module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily E. Tarasov, "General Fractional
   Dynamics", arXiv:2510.17806 (v1), https://arxiv.org/abs/2510.17806, DOI:
   https://doi.org/10.3390/math9131464. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.PrabhakarKernel
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import Papers.arxiv_2510_17806.SoninKernels
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator

/-!
# Examples of Non-Locality in the Form of Sonin Kernels

Formalizes Section 4 ("Examples Non-Locality in form of Sonin Kernels") of Vasily E. Tarasov,
*General Fractional Dynamics*, arXiv:2510.17806v1, for the first eight families of mutually
associated Sonin kernel pairs $(M, K) \in \mathcal{S}_{-1}$ (the ninth family with the Volterra
kernel is formalized in `VolterraKernel.lean`):
1. **Power-law kernels (`example1M`, `example1K`)**: $M(t) = h_\alpha(t) = t^{\alpha - 1} /
   \Gamma(\alpha)$ and $K(t) = h_{1 - \alpha}(t) = t^{-\alpha} / \Gamma(1 - \alpha)$ for
   $0 < \alpha < 1$.
2. **Tempered power-law and lower incomplete Gamma kernels (`example2M`, `example2K`)**:
   $M(t) = h_{\alpha, \lambda}(t) = \frac{t^{\alpha - 1}}{\Gamma(\alpha)}\mathrm{e}^{-\lambda t}$
   and $K(t) = h_{1 - \alpha, \lambda}(t) + \frac{\lambda^\alpha}{\Gamma(1 - \alpha)}
   \gamma(1 - \alpha, \lambda t)$ for $0 < \alpha < 1$ and $\lambda \ge 0$.
3. **Bessel and modified Bessel kernels (`example3M`, `example3K`)**:
   $M(t) = (\sqrt{t})^{\alpha - 1} J_{\alpha - 1}(2\sqrt{t})$ and
   $K(t) = (\sqrt{t})^{-\alpha} I_{-\alpha}(2\sqrt{t})$ for $0 < \alpha < 1$.
4. **Cosine and hyperbolic cosine kernels (`example4M`, `example4K`)**:
   $M(t) = \frac{\cos(2\sqrt{t})}{\sqrt{\pi t}}$ and
   $K(t) = \frac{\cosh(2\sqrt{t})}{\sqrt{\pi t}}$, the $\alpha = 1 / 2$ specialization of the
   Bessel/modified-Bessel Sonin pair.
5. **Two-term power-law and Mittag-Leffler kernels (`example5M`, `example5K`)**:
   $M(t) = h_{1 - \beta + \alpha}(t) + h_{1 - \beta}(t)$ and
   $K(t) = t^{\beta - 1} E_{\alpha, \beta}(-t^\alpha)$ for $0 < \alpha < \beta < 1$.
6. **Kummer confluent hypergeometric kernels (`example6M`, `example6K`,
   `kummerM_eq_Gamma_mul_prabhakar`)**:
   $M(t) = t^{\alpha - 1} \Phi(\beta, \alpha; -\lambda t)$ and
   $K(t) = \frac{\sin(\pi \alpha)}{\pi} t^{-\alpha} \Phi(-\beta, 1 - \alpha; -\lambda t)$ for
   $0 < \alpha < 1$ and $\beta, \lambda \in \mathbb{R}$, expressed via `Real.kummerM`.
7. **Complementary error function kernels (`example7MPaper`, `example7MRep`, `example7K`)**:
   disproof of the misprinted formula $M(t) = 1 + \frac{\lambda}{\Gamma(\alpha)\sqrt{t}}$ for all
   $\alpha \in \mathbb{R}$ at $\lambda = 2$ (and in particular $(\alpha, \lambda) = (1/2, 2)$) and
   proof of the repaired Samko–Cardoso Sonin pair $M(t) = \lambda + \frac{1}{\sqrt{\pi t}}$ and
   $K(t) = \frac{1}{\sqrt{\pi t}} - \lambda \mathrm{e}^{\lambda^2 t}
   \mathrm{erfc}(\lambda \sqrt{t})$ for all $\lambda > 0$.
8. **Mittag-Leffler relaxation kernels (`example8MPaper`, `example8MRep`, `example8K`)**:
   disproof of the misprinted formula $M(t) = 1 - \frac{\lambda}{\Gamma(\alpha)} t^{\alpha - 1}$ for
   all $0 < \alpha < 1$, $\lambda > 0$, and proof of the repaired Sonin pairs
   $M(t) = \frac{t^{\alpha - 1}}{\lambda \Gamma(\alpha)} - 1$ with
   $K(t) = \lambda t^{-\alpha} E_{1 - \alpha, 1 - \alpha}(\lambda t^{1 - \alpha})$ (and
   $M(t) = \frac{t^{\alpha - 1}}{\Gamma(\alpha)} - \lambda$ with
   $K(t) = t^{-\alpha} E_{1 - \alpha, 1 - \alpha}(\lambda t^{1 - \alpha})$).

## Main declarations

- `Papers.«arxiv-2510.17806».example1M`, `Papers.«arxiv-2510.17806».example1K`,
  `Papers.«arxiv-2510.17806».isSoninPair_example1`,
  `Papers.«arxiv-2510.17806».isSoninPair_example1_symm`: power-law Sonin pair.
- `Papers.«arxiv-2510.17806».example2M`, `Papers.«arxiv-2510.17806».example2K`,
  `Papers.«arxiv-2510.17806».isSoninPair_example2`,
  `Papers.«arxiv-2510.17806».isSoninPair_example2_symm`: tempered power-law and incomplete Gamma
  Sonin pair.
- `Papers.«arxiv-2510.17806».example3M`, `Papers.«arxiv-2510.17806».example3K`,
  `Papers.«arxiv-2510.17806».isSoninPair_example3`,
  `Papers.«arxiv-2510.17806».isSoninPair_example3_symm`: Bessel and modified Bessel Sonin pair.
- `Papers.«arxiv-2510.17806».example4M`, `Papers.«arxiv-2510.17806».example4K`,
  `Papers.«arxiv-2510.17806».isSoninPair_example4`,
  `Papers.«arxiv-2510.17806».isSoninPair_example4_symm`: cosine and hyperbolic cosine Sonin pair.
- `Papers.«arxiv-2510.17806».example5M`, `Papers.«arxiv-2510.17806».example5K`,
  `Papers.«arxiv-2510.17806».isSoninPair_example5`,
  `Papers.«arxiv-2510.17806».isSoninPair_example5_symm`: two-term power-law and Mittag-Leffler
  Sonin pair.
- `Papers.«arxiv-2510.17806».kummerM_eq_Gamma_mul_prabhakar`,
  `Papers.«arxiv-2510.17806».example6M`, `Papers.«arxiv-2510.17806».example6K`,
  `Papers.«arxiv-2510.17806».isSoninPair_example6`,
  `Papers.«arxiv-2510.17806».isSoninPair_example6_symm`: Kummer confluent hypergeometric Sonin
  pair on canonical `Real.kummerM`.
- `Papers.«arxiv-2510.17806».example7MPaper`, `Papers.«arxiv-2510.17806».example7MRep`,
  `Papers.«arxiv-2510.17806».example7K`, `Papers.«arxiv-2510.17806».isSoninPair_example7Rep`,
  `Papers.«arxiv-2510.17806».not_isSoninPair_example7Paper_all_alpha`,
  `Papers.«arxiv-2510.17806».not_isSoninPair_example7Paper`: complementary error function Sonin
  pair and universal-in-$\alpha$ counterexample to the misprinted formula.
- `Papers.«arxiv-2510.17806».example8MPaper`, `Papers.«arxiv-2510.17806».example8MRep`,
  `Papers.«arxiv-2510.17806».example8K`, `Papers.«arxiv-2510.17806».example8MAlt`,
  `Papers.«arxiv-2510.17806».example8KAlt`, `Papers.«arxiv-2510.17806».isSoninPair_example8Rep`,
  `Papers.«arxiv-2510.17806».isSoninPair_example8Alt`,
  `Papers.«arxiv-2510.17806».not_isSoninPair_example8Paper`: Mittag-Leffler relaxation Sonin pairs
  and counterexample to the misprinted formula.

## Source correspondence

* `GENERAL_FRACTIONAL_DYNAMICS_ForArXiV.tex` (Section 4,
  lines 809–969):
  - Example 3 (`\eqref{Example-1-M}`, `\eqref{Example-1-K}`, lines 832–843): `example1M`,
    `example1K`, `isSoninPair_example1`, `isSoninPair_example1_symm`.
  - Example 4 (`\eqref{Example-2-M}`, `\eqref{Example-2-K}`, lines 847–865): `example2M`,
    `example2K`, `isSoninPair_example2`, `isSoninPair_example2_symm`.
  - Example 5 (`\eqref{Example-3-M}`, `\eqref{Example-3-K}`, lines 869–888): `example3M`,
    `example3K`, `isSoninPair_example3`, `isSoninPair_example3_symm`.
  - Example 6 (`\eqref{Example-4-M}`, lines 891–901): `example4M`, `example4K`,
    `isSoninPair_example4`, `isSoninPair_example4_symm`.
  - Example 7 (`\eqref{Example-5-N}`, `\eqref{Example-5-K}`, lines 904–918): `example5M`,
    `example5K`, `isSoninPair_example5`, `isSoninPair_example5_symm`.
  - Example 8 (`\eqref{Example-6-M}`, `\eqref{Example-6-K}`, lines 921–936):
    `kummerM_eq_Gamma_mul_prabhakar`, `example6M`, `example6K`, `isSoninPair_example6`,
    `isSoninPair_example6_symm`.
  - Example 9 (`\eqref{Example-7-M}`, `\eqref{Example-7-K}`, lines 939–953): `example7MPaper`,
    `example7MRep`, `example7K`, `isSoninPair_example7Rep`,
    `not_isSoninPair_example7Paper_all_alpha`, `not_isSoninPair_example7Paper`.
  - Example 10 (`\eqref{Example-8-M}`, `\eqref{Example-8-K}`, lines 957–968): `example8MPaper`,
    `example8MRep`, `example8K`, `example8MAlt`, `example8KAlt`, `isSoninPair_example8Rep`,
    `isSoninPair_example8Alt`, `not_isSoninPair_example8Paper`.

## Formalization notes

1. **Section 4, Example 9 (`\eqref{Example-7-M}`, line 943 of `arXiv:2510.17806v1`)**:
   Prints $M(t) = 1 + \frac{\lambda}{\Gamma(\alpha)\sqrt{t}}$ paired with
   $K(t) = \frac{1}{\sqrt{\pi t}} - \lambda \mathrm{e}^{\lambda^2 t}
   \mathrm{erfc}(\lambda\sqrt{t})$, retaining a free $\alpha$ in $M$ and reversing the role of $1$
   and $\lambda$ relative to Samko–Cardoso Eq. (7.16)/(7.18); refuted for all
   $\alpha \in \mathbb{R}$ at $\lambda = 2$ in `not_isSoninPair_example7Paper_all_alpha` (and at
   $(\alpha, \lambda) = (1/2, 2)$ in `not_isSoninPair_example7Paper`) and repaired to
   $M(t) = \lambda + 1/\sqrt{\pi t}$ in `isSoninPair_example7Rep`.
2. **Section 4, Example 10 (`\eqref{Example-8-M}`, line 961 of `arXiv:2510.17806v1`)**:
   Prints $M(t) = 1 - \frac{\lambda}{\Gamma(\alpha)} t^{\alpha - 1}$ paired with
   $K(t) = \lambda t^{-\alpha} E_{1-\alpha, 1-\alpha}(\lambda t^{1-\alpha})$, inverting the sign
   and $\lambda$-factor relative to Samko–Cardoso Eq. (7.17)/(7.19); refuted for all
   $0 < \alpha < 1$, $\lambda > 0$ in `not_isSoninPair_example8Paper` and repaired in
   `isSoninPair_example8Rep` / `isSoninPair_example8Alt`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Nat Real Topology

namespace Papers.arxiv_2510_17806

/-! ### General Congruence and Prabhakar Semigroup Helpers for Sonin Pairs -/

/-- Membership in $C_{a, b}(0, \infty)$ is invariant under equality on $(0, \infty)$. -/
theorem MemCab.congr {a b : ℝ} {X₁ X₂ : ℝ → ℝ} (h : MemCab a b X₁) (heq : EqOn X₁ X₂ (Ioi 0)) :
    MemCab a b X₂ := by
  rcases h with ⟨p, hap, hpb, Y, hY, hX₁⟩
  exact ⟨p, hap, hpb, Y, hY, fun t ht ↦ (heq ht).symm.trans (hX₁ t ht)⟩

/-- Membership in $C_{a, b}(0, \infty)$ is preserved under left scalar multiplication. -/
theorem MemCab.const_mul {a b : ℝ} {X : ℝ → ℝ} (c : ℝ) (h : MemCab a b X) :
    MemCab a b (fun t ↦ c * X t) := by
  rcases h with ⟨p, hap, hpb, Y, hY, hX⟩
  refine ⟨p, hap, hpb, fun t ↦ c * Y t, continuousOn_const.mul hY, fun t ht ↦ ?_⟩
  dsimp only
  rw [hX t ht]
  ring

/-- The Sonin pair property $\mathcal{S}_{-1}$ depends only on the values of $M$ and $K$ on
$(0, \infty)$. -/
theorem IsSoninPair.congr {M₁ M₂ K₁ K₂ : ℝ → ℝ} (h : IsSoninPair M₁ K₁)
    (hM : EqOn M₁ M₂ (Ioi 0)) (hK : EqOn K₁ K₂ (Ioi 0)) :
    IsSoninPair M₂ K₂ := by
  refine ⟨h.1.congr hM, h.2.1.congr hK, fun t ht ↦ ?_⟩
  rw [← laplaceConv_congr_left (hM.mono fun u hu ↦ hu.1),
    ← laplaceConv_congr (hK.mono fun u hu ↦ hu.1)]
  exact h.2.2 t ht

/-- For $\rho > 0$ and $0 < \mu < 1$, the causal Prabhakar kernel
$e_{\rho, \mu}^\gamma(\omega; \cdot)$ belongs to $C_{-1, 0}(0, \infty)$. -/
theorem memCab_prabhakarKernel {ρ μ : ℝ} (hρ : 0 < ρ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (ω γ : ℝ) :
    MemCab (-1) 0 (Real.prabhakarKernel ρ μ ω γ) := by
  refine ⟨μ - 1, by linarith, by linarith,
    fun t ↦ Real.prabhakar ρ μ γ (ω * t ^ ρ), ?_, fun t _ ↦ rfl⟩
  exact ((Real.contDiff_prabhakar hρ μ γ).continuous.comp
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hρ.le))).continuousOn

/-- Laplace convolution semigroup identity for causal Prabhakar kernels on $(0, \infty)$:
for $\rho, \mu, \nu, t > 0$,
$(e_{\rho, \mu}^\gamma(\omega; \cdot) * e_{\rho, \nu}^\sigma(\omega; \cdot))(t) =
e_{\rho, \mu + \nu}^{\gamma + \sigma}(\omega; t)$. -/
theorem laplaceConv_prabhakarKernel_prabhakarKernel {ρ μ ν ω γ σ t : ℝ}
    (hρ : 0 < ρ) (hμ : 0 < μ) (hν : 0 < ν) (ht : 0 < t) :
    laplaceConv (Real.prabhakarKernel ρ μ ω γ) (Real.prabhakarKernel ρ ν ω σ) t =
      Real.prabhakarKernel ρ (μ + ν) ω (γ + σ) t := by
  have h := MeasureTheory.prabhakarIntegral_prabhakarKernel_sub (ω := ω) (γ := γ) (σ := σ)
    (a := 0) (x := t) hρ hμ hν ht
  simpa only [MeasureTheory.prabhakarIntegral_def, sub_zero, smul_eq_mul, laplaceConv_def] using h

/-- Complementary causal Prabhakar kernels $(c_1 e_{\rho, \mu}^\gamma(\omega; \cdot),
c_2 e_{\rho, 1 - \mu}^{-\gamma}(\omega; \cdot))$ with $\rho > 0$, $0 < \mu < 1$, and
$c_1 c_2 = 1$ form a Sonin pair in $\mathcal{S}_{-1}$. -/
theorem isSoninPair_const_mul_prabhakarKernel {ρ μ ω γ c₁ c₂ : ℝ}
    (hρ : 0 < ρ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc : c₁ * c₂ = 1) :
    IsSoninPair (fun t ↦ c₁ * Real.prabhakarKernel ρ μ ω γ t)
      (fun t ↦ c₂ * Real.prabhakarKernel ρ (1 - μ) ω (-γ) t) := by
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
  refine ⟨(memCab_prabhakarKernel hρ hμ0 hμ1 ω γ).const_mul c₁,
    (memCab_prabhakarKernel hρ h1μ (by linarith) ω (-γ)).const_mul c₂, fun t ht ↦ ?_⟩
  have hscale : laplaceConv (fun s ↦ c₁ * Real.prabhakarKernel ρ μ ω γ s)
      (fun s ↦ c₂ * Real.prabhakarKernel ρ (1 - μ) ω (-γ) s) t =
      (c₁ * c₂) * laplaceConv (Real.prabhakarKernel ρ μ ω γ)
        (Real.prabhakarKernel ρ (1 - μ) ω (-γ)) t := by
    rw [laplaceConv_def, laplaceConv_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  rw [hscale, hc, one_mul, laplaceConv_prabhakarKernel_prabhakarKernel hρ hμ0 h1μ ht,
    add_sub_cancel, add_neg_cancel, Real.prabhakarKernel_zero_gamma, sub_self, Real.rpow_zero,
    Real.Gamma_one, div_one]

/-- For $t > 0$, the $\gamma = -1$ Prabhakar kernel simplifies to the two-term power-law difference
$e_{\rho, \mu}^{-1}(\omega; t) = h_\mu(t) - \omega h_{\rho + \mu}(t)$. -/
theorem prabhakarKernel_neg_one_eq_powerKernel_sub (ρ μ ω : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.prabhakarKernel ρ μ ω (-1) t = powerKernel μ t - ω * powerKernel (ρ + μ) t := by
  rw [Real.prabhakarKernel_def, Real.prabhakar_neg_one_gamma, powerKernel_def, powerKernel_def]
  have hpow : t ^ (μ - 1) * t ^ ρ = t ^ (ρ + μ - 1) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  linear_combination -(ω / Real.Gamma (ρ + μ)) * hpow

/-! ### First Family: Power-Law Sonin Pair -/

/-- First kernel of the power-law Sonin pair: $M(t) = h_\alpha(t) = t^{\alpha - 1} /
\Gamma(\alpha)$. -/
noncomputable abbrev example1M (α t : ℝ) : ℝ :=
  powerKernel α t

/-- Second kernel of the power-law Sonin pair:
$K(t) = h_{1 - \alpha}(t) = t^{-\alpha} / \Gamma(1 - \alpha)$. -/
noncomputable abbrev example1K (α t : ℝ) : ℝ :=
  powerKernel (1 - α) t

/-- For $0 < \alpha < 1$, $(h_\alpha, h_{1 - \alpha})$ is a Sonin kernel pair in
$\mathcal{S}_{-1}$. -/
theorem isSoninPair_example1 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsSoninPair (example1M α) (example1K α) :=
  isSoninPair_powerKernel hα0 hα1

/-- By symmetry, $(h_{1 - \alpha}, h_\alpha)$ is a Sonin kernel pair in $\mathcal{S}_{-1}$ for
$0 < \alpha < 1$. -/
theorem isSoninPair_example1_symm {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsSoninPair (example1K α) (example1M α) :=
  (isSoninPair_example1 hα0 hα1).symm

/-! ### Second Family: Tempered Power-Law and Lower Incomplete Gamma Sonin Pair -/

/-- Tempered power-law kernel $h_{\alpha, \lambda}(t) = \frac{t^{\alpha - 1}}{\Gamma(\alpha)}
\mathrm{e}^{-\lambda t}$. -/
noncomputable def example2M (α lam t : ℝ) : ℝ :=
  powerKernel α t * Real.exp (-lam * t)

/-- Definitional unfolding of `example2M`. -/
lemma example2M_def (α lam t : ℝ) :
    example2M α lam t = powerKernel α t * Real.exp (-lam * t) := rfl

/-- Associated incomplete-Gamma kernel
$K(t) = h_{1 - \alpha, \lambda}(t) + \frac{\lambda^\alpha}{\Gamma(1 - \alpha)}
\gamma(1 - \alpha, \lambda t)$. -/
noncomputable def example2K (α lam t : ℝ) : ℝ :=
  example2M (1 - α) lam t +
    lam ^ α / Real.Gamma (1 - α) * TauCeti.lowerIncompleteGamma (1 - α) (lam * t)

/-- Definitional unfolding of `example2K`. -/
lemma example2K_def (α lam t : ℝ) :
    example2K α lam t =
      example2M (1 - α) lam t +
        lam ^ α / Real.Gamma (1 - α) * TauCeti.lowerIncompleteGamma (1 - α) (lam * t) := rfl

/-- At $\lambda = 0$ and $\alpha > 0$, `example2M α 0 = powerKernel α`. -/
@[simp, grind =] theorem example2M_zero_right (α t : ℝ) :
    example2M α 0 t = powerKernel α t := by
  simp [example2M_def]

/-- At $\lambda = 0$ and $\alpha > 0$, `example2K α 0 = powerKernel (1 - α)`. -/
theorem example2K_zero_right {α : ℝ} (hα : 0 < α) (t : ℝ) :
    example2K α 0 t = powerKernel (1 - α) t := by
  simp [example2K_def, Real.zero_rpow hα.ne']

/-- For $0 < \alpha < 1$ and all $\lambda \in \mathbb{R}$, `example2M α lam` belongs to
$C_{-1, 0}(0, \infty)$. -/
theorem memCab_example2M {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (lam : ℝ) :
    MemCab (-1) 0 (example2M α lam) := by
  refine ⟨α - 1, by linarith, by linarith,
    fun t ↦ Real.exp (-lam * t) / Real.Gamma α,
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const _).continuousOn,
    fun t _ ↦ ?_⟩
  rw [example2M_def, powerKernel_def]
  ring

/-- For $0 < \alpha < 1$ and all $\lambda \in \mathbb{R}$, `example2K α lam` belongs to
$C_{-1, 0}(0, \infty)$. -/
theorem memCab_example2K {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (lam : ℝ) :
    MemCab (-1) 0 (example2K α lam) := by
  refine ⟨-α, by linarith, by linarith,
    fun t ↦ Real.exp (-lam * t) / Real.Gamma (1 - α) +
      t ^ α * (lam ^ α / Real.Gamma (1 - α) * TauCeti.lowerIncompleteGamma (1 - α) (lam * t)),
    ?_, fun t ht ↦ ?_⟩
  · have h1 : Continuous fun t : ℝ ↦ Real.exp (-lam * t) / Real.Gamma (1 - α) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const _
    have h2 : Continuous fun t : ℝ ↦ t ^ α :=
      continuous_id.rpow_const fun _ ↦ Or.inr hα0.le
    have h3 : Continuous fun t : ℝ ↦
        lam ^ α / Real.Gamma (1 - α) * TauCeti.lowerIncompleteGamma (1 - α) (lam * t) :=
      continuous_const.mul
        ((TauCeti.continuous_lowerIncompleteGamma (1 - α)).comp
          (continuous_const.mul continuous_id))
    exact (h1.add (h2.mul h3)).continuousOn
  · have hpow : t ^ (-α) * t ^ α = 1 := by
      rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
    rw [example2K_def, example2M_def, powerKernel_def, show 1 - α - 1 = -α by ring]
    linear_combination (lam ^ α / Real.Gamma (1 - α) *
      TauCeti.lowerIncompleteGamma (1 - α) (lam * t)) * hpow.symm

/-- Exponential damping of the power-law Beta convolution: for $0 < \alpha < 1$,
$\lambda \in \mathbb{R}$, and $t > 0$,
$(h_{\alpha, \lambda} * h_{1 - \alpha, \lambda})(t) = \mathrm{e}^{-\lambda t}$. -/
theorem laplaceConv_example2M_example2M {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    laplaceConv (example2M α lam) (example2M (1 - α) lam) t = Real.exp (-lam * t) := by
  have hcongr : laplaceConv (example2M α lam) (example2M (1 - α) lam) t =
      Real.exp (-lam * t) * laplaceConv (powerKernel α) (powerKernel (1 - α)) t := by
    rw [laplaceConv_def, laplaceConv_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    simp only [example2M_def]
    have hexp : Real.exp (-lam * (t - τ)) * Real.exp (-lam * τ) = Real.exp (-lam * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linear_combination powerKernel α (t - τ) * powerKernel (1 - α) τ * hexp
  rw [hcongr, (isSoninPair_powerKernel hα0 hα1).2.2 t ht, mul_one]

private lemma lowerIncompleteGamma_term_eq_laplaceConv {α lam t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 ≤ lam) (ht : 0 < t) :
    lam ^ α / Real.Gamma (1 - α) * TauCeti.lowerIncompleteGamma (1 - α) (lam * t) =
      lam * laplaceConv (example2M (1 - α) lam) (fun _ ↦ 1) t := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp [Real.zero_rpow hα0.ne']
  · have hlt : 0 ≤ lam * t := by positivity
    rw [TauCeti.lowerIncompleteGamma_eq_integral hlt, laplaceConv_comm,
      laplaceConv_eq_intervalIntegral ht.le]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun v : ℝ ↦ v ^ (1 - α - 1) * Real.exp (-v)) (a := (0 : ℝ)) (b := t) hlam_pos.ne'
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hpull : (∫ v in (0 : ℝ)..lam * t, v ^ (1 - α - 1) * Real.exp (-v)) =
        lam * ∫ u in (0 : ℝ)..t, (lam * u) ^ (1 - α - 1) * Real.exp (-(lam * u)) := by
      calc (∫ v in (0 : ℝ)..lam * t, v ^ (1 - α - 1) * Real.exp (-v))
          = lam * (lam⁻¹ * ∫ v in (0 : ℝ)..lam * t, v ^ (1 - α - 1) * Real.exp (-v)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul]
        _ = lam * ∫ u in (0 : ℝ)..t, (lam * u) ^ (1 - α - 1) * Real.exp (-(lam * u)) := by
            rw [← hcomp]
    rw [hpull]
    have hcongr : (∫ u in (0 : ℝ)..t, (lam * u) ^ (1 - α - 1) * Real.exp (-(lam * u))) =
        lam ^ (-α) * Real.Gamma (1 - α) *
          ∫ u in (0 : ℝ)..t, 1 * example2M (1 - α) lam u := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.le,
        intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      simp only [example2M_def, powerKernel_def, show 1 - α - 1 = -α by ring, one_mul,
        Real.mul_rpow hlam_pos.le hu.1.le, neg_mul]
      field_simp [hG]
    rw [hcongr]
    have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hpow : lam ^ α * lam ^ (-α) = 1 := by
      rw [← Real.rpow_add hlam_pos, add_neg_cancel, Real.rpow_zero]
    calc lam ^ α / Real.Gamma (1 - α) *
          (lam * (lam ^ (-α) * Real.Gamma (1 - α) *
            ∫ u in (0 : ℝ)..t, 1 * example2M (1 - α) lam u))
        = (lam ^ α * lam ^ (-α)) * (Real.Gamma (1 - α) / Real.Gamma (1 - α)) *
            (lam * ∫ u in (0 : ℝ)..t, 1 * example2M (1 - α) lam u) := by ring
      _ = lam * ∫ u in (0 : ℝ)..t, 1 * example2M (1 - α) lam u := by
          rw [hpow, div_self hG, one_mul, one_mul]

/-- For $0 < \alpha < 1$ and $\lambda \ge 0$, $(h_{\alpha, \lambda}, K)$ defined by `example2M` and
`example2K` is a Sonin kernel pair in $\mathcal{S}_{-1}$. -/
theorem isSoninPair_example2 {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 ≤ lam) :
    IsSoninPair (example2M α lam) (example2K α lam) := by
  have hM1 : MemCab (-1) 0 (example2M α lam) := memCab_example2M hα0 hα1 lam
  have hM2 : MemCab (-1) 0 (example2M (1 - α) lam) :=
    memCab_example2M (by linarith) (by linarith) lam
  have hK : MemCab (-1) 0 (example2K α lam) := memCab_example2K hα0 hα1 lam
  refine ⟨hM1, hK, fun t ht ↦ ?_⟩
  let R : ℝ → ℝ := fun s ↦ lam * laplaceConv (example2M (1 - α) lam) (fun _ ↦ 1) s
  have hone : MemCnegOne (fun _ : ℝ ↦ (1 : ℝ)) :=
    memCnegOne_of_continuousOn_Ici continuousOn_const
  have hR_mem : MemCnegOne R := by
    rcases (hM2.memCnegOne le_rfl).laplaceConv hone with ⟨p, hp, Y, hY, hRY⟩
    exact ⟨p, hp, fun s ↦ lam * Y s, continuousOn_const.mul hY, fun s hs ↦ by
      dsimp [R]; rw [hRY s hs]; ring⟩
  have hK_eq : EqOn (example2K α lam) (example2M (1 - α) lam + R) (Ioo 0 t) := fun s hs ↦ by
    simp only [Pi.add_apply, R, example2K_def,
      lowerIncompleteGamma_term_eq_laplaceConv hα0 hα1 hlam hs.1]
  rw [laplaceConv_congr hK_eq,
    laplaceConv_add ((hM1.memCnegOne le_rfl).integrableOn_laplaceConv (hM2.memCnegOne le_rfl) ht)
      ((hM1.memCnegOne le_rfl).integrableOn_laplaceConv hR_mem ht),
    laplaceConv_example2M_example2M hα0 hα1 lam ht]
  dsimp only [R]
  rw [laplaceConv_const_mul,
    laplaceConv_assoc (hM1.memCnegOne le_rfl) (hM2.memCnegOne le_rfl) hone ht]
  have hconv_exp : EqOn (laplaceConv (example2M α lam) (example2M (1 - α) lam))
      (fun u ↦ Real.exp (-lam * u)) (Ioo 0 t) :=
    fun u hu ↦ laplaceConv_example2M_example2M hα0 hα1 lam hu.1
  rw [laplaceConv_congr_left hconv_exp, laplaceConv_comm, laplaceConv_eq_intervalIntegral ht.le]
  have hint_exp : lam * (∫ τ in (0 : ℝ)..t, 1 * Real.exp (-lam * τ)) =
      ∫ τ in (0 : ℝ)..t, lam * Real.exp (-lam * τ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hftc : (∫ τ in (0 : ℝ)..t, lam * Real.exp (-lam * τ)) = 1 - Real.exp (-lam * t) := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-lam * s)) (lam * Real.exp (-lam * u)) u := fun u _ ↦
      (((hasDerivAt_id' u).const_mul (-lam)).exp).neg.congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul lam
        |>.intervalIntegrable 0 t)]
    simp
    ring
  rw [hint_exp, hftc, add_sub_cancel]

/-- By symmetry, $(K, h_{\alpha, \lambda})$ is a Sonin kernel pair in $\mathcal{S}_{-1}$ for
$0 < \alpha < 1$ and $\lambda \ge 0$. -/
theorem isSoninPair_example2_symm {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 ≤ lam) :
    IsSoninPair (example2K α lam) (example2M α lam) :=
  (isSoninPair_example2 hα0 hα1 hlam).symm

/-! ### Third Family: Bessel and Modified Bessel Sonin Pair -/

/-- First kernel of the third Sonin family:
$M(t) = (\sqrt{t})^{\alpha - 1} J_{\alpha - 1}(2\sqrt{t})$. -/
noncomputable def example3M (α t : ℝ) : ℝ :=
  (Real.sqrt t) ^ (α - 1) * Real.besselJ (α - 1) (2 * Real.sqrt t)

/-- Definitional unfolding of `example3M`. -/
lemma example3M_def (α t : ℝ) :
    example3M α t = (Real.sqrt t) ^ (α - 1) * Real.besselJ (α - 1) (2 * Real.sqrt t) := rfl

/-- Second kernel of the third Sonin family:
$K(t) = (\sqrt{t})^{-\alpha} I_{-\alpha}(2\sqrt{t})$. -/
noncomputable def example3K (α t : ℝ) : ℝ :=
  (Real.sqrt t) ^ (-α) * Real.besselI (-α) (2 * Real.sqrt t)

/-- Definitional unfolding of `example3K`. -/
lemma example3K_def (α t : ℝ) :
    example3K α t = (Real.sqrt t) ^ (-α) * Real.besselI (-α) (2 * Real.sqrt t) := rfl

/-- For $t > 0$, `example3M α t` equals $t^{\alpha - 1}\,{}_0\tilde{F}_1(-; \alpha; -t)$. -/
theorem example3M_eq_rpow_mul_regularizedHGFun (α : ℝ) {t : ℝ} (ht : 0 < t) :
    example3M α t = t ^ (α - 1) * (Complex.regularizedHGFun 0 {(α : ℂ)} (-t : ℝ)).re := by
  have hsq : (2 * Real.sqrt t / 2) ^ 2 = t := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sq_sqrt ht.le]
  have hpow : (Real.sqrt t) ^ (α - 1) * (Real.sqrt t) ^ (α - 1) = t ^ (α - 1) := by
    rw [← Real.mul_rpow (Real.sqrt_nonneg t) (Real.sqrt_nonneg t), Real.mul_self_sqrt ht.le]
  rw [example3M_def, Real.besselJ_eq_rpow_mul, hsq,
    show 2 * Real.sqrt t / 2 = Real.sqrt t by ring,
    show α - 1 + 1 = α by ring, ← mul_assoc, hpow]

/-- For $t > 0$, `example3K α t` equals $t^{-\alpha}\,{}_0\tilde{F}_1(-; 1 - \alpha; t)$. -/
theorem example3K_eq_rpow_mul_regularizedHGFun (α : ℝ) {t : ℝ} (ht : 0 < t) :
    example3K α t = t ^ (-α) * (Complex.regularizedHGFun 0 {((1 - α : ℝ) : ℂ)} (t : ℝ)).re := by
  have hsq : (2 * Real.sqrt t / 2) ^ 2 = t := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sq_sqrt ht.le]
  have hpow : (Real.sqrt t) ^ (-α) * (Real.sqrt t) ^ (-α) = t ^ (-α) := by
    rw [← Real.mul_rpow (Real.sqrt_nonneg t) (Real.sqrt_nonneg t), Real.mul_self_sqrt ht.le]
  rw [example3K_def, Real.besselI_eq_rpow_mul, hsq,
    show 2 * Real.sqrt t / 2 = Real.sqrt t by ring,
    show -α + 1 = 1 - α by ring, ← mul_assoc, hpow]

/-- For $0 < \alpha < 1$, `example3M α` belongs to $C_{-1, 0}(0, \infty)$. -/
theorem memCab_example3M {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    MemCab (-1) 0 (example3M α) := by
  refine ⟨α - 1, by linarith, by linarith,
    fun t ↦ (Complex.regularizedHGFun 0 {(α : ℂ)} (-t : ℝ)).re,
    (Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
      (continuous_const.prodMk continuous_neg)).continuousOn,
    fun t ht ↦ example3M_eq_rpow_mul_regularizedHGFun α ht⟩

/-- For $0 < \alpha < 1$, `example3K α` belongs to $C_{-1, 0}(0, \infty)$. -/
theorem memCab_example3K {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    MemCab (-1) 0 (example3K α) := by
  refine ⟨-α, by linarith, by linarith,
    fun t ↦ (Complex.regularizedHGFun 0 {((1 - α : ℝ) : ℂ)} (t : ℝ)).re,
    (Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
      (continuous_const.prodMk continuous_id)).continuousOn,
    fun t ht ↦ example3K_eq_rpow_mul_regularizedHGFun α ht⟩

private lemma summable_norm_regularizedHGFun_zero_singleton_real {b : ℝ} (hb : 0 < b) (y : ℝ) :
    Summable fun n : ℕ ↦ ‖y ^ n / ((n ! : ℝ) * Real.Gamma (b + n))‖ := by
  refine (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re b |y|).summable.congr fun n ↦ ?_
  have hG : 0 < Real.Gamma (b + n) := Real.Gamma_pos_of_pos (by positivity)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, Nat.abs_cast, abs_of_pos hG]

private lemma sum_antidiagonal_pow_div_factorial (a b : ℝ) (k : ℕ) :
    (∑ ij ∈ Finset.antidiagonal k, a ^ ij.1 * b ^ ij.2 / ((ij.1 ! : ℝ) * (ij.2 ! : ℝ))) =
      (a + b) ^ k / (k ! : ℝ) := by
  have hbin := Commute.add_pow' (Commute.all a b) k
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  refine mul_left_cancel₀ hkf ?_
  rw [hbin, mul_div_cancel₀ _ hkf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hk : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
  have hchoose : ((k.choose ij.1 : ℝ) * (ij.1 ! : ℝ) * (ij.2 ! : ℝ)) = (k ! : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le.intro hk)
    rw [show k - ij.1 = ij.2 by omega] at hnat
    exact_mod_cast hnat
  have hf1 : (ij.1 ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ij.1.factorial_ne_zero
  have hf2 : (ij.2 ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ij.2.factorial_ne_zero
  rw [← hchoose, nsmul_eq_mul]
  field_simp [hf1, hf2]

/-- For $0 < \alpha < 1$, the Bessel and modified Bessel kernels
`example3M α` and `example3K α` form a Sonin pair in $\mathcal{S}_{-1}$. -/
theorem isSoninPair_example3 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsSoninPair (example3M α) (example3K α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  refine ⟨memCab_example3M hα0 hα1, memCab_example3K hα0 hα1, fun t ht ↦ ?_⟩
  let term : ℝ → ℕ → ℕ → ℝ → ℝ := fun s i j τ ↦
    (s ^ i / ((i ! : ℝ) * (j ! : ℝ))) *
      (powerKernel (α + i) (t - τ) * powerKernel (1 - α + j) τ)
  let F : ℝ → ℕ → ℝ → ℝ := fun s k τ ↦
    ∑ ij ∈ Finset.antidiagonal k, term s ij.1 ij.2 τ
  have hF_int : ∀ s k, IntegrableOn (F s k) (Ioo 0 t) := fun s k ↦
    integrable_finsetSum _ fun ij _ ↦
      ((memCnegOne_powerKernel (by positivity : 0 < α + ij.1)).integrableOn_laplaceConv
        (memCnegOne_powerKernel (by positivity : 0 < 1 - α + ij.2)) ht).const_mul _
  have hFk_eval : ∀ s k, (∫ τ in Ioo 0 t, F s k τ) =
      ((s + 1) ^ k / (k ! : ℝ)) * powerKernel ((k + 1 : ℕ) : ℝ) t := fun s k ↦ by
    change (∫ τ in Ioo 0 t, ∑ ij ∈ Finset.antidiagonal k, term s ij.1 ij.2 τ) = _
    rw [integral_finsetSum _ fun ij _ ↦
      ((memCnegOne_powerKernel (by positivity)).integrableOn_laplaceConv
        (memCnegOne_powerKernel (by positivity)) ht).const_mul _]
    have hterms : (∑ ij ∈ Finset.antidiagonal k, ∫ τ in Ioo 0 t, term s ij.1 ij.2 τ) =
        (∑ ij ∈ Finset.antidiagonal k, s ^ ij.1 * 1 ^ ij.2 / ((ij.1 ! : ℝ) * (ij.2 ! : ℝ))) *
          powerKernel ((k + 1 : ℕ) : ℝ) t := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hk : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
      dsimp only [term]
      rw [integral_const_mul, ← laplaceConv_def,
        laplaceConv_powerKernel_powerKernel (by positivity) (by positivity) ht,
        show α + (ij.1 : ℝ) + (1 - α + (ij.2 : ℝ)) = ((k + 1 : ℕ) : ℝ) by
          rw [← hk]; push_cast; ring,
        one_pow, mul_one]
    rw [hterms, sum_antidiagonal_pow_div_factorial s 1 k]
  have hnorm_le : ∀ k : ℕ, (∫ τ in Ioo 0 t, ‖F (-1) k τ‖) ≤ (2 * t) ^ k / (k ! : ℝ) := fun k ↦ by
    have hmono : (∫ τ in Ioo 0 t, ‖F (-1) k τ‖) ≤ ∫ τ in Ioo 0 t, F 1 k τ := by
      refine setIntegral_mono_on (hF_int (-1) k).norm (hF_int 1 k) measurableSet_Ioo fun τ hτ ↦ ?_
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij _ ↦ ?_)
      have hp1 : 0 ≤ powerKernel (α + ij.1) (t - τ) := by
        rw [powerKernel_def]
        exact div_nonneg (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)
          (Real.Gamma_pos_of_pos (by positivity)).le
      have hp2 : 0 ≤ powerKernel (1 - α + ij.2) τ := by
        rw [powerKernel_def]
        exact div_nonneg (Real.rpow_nonneg hτ.1.le _)
          (Real.Gamma_pos_of_pos (by positivity)).le
      dsimp only [term]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (ij.1 ! : ℝ) * (ij.2 ! : ℝ)),
        abs_of_nonneg (mul_nonneg hp1 hp2)]
    refine hmono.trans ?_
    rw [hFk_eval 1 k, powerKernel_nat_succ k ht, show (1 + 1 : ℝ) = 2 by norm_num,
      div_mul_div_comm, ← mul_pow, ← div_div]
    have hfac : (1 : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast k.factorial_pos
    calc (2 * t) ^ k / (k ! : ℝ) / (k ! : ℝ)
        ≤ (2 * t) ^ k / (k ! : ℝ) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac
      _ = (2 * t) ^ k / (k ! : ℝ) := div_one _
  have htsum := hasSum_integral_of_summable_integral_norm (hF_int (-1))
    (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_le
      (Real.summable_pow_div_factorial (2 * t)))
  have hcongr : laplaceConv (example3M α) (example3K α) t =
      ∫ τ in Ioo 0 t, ∑' k : ℕ, F (-1) k τ := by
    rw [laplaceConv_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have hsub : 0 < t - τ := sub_pos.mpr hτ.2
    rw [example3M_eq_rpow_mul_regularizedHGFun α hsub,
      example3K_eq_rpow_mul_regularizedHGFun α hτ.1]
    have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_regularizedHGFun_zero_singleton_real hα0 (-(t - τ)))
      (summable_norm_regularizedHGFun_zero_singleton_real h1α τ)
    rw [(Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re α (-(t - τ))).tsum_eq,
      (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (1 - α) τ).tsum_eq] at hprod
    rw [show (t - τ) ^ (α - 1) * (Complex.regularizedHGFun 0 {(α : ℂ)} (-(t - τ) : ℝ)).re *
          (τ ^ (-α) * (Complex.regularizedHGFun 0 {((1 - α : ℝ) : ℂ)} (τ : ℝ)).re) =
        ((t - τ) ^ (α - 1) * τ ^ (-α)) *
          ((Complex.regularizedHGFun 0 {(α : ℂ)} (-(t - τ) : ℝ)).re *
            (Complex.regularizedHGFun 0 {((1 - α : ℝ) : ℂ)} (τ : ℝ)).re) by ring,
      hprod, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [F]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    dsimp only [term]
    have hp1 : (t - τ) ^ (α - 1) * (-(t - τ)) ^ ij.1 =
        (-1 : ℝ) ^ ij.1 * (t - τ) ^ (α + (ij.1 : ℝ) - 1) := by
      rw [show -(t - τ) = (-1 : ℝ) * (t - τ) by ring, mul_pow, ← mul_assoc,
        mul_comm ((t - τ) ^ (α - 1)), mul_assoc, ← Real.rpow_natCast (t - τ),
        ← Real.rpow_add hsub, show α - 1 + (ij.1 : ℝ) = α + (ij.1 : ℝ) - 1 by ring]
    have hp2 : τ ^ (-α) * τ ^ ij.2 = τ ^ (1 - α + (ij.2 : ℝ) - 1) := by
      rw [← Real.rpow_natCast τ, ← Real.rpow_add hτ.1,
        show -α + (ij.2 : ℝ) = 1 - α + (ij.2 : ℝ) - 1 by ring]
    simp only [powerKernel_def]
    linear_combination ((-1 : ℝ) ^ ij.1 * (t - τ) ^ (α + (ij.1 : ℝ) - 1) * hp2 +
      τ ^ (-α) * τ ^ ij.2 * hp1) /
      ((ij.1 ! : ℝ) * Real.Gamma (α + ij.1) * ((ij.2 ! : ℝ) * Real.Gamma (1 - α + ij.2)))
  rw [hcongr]
  rw [funext (hFk_eval (-1))] at htsum
  refine htsum.unique ?_
  convert hasSum_ite_eq 0 (1 : ℝ) with k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [powerKernel_one ht]
  · simp [hk.ne', zero_pow hk.ne']

/-- By symmetry, `(example3K α, example3M α)` is a Sonin kernel pair in $\mathcal{S}_{-1}$ for
$0 < \alpha < 1$. -/
theorem isSoninPair_example3_symm {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsSoninPair (example3K α) (example3M α) :=
  (isSoninPair_example3 hα0 hα1).symm

/-! ### Fourth Family: Cosine and Hyperbolic Cosine Sonin Pair -/

/-- First kernel of the fourth Sonin family:
$M(t) = \frac{\cos(2\sqrt{t})}{\sqrt{\pi t}}$. -/
noncomputable def example4M (t : ℝ) : ℝ :=
  Real.cos (2 * Real.sqrt t) / Real.sqrt (Real.pi * t)

/-- Definitional unfolding of `example4M`. -/
lemma example4M_def (t : ℝ) :
    example4M t = Real.cos (2 * Real.sqrt t) / Real.sqrt (Real.pi * t) := rfl

/-- Second kernel of the fourth Sonin family:
$K(t) = \frac{\cosh(2\sqrt{t})}{\sqrt{\pi t}}$. -/
noncomputable def example4K (t : ℝ) : ℝ :=
  Real.cosh (2 * Real.sqrt t) / Real.sqrt (Real.pi * t)

/-- Definitional unfolding of `example4K`. -/
lemma example4K_def (t : ℝ) :
    example4K t = Real.cosh (2 * Real.sqrt t) / Real.sqrt (Real.pi * t) := rfl

private lemma regularizedHGFun_one_half_eq_mittagLeffler (y : ℝ) :
    (Complex.regularizedHGFun 0 {((1 / 2 : ℝ) : ℂ)} (y : ℝ)).re =
      Real.mittagLeffler 2 1 (4 * y) / Real.sqrt Real.pi := by
  refine (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (1 / 2) y).unique ?_
  have hml := (Real.hasSum_mittagLeffler (α := 2) two_pos 1 (4 * y)).div_const (Real.sqrt Real.pi)
  refine hml.congr_fun fun m ↦ ?_
  rw [show 1 / 2 + (m : ℝ) = (m : ℝ) + 1 / 2 by ring, Real.Gamma_nat_add_half_eq_factorial m,
    show 2 * (m : ℝ) + 1 = ((2 * m : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, mul_pow]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hmf : (m ! : ℝ) ≠ 0 := by positivity
  have h2mf : ((2 * m)! : ℝ) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hpi, hmf, h2mf, h4]

/-- On $(0, \infty)$, `example4M` is the $\alpha = 1 / 2$ specialization of `example3M`. -/
theorem eqOn_example4M_example3M :
    EqOn example4M (example3M (1 / 2)) (Ioi 0) := fun t ht ↦ by
  have ht' : 0 < t := ht
  have hpow : t ^ (1 / 2 - 1 : ℝ) = (Real.sqrt t)⁻¹ := by
    rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by ring, Real.rpow_neg ht'.le, Real.sqrt_eq_rpow]
  have h4t : 4 * (-t) = -(2 * Real.sqrt t) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ht'.le]
    ring
  rw [example3M_eq_rpow_mul_regularizedHGFun (1 / 2) ht',
    regularizedHGFun_one_half_eq_mittagLeffler (-t), h4t,
    Real.mittagLeffler_two_one_neg_sq, hpow, example4M_def, Real.sqrt_mul Real.pi_pos.le]
  ring

/-- On $(0, \infty)$, `example4K` is the $\alpha = 1 / 2$ specialization of `example3K`. -/
theorem eqOn_example4K_example3K :
    EqOn example4K (example3K (1 / 2)) (Ioi 0) := fun t ht ↦ by
  have ht' : 0 < t := ht
  have hpow : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
    rw [Real.rpow_neg ht'.le, Real.sqrt_eq_rpow]
  have h4t : 4 * t = (2 * Real.sqrt t) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ht'.le]
    ring
  rw [example3K_eq_rpow_mul_regularizedHGFun (1 / 2) ht',
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    regularizedHGFun_one_half_eq_mittagLeffler t, h4t,
    Real.mittagLeffler_two_one_sq, hpow, example4K_def, Real.sqrt_mul Real.pi_pos.le]
  ring

/-- The cosine and hyperbolic cosine kernels `(example4M, example4K)` form a Sonin pair in
$\mathcal{S}_{-1}$. -/
theorem isSoninPair_example4 :
    IsSoninPair example4M example4K :=
  (isSoninPair_example3 (α := 1 / 2) (by norm_num) (by norm_num)).congr
    eqOn_example4M_example3M.symm eqOn_example4K_example3K.symm

/-- By symmetry, `(example4K, example4M)` is a Sonin kernel pair in $\mathcal{S}_{-1}$. -/
theorem isSoninPair_example4_symm :
    IsSoninPair example4K example4M :=
  isSoninPair_example4.symm

/-! ### Fifth Family: Two-Term Power-Law and Mittag-Leffler Sonin Pair -/

/-- First kernel of the fifth Sonin family:
$M(t) = h_{1 - \beta + \alpha}(t) + h_{1 - \beta}(t)$. -/
noncomputable def example5M (α β t : ℝ) : ℝ :=
  powerKernel (1 - β + α) t + powerKernel (1 - β) t

/-- Definitional unfolding of `example5M`. -/
lemma example5M_def (α β t : ℝ) :
    example5M α β t = powerKernel (1 - β + α) t + powerKernel (1 - β) t := rfl

/-- Second kernel of the fifth Sonin family:
$K(t) = t^{\beta - 1} E_{\alpha, \beta}(-t^\alpha)$. -/
noncomputable def example5K (α β t : ℝ) : ℝ :=
  t ^ (β - 1) * Real.mittagLeffler α β (-(t ^ α))

/-- Definitional unfolding of `example5K`. -/
lemma example5K_def (α β t : ℝ) :
    example5K α β t = t ^ (β - 1) * Real.mittagLeffler α β (-(t ^ α)) := rfl

/-- For $0 < \alpha < \beta < 1$, $(h_{1 - \beta + \alpha} + h_{1 - \beta},
t^{\beta - 1} E_{\alpha, \beta}(-t^\alpha))$ is a Sonin kernel pair in $\mathcal{S}_{-1}$. -/
theorem isSoninPair_example5 {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) :
    IsSoninPair (example5M α β) (example5K α β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  have hbase := isSoninPair_const_mul_prabhakarKernel (ρ := α) (μ := 1 - β) (ω := -1) (γ := -1)
    (c₁ := 1) (c₂ := 1) hα h1β (by linarith) (mul_one 1)
  refine hbase.congr (fun t ht ↦ ?_) (fun t _ ↦ ?_)
  · dsimp only
    rw [one_mul, prabhakarKernel_neg_one_eq_powerKernel_sub α (1 - β) (-1) ht, example5M_def,
      show α + (1 - β) = 1 - β + α by ring]
    ring
  · dsimp only
    rw [one_mul, Real.prabhakarKernel_def, show 1 - (1 - β) = β by ring, neg_neg,
      Real.prabhakar_one_gamma, neg_one_mul, example5K_def]

/-- By symmetry, $(t^{\beta - 1} E_{\alpha, \beta}(-t^\alpha),
h_{1 - \beta + \alpha} + h_{1 - \beta})$ is a Sonin kernel pair in $\mathcal{S}_{-1}$ for
$0 < \alpha < \beta < 1$. -/
theorem isSoninPair_example5_symm {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) :
    IsSoninPair (example5K α β) (example5M α β) :=
  (isSoninPair_example5 hα hαβ hβ).symm

/-! ### Sixth Family: Kummer Confluent Hypergeometric Sonin Pair -/

/-- When $b > 0$, `Real.kummerM a b x = Real.Gamma b * Real.prabhakar 1 b a x`. -/
theorem kummerM_eq_Gamma_mul_prabhakar (a : ℝ) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Real.kummerM a b x = Real.Gamma b * Real.prabhakar 1 b a x := by
  have hreg : Complex.regularizedHGFun {(a : ℂ)} {(b : ℂ)} (x : ℂ) =
      Complex.prabhakar ((1 : ℝ) : ℂ) (b : ℂ) (a : ℂ) (x : ℂ) := by
    rw [← (Complex.hasSum_regularizedHGFun (a := {(a : ℂ)}) (b := {(b : ℂ)}) (by simp)
      (x : ℂ)).tsum_eq, Complex.prabhakar_def]
    refine tsum_congr fun n ↦ ?_
    simp [Complex.regularizedHGFunCoeff, add_comm (b : ℂ), div_eq_mul_inv, mul_comm]
  have hb_ne : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Real.kummerM_def, Complex.kummerM_eq_Gamma_mul_regularizedHGFun (a : ℂ) hb_ne (x : ℂ),
    hreg, Complex.Gamma_ofReal, Complex.re_ofReal_mul, ← Real.prabhakar_def]

/-- First kernel of the sixth Sonin family:
$M(t) = t^{\alpha - 1} \Phi(\beta, \alpha; -\lambda t)$. -/
noncomputable def example6M (α β lam t : ℝ) : ℝ :=
  t ^ (α - 1) * Real.kummerM β α (-lam * t)

/-- Definitional unfolding of `example6M`. -/
lemma example6M_def (α β lam t : ℝ) :
    example6M α β lam t = t ^ (α - 1) * Real.kummerM β α (-lam * t) := rfl

/-- Second kernel of the sixth Sonin family:
$K(t) = \frac{\sin(\pi \alpha)}{\pi} t^{-\alpha} \Phi(-\beta, 1 - \alpha; -\lambda t)$. -/
noncomputable def example6K (α β lam t : ℝ) : ℝ :=
  Real.sin (Real.pi * α) / Real.pi * t ^ (-α) * Real.kummerM (-β) (1 - α) (-lam * t)

/-- Definitional unfolding of `example6K`. -/
lemma example6K_def (α β lam t : ℝ) :
    example6K α β lam t =
      Real.sin (Real.pi * α) / Real.pi * t ^ (-α) * Real.kummerM (-β) (1 - α) (-lam * t) := rfl

/-- For $0 < \alpha < 1$ and $\beta, \lambda \in \mathbb{R}$, the Kummer confluent hypergeometric
kernels `example6M α β lam` and `example6K α β lam` form a Sonin pair in $\mathcal{S}_{-1}$. -/
theorem isSoninPair_example6 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (β lam : ℝ) :
    IsSoninPair (example6M α β lam) (example6K α β lam) := by
  have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hbase := isSoninPair_const_mul_prabhakarKernel (ρ := 1) (μ := α) (ω := -lam) (γ := β)
    (c₁ := Real.Gamma α) (c₂ := (Real.Gamma α)⁻¹) zero_lt_one hα0 hα1 (mul_inv_cancel₀ hGα)
  refine hbase.congr (fun t _ ↦ ?_) (fun t _ ↦ ?_)
  · dsimp only
    rw [example6M_def, kummerM_eq_Gamma_mul_prabhakar β hα0 (-lam * t),
      Real.prabhakarKernel_def, Real.rpow_one]
    ring
  · dsimp only
    have hrefl := Real.Gamma_mul_Gamma_one_sub α
    have hsin : Real.sin (Real.pi * α) / Real.pi * Real.Gamma (1 - α) = (Real.Gamma α)⁻¹ := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hsin_ne : Real.sin (Real.pi * α) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0)
          (mul_lt_of_lt_one_right Real.pi_pos hα1)).ne'
      refine mul_right_cancel₀ hGα ?_
      rw [inv_mul_cancel₀ hGα,
        show Real.sin (Real.pi * α) / Real.pi * Real.Gamma (1 - α) * Real.Gamma α =
          Real.sin (Real.pi * α) / Real.pi * (Real.Gamma α * Real.Gamma (1 - α)) by ring,
        hrefl]
      field_simp [hpi, hsin_ne]
    rw [example6K_def, kummerM_eq_Gamma_mul_prabhakar (-β) h1α (-lam * t),
      Real.prabhakarKernel_def, Real.rpow_one, show 1 - α - 1 = -α by ring]
    linear_combination t ^ (-α) * Real.prabhakar 1 (1 - α) (-β) (-lam * t) * hsin.symm

/-- By symmetry, `(example6K α β lam, example6M α β lam)` is a Sonin kernel pair in
$\mathcal{S}_{-1}$ for $0 < \alpha < 1$. -/
theorem isSoninPair_example6_symm {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (β lam : ℝ) :
    IsSoninPair (example6K α β lam) (example6M α β lam) :=
  (isSoninPair_example6 hα0 hα1 β lam).symm

/-! ### Seventh Family: Complementary Error Function Sonin Pair and Source Erratum -/

/-- The seventh family's first kernel as printed in the source paper:
$M_{\mathrm{paper}}(t) = 1 + \frac{\lambda}{\Gamma(\alpha)\sqrt{t}}$. -/
noncomputable def example7MPaper (α lam t : ℝ) : ℝ :=
  1 + lam / (Real.Gamma α * Real.sqrt t)

/-- Definitional unfolding of `example7MPaper`. -/
lemma example7MPaper_def (α lam t : ℝ) :
    example7MPaper α lam t = 1 + lam / (Real.Gamma α * Real.sqrt t) := rfl

/-- The seventh family's repaired first kernel (matching Samko–Cardoso):
$M(t) = \lambda + \frac{1}{\sqrt{\pi t}}$. -/
noncomputable def example7MRep (lam t : ℝ) : ℝ :=
  lam + 1 / Real.sqrt (Real.pi * t)

/-- Definitional unfolding of `example7MRep`. -/
lemma example7MRep_def (lam t : ℝ) :
    example7MRep lam t = lam + 1 / Real.sqrt (Real.pi * t) := rfl

/-- The seventh family's second kernel:
$K(t) = \frac{1}{\sqrt{\pi t}} - \lambda \mathrm{e}^{\lambda^2 t}
\mathrm{erfc}(\lambda \sqrt{t})$. -/
noncomputable def example7K (lam t : ℝ) : ℝ :=
  1 / Real.sqrt (Real.pi * t) -
    lam * Real.exp (lam ^ 2 * t) * TauCeti.Real.erfc (lam * Real.sqrt t)

/-- Definitional unfolding of `example7K`. -/
lemma example7K_def (lam t : ℝ) :
    example7K lam t =
      1 / Real.sqrt (Real.pi * t) -
        lam * Real.exp (lam ^ 2 * t) * TauCeti.Real.erfc (lam * Real.sqrt t) := rfl

/-- Closed-form identification of the half-order Mittag-Leffler function with the scaled
complementary error function: $E_{1 / 2, 1}(-x) = \mathrm{e}^{x^2}\mathrm{erfc}(x)$ for all
$x \in \mathbb{R}$. -/
theorem mittagLeffler_one_half_one_neg (x : ℝ) :
    Real.mittagLeffler (1 / 2) 1 (-x) = Real.exp (x ^ 2) * TauCeti.Real.erfc x := by
  have hprab : ∀ z : ℝ,
      Real.prabhakar (1 / 2) (3 / 2) 2 z =
        2 * z * Real.mittagLeffler (1 / 2) 1 z + 2 / Real.sqrt Real.pi := fun z ↦ by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [Real.prabhakar_zero, show (3 / 2 : ℝ) = 1 / 2 + 1 by ring,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hpi]
      ring
    · have h1 := Real.sub_one_mul_prabhakar_add (α := 1 / 2) (by norm_num) 1 1 z
      simp only [sub_self, zero_mul, zero_add, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
        show (1 : ℝ) + 1 = 2 by norm_num, mul_one, Real.prabhakar_one_gamma] at h1
      have h2 := Real.mul_mittagLeffler_add_left (α := 1 / 2) (by norm_num) 0 z
      simp only [add_zero, Real.Gamma_zero, inv_zero, sub_zero] at h2
      have h3 := Real.mul_mittagLeffler_add_left (α := 1 / 2) (by norm_num) (1 / 2) z
      rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one_half_eq] at h3
      refine mul_left_cancel₀ hz ?_
      linear_combination 2 * h1 - 2 * h2 - 2 * z * h3
  let F : ℝ → ℝ := fun u ↦ Real.exp (-u ^ 2) * Real.mittagLeffler (1 / 2) 1 (-u) -
    TauCeti.Real.erfc u
  have hF_deriv : ∀ u : ℝ, HasDerivAt F 0 u := fun u ↦ by
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2))
        (Real.exp (-u ^ 2) * (-2 * u)) u :=
      (((hasDerivAt_pow 2 u).neg).exp).congr_deriv (by simp)
    have hd_ml : HasDerivAt (fun s : ℝ ↦ Real.mittagLeffler (1 / 2) 1 (-s))
        (-(Real.prabhakar (1 / 2) (3 / 2) 2 (-u))) u :=
      ((Real.hasDerivAt_mittagLeffler (α := 1 / 2) (by norm_num) 1 (-u)).comp u
        (hasDerivAt_id' u).neg).congr_deriv (by
          rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
          ring)
    have hd_erfc := TauCeti.Real.hasDerivAt_erfc u
    refine ((hd_exp.mul hd_ml).sub hd_erfc).congr_deriv ?_
    rw [hprab (-u)]
    ring
  have hF_zero : F x = F 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hF_deriv u).differentiableAt)
      (fun u ↦ (hF_deriv u).deriv) x 0
  have hF0 : F 0 = 0 := by
    simp [F, Real.mittagLeffler_zero, Real.Gamma_one]
  have hFx : Real.exp (-x ^ 2) * Real.mittagLeffler (1 / 2) 1 (-x) = TauCeti.Real.erfc x :=
    sub_eq_zero.mp (hF_zero.trans hF0)
  calc Real.mittagLeffler (1 / 2) 1 (-x)
      = Real.exp (x ^ 2) * (Real.exp (-x ^ 2) * Real.mittagLeffler (1 / 2) 1 (-x)) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (x ^ 2) * TauCeti.Real.erfc x := by rw [hFx]

/-- For $t > 0$, `example7K lam t` coincides with the half-order Prabhakar kernel
$e_{1 / 2, 1 / 2}^1(-\lambda; t)$. -/
theorem example7K_eq_prabhakarKernel (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    example7K lam t = Real.prabhakarKernel (1 / 2) (1 / 2) (-lam) 1 t := by
  have hshift := Real.mul_mittagLeffler_add_left (α := 1 / 2) (by norm_num) (1 / 2)
    (-lam * Real.sqrt t)
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one_half_eq,
    show -lam * Real.sqrt t = -(lam * Real.sqrt t) by ring,
    mittagLeffler_one_half_one_neg (lam * Real.sqrt t), mul_pow,
    Real.sq_sqrt ht.le] at hshift
  have hml : Real.mittagLeffler (1 / 2) (1 / 2) (-(lam * Real.sqrt t)) =
      (Real.sqrt Real.pi)⁻¹ -
        lam * Real.sqrt t * (Real.exp (lam ^ 2 * t) * TauCeti.Real.erfc (lam * Real.sqrt t)) := by
    linarith
  have hpow1 : t ^ (1 / 2 - 1 : ℝ) = (Real.sqrt t)⁻¹ := by
    rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by ring, Real.rpow_neg ht.le, Real.sqrt_eq_rpow]
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [Real.prabhakarKernel_def, Real.prabhakar_one_gamma, hpow1, ← Real.sqrt_eq_rpow,
    show -lam * Real.sqrt t = -(lam * Real.sqrt t) by ring, hml, example7K_def,
    Real.sqrt_mul Real.pi_pos.le]
  field_simp [hsqrt_ne, (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- For $t > 0$, `example7MRep lam t` coincides with the $\gamma = -1$ Prabhakar kernel
$e_{1 / 2, 1 / 2}^{-1}(-\lambda; t)$. -/
theorem example7MRep_eq_prabhakarKernel (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    example7MRep lam t = Real.prabhakarKernel (1 / 2) (1 / 2) (-lam) (-1) t := by
  rw [prabhakarKernel_neg_one_eq_powerKernel_sub (1 / 2) (1 / 2) (-lam) ht,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, powerKernel_one ht, powerKernel_def,
    Real.Gamma_one_half_eq, show (1 / 2 - 1 : ℝ) = -(1 / 2) by ring, Real.rpow_neg ht.le,
    ← Real.sqrt_eq_rpow, example7MRep_def, Real.sqrt_mul Real.pi_pos.le]
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsqrt_ne, hpi_ne]
  ring

/-- For all $\lambda \in \mathbb{R}$ (in particular for $\lambda > 0$), the repaired seventh pair
`(example7MRep lam, example7K lam)` is a Sonin kernel pair in $\mathcal{S}_{-1}$. -/
theorem isSoninPair_example7Rep (lam : ℝ) :
    IsSoninPair (example7MRep lam) (example7K lam) := by
  have hbase := isSoninPair_const_mul_prabhakarKernel (ρ := 1 / 2) (μ := 1 / 2) (ω := -lam)
    (γ := -1) (c₁ := 1) (c₂ := 1) (by norm_num) (by norm_num) (by norm_num) (mul_one 1)
  refine hbase.congr (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · dsimp only
    rw [one_mul, example7MRep_eq_prabhakarKernel lam ht]
  · dsimp only
    rw [one_mul, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, neg_neg,
      example7K_eq_prabhakarKernel lam ht]

/-- By symmetry, `(example7K lam, example7MRep lam)` is a Sonin kernel pair in
$\mathcal{S}_{-1}$. -/
theorem isSoninPair_example7Rep_symm (lam : ℝ) :
    IsSoninPair (example7K lam) (example7MRep lam) :=
  (isSoninPair_example7Rep lam).symm

/-- For every $\alpha, \lambda \in \mathbb{R}$, the paper's seventh kernel
`example7MPaper α lam` belongs to $C_{-1, 0}(0, \infty)$. -/
theorem memCab_example7MPaper (α lam : ℝ) :
    MemCab (-1) 0 (example7MPaper α lam) := by
  refine ⟨-1 / 2, by norm_num, by norm_num,
    fun t ↦ Real.sqrt t + lam / Real.Gamma α,
    (Real.continuous_sqrt.add continuous_const).continuousOn, fun t ht ↦ ?_⟩
  have hpow : t ^ (-1 / 2 : ℝ) = (Real.sqrt t)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg ht.le, Real.sqrt_eq_rpow]
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [example7MPaper_def, hpow]
  field_simp [hsqrt_ne]

/-- For every $\lambda \in \mathbb{R}$, `example7K lam` belongs to $C_{-1, 0}(0, \infty)$. -/
theorem memCab_example7K (lam : ℝ) :
    MemCab (-1) 0 (example7K lam) :=
  (isSoninPair_example7Rep lam).2.1

/-- **Universal-in-$\alpha$ counterexample to the misprinted seventh formula**: at $\lambda = 2$,
for *every* parameter $\alpha \in \mathbb{R}$, `example7MPaper α 2` and `example7K 2` both belong
to $C_{-1, 0}(0, \infty)$, yet they never form a Sonin pair in $\mathcal{S}_{-1}$. -/
theorem not_isSoninPair_example7Paper_all_alpha (α : ℝ) :
    ¬ IsSoninPair (example7MPaper α 2) (example7K 2) := by
  intro hsonin
  have hrep := isSoninPair_example7Rep 2
  have hK_mem : MemCnegOne (example7K 2) := hrep.memCnegOne_right
  have hone_mem : MemCnegOne (fun _ : ℝ ↦ (1 : ℝ)) :=
    memCnegOne_of_continuousOn_Ici continuousOn_const
  let c : ℝ := 2 * Real.sqrt Real.pi / Real.Gamma α
  have hcM_mem : MemCnegOne (fun s ↦ c * example7MRep 2 s) :=
    MemCnegOne.const_mul c hrep.memCnegOne_left
  have hc1_mem : MemCnegOne (fun _ : ℝ ↦ (1 - 2 * c) * (1 : ℝ)) :=
    memCnegOne_of_continuousOn_Ici continuousOn_const
  have hlin : ∀ s > 0, example7MPaper α 2 s =
      c * example7MRep 2 s + (1 - 2 * c) * 1 := fun s hs ↦ by
    have hsqrt_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    dsimp only [c]
    rw [example7MPaper_def, example7MRep_def, Real.sqrt_mul Real.pi_pos.le]
    rcases eq_or_ne (Real.Gamma α) 0 with hG | hG
    · simp [hG]
    · field_simp [hG, hsqrt_ne, hpi_ne]
      ring
  have hconv_eq : ∀ {t : ℝ}, 0 < t →
      c + (1 - 2 * c) * laplaceConv (fun _ ↦ 1) (example7K 2) t = 1 := fun {t} ht ↦ by
    have hEqOn : EqOn (example7MPaper α 2)
        ((fun s ↦ c * example7MRep 2 s) + (fun _ ↦ (1 - 2 * c) * (1 : ℝ))) (Ioo 0 t) :=
      fun s hs ↦ hlin s hs.1
    have hconv : laplaceConv (example7MPaper α 2) (example7K 2) t =
        c * laplaceConv (example7MRep 2) (example7K 2) t +
          (1 - 2 * c) * laplaceConv (fun _ ↦ 1) (example7K 2) t := by
      rw [laplaceConv_congr_left hEqOn, laplaceConv_comm,
        laplaceConv_add
          (hK_mem.integrableOn_laplaceConv hcM_mem ht)
          (hK_mem.integrableOn_laplaceConv hc1_mem ht),
        laplaceConv_const_mul, laplaceConv_const_mul,
        laplaceConv_comm (example7K 2) (example7MRep 2),
        laplaceConv_comm (example7K 2) (fun _ ↦ 1)]
    rw [hsonin.2.2 t ht, hrep.2.2 t ht, mul_one] at hconv
    exact hconv.symm
  have ht₁ : (0 : ℝ) < 1 / 1000000 := by norm_num
  have hupper : laplaceConv (fun _ ↦ 1) (example7K 2) (1 / 1000000) ≤ 1 / 500 := by
    have hbound : laplaceConv (fun _ ↦ 1) (example7K 2) (1 / 1000000) ≤
        laplaceConv (powerKernel 1) (powerKernel (1 / 2)) (1 / 1000000) := by
      rw [laplaceConv_def, laplaceConv_def]
      refine setIntegral_mono_on (hone_mem.integrableOn_laplaceConv hK_mem ht₁)
        ((memCnegOne_powerKernel zero_lt_one).integrableOn_laplaceConv
          (memCnegOne_powerKernel (by norm_num)) ht₁)
        measurableSet_Ioo fun τ hτ ↦ ?_
      rw [one_mul, powerKernel_one (sub_pos.mpr hτ.2), one_mul, example7K_def, powerKernel_def,
        Real.Gamma_one_half_eq, show (1 / 2 - 1 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hτ.1.le,
        ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le, one_div, mul_inv, div_eq_inv_mul]
      have herfc_pos : 0 < TauCeti.Real.erfc (2 * Real.sqrt τ) := TauCeti.Real.erfc_pos _
      have hexp_pos : 0 < Real.exp (2 ^ 2 * τ) := Real.exp_pos _
      exact sub_le_self _ (by positivity)
    rw [laplaceConv_powerKernel_powerKernel zero_lt_one (by norm_num) ht₁,
      show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, powerKernel_def,
      show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show Real.sqrt (1 / 1000000 : ℝ) = 1 / 1000 by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 1000)]
        exact congrArg Real.sqrt (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq] at hbound
    have hpi_ge : (1 : ℝ) ≤ Real.sqrt Real.pi :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
    exact hbound.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have ht₂ : (0 : ℝ) < 1 / 1600 := by norm_num
  have hlower : (1 / 200 : ℝ) ≤ laplaceConv (fun _ ↦ 1) (example7K 2) (1 / 1600) := by
    have hconst_int : (∫ _ in Ioo (0 : ℝ) (1 / 1600), (8 : ℝ)) = 1 / 200 := by
      rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioo, smul_eq_mul]
      norm_num
    rw [← hconst_int, laplaceConv_def]
    refine setIntegral_mono_on
      ((memCnegOne_of_continuousOn_Ici continuousOn_const).integrableOn_Ioo ht₂.le)
      (hone_mem.integrableOn_laplaceConv hK_mem ht₂) measurableSet_Ioo fun τ hτ ↦ ?_
    rw [one_mul, example7K_def]
    have hsqrt_pos : 0 < Real.sqrt (Real.pi * τ) :=
      Real.sqrt_pos.mpr (mul_pos Real.pi_pos hτ.1)
    have hsqrt_le : Real.sqrt (Real.pi * τ) ≤ 1 / 20 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 20)]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_le_four, hτ.1, hτ.2])
    have hinv_ge : 20 ≤ 1 / Real.sqrt (Real.pi * τ) :=
      (le_div_iff₀ hsqrt_pos).mpr (by linarith)
    have hexp_le : Real.exp (2 ^ 2 * τ) ≤ 3 :=
      (Real.exp_le_exp.mpr (by linarith [hτ.2] : 2 ^ 2 * τ ≤ 1)).trans
        (by linarith [Real.exp_one_lt_d9])
    have hprod_le :
        2 * Real.exp (2 ^ 2 * τ) * TauCeti.Real.erfc (2 * Real.sqrt τ) ≤ 6 * 2 :=
      mul_le_mul (by linarith) (TauCeti.Real.erfc_lt_two _).le
        (TauCeti.Real.erfc_pos _).le (by norm_num)
    exact (sub_le_sub hinv_ge hprod_le).trans' (by norm_num)
  have heq₁ := hconv_eq ht₁
  have heq₂ := hconv_eq ht₂
  have hsub : (1 - 2 * c) *
      (laplaceConv (fun _ ↦ 1) (example7K 2) (1 / 1600) -
        laplaceConv (fun _ ↦ 1) (example7K 2) (1 / 1000000)) = 0 := by
    linear_combination heq₂ - heq₁
  rcases mul_eq_zero.mp hsub with hc | hdiff
  · rw [hc, zero_mul, add_zero] at heq₁
    linarith
  · linarith

/-- **Counterexample to the misprinted seventh formula**: at $\alpha = 1 / 2 \in (0, 1)$ and
$\lambda = 2 > 0$, although both `example7MPaper (1 / 2) 2` and `example7K 2` belong to
$C_{-1, 0}(0, \infty)$, they do not form a Sonin pair in $\mathcal{S}_{-1}$. -/
theorem not_isSoninPair_example7Paper :
    ¬ IsSoninPair (example7MPaper (1 / 2) 2) (example7K 2) :=
  not_isSoninPair_example7Paper_all_alpha (1 / 2)

/-! ### Eighth Family: Mittag-Leffler Relaxation Sonin Pair and Source Erratum -/

/-- The eighth family's first kernel as printed in the source paper:
$M_{\mathrm{paper}}(t) = 1 - \frac{\lambda}{\Gamma(\alpha)} t^{\alpha - 1}$. -/
noncomputable def example8MPaper (α lam t : ℝ) : ℝ :=
  1 - lam * powerKernel α t

/-- Definitional unfolding of `example8MPaper`. -/
lemma example8MPaper_def (α lam t : ℝ) :
    example8MPaper α lam t = 1 - lam * powerKernel α t := rfl

/-- The eighth family's repaired first kernel paired with `example8K`:
$M(t) = \frac{t^{\alpha - 1}}{\lambda \Gamma(\alpha)} - 1$. -/
noncomputable def example8MRep (α lam t : ℝ) : ℝ :=
  powerKernel α t / lam - 1

/-- Definitional unfolding of `example8MRep`. -/
lemma example8MRep_def (α lam t : ℝ) :
    example8MRep α lam t = powerKernel α t / lam - 1 := rfl

/-- The eighth family's second kernel:
$K(t) = \lambda t^{-\alpha} E_{1 - \alpha, 1 - \alpha}(\lambda t^{1 - \alpha})$. -/
noncomputable def example8K (α lam t : ℝ) : ℝ :=
  lam * t ^ (-α) * Real.mittagLeffler (1 - α) (1 - α) (lam * t ^ (1 - α))

/-- Definitional unfolding of `example8K`. -/
lemma example8K_def (α lam t : ℝ) :
    example8K α lam t =
      lam * t ^ (-α) * Real.mittagLeffler (1 - α) (1 - α) (lam * t ^ (1 - α)) := rfl

/-- Alternative Samko–Cardoso normalization of the eighth family's first kernel:
$M_{\mathrm{alt}}(t) = \frac{t^{\alpha - 1}}{\Gamma(\alpha)} - \lambda$. -/
noncomputable def example8MAlt (α lam t : ℝ) : ℝ :=
  powerKernel α t - lam

/-- Definitional unfolding of `example8MAlt`. -/
lemma example8MAlt_def (α lam t : ℝ) :
    example8MAlt α lam t = powerKernel α t - lam := rfl

/-- Alternative Samko–Cardoso normalization of the eighth family's second kernel:
$K_{\mathrm{alt}}(t) = t^{-\alpha} E_{1 - \alpha, 1 - \alpha}(\lambda t^{1 - \alpha})$. -/
noncomputable def example8KAlt (α lam t : ℝ) : ℝ :=
  t ^ (-α) * Real.mittagLeffler (1 - α) (1 - α) (lam * t ^ (1 - α))

/-- Definitional unfolding of `example8KAlt`. -/
lemma example8KAlt_def (α lam t : ℝ) :
    example8KAlt α lam t =
      t ^ (-α) * Real.mittagLeffler (1 - α) (1 - α) (lam * t ^ (1 - α)) := rfl

/-- For $0 < \alpha < 1$ and $\lambda \ne 0$, `(example8MRep α lam, example8K α lam)` is a Sonin
kernel pair in $\mathcal{S}_{-1}$. -/
theorem isSoninPair_example8Rep {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : lam ≠ 0) :
    IsSoninPair (example8MRep α lam) (example8K α lam) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hbase := isSoninPair_const_mul_prabhakarKernel (ρ := 1 - α) (μ := α) (ω := lam) (γ := -1)
    (c₁ := lam⁻¹) (c₂ := lam) h1α hα0 hα1 (inv_mul_cancel₀ hlam)
  refine hbase.congr (fun t ht ↦ ?_) (fun t _ ↦ ?_)
  · dsimp only
    rw [prabhakarKernel_neg_one_eq_powerKernel_sub (1 - α) α lam ht, sub_add_cancel,
      powerKernel_one ht, example8MRep_def]
    field_simp [hlam]
  · dsimp only
    rw [Real.prabhakarKernel_def, show 1 - α - 1 = -α by ring, neg_neg,
      Real.prabhakar_one_gamma, example8K_def, mul_assoc]

/-- By symmetry, `(example8K α lam, example8MRep α lam)` is a Sonin kernel pair in
$\mathcal{S}_{-1}$ for $0 < \alpha < 1$ and $\lambda \ne 0$. -/
theorem isSoninPair_example8Rep_symm {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : lam ≠ 0) :
    IsSoninPair (example8K α lam) (example8MRep α lam) :=
  (isSoninPair_example8Rep hα0 hα1 hlam).symm

/-- For $0 < \alpha < 1$ and all $\lambda \in \mathbb{R}$, the Samko–Cardoso pair
`(example8MAlt α lam, example8KAlt α lam)` is a Sonin kernel pair in $\mathcal{S}_{-1}$. -/
theorem isSoninPair_example8Alt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (lam : ℝ) :
    IsSoninPair (example8MAlt α lam) (example8KAlt α lam) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hbase := isSoninPair_const_mul_prabhakarKernel (ρ := 1 - α) (μ := α) (ω := lam) (γ := -1)
    (c₁ := 1) (c₂ := 1) h1α hα0 hα1 (mul_one 1)
  refine hbase.congr (fun t ht ↦ ?_) (fun t _ ↦ ?_)
  · dsimp only
    rw [one_mul, prabhakarKernel_neg_one_eq_powerKernel_sub (1 - α) α lam ht, sub_add_cancel,
      powerKernel_one ht, mul_one, example8MAlt_def]
  · dsimp only
    rw [one_mul, Real.prabhakarKernel_def, show 1 - α - 1 = -α by ring, neg_neg,
      Real.prabhakar_one_gamma, example8KAlt_def]

/-- For $0 < \alpha < 1$ and $\lambda \in \mathbb{R}$, the paper's eighth kernel
`example8MPaper α lam` belongs to $C_{-1, 0}(0, \infty)$. -/
theorem memCab_example8MPaper {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (lam : ℝ) :
    MemCab (-1) 0 (example8MPaper α lam) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  refine ⟨α - 1, by linarith, by linarith,
    fun t ↦ t ^ (1 - α) - lam / Real.Gamma α,
    ((continuous_id.rpow_const fun _ ↦ Or.inr h1α.le).sub continuous_const).continuousOn,
    fun t ht ↦ ?_⟩
  have hpow : t ^ (α - 1) * t ^ (1 - α) = 1 := by
    rw [← Real.rpow_add ht, sub_add_sub_cancel', sub_self, Real.rpow_zero]
  rw [example8MPaper_def, powerKernel_def]
  linear_combination -hpow

/-- For $0 < \alpha < 1$ and $\lambda \in \mathbb{R}$, `example8K α lam` belongs to
$C_{-1, 0}(0, \infty)$. -/
theorem memCab_example8K {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (lam : ℝ) :
    MemCab (-1) 0 (example8K α lam) :=
  ((isSoninPair_example8Alt hα0 hα1 lam).2.1.const_mul lam).congr fun t _ ↦ by
    dsimp only
    rw [example8K_def, example8KAlt_def, mul_assoc]

/-- **Universal counterexample to the misprinted eighth formula**: for every $0 < \alpha < 1$ and
$\lambda > 0$, although both `example8MPaper α lam` and `example8K α lam` belong to
$C_{-1, 0}(0, \infty)$, their Laplace convolution is nonpositive at
$t = (\lambda / \Gamma(\alpha))^{1 / (1 - \alpha)} > 0$, so they never form a Sonin pair. -/
theorem not_isSoninPair_example8Paper {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    ¬ IsSoninPair (example8MPaper α lam) (example8K α lam) := by
  intro hsonin
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  let c : ℝ := lam / Real.Gamma α
  have hc : 0 < c := div_pos hlam hGα
  let t : ℝ := c ^ ((1 - α)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos hc _
  have htc : t ^ (α - 1) = c⁻¹ := by
    dsimp [t]
    rw [← Real.rpow_mul hc.le, show (1 - α)⁻¹ * (α - 1) = -((1 - α)⁻¹ * (1 - α)) by ring,
      inv_mul_cancel₀ h1α.ne', Real.rpow_neg_one]
  have hle : laplaceConv (example8MPaper α lam) (example8K α lam) t ≤ 0 := by
    rw [laplaceConv_def]
    refine setIntegral_nonpos measurableSet_Ioo fun τ hτ ↦ ?_
    have hsub_pos : 0 < t - τ := sub_pos.mpr hτ.2
    have hsub_le : t - τ ≤ t := by linarith [hτ.1]
    have hrpow_ge : t ^ (α - 1) ≤ (t - τ) ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hsub_pos hsub_le (by linarith)
    have hM_nonpos : example8MPaper α lam (t - τ) ≤ 0 := by
      rw [example8MPaper_def, powerKernel_def]
      have h1 : 1 ≤ lam * ((t - τ) ^ (α - 1) / Real.Gamma α) := by
        calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
          _ = (lam / Real.Gamma α) * t ^ (α - 1) := by rw [htc]
          _ ≤ (lam / Real.Gamma α) * (t - τ) ^ (α - 1) :=
              mul_le_mul_of_nonneg_left hrpow_ge hc.le
          _ = lam * ((t - τ) ^ (α - 1) / Real.Gamma α) := by ring
      linarith
    have hK_nonneg : 0 ≤ example8K α lam τ := by
      rw [example8K_def]
      exact mul_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg hτ.1.le _))
        (Real.mittagLeffler_pos h1α h1α (mul_nonneg hlam.le (Real.rpow_nonneg hτ.1.le _))).le
    exact mul_nonpos_of_nonpos_of_nonneg hM_nonpos hK_nonneg
  linarith [hsonin.2.2 t ht]

end Papers.arxiv_2510_17806
