module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anaté K. Lakmon, Yaogan Mensah, "On
   quantum Sobolev spaces consisting of Hilbert-Schmidt operators", arXiv:2509.16575,
   https://arxiv.org/abs/2509.16575. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16575.QuantumSobolev

/-!
# Operator Partial Differential Equations in Quantum Sobolev Spaces

This module formalizes Section 4 of Lakmon and Mensah (`arXiv:2509.16575`), solving two linear
operator partial differential equations in the Hilbert--Schmidt class $S_2(H)$ via the quantum
Fourier transform $\mathcal{F}_U$:

1. **The quantum Poisson-type equation (Subsection 4.1, Theorem 4.1)**:
   $$
     \mathscr{L}_0 T := \mathcal{F}_U^{-1}\left[(1 + \gamma(\xi)^2)\mathcal{F}_U(T)\right] = S
   $$
   with domain $D(\mathscr{L}_0) = \mathfrak{H}^2_\gamma(G, H)$. For every $S \in S_2(H)$, there is
   a unique solution $T_0 = \mathcal{F}_U^{-1}(\mathcal{F}_U(S) / (1 + \gamma(\cdot)^2))$ in
   $\mathfrak{H}^2_\gamma(G, H)$, satisfying
   $\|T_0\|_{\mathfrak{H}^2_\gamma(G, H)} = \|S\|_{S_2(H)}$.
2. **The quantum generalized bosonic string equation (Subsection 4.2, Theorem 4.2)**:
   for $c > 0$,
   $$
     \mathscr{L}_c T :=
       -\mathcal{F}_U^{-1}\left[(1 + \gamma(\xi)^2 e^{c\gamma(\xi)^2})\mathcal{F}_U(T)\right] = S
   $$
   with domain $D(\mathscr{L}_c) = \mathfrak{H}^\infty_{c, \gamma}(G, H)$. For every $S \in S_2(H)$,
   there is a unique solution
   $T_0 = -\mathcal{F}_U^{-1}(\mathcal{F}_U(S) / (1 + \gamma(\cdot)^2 e^{c\gamma(\cdot)^2}))$ in
   $\mathfrak{H}^\infty_{c, \gamma}(G, H)$, satisfying
   $\|T_0\|_{\mathfrak{H}^\infty_{c, \gamma}(G, H)} = \|S\|_{S_2(H)}$.

## Main declarations

* `Papers.arxiv_2509_16575.quantumPoissonTransformer`,
  `Papers.arxiv_2509_16575.quantumPoissonSolution`,
  `Papers.arxiv_2509_16575.existsUnique_quantumPoisson_solution`,
  `Papers.arxiv_2509_16575.norm_quantumPoissonSolution_eq`: the quantum Poisson-type transformer
  $\mathscr{L}_0$, its unique solution in $\mathfrak{H}^2_\gamma(G, H)$, and the isometric norm
  identity (Theorem 4.1).
* `Papers.arxiv_2509_16575.bosonicWeight`,
  `Papers.arxiv_2509_16575.IsInQuantumBosonicSobolev`,
  `Papers.arxiv_2509_16575.QuantumBosonicSobolevSpace`,
  `Papers.arxiv_2509_16575.bosonicWeightedPlancherelIso`: the domain space
  $\mathfrak{H}^\infty_{c, \gamma}(G, H)$ and its Hilbert space structure.
* `Papers.arxiv_2509_16575.quantumBosonicStringTransformer`,
  `Papers.arxiv_2509_16575.quantumBosonicStringSolution`,
  `Papers.arxiv_2509_16575.existsUnique_quantumBosonicString_solution`,
  `Papers.arxiv_2509_16575.norm_quantumBosonicStringSolution_eq`: the quantum generalized
  bosonic string transformer $\mathscr{L}_c$, its unique solution in
  $\mathfrak{H}^\infty_{c, \gamma}(G, H)$, and the isometric norm identity (Theorem 4.2).

## Source correspondence

* `LM_qSobolev.tex` (`arXiv:2509.16575`):
  * Subsection 4.1, Equations (10) & (11) (lines 255--262): `quantumPoissonTransformer`,
    `quantumPoissonTransformer_apply`.
  * Subsection 4.1, Theorem 4.1 (lines 263--283): `quantumPoissonSolution`,
    `quantumPoissonTransformer_quantumPoissonSolution`, `existsUnique_quantumPoisson_solution`,
    `norm_quantumPoissonSolution_eq`.
  * Subsection 4.2, Equations (13)--(15) (lines 316--327): `bosonicWeight`,
    `QuantumBosonicSobolevSpace`, `quantumBosonicStringTransformer`.
  * Subsection 4.2, Theorem 4.2 (lines 329--339): `quantumBosonicStringSolution`,
    `quantumBosonicStringTransformer_quantumBosonicStringSolution`,
    `existsUnique_quantumBosonicString_solution`, `norm_quantumBosonicStringSolution_eq`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory Complex QuantumHarmonic
open TauCeti (IsSchatten SchattenEnd SchattenSpace)
open scoped ENNReal NNReal InnerProductSpace QuantumHarmonic

namespace Papers.arxiv_2509_16575

/-! ### Subsection 4.1: The Quantum Poisson-Type Equation (Theorem 4.1) -/

section PoissonEquation

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- At $s = 2$, `sobolevWeight γ 2 ξ` simplifies to $1 + \gamma(\xi)^2$. -/
@[simp]
theorem sobolevWeight_two (γ : PontryaginDual G → ℝ) (ξ : PontryaginDual G) :
    sobolevWeight γ 2 ξ = 1 + γ ξ ^ 2 := by
  rw [sobolevWeight_def]
  norm_num

/-- At $s = -2$, `sobolevWeight γ (-2) ξ` simplifies to $(1 + \gamma(\xi)^2)^{-1}$. -/
@[simp]
theorem sobolevWeight_neg_two (γ : PontryaginDual G → ℝ) (ξ : PontryaginDual G) :
    sobolevWeight γ (-2) ξ = (1 + γ ξ ^ 2)⁻¹ := by
  rw [sobolevWeight_def, show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]

variable {H : Type*} [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

/-- The quantum Poisson-type transformer
$\mathscr{L}_0 T = \mathcal{F}_U^{-1}\left[(1 + \gamma(\cdot)^2)\mathcal{F}_U(T)\right]$
acting continuously from $D(\mathscr{L}_0) = \mathfrak{H}^2_\gamma(G, H)$ to $S_2(H)$. -/
def quantumPoissonTransformer {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (γ : PontryaginDual G → ℝ) :
    QuantumSobolevSpace hm hirr hsq γ 2 →L[ℂ] SchattenEnd ℂ H 2 one_le_two :=
  ((quantumFourierPlancherel hm hirr hsq).symm.toLinearIsometry.toContinuousLinearMap).comp
    ((toWeightedL2Linear hm hirr hsq γ 2).mkContinuous 1 fun T ↦ by
      rw [one_mul]
      rfl)

/-- Unfolding of `quantumPoissonTransformer` via `toWeightedL2Linear` and
`(quantumFourierPlancherel ...).symm`. -/
theorem quantumPoissonTransformer_apply {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (γ : PontryaginDual G → ℝ)
    (T : QuantumSobolevSpace hm hirr hsq γ 2) :
    quantumPoissonTransformer hm hirr hsq γ T =
      (quantumFourierPlancherel hm hirr hsq).symm (toWeightedL2Linear hm hirr hsq γ 2 T) :=
  rfl

/-- `quantumPoissonTransformer` preserves norms:
$\|\mathscr{L}_0 T\|_{S_2(H)} = \|T\|_{\mathfrak{H}^2_\gamma(G, H)}$. -/
theorem norm_quantumPoissonTransformer_apply {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (γ : PontryaginDual G → ℝ)
    (T : QuantumSobolevSpace hm hirr hsq γ 2) :
    ‖quantumPoissonTransformer hm hirr hsq γ T‖ = ‖T‖ := by
  rw [quantumPoissonTransformer_apply, LinearIsometryEquiv.norm_map]
  rfl

/-- `quantumPoissonTransformer` is injective on $D(\mathscr{L}_0) = \mathfrak{H}^2_\gamma(G, H)$. -/
theorem quantumPoissonTransformer_injective {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (γ : PontryaginDual G → ℝ) :
    Function.Injective (quantumPoissonTransformer hm hirr hsq γ) := by
  rw [injective_iff_map_eq_zero]
  intro T hT
  rw [← norm_eq_zero, ← norm_quantumPoissonTransformer_apply hm hirr hsq γ T, hT, norm_zero]

/-- Explicit solution
$T_0 = \mathcal{F}_U^{-1}\left(\frac{\mathcal{F}_U(S)}{1 + \gamma(\cdot)^2}\right) \in
\mathfrak{H}^2_\gamma(G, H)$ to the quantum Poisson-type equation $\mathscr{L}_0 T = S$ for
$S \in S_2(H)$. -/
def quantumPoissonSolution {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    (S : SchattenEnd ℂ H 2 one_le_two) :
    QuantumSobolevSpace hm hirr hsq γ 2 :=
  (weightedPlancherelIso hm hirr hsq hγ (by norm_num)).symm
    (quantumFourierPlancherel hm hirr hsq S)

/-- Spectral formula for `quantumPoissonSolution`: $\mathcal{F}_U(T_0)(\xi) =
\frac{\mathcal{F}_U(S)(\xi)}{1 + \gamma(\xi)^2}$ for $\nu_U$-almost every $\xi \in \widehat{G}$. -/
theorem quantumPoissonSolution_fourier_ae_eq {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    (S : SchattenEnd ℂ H 2 one_le_two) :
    (quantumFourierPlancherel hm hirr hsq
      (quantumPoissonSolution hm hirr hsq hγ S).toHilbertSchmidt : PontryaginDual G → ℂ)
      =ᵐ[hm.plancherelMeasure hirr hsq]
      fun ξ ↦ (quantumFourierPlancherel hm hirr hsq S : PontryaginDual G → ℂ) ξ /
        (1 + γ ξ ^ 2 : ℂ) := by
  filter_upwards [weightedPlancherelIso_symm_fourier_ae_eq hm hirr hsq hγ
    (by norm_num : (0 : ℝ) ≤ 2) (quantumFourierPlancherel hm hirr hsq S)] with ξ hξ
  rw [quantumPoissonSolution, hξ, sobolevWeight_neg_two, Complex.ofReal_inv, div_eq_mul_inv,
    mul_comm]
  push_cast
  rfl

/-- `quantumPoissonSolution` satisfies $\mathscr{L}_0 T_0 = S$. -/
@[simp]
theorem quantumPoissonTransformer_quantumPoissonSolution {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    (S : SchattenEnd ℂ H 2 one_le_two) :
    quantumPoissonTransformer hm hirr hsq γ (quantumPoissonSolution hm hirr hsq hγ S) = S := by
  rw [quantumPoissonTransformer_apply]
  change (quantumFourierPlancherel hm hirr hsq).symm
    (weightedPlancherelIso hm hirr hsq hγ (by norm_num)
      ((weightedPlancherelIso hm hirr hsq hγ (by norm_num)).symm
        (quantumFourierPlancherel hm hirr hsq S))) = S
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply]

/-- Uniqueness characterization for $\mathscr{L}_0 T = S$: any $T \in \mathfrak{H}^2_\gamma(G, H)$
with $\mathscr{L}_0 T = S$ equals `quantumPoissonSolution hm hirr hsq hγ S`. -/
theorem quantumPoissonSolution_eq_of_eq {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    {S : SchattenEnd ℂ H 2 one_le_two} {T : QuantumSobolevSpace hm hirr hsq γ 2}
    (hT : quantumPoissonTransformer hm hirr hsq γ T = S) :
    T = quantumPoissonSolution hm hirr hsq hγ S :=
  quantumPoissonTransformer_injective hm hirr hsq γ
    (hT.trans (quantumPoissonTransformer_quantumPoissonSolution hm hirr hsq hγ S).symm)

/-- **Theorem 4.1 (Existence and Uniqueness for the Quantum Poisson-Type Equation)**: for every
$S \in S_2(H)$ and measurable $\gamma$, there exists a unique $T_0 \in D(\mathscr{L}_0) =
\mathfrak{H}^2_\gamma(G, H)$ such that $\mathscr{L}_0 T_0 = S$. -/
theorem existsUnique_quantumPoisson_solution {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    (S : SchattenEnd ℂ H 2 one_le_two) :
    ∃! T₀ : QuantumSobolevSpace hm hirr hsq γ 2,
      quantumPoissonTransformer hm hirr hsq γ T₀ = S :=
  ⟨quantumPoissonSolution hm hirr hsq hγ S,
    quantumPoissonTransformer_quantumPoissonSolution hm hirr hsq hγ S,
    fun _ hT ↦ quantumPoissonSolution_eq_of_eq hm hirr hsq hγ hT⟩

/-- **Theorem 4.1 (Norm Identity)**: the unique solution $T_0 \in \mathfrak{H}^2_\gamma(G, H)$ to
$\mathscr{L}_0 T_0 = S$ satisfies $\|T_0\|_{\mathfrak{H}^2_\gamma(G, H)} = \|S\|_{S_2(H)}$. -/
theorem norm_quantumPoissonSolution_eq {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    (S : SchattenEnd ℂ H 2 one_le_two) :
    ‖quantumPoissonSolution hm hirr hsq hγ S‖ = ‖S‖ := by
  dsimp only [quantumPoissonSolution]
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

end PoissonEquation

/-! ### Subsection 4.2: The Quantum Generalized Bosonic String Equation (Theorem 4.2) -/

section BosonicStringEquation

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The spectral multiplier weight $\xi \mapsto 1 + \gamma(\xi)^2 e^{c \gamma(\xi)^2}$
associated to the quantum generalized bosonic string transformer
$\mathscr{L}_c = \Delta e^{c\Delta} - \mathscr{I}$. -/
def bosonicWeight (c : ℝ) (γ : PontryaginDual G → ℝ) (ξ : PontryaginDual G) : ℝ :=
  1 + γ ξ ^ 2 * Real.exp (c * γ ξ ^ 2)

/-- Unfolding lemma for `bosonicWeight`. -/
theorem bosonicWeight_def (c : ℝ) (γ : PontryaginDual G → ℝ) (ξ : PontryaginDual G) :
    bosonicWeight c γ ξ = 1 + γ ξ ^ 2 * Real.exp (c * γ ξ ^ 2) :=
  rfl

/-- For every $c \in \mathbb{R}$ and $\xi \in \widehat{G}$,
$1 \le 1 + \gamma(\xi)^2 e^{c\gamma(\xi)^2}$. -/
theorem one_le_bosonicWeight (c : ℝ) (γ : PontryaginDual G → ℝ) (ξ : PontryaginDual G) :
    1 ≤ bosonicWeight c γ ξ := by
  rw [bosonicWeight_def]
  have hnonneg : 0 ≤ γ ξ ^ 2 * Real.exp (c * γ ξ ^ 2) :=
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  linarith

/-- Positivity of `bosonicWeight`. -/
theorem bosonicWeight_pos (c : ℝ) (γ : PontryaginDual G → ℝ) (ξ : PontryaginDual G) :
    0 < bosonicWeight c γ ξ :=
  zero_lt_one.trans_le (one_le_bosonicWeight c γ ξ)

/-- The reciprocal weight $(1 + \gamma(\xi)^2 e^{c\gamma(\xi)^2})^{-1}$ satisfies
$0 < w(\xi)^{-1} \le 1$. -/
theorem inv_bosonicWeight_le_one (c : ℝ) (γ : PontryaginDual G → ℝ) (ξ : PontryaginDual G) :
    (bosonicWeight c γ ξ)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_bosonicWeight c γ ξ)

/-- Measurability of `bosonicWeight c γ` when $\gamma$ is measurable. -/
theorem measurable_bosonicWeight
    (c : ℝ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ) :
    Measurable (bosonicWeight c γ) :=
  measurable_const.add
    ((hγ.pow_const 2).mul (Real.measurable_exp.comp (measurable_const.mul (hγ.pow_const 2))))

variable {H : Type*} [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

/-- Membership predicate for the domain
$D(\mathscr{L}_c) = \mathfrak{H}^\infty_{c, \gamma}(G, H)$
of the quantum generalized bosonic string transformer:
$\xi \mapsto (1 + \gamma(\xi)^2 e^{c\gamma(\xi)^2}) \mathcal{F}_U(T)(\xi) \in
L^2(\widehat{G}, \nu_U)$. -/
def IsInQuantumBosonicSobolev {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (c : ℝ) (γ : PontryaginDual G → ℝ)
    (T : SchattenEnd ℂ H 2 one_le_two) : Prop :=
  MemLp (fun ξ ↦ (bosonicWeight c γ ξ : ℂ) *
    (quantumFourierPlancherel hm hirr hsq T : PontryaginDual G → ℂ) ξ)
    2 (hm.plancherelMeasure hirr hsq)

/-- Characterization of `IsInQuantumBosonicSobolev` by integrability of
$(1 + \gamma(\xi)^2 e^{c\gamma(\xi)^2})^2 \|\mathcal{F}_U(T)(\xi)\|^2$ against $\nu_U$. -/
theorem isInQuantumBosonicSobolev_iff_integrable {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (c : ℝ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    (T : SchattenEnd ℂ H 2 one_le_two) :
    IsInQuantumBosonicSobolev hm hirr hsq c γ T ↔
      Integrable (fun ξ ↦ (1 + γ ξ ^ 2 * Real.exp (c * γ ξ ^ 2)) ^ 2 *
        ‖(quantumFourierPlancherel hm hirr hsq T : PontryaginDual G → ℂ) ξ‖ ^ 2)
        (hm.plancherelMeasure hirr hsq) := by
  let ν := hm.plancherelMeasure hirr hsq
  let F := (quantumFourierPlancherel hm hirr hsq T : PontryaginDual G → ℂ)
  have hmeas : AEStronglyMeasurable
      (fun ξ ↦ (bosonicWeight c γ ξ : ℂ) * F ξ) ν :=
    ((Complex.continuous_ofReal.measurable.comp
      (measurable_bosonicWeight c hγ)).aestronglyMeasurable).mul
      (Lp.stronglyMeasurable _).aestronglyMeasurable
  have hnorm_sq : ∀ ξ, ‖(bosonicWeight c γ ξ : ℂ) * F ξ‖ ^ (2 : ℝ) =
      (1 + γ ξ ^ 2 * Real.exp (c * γ ξ ^ 2)) ^ 2 * ‖F ξ‖ ^ 2 := by
    intro ξ
    rw [Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (bosonicWeight_pos c γ ξ).le, mul_pow, bosonicWeight_def]
  rw [IsInQuantumBosonicSobolev]
  constructor
  · intro hmem
    have hint := hmem.integrable_norm_rpow (by norm_num) (by norm_num)
    exact hint.congr (Filter.Eventually.of_forall fun ξ ↦ hnorm_sq ξ)
  · intro hint
    dsimp only [F] at hmeas
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    refine hint.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simpa only [F, Real.rpow_two] using (hnorm_sq ξ).symm

/-- The domain space $D(\mathscr{L}_c) = \mathfrak{H}^\infty_{c, \gamma}(G, H)$ for the quantum
generalized bosonic string equation, equipped with the norm
$\|T\|_{\mathfrak{H}^\infty_{c, \gamma}(G, H)} =
\left(\int_{\widehat{G}} (1 + \gamma(\xi)^2 e^{c\gamma(\xi)^2})^2 |\mathcal{F}_U(T)(\xi)|^2 \,
d\nu_U(\xi)\right)^{1/2}$. -/
@[ext]
structure QuantumBosonicSobolevSpace {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (c : ℝ) (γ : PontryaginDual G → ℝ) where
  /-- The underlying Hilbert--Schmidt operator in $S_2(H)$. -/
  toHilbertSchmidt : SchattenEnd ℂ H 2 one_le_two
  /-- Square-integrability of the exponentially weighted quantum Fourier transform. -/
  mem_bosonicSobolev : IsInQuantumBosonicSobolev hm hirr hsq c γ toHilbertSchmidt

/-- Injectivity of `QuantumBosonicSobolevSpace.toHilbertSchmidt`. -/
theorem bosonicToHilbertSchmidt_injective {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (c : ℝ) (γ : PontryaginDual G → ℝ) :
    Function.Injective (QuantumBosonicSobolevSpace.toHilbertSchmidt (hm := hm) (hirr := hirr)
      (hsq := hsq) (c := c) (γ := γ)) := by
  intro S T hST
  cases S
  cases T
  cases hST
  rfl

section BosonicVectorSpace

variable {hU : IsContUnitaryProjectiveRep U m}
  {hm : hU.IsHeisenbergMultiplier} {hirr : IsTopIrreducible U}
  {hsq : IsSquareIntegrableProjRep U μ} {c : ℝ} {γ : PontryaginDual G → ℝ}

instance instZeroQuantumBosonicSobolevSpace :
    Zero (QuantumBosonicSobolevSpace hm hirr hsq c γ) where
  zero := ⟨0, by
    rw [IsInQuantumBosonicSobolev, map_zero]
    refine (MemLp.zero (p := 2) (μ := hm.plancherelMeasure hirr hsq)).ae_eq ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (hm.plancherelMeasure hirr hsq)] with ξ hξ
    rw [Pi.zero_apply, hξ, Pi.zero_apply, mul_zero]⟩

theorem bosonicToHilbertSchmidt_zero :
    (0 : QuantumBosonicSobolevSpace hm hirr hsq c γ).toHilbertSchmidt = 0 :=
  rfl

instance instAddQuantumBosonicSobolevSpace :
    Add (QuantumBosonicSobolevSpace hm hirr hsq c γ) where
  add S T := ⟨S.toHilbertSchmidt + T.toHilbertSchmidt, by
    rw [IsInQuantumBosonicSobolev, map_add]
    refine (MemLp.add S.mem_bosonicSobolev T.mem_bosonicSobolev).ae_eq ?_
    filter_upwards [Lp.coeFn_add (quantumFourierPlancherel hm hirr hsq S.toHilbertSchmidt)
      (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt)] with ξ hξ
    rw [Pi.add_apply, hξ, Pi.add_apply, mul_add]⟩

theorem bosonicToHilbertSchmidt_add (S T : QuantumBosonicSobolevSpace hm hirr hsq c γ) :
    (S + T).toHilbertSchmidt = S.toHilbertSchmidt + T.toHilbertSchmidt :=
  rfl

instance instNegQuantumBosonicSobolevSpace :
    Neg (QuantumBosonicSobolevSpace hm hirr hsq c γ) where
  neg T := ⟨-T.toHilbertSchmidt, by
    rw [IsInQuantumBosonicSobolev, map_neg]
    refine (MemLp.neg T.mem_bosonicSobolev).ae_eq ?_
    filter_upwards [Lp.coeFn_neg (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt)]
      with ξ hξ
    rw [Pi.neg_apply, hξ, Pi.neg_apply, mul_neg]⟩

theorem bosonicToHilbertSchmidt_neg (T : QuantumBosonicSobolevSpace hm hirr hsq c γ) :
    (-T).toHilbertSchmidt = -T.toHilbertSchmidt :=
  rfl

instance instSubQuantumBosonicSobolevSpace :
    Sub (QuantumBosonicSobolevSpace hm hirr hsq c γ) where
  sub S T := ⟨S.toHilbertSchmidt - T.toHilbertSchmidt, by
    rw [IsInQuantumBosonicSobolev, map_sub]
    refine (MemLp.sub S.mem_bosonicSobolev T.mem_bosonicSobolev).ae_eq ?_
    filter_upwards [Lp.coeFn_sub (quantumFourierPlancherel hm hirr hsq S.toHilbertSchmidt)
      (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt)] with ξ hξ
    rw [Pi.sub_apply, hξ, Pi.sub_apply, mul_sub]⟩

theorem bosonicToHilbertSchmidt_sub (S T : QuantumBosonicSobolevSpace hm hirr hsq c γ) :
    (S - T).toHilbertSchmidt = S.toHilbertSchmidt - T.toHilbertSchmidt :=
  rfl

instance instSMulComplexQuantumBosonicSobolevSpace :
    SMul ℂ (QuantumBosonicSobolevSpace hm hirr hsq c γ) where
  smul k T := ⟨k • T.toHilbertSchmidt, by
    rw [IsInQuantumBosonicSobolev, map_smul]
    refine (MemLp.const_smul T.mem_bosonicSobolev k).ae_eq ?_
    filter_upwards [Lp.coeFn_smul k (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt)]
      with ξ hξ
    simp only [Pi.smul_apply, smul_eq_mul, hξ]
    ring⟩

theorem bosonicToHilbertSchmidt_smul (k : ℂ) (T : QuantumBosonicSobolevSpace hm hirr hsq c γ) :
    (k • T).toHilbertSchmidt = k • T.toHilbertSchmidt :=
  rfl

instance instAddCommGroupQuantumBosonicSobolevSpace :
    AddCommGroup (QuantumBosonicSobolevSpace hm hirr hsq c γ) where
  add_assoc A B C := by ext v; exact add_assoc _ _ _
  zero_add A := by ext v; exact zero_add _
  add_zero A := by ext v; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel A := by ext v; exact neg_add_cancel _
  add_comm A B := by ext v; exact add_comm _ _
  sub_eq_add_neg A B := by ext v; exact sub_eq_add_neg _ _

instance instModuleComplexQuantumBosonicSobolevSpace :
    Module ℂ (QuantumBosonicSobolevSpace hm hirr hsq c γ) where
  one_smul A := by ext v; exact one_smul _ _
  mul_smul k d A := by ext v; exact mul_smul _ _ _
  smul_zero k := by ext v; exact smul_zero _
  smul_add k A B := by ext v; exact smul_add _ _ _
  add_smul k d A := by ext v; exact add_smul _ _ _
  zero_smul A := by ext v; exact zero_smul _ _

end BosonicVectorSpace

/-- The $\mathbb{C}$-linear weighted Plancherel map
$T \mapsto (1 + \gamma(\cdot)^2 e^{c\gamma(\cdot)^2}) \mathcal{F}_U(T)$ from
$\mathfrak{H}^\infty_{c, \gamma}(G, H)$ into $L^2(\widehat{G}, \nu_U)$. -/
def toBosonicWeightedL2Linear {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (c : ℝ) (γ : PontryaginDual G → ℝ) :
    QuantumBosonicSobolevSpace hm hirr hsq c γ →ₗ[ℂ]
      Lp ℂ 2 (hm.plancherelMeasure hirr hsq) where
  toFun T := T.mem_bosonicSobolev.toLp _
  map_add' S T := by
    apply Lp.ext
    filter_upwards [(S + T).mem_bosonicSobolev.coeFn_toLp,
      Lp.coeFn_add (S.mem_bosonicSobolev.toLp _) (T.mem_bosonicSobolev.toLp _),
      S.mem_bosonicSobolev.coeFn_toLp, T.mem_bosonicSobolev.coeFn_toLp,
      Lp.coeFn_add (quantumFourierPlancherel hm hirr hsq S.toHilbertSchmidt)
        (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt)] with ξ h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, bosonicToHilbertSchmidt_add, map_add, h5, Pi.add_apply,
      mul_add]
  map_smul' k T := by
    apply Lp.ext
    filter_upwards [(k • T).mem_bosonicSobolev.coeFn_toLp,
      Lp.coeFn_smul k (T.mem_bosonicSobolev.toLp _), T.mem_bosonicSobolev.coeFn_toLp,
      Lp.coeFn_smul k (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt)] with ξ h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, smul_eq_mul, h3, bosonicToHilbertSchmidt_smul,
      map_smul, h4, Pi.smul_apply, smul_eq_mul]
    ring

omit [μ.Regular] [TopologicalSpace.SeparableSpace H] in
/-- Multiplication by $(1 + \gamma(\cdot)^2 e^{c\gamma(\cdot)^2})^{-1}$ preserves
$L^2(\widehat{G}, \nu_U)$ for any $c \in \mathbb{R}$ and measurable $\gamma$. -/
theorem memLp_invBosonicWeight_mul {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (c : ℝ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    (g : Lp ℂ 2 (hm.plancherelMeasure hirr hsq)) :
    MemLp (fun ξ ↦ (((bosonicWeight c γ ξ)⁻¹ : ℝ) : ℂ) * (g : PontryaginDual G → ℂ) ξ)
      2 (hm.plancherelMeasure hirr hsq) := by
  refine (Lp.memLp g).of_le
    (((Complex.continuous_ofReal.measurable.comp
      (measurable_bosonicWeight c hγ).inv).aestronglyMeasurable).mul
      (Lp.stronglyMeasurable g).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (bosonicWeight_pos c γ ξ).le)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_bosonicWeight_le_one c γ ξ)

/-- The inverse weighted Plancherel map
$g \mapsto \mathcal{F}_U^{-1}((1 + \gamma(\cdot)^2 e^{c\gamma(\cdot)^2})^{-1} g)$ mapping
$L^2(\widehat{G}, \nu_U)$ into $\mathfrak{H}^\infty_{c, \gamma}(G, H)$. -/
def ofBosonicWeightedL2Linear {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (c : ℝ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ) :
    Lp ℂ 2 (hm.plancherelMeasure hirr hsq) →ₗ[ℂ]
      QuantumBosonicSobolevSpace hm hirr hsq c γ where
  toFun g :=
    ⟨(quantumFourierPlancherel hm hirr hsq).symm
        (MemLp.toLp (fun ξ ↦ (((bosonicWeight c γ ξ)⁻¹ : ℝ) : ℂ) * (g : PontryaginDual G → ℂ) ξ)
          (memLp_invBosonicWeight_mul hm hirr hsq c hγ g)),
      by
        rw [IsInQuantumBosonicSobolev, (quantumFourierPlancherel hm hirr hsq).apply_symm_apply]
        refine (Lp.memLp g).ae_eq ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_invBosonicWeight_mul hm hirr hsq c hγ g)]
          with ξ hξ
        rw [hξ, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (bosonicWeight_pos c γ ξ).ne', Complex.ofReal_one, one_mul]⟩
  map_add' g₁ g₂ := by
    ext (v : H)
    have heq : (memLp_invBosonicWeight_mul hm hirr hsq c hγ (g₁ + g₂)).toLp _ =
        (memLp_invBosonicWeight_mul hm hirr hsq c hγ g₁).toLp _ +
        (memLp_invBosonicWeight_mul hm hirr hsq c hγ g₂).toLp _ := by
      apply Lp.ext
      filter_upwards [(memLp_invBosonicWeight_mul hm hirr hsq c hγ (g₁ + g₂)).coeFn_toLp,
        Lp.coeFn_add ((memLp_invBosonicWeight_mul hm hirr hsq c hγ g₁).toLp _)
          ((memLp_invBosonicWeight_mul hm hirr hsq c hγ g₂).toLp _),
        (memLp_invBosonicWeight_mul hm hirr hsq c hγ g₁).coeFn_toLp,
        (memLp_invBosonicWeight_mul hm hirr hsq c hγ g₂).coeFn_toLp,
        Lp.coeFn_add g₁ g₂] with ξ h1 h2 h3 h4 h5
      rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
    change ((quantumFourierPlancherel hm hirr hsq).symm
      ((memLp_invBosonicWeight_mul hm hirr hsq c hγ (g₁ + g₂)).toLp _)).toContinuousLinearMap v =
      ((quantumFourierPlancherel hm hirr hsq).symm
        ((memLp_invBosonicWeight_mul hm hirr hsq c hγ g₁).toLp _) +
       (quantumFourierPlancherel hm hirr hsq).symm
        ((memLp_invBosonicWeight_mul hm hirr hsq c hγ g₂).toLp _)).toContinuousLinearMap v
    rw [heq, map_add]
  map_smul' k g := by
    ext (v : H)
    have heq : (memLp_invBosonicWeight_mul hm hirr hsq c hγ (k • g)).toLp _ =
        k • (memLp_invBosonicWeight_mul hm hirr hsq c hγ g).toLp _ := by
      apply Lp.ext
      filter_upwards [(memLp_invBosonicWeight_mul hm hirr hsq c hγ (k • g)).coeFn_toLp,
        Lp.coeFn_smul k ((memLp_invBosonicWeight_mul hm hirr hsq c hγ g).toLp _),
        (memLp_invBosonicWeight_mul hm hirr hsq c hγ g).coeFn_toLp,
        Lp.coeFn_smul k g] with ξ h1 h2 h3 h4
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply, smul_eq_mul]
      ring
    change ((quantumFourierPlancherel hm hirr hsq).symm
      ((memLp_invBosonicWeight_mul hm hirr hsq c hγ (k • g)).toLp _)).toContinuousLinearMap v =
      (k • (quantumFourierPlancherel hm hirr hsq).symm
        ((memLp_invBosonicWeight_mul hm hirr hsq c hγ g).toLp _)).toContinuousLinearMap v
    rw [heq, map_smul]

instance instInnerQuantumBosonicSobolevSpace {hU : IsContUnitaryProjectiveRep U m}
    {hm : hU.IsHeisenbergMultiplier} {hirr : IsTopIrreducible U}
    {hsq : IsSquareIntegrableProjRep U μ} {c : ℝ} {γ : PontryaginDual G → ℝ} :
    Inner ℂ (QuantumBosonicSobolevSpace hm hirr hsq c γ) where
  inner S T :=
    ⟪toBosonicWeightedL2Linear hm hirr hsq c γ S, toBosonicWeightedL2Linear hm hirr hsq c γ T⟫_ℂ

instance instNormQuantumBosonicSobolevSpace {hU : IsContUnitaryProjectiveRep U m}
    {hm : hU.IsHeisenbergMultiplier} {hirr : IsTopIrreducible U}
    {hsq : IsSquareIntegrableProjRep U μ} {c : ℝ} {γ : PontryaginDual G → ℝ} :
    Norm (QuantumBosonicSobolevSpace hm hirr hsq c γ) where
  norm T := ‖toBosonicWeightedL2Linear hm hirr hsq c γ T‖

instance instNormedAddCommGroupQuantumBosonicSobolevSpace {hU : IsContUnitaryProjectiveRep U m}
    {hm : hU.IsHeisenbergMultiplier} {hirr : IsTopIrreducible U}
    {hsq : IsSquareIntegrableProjRep U μ} {c : ℝ} {γ : PontryaginDual G → ℝ} :
    NormedAddCommGroup (QuantumBosonicSobolevSpace hm hirr hsq c γ) :=
  NormedAddCommGroup.induced (QuantumBosonicSobolevSpace hm hirr hsq c γ)
    (Lp ℂ 2 (hm.plancherelMeasure hirr hsq))
    (toBosonicWeightedL2Linear hm hirr hsq c γ)
    (fun S T hST ↦ by
      apply bosonicToHilbertSchmidt_injective hm hirr hsq c γ
      apply (quantumFourierPlancherel hm hirr hsq).injective
      apply Lp.ext
      have hae : (fun ξ ↦ (bosonicWeight c γ ξ : ℂ) *
          (quantumFourierPlancherel hm hirr hsq S.toHilbertSchmidt : PontryaginDual G → ℂ) ξ)
          =ᵐ[hm.plancherelMeasure hirr hsq]
          fun ξ ↦ (bosonicWeight c γ ξ : ℂ) *
            (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt : PontryaginDual G → ℂ) ξ := by
        filter_upwards [S.mem_bosonicSobolev.coeFn_toLp, T.mem_bosonicSobolev.coeFn_toLp]
          with ξ h1 h2
        rw [← h1, ← h2]
        change (toBosonicWeightedL2Linear hm hirr hsq c γ S : PontryaginDual G → ℂ) ξ =
          (toBosonicWeightedL2Linear hm hirr hsq c γ T : PontryaginDual G → ℂ) ξ
        rw [hST]
      filter_upwards [hae] with ξ hξ
      have hw : (bosonicWeight c γ ξ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (bosonicWeight_pos c γ ξ).ne'
      exact mul_left_cancel₀ hw hξ)

instance instNormedSpaceQuantumBosonicSobolevSpace {hU : IsContUnitaryProjectiveRep U m}
    {hm : hU.IsHeisenbergMultiplier} {hirr : IsTopIrreducible U}
    {hsq : IsSquareIntegrableProjRep U μ} {c : ℝ} {γ : PontryaginDual G → ℝ} :
    NormedSpace ℂ (QuantumBosonicSobolevSpace hm hirr hsq c γ) where
  norm_smul_le k T := by
    change ‖toBosonicWeightedL2Linear hm hirr hsq c γ (k • T)‖ ≤
      ‖k‖ * ‖toBosonicWeightedL2Linear hm hirr hsq c γ T‖
    rw [map_smul]
    exact norm_smul_le k _

instance instInnerProductSpaceQuantumBosonicSobolevSpace {hU : IsContUnitaryProjectiveRep U m}
    {hm : hU.IsHeisenbergMultiplier} {hirr : IsTopIrreducible U}
    {hsq : IsSquareIntegrableProjRep U μ} {c : ℝ} {γ : PontryaginDual G → ℝ} :
    InnerProductSpace ℂ (QuantumBosonicSobolevSpace hm hirr hsq c γ) where
  norm_sq_eq_re_inner T :=
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (toBosonicWeightedL2Linear hm hirr hsq c γ T)
  conj_inner_symm S T := by
    change (starRingEnd ℂ)
        ⟪toBosonicWeightedL2Linear hm hirr hsq c γ T,
          toBosonicWeightedL2Linear hm hirr hsq c γ S⟫_ℂ =
      ⟪toBosonicWeightedL2Linear hm hirr hsq c γ S,
        toBosonicWeightedL2Linear hm hirr hsq c γ T⟫_ℂ
    exact inner_conj_symm _ _
  add_left S₁ S₂ T := by
    change ⟪toBosonicWeightedL2Linear hm hirr hsq c γ (S₁ + S₂), _⟫_ℂ = _
    rw [map_add, inner_add_left]; rfl
  smul_left S T k := by
    change ⟪toBosonicWeightedL2Linear hm hirr hsq c γ (k • S), _⟫_ℂ = _
    rw [map_smul, inner_smul_left]; rfl

/-- Isometric linear equivalence
$\mathfrak{H}^\infty_{c, \gamma}(G, H) \simeqₗᵢ[\mathbb{C}] L^2(\widehat{G}, \nu_U)$ via
$T \mapsto (1 + \gamma(\cdot)^2 e^{c\gamma(\cdot)^2}) \mathcal{F}_U(T)$. -/
def bosonicWeightedPlancherelIso {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    (c : ℝ) :
    QuantumBosonicSobolevSpace hm hirr hsq c γ ≃ₗᵢ[ℂ]
      Lp ℂ 2 (hm.plancherelMeasure hirr hsq) where
  toLinearMap := toBosonicWeightedL2Linear hm hirr hsq c γ
  invFun := ofBosonicWeightedL2Linear hm hirr hsq c hγ
  left_inv T := by
    apply bosonicToHilbertSchmidt_injective hm hirr hsq c γ
    apply (quantumFourierPlancherel hm hirr hsq).injective
    change (quantumFourierPlancherel hm hirr hsq)
      ((quantumFourierPlancherel hm hirr hsq).symm
        (MemLp.toLp _ (memLp_invBosonicWeight_mul hm hirr hsq c hγ
          (T.mem_bosonicSobolev.toLp _)))) =
      quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt
    rw [(quantumFourierPlancherel hm hirr hsq).apply_symm_apply]
    apply Lp.ext
    filter_upwards [(memLp_invBosonicWeight_mul hm hirr hsq c hγ
      (T.mem_bosonicSobolev.toLp _)).coeFn_toLp,
      T.mem_bosonicSobolev.coeFn_toLp] with ξ h1 h2
    rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (bosonicWeight_pos c γ ξ).ne', Complex.ofReal_one, one_mul]
  right_inv g := by
    apply Lp.ext
    have hmem : MemLp (fun ξ ↦ (((bosonicWeight c γ ξ)⁻¹ : ℝ) : ℂ) * (g : PontryaginDual G → ℂ) ξ)
        2 (hm.plancherelMeasure hirr hsq) :=
      memLp_invBosonicWeight_mul hm hirr hsq c hγ g
    have hsymm : (quantumFourierPlancherel hm hirr hsq
        ((quantumFourierPlancherel hm hirr hsq).symm (MemLp.toLp _ hmem)) :
        PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq]
        fun ξ ↦ (((bosonicWeight c γ ξ)⁻¹ : ℝ) : ℂ) * (g : PontryaginDual G → ℂ) ξ := by
      rw [(quantumFourierPlancherel hm hirr hsq).apply_symm_apply]
      exact MemLp.coeFn_toLp hmem
    have hmem2 : MemLp (fun ξ ↦ (bosonicWeight c γ ξ : ℂ) *
        (quantumFourierPlancherel hm hirr hsq
          ((quantumFourierPlancherel hm hirr hsq).symm (MemLp.toLp _ hmem)) :
          PontryaginDual G → ℂ) ξ) 2 (hm.plancherelMeasure hirr hsq) :=
      (ofBosonicWeightedL2Linear hm hirr hsq c hγ g).mem_bosonicSobolev
    filter_upwards [MemLp.coeFn_toLp hmem2, hsymm] with ξ h1 h2
    change (MemLp.toLp (fun ξ ↦ (bosonicWeight c γ ξ : ℂ) *
      (quantumFourierPlancherel hm hirr hsq
        ((quantumFourierPlancherel hm hirr hsq).symm (MemLp.toLp _ hmem)) :
        PontryaginDual G → ℂ) ξ) hmem2) ξ = (g : PontryaginDual G → ℂ) ξ
    rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (bosonicWeight_pos c γ ξ).ne', Complex.ofReal_one, one_mul]
  norm_map' _ := rfl

/-- Completeness of $\mathfrak{H}^\infty_{c, \gamma}(G, H)$. -/
theorem completeSpace_quantumBosonicSobolevSpace {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    (c : ℝ) :
    CompleteSpace (QuantumBosonicSobolevSpace hm hirr hsq c γ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let e := bosonicWeightedPlancherelIso hm hirr hsq hγ c
  have hu' : CauchySeq (fun n ↦ e (u n)) :=
    (SemilinearIsometryClass.isometry e).uniformContinuous.comp_cauchySeq hu
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hu'
  refine ⟨e.symm g, ?_⟩
  have hlim := ((SemilinearIsometryClass.isometry e.symm).continuous.tendsto g).comp hg
  have hcomp : (⇑e.symm ∘ fun n ↦ e (u n)) = u := funext fun n ↦ e.symm_apply_apply (u n)
  rwa [hcomp] at hlim

/-- Explicit integral formula for the norm squared on $\mathfrak{H}^\infty_{c, \gamma}(G, H)$:
$$
  \|T\|_{\mathfrak{H}^\infty_{c, \gamma}(G, H)}^2 =
    \int_{\widehat{G}} (1 + \gamma(\xi)^2 e^{c\gamma(\xi)^2})^2
      |\mathcal{F}_U(T)(\xi)|^2 \, d\nu_U(\xi).
$$ -/
theorem quantumBosonicSobolevSpace_norm_sq_eq {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (c : ℝ) (γ : PontryaginDual G → ℝ)
    (T : QuantumBosonicSobolevSpace hm hirr hsq c γ) :
    ‖T‖ ^ 2 = ∫ ξ, (1 + γ ξ ^ 2 * Real.exp (c * γ ξ ^ 2)) ^ 2 *
      ‖(quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt : PontryaginDual G → ℂ) ξ‖ ^ 2
      ∂(hm.plancherelMeasure hirr hsq) := by
  change ‖toBosonicWeightedL2Linear hm hirr hsq c γ T‖ ^ 2 = _
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),
    L2.inner_def (𝕜 := ℂ) (toBosonicWeightedL2Linear hm hirr hsq c γ T)
      (toBosonicWeightedL2Linear hm hirr hsq c γ T)]
  have hint_inner : Integrable
      (fun ξ ↦ ⟪(toBosonicWeightedL2Linear hm hirr hsq c γ T : PontryaginDual G → ℂ) ξ,
        (toBosonicWeightedL2Linear hm hirr hsq c γ T : PontryaginDual G → ℂ) ξ⟫_ℂ)
      (hm.plancherelMeasure hirr hsq) :=
    L2.integrable_inner (𝕜 := ℂ)
      (toBosonicWeightedL2Linear hm hirr hsq c γ T) (toBosonicWeightedL2Linear hm hirr hsq c γ T)
  rw [RCLike.re_to_complex, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm hint_inner]
  refine integral_congr_ae ?_
  filter_upwards [T.mem_bosonicSobolev.coeFn_toLp] with ξ hξ
  change Complex.reCLM ⟪(T.mem_bosonicSobolev.toLp _) ξ, (T.mem_bosonicSobolev.toLp _) ξ⟫_ℂ = _
  rw [hξ, Complex.reCLM_apply, RCLike.inner_apply (𝕜 := ℂ), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (bosonicWeight_pos c γ ξ).le, mul_pow, bosonicWeight_def]

/-- Explicit integral formula (Equation 15) for the norm on
$\mathfrak{H}^\infty_{c, \gamma}(G, H)$:
$$
  \|T\|_{\mathfrak{H}^\infty_{c, \gamma}(G, H)} =
    \left(\int_{\widehat{G}} (1 + \gamma(\xi)^2 e^{c\gamma(\xi)^2})^2
      |\mathcal{F}_U(T)(\xi)|^2 \, d\nu_U(\xi)\right)^{1/2}.
$$ -/
theorem quantumBosonicSobolevSpace_norm_eq {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (c : ℝ) (γ : PontryaginDual G → ℝ)
    (T : QuantumBosonicSobolevSpace hm hirr hsq c γ) :
    ‖T‖ = (∫ ξ, (1 + γ ξ ^ 2 * Real.exp (c * γ ξ ^ 2)) ^ 2 *
      ‖(quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt : PontryaginDual G → ℂ) ξ‖ ^ 2
      ∂(hm.plancherelMeasure hirr hsq)) ^ ((1 : ℝ) / 2) := by
  rw [← quantumBosonicSobolevSpace_norm_sq_eq hm hirr hsq c γ T, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg T)]
  norm_num

/-- The quantum generalized bosonic string transformer
$\mathscr{L}_c T = -\mathcal{F}_U^{-1}\left[(1 + \gamma(\cdot)^2 e^{c\gamma(\cdot)^2})
\mathcal{F}_U(T)\right]$ acting continuously from $D(\mathscr{L}_c) =
\mathfrak{H}^\infty_{c, \gamma}(G, H)$ into $S_2(H)$. -/
def quantumBosonicStringTransformer {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (c : ℝ) (γ : PontryaginDual G → ℝ) :
    QuantumBosonicSobolevSpace hm hirr hsq c γ →L[ℂ] SchattenEnd ℂ H 2 one_le_two :=
  -(((quantumFourierPlancherel hm hirr hsq).symm.toLinearIsometry.toContinuousLinearMap).comp
    ((toBosonicWeightedL2Linear hm hirr hsq c γ).mkContinuous 1 fun T ↦ by
      rw [one_mul]
      rfl))

/-- Unfolding of `quantumBosonicStringTransformer`:
$\mathscr{L}_c T = -\mathcal{F}_U^{-1}\left[(1 + \gamma(\cdot)^2 e^{c\gamma(\cdot)^2})
\mathcal{F}_U(T)\right]$. -/
theorem quantumBosonicStringTransformer_apply {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (c : ℝ) (γ : PontryaginDual G → ℝ)
    (T : QuantumBosonicSobolevSpace hm hirr hsq c γ) :
    quantumBosonicStringTransformer hm hirr hsq c γ T =
      -((quantumFourierPlancherel hm hirr hsq).symm
        (toBosonicWeightedL2Linear hm hirr hsq c γ T)) :=
  rfl

/-- `quantumBosonicStringTransformer` preserves norms:
$\|\mathscr{L}_c T\|_{S_2(H)} = \|T\|_{\mathfrak{H}^\infty_{c, \gamma}(G, H)}$. -/
theorem norm_quantumBosonicStringTransformer_apply {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (c : ℝ) (γ : PontryaginDual G → ℝ)
    (T : QuantumBosonicSobolevSpace hm hirr hsq c γ) :
    ‖quantumBosonicStringTransformer hm hirr hsq c γ T‖ = ‖T‖ := by
  rw [quantumBosonicStringTransformer_apply, norm_neg, LinearIsometryEquiv.norm_map]
  rfl

/-- `quantumBosonicStringTransformer` is injective on $D(\mathscr{L}_c) =
\mathfrak{H}^\infty_{c, \gamma}(G, H)$. -/
theorem quantumBosonicStringTransformer_injective {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (c : ℝ) (γ : PontryaginDual G → ℝ) :
    Function.Injective (quantumBosonicStringTransformer hm hirr hsq c γ) := by
  rw [injective_iff_map_eq_zero]
  intro T hT
  rw [← norm_eq_zero, ← norm_quantumBosonicStringTransformer_apply hm hirr hsq c γ T, hT, norm_zero]

/-- Explicit solution
$T_0 = -\mathcal{F}_U^{-1}\left(\frac{\mathcal{F}_U(S)}{1 + \gamma(\cdot)^2
e^{c\gamma(\cdot)^2}}\right) \in \mathfrak{H}^\infty_{c, \gamma}(G, H)$ to the quantum
generalized bosonic string equation $\mathscr{L}_c T = S$ for $S \in S_2(H)$. -/
def quantumBosonicStringSolution {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    (c : ℝ) (S : SchattenEnd ℂ H 2 one_le_two) :
    QuantumBosonicSobolevSpace hm hirr hsq c γ :=
  -((bosonicWeightedPlancherelIso hm hirr hsq hγ c).symm
    (quantumFourierPlancherel hm hirr hsq S))

/-- Spectral formula for `quantumBosonicStringSolution`:
$\mathcal{F}_U(T_0)(\xi) = -\frac{\mathcal{F}_U(S)(\xi)}{1 + \gamma(\xi)^2 e^{c\gamma(\xi)^2}}$
for $\nu_U$-almost every $\xi \in \widehat{G}$. -/
theorem quantumBosonicStringSolution_fourier_ae_eq {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    (c : ℝ) (S : SchattenEnd ℂ H 2 one_le_two) :
    (quantumFourierPlancherel hm hirr hsq
      (quantumBosonicStringSolution hm hirr hsq hγ c S).toHilbertSchmidt :
      PontryaginDual G → ℂ)
      =ᵐ[hm.plancherelMeasure hirr hsq]
      fun ξ ↦ -((quantumFourierPlancherel hm hirr hsq S : PontryaginDual G → ℂ) ξ /
        (1 + γ ξ ^ 2 * Real.exp (c * γ ξ ^ 2) : ℂ)) := by
  rw [quantumBosonicStringSolution, bosonicToHilbertSchmidt_neg, map_neg]
  have hsymm : (quantumFourierPlancherel hm hirr hsq
      ((bosonicWeightedPlancherelIso hm hirr hsq hγ c).symm
        (quantumFourierPlancherel hm hirr hsq S)).toHilbertSchmidt :
      PontryaginDual G → ℂ)
      =ᵐ[hm.plancherelMeasure hirr hsq]
      fun ξ ↦ (((bosonicWeight c γ ξ)⁻¹ : ℝ) : ℂ) *
        (quantumFourierPlancherel hm hirr hsq S : PontryaginDual G → ℂ) ξ := by
    change (quantumFourierPlancherel hm hirr hsq
      ((quantumFourierPlancherel hm hirr hsq).symm
        (MemLp.toLp (fun ξ ↦ (((bosonicWeight c γ ξ)⁻¹ : ℝ) : ℂ) *
          (quantumFourierPlancherel hm hirr hsq S : PontryaginDual G → ℂ) ξ)
          (memLp_invBosonicWeight_mul hm hirr hsq c hγ
            (quantumFourierPlancherel hm hirr hsq S)))) :
      PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq] _
    rw [(quantumFourierPlancherel hm hirr hsq).apply_symm_apply]
    exact MemLp.coeFn_toLp _
  filter_upwards [Lp.coeFn_neg ((quantumFourierPlancherel hm hirr hsq)
      ((bosonicWeightedPlancherelIso hm hirr hsq hγ c).symm
        (quantumFourierPlancherel hm hirr hsq S)).toHilbertSchmidt), hsymm] with ξ hneg hξ
  rw [hneg, Pi.neg_apply, hξ, bosonicWeight_def, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  push_cast
  rfl

/-- `quantumBosonicStringSolution` satisfies $\mathscr{L}_c T_0 = S$. -/
@[simp]
theorem quantumBosonicStringTransformer_quantumBosonicStringSolution
    {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    (c : ℝ) (S : SchattenEnd ℂ H 2 one_le_two) :
    quantumBosonicStringTransformer hm hirr hsq c γ
      (quantumBosonicStringSolution hm hirr hsq hγ c S) = S := by
  rw [quantumBosonicStringTransformer_apply, quantumBosonicStringSolution, map_neg, map_neg,
    neg_neg]
  change (quantumFourierPlancherel hm hirr hsq).symm
    (bosonicWeightedPlancherelIso hm hirr hsq hγ c
      ((bosonicWeightedPlancherelIso hm hirr hsq hγ c).symm
        (quantumFourierPlancherel hm hirr hsq S))) = S
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply]

/-- Uniqueness characterization for $\mathscr{L}_c T = S$: any
$T \in \mathfrak{H}^\infty_{c, \gamma}(G, H)$ with $\mathscr{L}_c T = S$ equals
`quantumBosonicStringSolution hm hirr hsq hγ c S`. -/
theorem quantumBosonicStringSolution_eq_of_eq {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    {c : ℝ} {S : SchattenEnd ℂ H 2 one_le_two}
    {T : QuantumBosonicSobolevSpace hm hirr hsq c γ}
    (hT : quantumBosonicStringTransformer hm hirr hsq c γ T = S) :
    T = quantumBosonicStringSolution hm hirr hsq hγ c S :=
  quantumBosonicStringTransformer_injective hm hirr hsq c γ
    (hT.trans (quantumBosonicStringTransformer_quantumBosonicStringSolution
      hm hirr hsq hγ c S).symm)

/-- **Theorem 4.2 (Existence and Uniqueness for the Quantum Generalized Bosonic String
Equation)**: for every $c > 0$, $S \in S_2(H)$, and measurable $\gamma$, there exists a unique
$T_0 \in D(\mathscr{L}_c) = \mathfrak{H}^\infty_{c, \gamma}(G, H)$ such that
$\mathscr{L}_c T_0 = S$. -/
theorem existsUnique_quantumBosonicString_solution {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    {c : ℝ} (_hc : 0 < c) (S : SchattenEnd ℂ H 2 one_le_two) :
    ∃! T₀ : QuantumBosonicSobolevSpace hm hirr hsq c γ,
      quantumBosonicStringTransformer hm hirr hsq c γ T₀ = S :=
  ⟨quantumBosonicStringSolution hm hirr hsq hγ c S,
    quantumBosonicStringTransformer_quantumBosonicStringSolution hm hirr hsq hγ c S,
    fun _ hT ↦ quantumBosonicStringSolution_eq_of_eq hm hirr hsq hγ hT⟩

/-- **Theorem 4.2 (Norm Identity)**: the unique solution
$T_0 \in \mathfrak{H}^\infty_{c, \gamma}(G, H)$ to $\mathscr{L}_c T_0 = S$ satisfies
$\|T_0\|_{\mathfrak{H}^\infty_{c, \gamma}(G, H)} = \|S\|_{S_2(H)}$. -/
theorem norm_quantumBosonicStringSolution_eq {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    (c : ℝ) (S : SchattenEnd ℂ H 2 one_le_two) :
    ‖quantumBosonicStringSolution hm hirr hsq hγ c S‖ = ‖S‖ := by
  dsimp only [quantumBosonicStringSolution]
  rw [norm_neg, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

end BosonicStringEquation

end Papers.arxiv_2509_16575
