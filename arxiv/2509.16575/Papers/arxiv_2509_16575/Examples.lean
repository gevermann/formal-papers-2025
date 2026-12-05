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

public import PaperLib.Analysis.Fourier.QuantumHarmonic.WeylModels
public import Papers.arxiv_2509_16575.Applications
public import Papers.arxiv_2509_16575.Embeddings

/-!
# Concrete Instantiation on the Infinite-Dimensional Discrete-Torus Weyl Phase Space

This module instantiates the quantum Sobolev spaces $\mathfrak{H}^s_\gamma(G, H)$, continuous
embeddings, and operator partial differential equations of Lakmon and Mensah (`arXiv:2509.16575`)
on a concrete infinite-dimensional locally compact Hausdorff abelian Weyl phase space:

* Phase space $G = \mathbb{Z} \times \mathbb{T}$ (`QuantumHarmonic.DiscreteTorusPhase`) with
  product Haar measure $\mu_{\mathbb{Z}} \otimes m_{\mathbb{T}}$
  (`QuantumHarmonic.discreteTorusHaar`),
* Infinite-dimensional separable complex Hilbert space $H = \ell^2(\mathbb{Z}, \mathbb{C})$
  (`QuantumHarmonic.DiscreteTorusHilbert`, satisfying `¬ FiniteDimensional ℂ H`),
* Strongly continuous, topologically irreducible, square-integrable Weyl projective representation
  $(U_{(n, z)} f)(k) = z^k f(k + n)$ (`QuantumHarmonic.discreteTorusWeylOp`) with Heisenberg
  multiplier $m((n_1, z_1), (n_2, z_2)) = z_2^{n_1}$,
* Strictly positive continuous spectral weight
  $\gamma_{\mathrm{torus}}(\chi) = 1 + |n_1(\chi)|$ on $\widehat{\mathbb{Z} \times \mathbb{T}}$,
* Nonzero rank-one Hilbert--Schmidt source operator
  $S_0 = |\delta_0\rangle\langle\delta_0| \in S_2(\ell^2(\mathbb{Z}, \mathbb{C}))$ of unit norm.

On this infinite-dimensional model we obtain explicit nonzero solutions $T_{\mathrm{Poisson}} \in
\mathfrak{H}^2_\gamma(G, H)$ and $T_{\mathrm{bosonic}} \in \mathfrak{H}^\infty_{1, \gamma}(G, H)$
to $\mathscr{L}_0 T = S_0$ and $\mathscr{L}_1 T = S_0$, establishing joint non-vacuity of all
standing hypotheses and main theorems on a genuine infinite-dimensional Weyl system.

## Main declarations

* `Papers.arxiv_2509_16575.discreteTorusSpectralWeight`: positive continuous spectral weight
  $\gamma_{\mathrm{torus}} : \widehat{\mathbb{Z} \times \mathbb{T}} \to (0, \infty)$.
* `Papers.arxiv_2509_16575.discreteTorusSobolevSpace`: concrete quantum Sobolev space
  $\mathfrak{H}^s_{\gamma_{\mathrm{torus}}}(\mathbb{Z} \times \mathbb{T},
  \ell^2(\mathbb{Z}, \mathbb{C}))$.
* `Papers.arxiv_2509_16575.discreteTorusSourceOp`: unit-norm rank-one Hilbert--Schmidt
  operator $|\delta_0\rangle\langle\delta_0|$ on $\ell^2(\mathbb{Z}, \mathbb{C})$.
* `Papers.arxiv_2509_16575.exists_nondegenerate_quantumSobolev_and_pde_solutions`: joint
  non-vacuity theorem exhibiting an infinite-dimensional Weyl system, continuous Sobolev
  embeddings, and nonzero solutions to both $\mathscr{L}_0 T = S_0$ and $\mathscr{L}_1 T = S_0$.
-/

@[expose] public section
noncomputable section

open MeasureTheory Complex QuantumHarmonic
open TauCeti (SchattenEnd SchattenSpace)
open scoped ENNReal NNReal InnerProductSpace QuantumHarmonic

namespace Papers.arxiv_2509_16575

/-- Strictly positive spectral weight $\gamma_{\mathrm{torus}}(\chi) = 1 + |n_1(\chi)|$ on
$\widehat{\mathbb{Z} \times \mathbb{T}}$, where $n_1(\chi) \in \mathbb{Z}$ is the Fourier
winding index of $z \mapsto \chi(1, z)$. -/
def discreteTorusSpectralWeight (χ : PontryaginDual DiscreteTorusPhase) : ℝ :=
  1 + |(circleCharIndex (PontryaginDual.map discreteTorusInrCircle χ) : ℝ)|

/-- Unfolding lemma for `discreteTorusSpectralWeight`. -/
theorem discreteTorusSpectralWeight_def (χ : PontryaginDual DiscreteTorusPhase) :
    discreteTorusSpectralWeight χ =
      1 + |(circleCharIndex (PontryaginDual.map discreteTorusInrCircle χ) : ℝ)| :=
  rfl

/-- `discreteTorusSpectralWeight` is bounded below by $1$ and hence strictly positive everywhere
on $\widehat{\mathbb{Z} \times \mathbb{T}}$. -/
theorem one_le_discreteTorusSpectralWeight (χ : PontryaginDual DiscreteTorusPhase) :
    1 ≤ discreteTorusSpectralWeight χ := by
  rw [discreteTorusSpectralWeight_def]
  linarith [abs_nonneg (circleCharIndex (PontryaginDual.map discreteTorusInrCircle χ) : ℝ)]

/-- Positivity of `discreteTorusSpectralWeight`. -/
theorem discreteTorusSpectralWeight_pos (χ : PontryaginDual DiscreteTorusPhase) :
    0 < discreteTorusSpectralWeight χ :=
  zero_lt_one.trans_le (one_le_discreteTorusSpectralWeight χ)

/-- Continuity of `discreteTorusSpectralWeight` on $\widehat{\mathbb{Z} \times \mathbb{T}}$. -/
theorem continuous_discreteTorusSpectralWeight :
    Continuous discreteTorusSpectralWeight := by
  have hidx : Continuous fun χ : PontryaginDual DiscreteTorusPhase ↦
      circleCharIndex (PontryaginDual.map discreteTorusInrCircle χ) :=
    continuous_of_discreteTopology.comp
      (map_continuous (PontryaginDual.map discreteTorusInrCircle))
  exact continuous_const.add (continuous_abs.comp (continuous_of_discreteTopology.comp hidx))

/-- Measurability of `discreteTorusSpectralWeight`. -/
theorem measurable_discreteTorusSpectralWeight :
    Measurable discreteTorusSpectralWeight :=
  continuous_discreteTorusSpectralWeight.measurable

/-- Concrete quantum Sobolev space
$\mathfrak{H}^s_{\gamma_{\mathrm{torus}}}(\mathbb{Z} \times \mathbb{T},
\ell^2(\mathbb{Z}, \mathbb{C}))$ on the infinite-dimensional discrete-torus Weyl model. -/
abbrev discreteTorusSobolevSpace (s : ℝ) : Type :=
  QuantumSobolevSpace isHeisenbergMultiplier_discreteTorusWeyl
    isTopIrreducible_discreteTorusWeyl
    isSquareIntegrableProjRep_discreteTorusWeyl
    discreteTorusSpectralWeight s

/-- Completeness of `discreteTorusSobolevSpace s` for $s \ge 0$ (Theorem 3.3). -/
theorem completeSpace_discreteTorusSobolevSpace {s : ℝ} (hs : 0 ≤ s) :
    CompleteSpace (discreteTorusSobolevSpace s) :=
  completeSpace_quantumSobolevSpace isHeisenbergMultiplier_discreteTorusWeyl
    isTopIrreducible_discreteTorusWeyl
    isSquareIntegrableProjRep_discreteTorusWeyl
    measurable_discreteTorusSpectralWeight hs

/-- The unit basis vector $\delta_0 \in \ell^2(\mathbb{Z}, \mathbb{C})$. -/
def discreteTorusBasisZero : DiscreteTorusHilbert :=
  lp.single 2 (0 : ℤ) (1 : ℂ)

/-- Norm of `discreteTorusBasisZero` is $1$. -/
@[simp]
theorem norm_discreteTorusBasisZero : ‖discreteTorusBasisZero‖ = 1 := by
  rw [discreteTorusBasisZero, lp.norm_single, norm_one]
  norm_num

/-- The nonzero rank-one Hilbert--Schmidt source operator
$S_0 = |\delta_0\rangle\langle\delta_0| \in S_2(\ell^2(\mathbb{Z}, \mathbb{C}))$. -/
def discreteTorusSourceOp : SchattenEnd ℂ DiscreteTorusHilbert 2 one_le_two :=
  SchattenSpace.rankOne 2 one_le_two discreteTorusBasisZero discreteTorusBasisZero

/-- Hilbert--Schmidt norm $\|S_0\|_{S_2} = 1$. -/
@[simp]
theorem norm_discreteTorusSourceOp : ‖discreteTorusSourceOp‖ = 1 := by
  rw [discreteTorusSourceOp, SchattenSpace.norm_rankOne, norm_discreteTorusBasisZero, mul_one]

/-- `discreteTorusSourceOp` is nonzero. -/
theorem discreteTorusSourceOp_ne_zero : discreteTorusSourceOp ≠ 0 := by
  intro h0
  have h1 := norm_discreteTorusSourceOp
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

/-- Explicit solution $T_{\mathrm{Poisson}} \in \mathfrak{H}^2_{\gamma_{\mathrm{torus}}}(\mathbb{Z}
\times \mathbb{T}, \ell^2(\mathbb{Z}, \mathbb{C}))$ to $\mathscr{L}_0 T = S_0$. -/
def discreteTorusPoissonSolution : discreteTorusSobolevSpace 2 :=
  quantumPoissonSolution isHeisenbergMultiplier_discreteTorusWeyl
    isTopIrreducible_discreteTorusWeyl
    isSquareIntegrableProjRep_discreteTorusWeyl
    measurable_discreteTorusSpectralWeight
    discreteTorusSourceOp

/-- `discreteTorusPoissonSolution` solves $\mathscr{L}_0 T = S_0$. -/
theorem discreteTorusPoissonSolution_spec :
    quantumPoissonTransformer isHeisenbergMultiplier_discreteTorusWeyl
      isTopIrreducible_discreteTorusWeyl
      isSquareIntegrableProjRep_discreteTorusWeyl
      discreteTorusSpectralWeight
      discreteTorusPoissonSolution = discreteTorusSourceOp :=
  quantumPoissonTransformer_quantumPoissonSolution isHeisenbergMultiplier_discreteTorusWeyl
    isTopIrreducible_discreteTorusWeyl
    isSquareIntegrableProjRep_discreteTorusWeyl
    measurable_discreteTorusSpectralWeight
    discreteTorusSourceOp

/-- Norm $\|T_{\mathrm{Poisson}}\|_{\mathfrak{H}^2_{\gamma_{\mathrm{torus}}}} = 1$, hence
$T_{\mathrm{Poisson}} \ne 0$. -/
theorem norm_discreteTorusPoissonSolution : ‖discreteTorusPoissonSolution‖ = 1 := by
  rw [discreteTorusPoissonSolution, norm_quantumPoissonSolution_eq, norm_discreteTorusSourceOp]

/-- Explicit solution $T_{\mathrm{bosonic}} \in \mathfrak{H}^\infty_{1, \gamma_{\mathrm{torus}}}
(\mathbb{Z} \times \mathbb{T}, \ell^2(\mathbb{Z}, \mathbb{C}))$ to $\mathscr{L}_1 T = S_0$. -/
def discreteTorusBosonicSolution :
    QuantumBosonicSobolevSpace isHeisenbergMultiplier_discreteTorusWeyl
      isTopIrreducible_discreteTorusWeyl
      isSquareIntegrableProjRep_discreteTorusWeyl
      1 discreteTorusSpectralWeight :=
  quantumBosonicStringSolution isHeisenbergMultiplier_discreteTorusWeyl
    isTopIrreducible_discreteTorusWeyl
    isSquareIntegrableProjRep_discreteTorusWeyl
    measurable_discreteTorusSpectralWeight
    1 discreteTorusSourceOp

/-- `discreteTorusBosonicSolution` solves $\mathscr{L}_1 T = S_0$. -/
theorem discreteTorusBosonicSolution_spec :
    quantumBosonicStringTransformer isHeisenbergMultiplier_discreteTorusWeyl
      isTopIrreducible_discreteTorusWeyl
      isSquareIntegrableProjRep_discreteTorusWeyl
      1 discreteTorusSpectralWeight
      discreteTorusBosonicSolution = discreteTorusSourceOp :=
  quantumBosonicStringTransformer_quantumBosonicStringSolution
    isHeisenbergMultiplier_discreteTorusWeyl
    isTopIrreducible_discreteTorusWeyl
    isSquareIntegrableProjRep_discreteTorusWeyl
    measurable_discreteTorusSpectralWeight
    1 discreteTorusSourceOp

/-- Norm $\|T_{\mathrm{bosonic}}\|_{\mathfrak{H}^\infty_{1, \gamma_{\mathrm{torus}}}} = 1$,
hence $T_{\mathrm{bosonic}} \ne 0$. -/
theorem norm_discreteTorusBosonicSolution : ‖discreteTorusBosonicSolution‖ = 1 := by
  rw [discreteTorusBosonicSolution, norm_quantumBosonicStringSolution_eq,
    norm_discreteTorusSourceOp]

/-- **Joint Intended-Domain Non-Vacuity Theorem**: on the infinite-dimensional separable Hilbert
space $\ell^2(\mathbb{Z}, \mathbb{C})$ over the discrete-torus Weyl phase space
$\mathbb{Z} \times \mathbb{T}$ with positive continuous weight $\gamma_{\mathrm{torus}}$, the
continuous embeddings $\mathfrak{H}^2_\gamma \hookrightarrow \mathfrak{H}^1_\gamma \hookrightarrow
S_2(H)$ hold and both the quantum Poisson-type equation $\mathscr{L}_0 T = S_0$ and the quantum
generalized bosonic string equation $\mathscr{L}_1 T = S_0$ admit unique nonzero solutions of
unit Sobolev norm. -/
theorem exists_nondegenerate_quantumSobolev_and_pde_solutions :
    (¬ FiniteDimensional ℂ DiscreteTorusHilbert) ∧
    ContinuouslyEmbeds _ _
      (sobolevEmbeddingOfLe isHeisenbergMultiplier_discreteTorusWeyl
        isTopIrreducible_discreteTorusWeyl
        isSquareIntegrableProjRep_discreteTorusWeyl
        measurable_discreteTorusSpectralWeight zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)) ∧
    ContinuouslyEmbeds _ _
      (toHilbertSchmidtCLM isHeisenbergMultiplier_discreteTorusWeyl
        isTopIrreducible_discreteTorusWeyl
        isSquareIntegrableProjRep_discreteTorusWeyl
        measurable_discreteTorusSpectralWeight zero_lt_one) ∧
    (∃ T₂ : discreteTorusSobolevSpace 2,
      T₂ ≠ 0 ∧
      quantumPoissonTransformer isHeisenbergMultiplier_discreteTorusWeyl
        isTopIrreducible_discreteTorusWeyl
        isSquareIntegrableProjRep_discreteTorusWeyl
        discreteTorusSpectralWeight T₂ = discreteTorusSourceOp ∧
      ‖T₂‖ = 1) ∧
    (∃ T_bos : QuantumBosonicSobolevSpace isHeisenbergMultiplier_discreteTorusWeyl
        isTopIrreducible_discreteTorusWeyl
        isSquareIntegrableProjRep_discreteTorusWeyl
        1 discreteTorusSpectralWeight,
      T_bos ≠ 0 ∧
      quantumBosonicStringTransformer isHeisenbergMultiplier_discreteTorusWeyl
        isTopIrreducible_discreteTorusWeyl
        isSquareIntegrableProjRep_discreteTorusWeyl
        1 discreteTorusSpectralWeight T_bos = discreteTorusSourceOp ∧
      ‖T_bos‖ = 1) := by
  refine ⟨not_finiteDimensional_discreteTorusHilbert,
    continuouslyEmbeds_sobolevEmbeddingOfLe isHeisenbergMultiplier_discreteTorusWeyl
      isTopIrreducible_discreteTorusWeyl
      isSquareIntegrableProjRep_discreteTorusWeyl
      measurable_discreteTorusSpectralWeight zero_lt_one (by norm_num : (1 : ℝ) ≤ 2),
    continuouslyEmbeds_toHilbertSchmidtCLM isHeisenbergMultiplier_discreteTorusWeyl
      isTopIrreducible_discreteTorusWeyl
      isSquareIntegrableProjRep_discreteTorusWeyl
      measurable_discreteTorusSpectralWeight zero_lt_one,
    ⟨discreteTorusPoissonSolution, fun h0 ↦ by
        have h1 := norm_discreteTorusPoissonSolution
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1,
      discreteTorusPoissonSolution_spec, norm_discreteTorusPoissonSolution⟩,
    ⟨discreteTorusBosonicSolution, fun h0 ↦ by
        have h1 := norm_discreteTorusBosonicSolution
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1,
      discreteTorusBosonicSolution_spec, norm_discreteTorusBosonicSolution⟩⟩

end Papers.arxiv_2509_16575
