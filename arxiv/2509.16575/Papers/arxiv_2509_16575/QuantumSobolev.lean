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

public import PaperLib.Analysis.Fourier.QuantumHarmonic.Plancherel

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Quantum Sobolev Spaces of Hilbert--Schmidt Operators

For a locally compact Hausdorff abelian group $G$ equipped with a regular Haar measure $\mu$, a
separable complex Hilbert space $H$, a strongly continuous, topologically irreducible,
square-integrable unitary projective representation $U : G \to \mathcal{U}(H)$ with Heisenberg
multiplier $m$, and a measurable spectral weight $\gamma : \widehat{G} \to \mathbb{R}$, the
quantum Sobolev space $\mathfrak{H}^s_\gamma(G, H)$ ($s > 0$) consists of all Hilbert--Schmidt
operators $T \in S_2(H)$ whose quantum Plancherel transform $\mathcal{F}_U(T)$ satisfies
$$
  \int_{\widehat{G}} (1 + \gamma(\xi)^2)^s |\mathcal{F}_U(T)(\xi)|^2 \, d\nu_U(\xi) < \infty.
$$
We establish its isometric linear isomorphism onto $L^2(\widehat{G}, \nu_U)$ via the weight
$\xi \mapsto (1 + \gamma(\xi)^2)^{s/2}$, its complex Hilbert space structure, the monotone
continuous embeddings $\mathfrak{H}^{s_2}_\gamma(G, H) \hookrightarrow
\mathfrak{H}^{s_1}_\gamma(G, H)$ for $s_2 \ge s_1 > 0$, and the continuous embedding
$\mathfrak{H}^s_\gamma(G, H) \hookrightarrow S_2(H)$.

## Main declarations

* `Papers.arxiv_2509_16575.sobolevWeight`, `Papers.arxiv_2509_16575.sobolevWeightSq`,
  `Papers.arxiv_2509_16575.one_le_one_add_sq`, `Papers.arxiv_2509_16575.one_add_sq_pos`:
  Bessel-type spectral weights $(1 + \gamma(\xi)^2)^{s/2}$ and $(1 + \gamma(\xi)^2)^s$ on
  $\widehat{G}$ and their positivity bounds.
* `Papers.arxiv_2509_16575.IsInQuantumSobolev`,
  `Papers.arxiv_2509_16575.QuantumSobolevSpace`: membership predicate and carrier structure for
  the quantum Sobolev space $\mathfrak{H}^s_\gamma(G, H)$ inside $S_2(H)$.
* `Papers.arxiv_2509_16575.weightedPlancherelIso`,
  `Papers.arxiv_2509_16575.quantumSobolevSpace_norm_eq`,
  `Papers.arxiv_2509_16575.quantumSobolevSpace_inner_eq`: isometric linear equivalence
  $\mathfrak{H}^s_\gamma(G, H) \simeqₗᵢ[\mathbb{C}] L^2(\widehat{G}, \nu_U)$, Hilbert space
  instances, and explicit norm and inner product formulas.
* `Papers.arxiv_2509_16575.ContinuouslyEmbeds`,
  `Papers.arxiv_2509_16575.sobolevEmbeddingOfLe`,
  `Papers.arxiv_2509_16575.toHilbertSchmidtCLM`: continuous linear embeddings
  $\mathfrak{H}^{s_2}_\gamma(G, H) \hookrightarrow \mathfrak{H}^{s_1}_\gamma(G, H)$
  ($s_2 \ge s_1 > 0$) and $\mathfrak{H}^s_\gamma(G, H) \hookrightarrow S_2(H)$ ($s > 0$).

## Source correspondence

* `LM_qSobolev.tex` (`arXiv:2509.16575`):
  * Section 3, Definition 3.1 (lines 136--146): `IsInQuantumSobolev`, `QuantumSobolevSpace`.
  * Section 3, Remark 3.2 (lines 149--151): `ContinuouslyEmbeds`.
  * Section 3, Theorem 3.3 (lines 152--158): `weightedPlancherelIso`,
    `instNormedAddCommGroupQuantumSobolevSpace`, `instInnerProductSpaceQuantumSobolevSpace`,
    `instCompleteSpaceQuantumSobolevSpace`, `quantumSobolevSpace_inner_eq`.
  * Section 3, Theorem 3.4 (lines 161--167): `sobolevEmbeddingOfLe`,
    `continuouslyEmbeds_sobolevEmbeddingOfLe`, `norm_sobolevEmbeddingOfLe_apply_le`.
  * Section 3, Theorem 3.5 (lines 169--179): `toHilbertSchmidtCLM`,
    `continuouslyEmbeds_toHilbertSchmidtCLM`, `norm_toHilbertSchmidt_le`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory Complex QuantumHarmonic
open TauCeti (IsSchatten SchattenEnd SchattenSpace)
open scoped ENNReal NNReal InnerProductSpace QuantumHarmonic

namespace Papers.arxiv_2509_16575

/-! ### Bessel-Type Spectral Weights on $\widehat{G}$ -/

section Weights

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The spectral Sobolev weight $\xi \mapsto (1 + \gamma(\xi)^2)^{s/2}$ on $\widehat{G}$. -/
def sobolevWeight (γ : PontryaginDual G → ℝ) (s : ℝ) (ξ : PontryaginDual G) : ℝ :=
  (1 + γ ξ ^ 2) ^ (s / 2)

/-- The squared spectral Sobolev weight $\xi \mapsto (1 + \gamma(\xi)^2)^s$ on $\widehat{G}$. -/
def sobolevWeightSq (γ : PontryaginDual G → ℝ) (s : ℝ) (ξ : PontryaginDual G) : ℝ :=
  (1 + γ ξ ^ 2) ^ s

/-- Unfolding lemma for `sobolevWeight`. -/
theorem sobolevWeight_def (γ : PontryaginDual G → ℝ) (s : ℝ) (ξ : PontryaginDual G) :
    sobolevWeight γ s ξ = (1 + γ ξ ^ 2) ^ (s / 2) :=
  rfl

/-- Unfolding lemma for `sobolevWeightSq`. -/
theorem sobolevWeightSq_def (γ : PontryaginDual G → ℝ) (s : ℝ) (ξ : PontryaginDual G) :
    sobolevWeightSq γ s ξ = (1 + γ ξ ^ 2) ^ s :=
  rfl

/-- For every $\xi \in \widehat{G}$, $1 \le 1 + \gamma(\xi)^2$. -/
theorem one_le_one_add_sq (γ : PontryaginDual G → ℝ) (ξ : PontryaginDual G) :
    1 ≤ 1 + γ ξ ^ 2 := by
  linarith [sq_nonneg (γ ξ)]

/-- For every $\xi \in \widehat{G}$, $0 < 1 + \gamma(\xi)^2$. -/
theorem one_add_sq_pos (γ : PontryaginDual G → ℝ) (ξ : PontryaginDual G) :
    0 < 1 + γ ξ ^ 2 := by
  positivity

/-- Positivity of `sobolevWeight`. -/
theorem sobolevWeight_pos (γ : PontryaginDual G → ℝ) (s : ℝ) (ξ : PontryaginDual G) :
    0 < sobolevWeight γ s ξ :=
  Real.rpow_pos_of_pos (one_add_sq_pos γ ξ) _

/-- Positivity of `sobolevWeightSq`. -/
theorem sobolevWeightSq_pos (γ : PontryaginDual G → ℝ) (s : ℝ) (ξ : PontryaginDual G) :
    0 < sobolevWeightSq γ s ξ :=
  Real.rpow_pos_of_pos (one_add_sq_pos γ ξ) _

/-- Squaring `sobolevWeight γ s ξ` recovers `sobolevWeightSq γ s ξ`. -/
@[simp]
theorem sobolevWeight_sq (γ : PontryaginDual G → ℝ) (s : ℝ) (ξ : PontryaginDual G) :
    sobolevWeight γ s ξ ^ 2 = sobolevWeightSq γ s ξ := by
  rw [sobolevWeight_def, sobolevWeightSq_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (one_add_sq_pos γ ξ).le]
  norm_num

/-- Multiplying `sobolevWeight γ s ξ` by `sobolevWeight γ (-s) ξ` gives `1`. -/
@[simp]
theorem sobolevWeight_mul_neg (γ : PontryaginDual G → ℝ) (s : ℝ) (ξ : PontryaginDual G) :
    sobolevWeight γ s ξ * sobolevWeight γ (-s) ξ = 1 := by
  rw [sobolevWeight_def, sobolevWeight_def, ← Real.rpow_add (one_add_sq_pos γ ξ)]
  have hexp : s / 2 + -s / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero]

/-- Multiplying `sobolevWeight γ (-s) ξ` by `sobolevWeight γ s ξ` gives `1`. -/
@[simp]
theorem sobolevWeight_neg_mul (γ : PontryaginDual G → ℝ) (s : ℝ) (ξ : PontryaginDual G) :
    sobolevWeight γ (-s) ξ * sobolevWeight γ s ξ = 1 := by
  rw [mul_comm, sobolevWeight_mul_neg]

/-- For $s \ge 0$, `1 ≤ sobolevWeight γ s ξ`. -/
theorem one_le_sobolevWeight {γ : PontryaginDual G → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (ξ : PontryaginDual G) : 1 ≤ sobolevWeight γ s ξ :=
  Real.one_le_rpow (one_le_one_add_sq γ ξ) (by positivity)

/-- For $s \le 0$, `sobolevWeight γ s ξ ≤ 1`. -/
theorem sobolevWeight_le_one_of_nonpos {γ : PontryaginDual G → ℝ} {s : ℝ} (hs : s ≤ 0)
    (ξ : PontryaginDual G) : sobolevWeight γ s ξ ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_one_add_sq γ ξ) (by linarith)

/-- Monotonicity of `sobolevWeight` in the smoothness parameter $s$. -/
theorem sobolevWeight_le_sobolevWeight {γ : PontryaginDual G → ℝ} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (ξ : PontryaginDual G) : sobolevWeight γ s₁ ξ ≤ sobolevWeight γ s₂ ξ :=
  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_sq γ ξ) (by linarith)

/-- Monotonicity of `sobolevWeightSq` in the smoothness parameter $s$. -/
theorem sobolevWeightSq_le_sobolevWeightSq {γ : PontryaginDual G → ℝ} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (ξ : PontryaginDual G) : sobolevWeightSq γ s₁ ξ ≤ sobolevWeightSq γ s₂ ξ :=
  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_sq γ ξ) hs

/-- Measurability of `sobolevWeight γ s` when $\gamma$ is measurable. -/
theorem measurable_sobolevWeight
    {γ : PontryaginDual G → ℝ} (hγ : Measurable γ) (s : ℝ) :
    Measurable (sobolevWeight γ s) :=
  ((measurable_const.add (hγ.pow_const 2)).pow_const (s / 2))

/-- Measurability of `sobolevWeightSq γ s` when $\gamma$ is measurable. -/
theorem measurable_sobolevWeightSq
    {γ : PontryaginDual G → ℝ} (hγ : Measurable γ) (s : ℝ) :
    Measurable (sobolevWeightSq γ s) :=
  ((measurable_const.add (hγ.pow_const 2)).pow_const s)

end Weights

/-! ### Definition of Quantum Sobolev Spaces $\mathfrak{H}^s_\gamma(G, H)$ -/

section Definition

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

/-- Membership predicate for the quantum Sobolev space $\mathfrak{H}^s_\gamma(G, H)$: a
Hilbert--Schmidt operator $T \in S_2(H)$ belongs to $\mathfrak{H}^s_\gamma(G, H)$ when
$\xi \mapsto (1 + \gamma(\xi)^2)^{s/2} \mathcal{F}_U(T)(\xi)$ lies in
$L^2(\widehat{G}, \nu_U)$. -/
def IsInQuantumSobolev {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (γ : PontryaginDual G → ℝ) (s : ℝ)
    (T : SchattenEnd ℂ H 2 one_le_two) : Prop :=
  MemLp (fun ξ ↦ (sobolevWeight γ s ξ : ℂ) *
    (quantumFourierPlancherel hm hirr hsq T : PontryaginDual G → ℂ) ξ)
    2 (hm.plancherelMeasure hirr hsq)

/-- Characterization of `IsInQuantumSobolev` by integrability of
$(1 + \gamma(\xi)^2)^s \|\mathcal{F}_U(T)(\xi)\|^2$ against $\nu_U$. -/
theorem isInQuantumSobolev_iff_integrable {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    (s : ℝ) (T : SchattenEnd ℂ H 2 one_le_two) :
    IsInQuantumSobolev hm hirr hsq γ s T ↔
      Integrable (fun ξ ↦ (1 + γ ξ ^ 2) ^ s *
        ‖(quantumFourierPlancherel hm hirr hsq T : PontryaginDual G → ℂ) ξ‖ ^ 2)
        (hm.plancherelMeasure hirr hsq) := by
  let ν := hm.plancherelMeasure hirr hsq
  let F := (quantumFourierPlancherel hm hirr hsq T : PontryaginDual G → ℂ)
  have hmeas : AEStronglyMeasurable
      (fun ξ ↦ (sobolevWeight γ s ξ : ℂ) * F ξ) ν :=
    ((Complex.continuous_ofReal.measurable.comp
      (measurable_sobolevWeight hγ s)).aestronglyMeasurable).mul
      (Lp.stronglyMeasurable _).aestronglyMeasurable
  have hnorm_sq : ∀ ξ, ‖(sobolevWeight γ s ξ : ℂ) * F ξ‖ ^ (2 : ℝ) =
      (1 + γ ξ ^ 2) ^ s * ‖F ξ‖ ^ 2 := by
    intro ξ
    rw [Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sobolevWeight_pos γ s ξ).le, mul_pow, sobolevWeight_sq,
      sobolevWeightSq_def]
  rw [IsInQuantumSobolev]
  constructor
  · intro hmem
    have hint := hmem.integrable_norm_rpow (by norm_num) (by norm_num)
    exact hint.congr (Filter.Eventually.of_forall fun ξ ↦ hnorm_sq ξ)
  · intro hint
    dsimp only [F] at hmeas
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    refine hint.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simpa only [F, Real.rpow_two] using (hnorm_sq ξ).symm

/-- The **Quantum Sobolev Space** $\mathfrak{H}^s_\gamma(G, H)$ consisting of Hilbert--Schmidt
operators $T \in S_2(H)$ satisfying
$\int_{\widehat{G}} (1 + \gamma(\xi)^2)^s |\mathcal{F}_U(T)(\xi)|^2 \, d\nu_U(\xi) < \infty$. -/
@[ext]
structure QuantumSobolevSpace {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (γ : PontryaginDual G → ℝ) (s : ℝ) where
  /-- The underlying Hilbert--Schmidt operator in $S_2(H)$. -/
  toHilbertSchmidt : SchattenEnd ℂ H 2 one_le_two
  /-- Square-integrability of the spectrally weighted quantum Fourier transform. -/
  mem_sobolev : IsInQuantumSobolev hm hirr hsq γ s toHilbertSchmidt

/-- Injectivity of the forgetful coercion from $\mathfrak{H}^s_\gamma(G, H)$ to $S_2(H)$. -/
theorem toHilbertSchmidt_injective {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (γ : PontryaginDual G → ℝ) (s : ℝ) :
    Function.Injective (QuantumSobolevSpace.toHilbertSchmidt (hm := hm) (hirr := hirr)
      (hsq := hsq) (γ := γ) (s := s)) := by
  intro S T hST
  cases S
  cases T
  cases hST
  rfl

section VectorSpace

variable {hU : IsContUnitaryProjectiveRep U m}
  {hm : hU.IsHeisenbergMultiplier} {hirr : IsTopIrreducible U}
  {hsq : IsSquareIntegrableProjRep U μ} {γ : PontryaginDual G → ℝ} {s : ℝ}

instance instZeroQuantumSobolevSpace :
    Zero (QuantumSobolevSpace hm hirr hsq γ s) where
  zero := ⟨0, by
    rw [IsInQuantumSobolev, map_zero]
    refine (MemLp.zero (p := 2) (μ := hm.plancherelMeasure hirr hsq)).ae_eq ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (hm.plancherelMeasure hirr hsq)] with ξ hξ
    rw [Pi.zero_apply, hξ, Pi.zero_apply, mul_zero]⟩

theorem toHilbertSchmidt_zero :
    (0 : QuantumSobolevSpace hm hirr hsq γ s).toHilbertSchmidt = 0 :=
  rfl

instance instAddQuantumSobolevSpace :
    Add (QuantumSobolevSpace hm hirr hsq γ s) where
  add S T := ⟨S.toHilbertSchmidt + T.toHilbertSchmidt, by
    rw [IsInQuantumSobolev, map_add]
    refine (MemLp.add S.mem_sobolev T.mem_sobolev).ae_eq ?_
    filter_upwards [Lp.coeFn_add (quantumFourierPlancherel hm hirr hsq S.toHilbertSchmidt)
      (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt)] with ξ hξ
    rw [Pi.add_apply, hξ, Pi.add_apply, mul_add]⟩

theorem toHilbertSchmidt_add (S T : QuantumSobolevSpace hm hirr hsq γ s) :
    (S + T).toHilbertSchmidt = S.toHilbertSchmidt + T.toHilbertSchmidt :=
  rfl

instance instNegQuantumSobolevSpace :
    Neg (QuantumSobolevSpace hm hirr hsq γ s) where
  neg T := ⟨-T.toHilbertSchmidt, by
    rw [IsInQuantumSobolev, map_neg]
    refine (MemLp.neg T.mem_sobolev).ae_eq ?_
    filter_upwards [Lp.coeFn_neg (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt)]
      with ξ hξ
    rw [Pi.neg_apply, hξ, Pi.neg_apply, mul_neg]⟩

theorem toHilbertSchmidt_neg (T : QuantumSobolevSpace hm hirr hsq γ s) :
    (-T).toHilbertSchmidt = -T.toHilbertSchmidt :=
  rfl

instance instSubQuantumSobolevSpace :
    Sub (QuantumSobolevSpace hm hirr hsq γ s) where
  sub S T := ⟨S.toHilbertSchmidt - T.toHilbertSchmidt, by
    rw [IsInQuantumSobolev, map_sub]
    refine (MemLp.sub S.mem_sobolev T.mem_sobolev).ae_eq ?_
    filter_upwards [Lp.coeFn_sub (quantumFourierPlancherel hm hirr hsq S.toHilbertSchmidt)
      (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt)] with ξ hξ
    rw [Pi.sub_apply, hξ, Pi.sub_apply, mul_sub]⟩

theorem toHilbertSchmidt_sub (S T : QuantumSobolevSpace hm hirr hsq γ s) :
    (S - T).toHilbertSchmidt = S.toHilbertSchmidt - T.toHilbertSchmidt :=
  rfl

instance instSMulComplexQuantumSobolevSpace :
    SMul ℂ (QuantumSobolevSpace hm hirr hsq γ s) where
  smul c T := ⟨c • T.toHilbertSchmidt, by
    rw [IsInQuantumSobolev, map_smul]
    refine (MemLp.const_smul T.mem_sobolev c).ae_eq ?_
    filter_upwards [Lp.coeFn_smul c (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt)]
      with ξ hξ
    simp only [Pi.smul_apply, smul_eq_mul, hξ]
    ring⟩

theorem toHilbertSchmidt_smul (c : ℂ) (T : QuantumSobolevSpace hm hirr hsq γ s) :
    (c • T).toHilbertSchmidt = c • T.toHilbertSchmidt :=
  rfl

instance instAddCommGroupQuantumSobolevSpace :
    AddCommGroup (QuantumSobolevSpace hm hirr hsq γ s) where
  add_assoc A B C := by ext v; exact add_assoc _ _ _
  zero_add A := by ext v; exact zero_add _
  add_zero A := by ext v; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel A := by ext v; exact neg_add_cancel _
  add_comm A B := by ext v; exact add_comm _ _
  sub_eq_add_neg A B := by ext v; exact sub_eq_add_neg _ _

instance instModuleComplexQuantumSobolevSpace :
    Module ℂ (QuantumSobolevSpace hm hirr hsq γ s) where
  one_smul A := by ext v; exact one_smul _ _
  mul_smul c d A := by ext v; exact mul_smul _ _ _
  smul_zero c := by ext v; exact smul_zero _
  smul_add c A B := by ext v; exact smul_add _ _ _
  add_smul c d A := by ext v; exact add_smul _ _ _
  zero_smul A := by ext v; exact zero_smul _ _

/-- The canonical $\mathbb{C}$-linear inclusion
$\mathfrak{H}^s_\gamma(G, H) \toₗ[\mathbb{C}] S_2(H)$. -/
def toHilbertSchmidtLinear :
    QuantumSobolevSpace hm hirr hsq γ s →ₗ[ℂ] SchattenEnd ℂ H 2 one_le_two where
  toFun := QuantumSobolevSpace.toHilbertSchmidt
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end VectorSpace

end Definition

/-! ### Hilbert Space Structure and Isometric Equivalence with $L^2(\widehat{G}, \nu_U)$ -/

section HilbertSpace

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

/-- The $\mathbb{C}$-linear weighted Plancherel map
$T \mapsto (1 + \gamma(\cdot)^2)^{s/2} \mathcal{F}_U(T)$ from $\mathfrak{H}^s_\gamma(G, H)$
into $L^2(\widehat{G}, \nu_U)$. -/
def toWeightedL2Linear {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (γ : PontryaginDual G → ℝ) (s : ℝ) :
    QuantumSobolevSpace hm hirr hsq γ s →ₗ[ℂ] Lp ℂ 2 (hm.plancherelMeasure hirr hsq) where
  toFun T := T.mem_sobolev.toLp _
  map_add' S T := by
    apply Lp.ext
    filter_upwards [(S + T).mem_sobolev.coeFn_toLp,
      Lp.coeFn_add (S.mem_sobolev.toLp _) (T.mem_sobolev.toLp _),
      S.mem_sobolev.coeFn_toLp, T.mem_sobolev.coeFn_toLp,
      Lp.coeFn_add (quantumFourierPlancherel hm hirr hsq S.toHilbertSchmidt)
        (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt)] with ξ h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, toHilbertSchmidt_add, map_add, h5, Pi.add_apply, mul_add]
  map_smul' c T := by
    apply Lp.ext
    filter_upwards [(c • T).mem_sobolev.coeFn_toLp,
      Lp.coeFn_smul c (T.mem_sobolev.toLp _), T.mem_sobolev.coeFn_toLp,
      Lp.coeFn_smul c (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt)] with ξ h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, smul_eq_mul, h3, toHilbertSchmidt_smul,
      map_smul, h4, Pi.smul_apply, smul_eq_mul]
    ring

omit [μ.Regular] [TopologicalSpace.SeparableSpace H] in
/-- Multiplication by $(1 + \gamma(\cdot)^2)^{-s/2}$ preserves $L^2(\widehat{G}, \nu_U)$ for
$s \ge 0$ and measurable $\gamma$. -/
theorem memLp_invWeight_mul {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    {s : ℝ} (hs : 0 ≤ s) (g : Lp ℂ 2 (hm.plancherelMeasure hirr hsq)) :
    MemLp (fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ) * (g : PontryaginDual G → ℂ) ξ)
      2 (hm.plancherelMeasure hirr hsq) := by
  refine (Lp.memLp g).of_le
    (((Complex.continuous_ofReal.measurable.comp
      (measurable_sobolevWeight hγ (-s))).aestronglyMeasurable).mul
      (Lp.stronglyMeasurable g).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_pos γ (-s) ξ).le]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (sobolevWeight_le_one_of_nonpos (neg_nonpos.mpr hs) ξ)

/-- For $s \ge 0$ and measurable $\gamma$, the inverse weighted Plancherel map
$g \mapsto \mathcal{F}_U^{-1}((1 + \gamma(\cdot)^2)^{-s/2} g)$ mapping $L^2(\widehat{G}, \nu_U)$
into $\mathfrak{H}^s_\gamma(G, H)$. -/
def ofWeightedL2Linear {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    {s : ℝ} (hs : 0 ≤ s) :
    Lp ℂ 2 (hm.plancherelMeasure hirr hsq) →ₗ[ℂ] QuantumSobolevSpace hm hirr hsq γ s where
  toFun g :=
    ⟨(quantumFourierPlancherel hm hirr hsq).symm
        (MemLp.toLp (fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ) * (g : PontryaginDual G → ℂ) ξ)
          (memLp_invWeight_mul hm hirr hsq hγ hs g)),
      by
        rw [IsInQuantumSobolev, (quantumFourierPlancherel hm hirr hsq).apply_symm_apply]
        refine (Lp.memLp g).ae_eq ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_invWeight_mul hm hirr hsq hγ hs g)] with ξ hξ
        rw [hξ, ← mul_assoc, ← Complex.ofReal_mul, sobolevWeight_mul_neg, Complex.ofReal_one,
          one_mul]⟩
  map_add' g₁ g₂ := by
    ext v
    have heq :
        (MemLp.toLp (fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ) *
          ((g₁ + g₂ : Lp ℂ 2 (hm.plancherelMeasure hirr hsq)) :
          PontryaginDual G → ℂ) ξ) (memLp_invWeight_mul hm hirr hsq hγ hs (g₁ + g₂))) =
        MemLp.toLp (fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ) * (g₁ : PontryaginDual G → ℂ) ξ)
          (memLp_invWeight_mul hm hirr hsq hγ hs g₁) +
        MemLp.toLp (fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ) * (g₂ : PontryaginDual G → ℂ) ξ)
          (memLp_invWeight_mul hm hirr hsq hγ hs g₂) := by
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (memLp_invWeight_mul hm hirr hsq hγ hs (g₁ + g₂)),
        Lp.coeFn_add
          (MemLp.toLp (fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ) * (g₁ : PontryaginDual G → ℂ) ξ)
            (memLp_invWeight_mul hm hirr hsq hγ hs g₁))
          (MemLp.toLp (fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ) * (g₂ : PontryaginDual G → ℂ) ξ)
            (memLp_invWeight_mul hm hirr hsq hγ hs g₂)),
        MemLp.coeFn_toLp (memLp_invWeight_mul hm hirr hsq hγ hs g₁),
        MemLp.coeFn_toLp (memLp_invWeight_mul hm hirr hsq hγ hs g₂),
        Lp.coeFn_add g₁ g₂] with ξ h1 h2 h3 h4 h5
      rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
    change ((quantumFourierPlancherel hm hirr hsq).symm
      (MemLp.toLp _ (memLp_invWeight_mul hm hirr hsq hγ hs (g₁ + g₂)))).toContinuousLinearMap v =
      ((quantumFourierPlancherel hm hirr hsq).symm
        (MemLp.toLp _ (memLp_invWeight_mul hm hirr hsq hγ hs g₁)) +
       (quantumFourierPlancherel hm hirr hsq).symm
        (MemLp.toLp _ (memLp_invWeight_mul hm hirr hsq hγ hs g₂))).toContinuousLinearMap v
    rw [heq, map_add]
  map_smul' c g := by
    ext v
    have heq :
        (MemLp.toLp (fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ) *
          ((c • g : Lp ℂ 2 (hm.plancherelMeasure hirr hsq)) :
          PontryaginDual G → ℂ) ξ) (memLp_invWeight_mul hm hirr hsq hγ hs (c • g))) =
        c • MemLp.toLp (fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ) * (g : PontryaginDual G → ℂ) ξ)
          (memLp_invWeight_mul hm hirr hsq hγ hs g) := by
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (memLp_invWeight_mul hm hirr hsq hγ hs (c • g)),
        Lp.coeFn_smul c
          (MemLp.toLp (fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ) * (g : PontryaginDual G → ℂ) ξ)
            (memLp_invWeight_mul hm hirr hsq hγ hs g)),
        MemLp.coeFn_toLp (memLp_invWeight_mul hm hirr hsq hγ hs g),
        Lp.coeFn_smul c g] with ξ h1 h2 h3 h4
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply, smul_eq_mul]
      ring
    change ((quantumFourierPlancherel hm hirr hsq).symm
      (MemLp.toLp _ (memLp_invWeight_mul hm hirr hsq hγ hs (c • g)))).toContinuousLinearMap v =
      (c • (quantumFourierPlancherel hm hirr hsq).symm
        (MemLp.toLp _ (memLp_invWeight_mul hm hirr hsq hγ hs g))).toContinuousLinearMap v
    rw [heq, map_smul]

/-- The canonical $\mathbb{C}$-linear isomorphism
$\mathfrak{H}^s_\gamma(G, H) \simeqₗ[\mathbb{C}] L^2(\widehat{G}, \nu_U)$ for $s \ge 0$ and
measurable $\gamma$. -/
def weightedPlancherelLinearEquiv {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    {s : ℝ} (hs : 0 ≤ s) :
    QuantumSobolevSpace hm hirr hsq γ s ≃ₗ[ℂ] Lp ℂ 2 (hm.plancherelMeasure hirr hsq) where
  toLinearMap := toWeightedL2Linear hm hirr hsq γ s
  invFun := ofWeightedL2Linear hm hirr hsq hγ hs
  left_inv T := by
    apply toHilbertSchmidt_injective hm hirr hsq γ s
    apply (quantumFourierPlancherel hm hirr hsq).injective
    change (quantumFourierPlancherel hm hirr hsq)
      ((quantumFourierPlancherel hm hirr hsq).symm
        (MemLp.toLp _ (memLp_invWeight_mul hm hirr hsq hγ hs (T.mem_sobolev.toLp _)))) =
      quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt
    rw [(quantumFourierPlancherel hm hirr hsq).apply_symm_apply]
    apply Lp.ext
    filter_upwards [(memLp_invWeight_mul hm hirr hsq hγ hs (T.mem_sobolev.toLp _)).coeFn_toLp,
      T.mem_sobolev.coeFn_toLp] with ξ h1 h2
    rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, sobolevWeight_neg_mul, Complex.ofReal_one,
      one_mul]
  right_inv g := by
    apply Lp.ext
    have hmem : MemLp (fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ) * (g : PontryaginDual G → ℂ) ξ)
        2 (hm.plancherelMeasure hirr hsq) := memLp_invWeight_mul hm hirr hsq hγ hs g
    have hsymm : (quantumFourierPlancherel hm hirr hsq
        ((quantumFourierPlancherel hm hirr hsq).symm (MemLp.toLp _ hmem)) :
        PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq]
        fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ) * (g : PontryaginDual G → ℂ) ξ := by
      rw [(quantumFourierPlancherel hm hirr hsq).apply_symm_apply]
      exact MemLp.coeFn_toLp hmem
    have hmem2 : MemLp (fun ξ ↦ (sobolevWeight γ s ξ : ℂ) *
        (quantumFourierPlancherel hm hirr hsq
          ((quantumFourierPlancherel hm hirr hsq).symm (MemLp.toLp _ hmem)) :
          PontryaginDual G → ℂ) ξ) 2 (hm.plancherelMeasure hirr hsq) :=
      (ofWeightedL2Linear hm hirr hsq hγ hs g).mem_sobolev
    filter_upwards [MemLp.coeFn_toLp hmem2, hsymm] with ξ h1 h2
    change (MemLp.toLp (fun ξ ↦ (sobolevWeight γ s ξ : ℂ) *
      (quantumFourierPlancherel hm hirr hsq
        ((quantumFourierPlancherel hm hirr hsq).symm (MemLp.toLp _ hmem)) :
        PontryaginDual G → ℂ) ξ) hmem2) ξ = (g : PontryaginDual G → ℂ) ξ
    rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, sobolevWeight_mul_neg, Complex.ofReal_one,
      one_mul]

/-- The Hilbert-space inner product on $\mathfrak{H}^s_\gamma(G, H)$, pulled back from
$L^2(\widehat{G}, \nu_U)$ along `toWeightedL2Linear`. -/
instance instInnerQuantumSobolevSpace {hU : IsContUnitaryProjectiveRep U m}
    {hm : hU.IsHeisenbergMultiplier} {hirr : IsTopIrreducible U}
    {hsq : IsSquareIntegrableProjRep U μ} {γ : PontryaginDual G → ℝ} {s : ℝ} :
    Inner ℂ (QuantumSobolevSpace hm hirr hsq γ s) where
  inner S T := ⟪toWeightedL2Linear hm hirr hsq γ s S, toWeightedL2Linear hm hirr hsq γ s T⟫_ℂ

/-- The norm on $\mathfrak{H}^s_\gamma(G, H)$, pulled back from $L^2(\widehat{G}, \nu_U)$ along
`toWeightedL2Linear`. -/
instance instNormQuantumSobolevSpace {hU : IsContUnitaryProjectiveRep U m}
    {hm : hU.IsHeisenbergMultiplier} {hirr : IsTopIrreducible U}
    {hsq : IsSquareIntegrableProjRep U μ} {γ : PontryaginDual G → ℝ} {s : ℝ} :
    Norm (QuantumSobolevSpace hm hirr hsq γ s) where
  norm T := ‖toWeightedL2Linear hm hirr hsq γ s T‖

/-- The normed additive commutative group structure on $\mathfrak{H}^s_\gamma(G, H)$ induced by
the injective linear map `toWeightedL2Linear` into $L^2(\widehat{G}, \nu_U)$. -/
instance instNormedAddCommGroupQuantumSobolevSpace {hU : IsContUnitaryProjectiveRep U m}
    {hm : hU.IsHeisenbergMultiplier} {hirr : IsTopIrreducible U}
    {hsq : IsSquareIntegrableProjRep U μ} {γ : PontryaginDual G → ℝ} {s : ℝ} :
    NormedAddCommGroup (QuantumSobolevSpace hm hirr hsq γ s) :=
  NormedAddCommGroup.induced (QuantumSobolevSpace hm hirr hsq γ s)
    (Lp ℂ 2 (hm.plancherelMeasure hirr hsq))
    (toWeightedL2Linear hm hirr hsq γ s)
    (fun S T hST ↦ by
      apply toHilbertSchmidt_injective hm hirr hsq γ s
      apply (quantumFourierPlancherel hm hirr hsq).injective
      apply Lp.ext
      have hae : (fun ξ ↦ (sobolevWeight γ s ξ : ℂ) *
          (quantumFourierPlancherel hm hirr hsq S.toHilbertSchmidt : PontryaginDual G → ℂ) ξ)
          =ᵐ[hm.plancherelMeasure hirr hsq]
          fun ξ ↦ (sobolevWeight γ s ξ : ℂ) *
            (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt : PontryaginDual G → ℂ) ξ := by
        filter_upwards [S.mem_sobolev.coeFn_toLp, T.mem_sobolev.coeFn_toLp] with ξ h1 h2
        rw [← h1, ← h2]
        change (toWeightedL2Linear hm hirr hsq γ s S : PontryaginDual G → ℂ) ξ =
          (toWeightedL2Linear hm hirr hsq γ s T : PontryaginDual G → ℂ) ξ
        rw [hST]
      filter_upwards [hae] with ξ hξ
      have hw : (sobolevWeight γ s ξ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sobolevWeight_pos γ s ξ).ne'
      exact mul_left_cancel₀ hw hξ)

/-- The complex normed space structure on $\mathfrak{H}^s_\gamma(G, H)$. -/
instance instNormedSpaceQuantumSobolevSpace {hU : IsContUnitaryProjectiveRep U m}
    {hm : hU.IsHeisenbergMultiplier} {hirr : IsTopIrreducible U}
    {hsq : IsSquareIntegrableProjRep U μ} {γ : PontryaginDual G → ℝ} {s : ℝ} :
    NormedSpace ℂ (QuantumSobolevSpace hm hirr hsq γ s) where
  norm_smul_le c T := by
    change ‖toWeightedL2Linear hm hirr hsq γ s (c • T)‖ ≤
      ‖c‖ * ‖toWeightedL2Linear hm hirr hsq γ s T‖
    rw [map_smul]
    exact norm_smul_le c _

/-- The complex inner product space structure on $\mathfrak{H}^s_\gamma(G, H)$. -/
instance instInnerProductSpaceQuantumSobolevSpace {hU : IsContUnitaryProjectiveRep U m}
    {hm : hU.IsHeisenbergMultiplier} {hirr : IsTopIrreducible U}
    {hsq : IsSquareIntegrableProjRep U μ} {γ : PontryaginDual G → ℝ} {s : ℝ} :
    InnerProductSpace ℂ (QuantumSobolevSpace hm hirr hsq γ s) where
  norm_sq_eq_re_inner T :=
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (toWeightedL2Linear hm hirr hsq γ s T)
  conj_inner_symm S T := by
    change (starRingEnd ℂ)
        ⟪toWeightedL2Linear hm hirr hsq γ s T, toWeightedL2Linear hm hirr hsq γ s S⟫_ℂ =
      ⟪toWeightedL2Linear hm hirr hsq γ s S, toWeightedL2Linear hm hirr hsq γ s T⟫_ℂ
    exact inner_conj_symm _ _
  add_left S₁ S₂ T := by
    change ⟪toWeightedL2Linear hm hirr hsq γ s (S₁ + S₂), _⟫_ℂ = _
    rw [map_add, inner_add_left]; rfl
  smul_left S T c := by
    change ⟪toWeightedL2Linear hm hirr hsq γ s (c • S), _⟫_ℂ = _
    rw [map_smul, inner_smul_left]; rfl

/-- **Theorem 3.3 (Isometric Isomorphism onto $L^2(\widehat{G}, \nu_U)$)**: for $s \ge 0$ and
measurable $\gamma$, the map $T \mapsto (1 + \gamma(\cdot)^2)^{s/2} \mathcal{F}_U(T)$ is a
$\mathbb{C}$-linear isometric equivalence
$\mathfrak{H}^s_\gamma(G, H) \simeqₗᵢ[\mathbb{C}] L^2(\widehat{G}, \nu_U)$. -/
def weightedPlancherelIso {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    {s : ℝ} (hs : 0 ≤ s) :
    QuantumSobolevSpace hm hirr hsq γ s ≃ₗᵢ[ℂ] Lp ℂ 2 (hm.plancherelMeasure hirr hsq) where
  toLinearEquiv := weightedPlancherelLinearEquiv hm hirr hsq hγ hs
  norm_map' _ := rfl

/-- Almost-everywhere spectral formula for `(weightedPlancherelIso ...).symm g`:
$\mathcal{F}_U(\Phi^{-1}(g))(\xi) = (1 + \gamma(\xi)^2)^{-s/2} g(\xi)$ for $\nu_U$-almost every
$\xi \in \widehat{G}$. -/
theorem weightedPlancherelIso_symm_fourier_ae_eq {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    {s : ℝ} (hs : 0 ≤ s) (g : Lp ℂ 2 (hm.plancherelMeasure hirr hsq)) :
    (quantumFourierPlancherel hm hirr hsq
      ((weightedPlancherelIso hm hirr hsq hγ hs).symm g).toHilbertSchmidt :
      PontryaginDual G → ℂ)
      =ᵐ[hm.plancherelMeasure hirr hsq]
      fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ) * (g : PontryaginDual G → ℂ) ξ := by
  change (quantumFourierPlancherel hm hirr hsq
      ((quantumFourierPlancherel hm hirr hsq).symm
        (MemLp.toLp (fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ) * (g : PontryaginDual G → ℂ) ξ)
          (memLp_invWeight_mul hm hirr hsq hγ hs g))) :
      PontryaginDual G → ℂ)
      =ᵐ[hm.plancherelMeasure hirr hsq]
      fun ξ ↦ (sobolevWeight γ (-s) ξ : ℂ) * (g : PontryaginDual G → ℂ) ξ
  rw [(quantumFourierPlancherel hm hirr hsq).apply_symm_apply]
  exact MemLp.coeFn_toLp (memLp_invWeight_mul hm hirr hsq hγ hs g)

/-- **Theorem 3.3 (Completeness)**: for $s \ge 0$ and measurable $\gamma$, the quantum Sobolev
space $\mathfrak{H}^s_\gamma(G, H)$ is complete and hence a complex Hilbert space. -/
theorem completeSpace_quantumSobolevSpace {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    {s : ℝ} (hs : 0 ≤ s) :
    CompleteSpace (QuantumSobolevSpace hm hirr hsq γ s) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let e := weightedPlancherelIso hm hirr hsq hγ hs
  have hu' : CauchySeq (fun n ↦ e (u n)) :=
    (SemilinearIsometryClass.isometry e).uniformContinuous.comp_cauchySeq hu
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hu'
  refine ⟨e.symm g, ?_⟩
  have hlim := ((SemilinearIsometryClass.isometry e.symm).continuous.tendsto g).comp hg
  have hcomp : (⇑e.symm ∘ fun n ↦ e (u n)) = u := funext fun n ↦ e.symm_apply_apply (u n)
  rwa [hcomp] at hlim

/-- Explicit integral formula for the norm squared on $\mathfrak{H}^s_\gamma(G, H)$:
$$
  \|T\|_{\mathfrak{H}^s_\gamma(G, H)}^2 =
    \int_{\widehat{G}} (1 + \gamma(\xi)^2)^s |\mathcal{F}_U(T)(\xi)|^2 \, d\nu_U(\xi).
$$ -/
theorem quantumSobolevSpace_norm_sq_eq {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (γ : PontryaginDual G → ℝ) (s : ℝ)
    (T : QuantumSobolevSpace hm hirr hsq γ s) :
    ‖T‖ ^ 2 = ∫ ξ, (1 + γ ξ ^ 2) ^ s *
      ‖(quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt : PontryaginDual G → ℂ) ξ‖ ^ 2
      ∂(hm.plancherelMeasure hirr hsq) := by
  change ‖toWeightedL2Linear hm hirr hsq γ s T‖ ^ 2 = _
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),
    L2.inner_def (𝕜 := ℂ) (toWeightedL2Linear hm hirr hsq γ s T)
      (toWeightedL2Linear hm hirr hsq γ s T)]
  have hint_inner : Integrable
      (fun ξ ↦ ⟪(toWeightedL2Linear hm hirr hsq γ s T : PontryaginDual G → ℂ) ξ,
        (toWeightedL2Linear hm hirr hsq γ s T : PontryaginDual G → ℂ) ξ⟫_ℂ)
      (hm.plancherelMeasure hirr hsq) :=
    L2.integrable_inner (𝕜 := ℂ)
      (toWeightedL2Linear hm hirr hsq γ s T) (toWeightedL2Linear hm hirr hsq γ s T)
  rw [RCLike.re_to_complex, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_inner]
  refine integral_congr_ae ?_
  filter_upwards [T.mem_sobolev.coeFn_toLp] with ξ hξ
  change Complex.reCLM ⟪(T.mem_sobolev.toLp _) ξ, (T.mem_sobolev.toLp _) ξ⟫_ℂ = _
  rw [hξ, Complex.reCLM_apply, RCLike.inner_apply (𝕜 := ℂ), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sobolevWeight_pos γ s ξ).le, mul_pow, sobolevWeight_sq,
    sobolevWeightSq_def]

/-- Explicit integral formula for the norm on $\mathfrak{H}^s_\gamma(G, H)$:
$$
  \|T\|_{\mathfrak{H}^s_\gamma(G, H)} =
    \left(\int_{\widehat{G}} (1 + \gamma(\xi)^2)^s
      |\mathcal{F}_U(T)(\xi)|^2 \, d\nu_U(\xi)\right)^{1/2}.
$$ -/
theorem quantumSobolevSpace_norm_eq {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (γ : PontryaginDual G → ℝ) (s : ℝ)
    (T : QuantumSobolevSpace hm hirr hsq γ s) :
    ‖T‖ = (∫ ξ, (1 + γ ξ ^ 2) ^ s *
      ‖(quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt : PontryaginDual G → ℂ) ξ‖ ^ 2
      ∂(hm.plancherelMeasure hirr hsq)) ^ ((1 : ℝ) / 2) := by
  rw [← quantumSobolevSpace_norm_sq_eq hm hirr hsq γ s T, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg T)]
  norm_num

/-- **Theorem 3.3 (Inner Product Formula)**: for $S, T \in \mathfrak{H}^s_\gamma(G, H)$,
$$
  \langle S, T \rangle_{\mathfrak{H}^s_\gamma(G, H)} =
    \int_{\widehat{G}} (1 + \gamma(\xi)^2)^s
      \overline{\mathcal{F}_U(S)(\xi)}\,\mathcal{F}_U(T)(\xi) \, d\nu_U(\xi).
$$ -/
theorem quantumSobolevSpace_inner_eq {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (γ : PontryaginDual G → ℝ) (s : ℝ)
    (S T : QuantumSobolevSpace hm hirr hsq γ s) :
    ⟪S, T⟫_ℂ = ∫ ξ, (((1 + γ ξ ^ 2) ^ s : ℝ) : ℂ) *
      (star ((quantumFourierPlancherel hm hirr hsq S.toHilbertSchmidt : PontryaginDual G → ℂ) ξ) *
        (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt : PontryaginDual G → ℂ) ξ)
      ∂(hm.plancherelMeasure hirr hsq) := by
  change ⟪toWeightedL2Linear hm hirr hsq γ s S, toWeightedL2Linear hm hirr hsq γ s T⟫_ℂ = _
  rw [L2.inner_def (𝕜 := ℂ) (toWeightedL2Linear hm hirr hsq γ s S)
    (toWeightedL2Linear hm hirr hsq γ s T)]
  refine integral_congr_ae ?_
  filter_upwards [S.mem_sobolev.coeFn_toLp, T.mem_sobolev.coeFn_toLp] with ξ hS hT
  change ⟪(S.mem_sobolev.toLp _) ξ, (T.mem_sobolev.toLp _) ξ⟫_ℂ = _
  rw [hS, hT, RCLike.inner_apply (𝕜 := ℂ), mul_comm, map_mul, Complex.conj_ofReal,
    ← RCLike.star_def]
  calc (sobolevWeight γ s ξ : ℂ) *
        star ((quantumFourierPlancherel hm hirr hsq S.toHilbertSchmidt :
          PontryaginDual G → ℂ) ξ) *
        ((sobolevWeight γ s ξ : ℂ) *
          (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt :
            PontryaginDual G → ℂ) ξ)
      = ((sobolevWeight γ s ξ * sobolevWeight γ s ξ : ℝ) : ℂ) *
          (star ((quantumFourierPlancherel hm hirr hsq S.toHilbertSchmidt :
            PontryaginDual G → ℂ) ξ) *
          (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt :
            PontryaginDual G → ℂ) ξ) := by push_cast; ring
    _ = (((1 + γ ξ ^ 2) ^ s : ℝ) : ℂ) *
          (star ((quantumFourierPlancherel hm hirr hsq S.toHilbertSchmidt :
            PontryaginDual G → ℂ) ξ) *
          (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt :
            PontryaginDual G → ℂ) ξ) := by
        rw [← sq, sobolevWeight_sq, sobolevWeightSq_def]

end HilbertSpace

/-! ### Continuous Embeddings Between Quantum Sobolev Spaces and $S_2(H)$ -/

section BasicEmbeddings

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

/-- **Remark 3.2 (Continuous Embedding $X \hookrightarrow Y$)**: a continuous $\mathbb{C}$-linear
map $\iota : X \toL[\mathbb{C}] Y$ between complex normed spaces is a continuous embedding when it
is injective and satisfies $\|\iota(x)\|_Y \le C \|x\|_X$ for some constant $C > 0$. -/
def ContinuouslyEmbeds (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (ι : X →L[ℂ] Y) : Prop :=
  Function.Injective ι ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : X, ‖ι x‖ ≤ C * ‖x‖

/-- **Theorem 3.4 (Monotonicity in the Smoothness Order)**: if $0 < s_1 \le s_2$ (in particular
$s_2 > s_1 > 0$) and $\gamma$ is measurable, then
$\mathfrak{H}^{s_2}_\gamma(G, H) \hookrightarrow \mathfrak{H}^{s_1}_\gamma(G, H)$ with
$\|T\|_{\mathfrak{H}^{s_1}_\gamma(G, H)} \le \|T\|_{\mathfrak{H}^{s_2}_\gamma(G, H)}$. -/
def sobolevEmbeddingOfLe {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    {s₁ s₂ : ℝ} (_hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) :
    QuantumSobolevSpace hm hirr hsq γ s₂ →L[ℂ] QuantumSobolevSpace hm hirr hsq γ s₁ :=
  let emb : QuantumSobolevSpace hm hirr hsq γ s₂ →ₗ[ℂ] QuantumSobolevSpace hm hirr hsq γ s₁ :=
    { toFun := fun T ↦ ⟨T.toHilbertSchmidt, by
        refine (T.mem_sobolev : MemLp _ _ _).of_le
          (((Complex.continuous_ofReal.measurable.comp
            (measurable_sobolevWeight hγ s₁)).aestronglyMeasurable).mul
            (Lp.stronglyMeasurable _).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ξ ↦ ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (sobolevWeight_pos γ s₁ ξ).le,
          Real.norm_of_nonneg (sobolevWeight_pos γ s₂ ξ).le]
        exact mul_le_mul_of_nonneg_right (sobolevWeight_le_sobolevWeight hs₁₂ ξ) (norm_nonneg _)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  emb.mkContinuous 1 fun T ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      quantumSobolevSpace_norm_sq_eq hm hirr hsq γ s₁,
      quantumSobolevSpace_norm_sq_eq hm hirr hsq γ s₂]
    refine integral_mono
      ((isInQuantumSobolev_iff_integrable hm hirr hsq hγ s₁ _).mp (emb T).mem_sobolev)
      ((isInQuantumSobolev_iff_integrable hm hirr hsq hγ s₂ T.toHilbertSchmidt).mp T.mem_sobolev)
      fun ξ ↦ ?_
    exact mul_le_mul_of_nonneg_right (sobolevWeightSq_le_sobolevWeightSq hs₁₂ ξ) (sq_nonneg _)

/-- Norm bound in Theorem 3.4: for $0 < s_1 \le s_2$,
$\|T\|_{\mathfrak{H}^{s_1}_\gamma(G, H)} \le \|T\|_{\mathfrak{H}^{s_2}_\gamma(G, H)}$. -/
theorem norm_sobolevEmbeddingOfLe_apply_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂)
    (T : QuantumSobolevSpace hm hirr hsq γ s₂) :
    ‖sobolevEmbeddingOfLe hm hirr hsq hγ hs₁ hs₁₂ T‖ ≤ ‖T‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    quantumSobolevSpace_norm_sq_eq hm hirr hsq γ s₁,
    quantumSobolevSpace_norm_sq_eq hm hirr hsq γ s₂]
  refine integral_mono
    ((isInQuantumSobolev_iff_integrable hm hirr hsq hγ s₁ _).mp
      (sobolevEmbeddingOfLe hm hirr hsq hγ hs₁ hs₁₂ T).mem_sobolev)
    ((isInQuantumSobolev_iff_integrable hm hirr hsq hγ s₂ T.toHilbertSchmidt).mp T.mem_sobolev)
    fun ξ ↦ ?_
  exact mul_le_mul_of_nonneg_right (sobolevWeightSq_le_sobolevWeightSq hs₁₂ ξ) (sq_nonneg _)

/-- **Theorem 3.4**:
$\mathfrak{H}^{s_2}_\gamma(G, H) \hookrightarrow \mathfrak{H}^{s_1}_\gamma(G, H)$
for $0 < s_1 \le s_2$ (in particular $s_2 > s_1 > 0$). -/
theorem continuouslyEmbeds_sobolevEmbeddingOfLe {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) :
    ContinuouslyEmbeds _ _ (sobolevEmbeddingOfLe hm hirr hsq hγ hs₁ hs₁₂) :=
  ⟨fun S T hST ↦ by
      have h' : (sobolevEmbeddingOfLe hm hirr hsq hγ hs₁ hs₁₂ S).toHilbertSchmidt =
          (sobolevEmbeddingOfLe hm hirr hsq hγ hs₁ hs₁₂ T).toHilbertSchmidt :=
        congrArg QuantumSobolevSpace.toHilbertSchmidt hST
      exact toHilbertSchmidt_injective hm hirr hsq γ s₂ h',
    1, zero_lt_one, fun T ↦ by
      rw [one_mul]; exact norm_sobolevEmbeddingOfLe_apply_le hm hirr hsq hγ hs₁ hs₁₂ T⟩

/-- **Theorem 3.5 (Continuous Embedding into $S_2(H)$)**: for $s > 0$ and measurable $\gamma$,
the canonical inclusion $\mathfrak{H}^s_\gamma(G, H) \hookrightarrow S_2(H)$ is a continuous
linear contraction with $\|T\|_{S_2(H)} \le \|T\|_{\mathfrak{H}^s_\gamma(G, H)}$. -/
def toHilbertSchmidtCLM {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    {s : ℝ} (hs : 0 < s) :
    QuantumSobolevSpace hm hirr hsq γ s →L[ℂ] SchattenEnd ℂ H 2 one_le_two :=
  (toHilbertSchmidtLinear (hm := hm) (hirr := hirr) (hsq := hsq) (γ := γ) (s := s)).mkContinuous 1
    fun T ↦ by
      change ‖T.toHilbertSchmidt‖ ≤ 1 * ‖T‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← (quantumFourierPlancherel hm hirr hsq).norm_map,
        quantumSobolevSpace_norm_sq_eq hm hirr hsq γ s T,
        ← inner_self_eq_norm_sq (𝕜 := ℂ),
        L2.inner_def (𝕜 := ℂ) (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt)
          (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt)]
      have hint_inner : Integrable
          (fun ξ ↦ ⟪(quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt :
            PontryaginDual G → ℂ) ξ,
            (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt :
            PontryaginDual G → ℂ) ξ⟫_ℂ)
          (hm.plancherelMeasure hirr hsq) :=
        L2.integrable_inner (𝕜 := ℂ)
          (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt)
          (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt)
      rw [RCLike.re_to_complex, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm hint_inner]
      have hint_2 : Integrable
          (fun ξ ↦ ‖(quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt :
            PontryaginDual G → ℂ) ξ‖ ^ 2)
          (hm.plancherelMeasure hirr hsq) := by
        simpa [Real.rpow_two] using
          (Lp.memLp (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt)).integrable_norm_rpow
            (by norm_num) (by norm_num)
      have hint_s : Integrable
          (fun ξ ↦ (1 + γ ξ ^ 2) ^ s * ‖(quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt :
            PontryaginDual G → ℂ) ξ‖ ^ 2)
          (hm.plancherelMeasure hirr hsq) :=
        (isInQuantumSobolev_iff_integrable hm hirr hsq hγ s T.toHilbertSchmidt).mp T.mem_sobolev
      have hlhs : ∫ ξ, Complex.reCLM
          ⟪(quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt :
            PontryaginDual G → ℂ) ξ,
            (quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt :
            PontryaginDual G → ℂ) ξ⟫_ℂ ∂(hm.plancherelMeasure hirr hsq) =
          ∫ ξ, ‖(quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt :
          PontryaginDual G → ℂ) ξ‖ ^ 2 ∂(hm.plancherelMeasure hirr hsq) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        simp [Complex.reCLM_apply, ← Complex.ofReal_pow]
      rw [hlhs]
      refine integral_mono hint_2 hint_s fun ξ ↦ ?_
      have h1 : 1 ≤ (1 + γ ξ ^ 2) ^ s := Real.one_le_rpow (one_le_one_add_sq γ ξ) hs.le
      nlinarith [sq_nonneg ‖(quantumFourierPlancherel hm hirr hsq T.toHilbertSchmidt :
        PontryaginDual G → ℂ) ξ‖]

/-- Norm bound in Theorem 3.5: $\|T\|_{S_2(H)} \le \|T\|_{\mathfrak{H}^s_\gamma(G, H)}$. -/
theorem norm_toHilbertSchmidt_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    {s : ℝ} (hs : 0 < s) (T : QuantumSobolevSpace hm hirr hsq γ s) :
    ‖T.toHilbertSchmidt‖ ≤ ‖T‖ := by
  have h := (toHilbertSchmidtCLM hm hirr hsq hγ hs).le_opNorm T
  have h1 : ‖toHilbertSchmidtCLM hm hirr hsq hγ hs‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  change ‖T.toHilbertSchmidt‖ ≤ ‖toHilbertSchmidtCLM hm hirr hsq hγ hs‖ * ‖T‖ at h
  nlinarith [norm_nonneg T]

/-- **Theorem 3.5**: $\mathfrak{H}^s_\gamma(G, H) \hookrightarrow S_2(H)$ for every $s > 0$. -/
theorem continuouslyEmbeds_toHilbertSchmidtCLM {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {γ : PontryaginDual G → ℝ} (hγ : Measurable γ)
    {s : ℝ} (hs : 0 < s) :
    ContinuouslyEmbeds _ _ (toHilbertSchmidtCLM hm hirr hsq hγ hs) :=
  ⟨toHilbertSchmidt_injective hm hirr hsq γ s,
    1, zero_lt_one, fun T ↦ by
      rw [one_mul]; exact norm_toHilbertSchmidt_le hm hirr hsq hγ hs T⟩

end BasicEmbeddings

end Papers.arxiv_2509_16575
