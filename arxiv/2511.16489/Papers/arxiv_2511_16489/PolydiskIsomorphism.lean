module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario P. Maletzki,
"Embedding $H^\infty(\mathbb{D})$ into $L^\infty(\mathbb{T})$: a proof without non-tangential
limits", arXiv:2511.16489 (v1), https://arxiv.org/abs/2511.16489.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_16489.PolydiskBoundary
public import Papers.arxiv_2511_16489.PolydiskHarmonicity

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Surjective Isometric Isomorphism on $h^\infty_{\mathbb{C}}(\mathbb{D}^n)$ and Bidisk
Non-Multiplicativity Witness

Completes the polydisk formalization (Remark, lines 285--287 of `arXiv:2511.16489v1`) for
arbitrary finite dimension $n : \mathbb{N}$:

* `polydiskPoissonIntegralBoundedNHarmonic`: the polydisk Poisson integral of
  $g \in L^\infty(\mathbb{T}^n)$ as an element of $h^\infty_{\mathbb{C}}(\mathbb{D}^n)$.
* `polydiskHarmonicBoundaryLinearIsometry_poissonIntegralBoundedNHarmonic` and
  `surjective_polydiskHarmonicBoundaryLinearIsometry`: surjectivity of
  `polydiskHarmonicBoundaryLinearIsometry n` onto $L^\infty(\mathbb{T}^n)$.
* `hInftyPolydiskHarmonicBoundaryEquiv`: the surjective complex-linear isometry
  $h^\infty_{\mathbb{C}}(\mathbb{D}^n) \simeqₗᵢ[\mathbb{C}] L^\infty(\mathbb{T}^n)$.
* `hInftyPolydiskHarmonicBoundaryEquiv_star` and
  `hInftyPolydiskHarmonicBoundaryEquiv_comp_hInftyPolydiskToBoundedNHarmonic`: conjugation
  preservation and restriction to `hInftyPolydiskBoundaryHom n` on $H^\infty(\mathbb{D}^n)$.
* `boundedNHarmonicPolydisk_boundary_isometry`: complete summary theorem for
  $h^\infty_{\mathbb{C}}(\mathbb{D}^n)$.
* `torusTwoCoordZeroLp`, `torusTwoCoordZeroConjLp`, and
  `hInftyPolydiskHarmonicBoundaryEquiv_two_symm_mul_ne_mul`: explicit non-multiplicativity witness
  showing `hInftyPolydiskHarmonicBoundaryEquiv 2` is a linear isometry equivalence rather than a
  ring isomorphism.
-/

public section

noncomputable section

open BoundedContinuousFunction Complex Filter InnerProductSpace MeasureTheory Metric Set
  TauCeti.Probability
open scoped ComplexConjugate ENNReal Topology

namespace Papers.arxiv_2511_16489

local instance instFactOneLeTopPolydiskIso : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩

private def linftyToL1Polydisk (n : ℕ) (g : Lp ℂ ∞ (torusCircleMeasure n)) :
    Lp ℂ 1 (torusCircleMeasure n) :=
  ((Lp.memLp g).mono_exponent le_top).toLp g

private lemma coeFn_linftyToL1Polydisk (n : ℕ) (g : Lp ℂ ∞ (torusCircleMeasure n)) :
    ⇑(linftyToL1Polydisk n g) =ᵐ[torusCircleMeasure n] ⇑g :=
  MemLp.coeFn_toLp _

private lemma integral_polydiskPoissonKernelCircle_mul_eq_polydiskPoissonIntegral
    {n : ℕ} (g : Lp ℂ ∞ (torusCircleMeasure n)) (z : Fin n → ℂ) :
    (∫ ζ : Fin n → Circle,
        (polydiskPoissonKernelCircle n z (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * g ζ
        ∂(torusCircleMeasure n)) =
      polydiskPoissonIntegral n (linftyToL1Polydisk n g) z := by
  rw [polydiskPoissonIntegral_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_linftyToL1Polydisk n g] with ζ hζ
  have hζ' : linftyToL1Polydisk n g ζ = g ζ := hζ
  rw [hζ']

private lemma mem_polydisk_iff_iso {n : ℕ} {z : Fin n → ℂ} :
    z ∈ ball (0 : Fin n → ℂ) 1 ↔ ∀ i : Fin n, z i ∈ ball (0 : ℂ) 1 := by
  simp only [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]

private lemma update_mem_polydisk_iso {n : ℕ} (z : ball (0 : Fin n → ℂ) 1) (i : Fin n) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    Function.update z.1 i w ∈ ball (0 : Fin n → ℂ) 1 := by
  rw [mem_polydisk_iff_iso]
  intro j
  by_cases hj : j = i
  · subst hj; simpa [Function.update_self] using hw
  · rw [Function.update_of_ne hj]; exact mem_polydisk_iff_iso.mp z.2 j

private lemma integral_polydiskPoissonKernelCircle_real_iso {n : ℕ}
    (z : ball (0 : Fin n → ℂ) 1) :
    ∫ ζ : Fin n → Circle,
        polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1))
        ∂(torusCircleMeasure n) = 1 := by
  let z' : Fin n → ball (0 : ℂ) 1 := fun i ↦ ⟨z.1 i, mem_polydisk_iff_iso.mp z.2 i⟩
  rw [torusCircleMeasure_def]
  exact integral_polydiskPoissonKernelCircle_eq_one n z'

private lemma norm_integral_polydiskPoissonKernelCircle_mul_le {n : ℕ}
    (g : Lp ℂ ∞ (torusCircleMeasure n)) (z : ball (0 : Fin n → ℂ) 1) :
    ‖∫ ζ : Fin n → Circle,
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * g ζ
        ∂(torusCircleMeasure n)‖ ≤ ‖g‖ := by
  have hker_nonneg : ∀ ζ : Fin n → Circle,
      0 ≤ polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) := fun ζ ↦
    polydiskPoissonKernelCircle_nonneg (mem_polydisk_iff_iso.mp z.2) _
  have hae_norm : ∀ᵐ ζ ∂(torusCircleMeasure n), ‖g ζ‖ ≤ ‖g‖ := by
    simpa only [← toReal_eLpNorm, ← Lp.norm_def] using ae_le_lpNorm_exponent_top (Lp.memLp g)
  have hae_bound : ∀ᵐ ζ ∂(torusCircleMeasure n),
      ‖(polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * g ζ‖ ≤
        polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) * ‖g‖ := by
    filter_upwards [hae_norm] with ζ hζ
    have hζ' : ‖g ζ‖ ≤ ‖g‖ := hζ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hker_nonneg ζ)]
    exact mul_le_mul_of_nonneg_left hζ' (hker_nonneg ζ)
  let k : C(Fin n → Circle, ℝ) :=
    ⟨fun ζ ↦ polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)),
      continuous_polydiskPoissonKernelCircle z.2⟩
  have hker_int : Integrable
      (fun ζ : Fin n → Circle ↦
        polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)))
      (torusCircleMeasure n) :=
    memLp_one_iff_integrable.mp
      ((Lp.memLp (ContinuousMap.toLp 1 (torusCircleMeasure n) ℝ k)).ae_eq
        (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (torusCircleMeasure n) k))
  have hint_ker : Integrable
      (fun ζ : Fin n → Circle ↦
        polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) * ‖g‖)
      (torusCircleMeasure n) :=
    hker_int.mul_const ‖g‖
  have hint_lhs : Integrable
      (fun ζ : Fin n → Circle ↦
        ‖(polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * g ζ‖)
      (torusCircleMeasure n) := by
    have hmem1 : MemLp (fun ζ : Fin n → Circle ↦
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ)) 1
        (torusCircleMeasure n) :=
      (Lp.memLp (polydiskPoissonKernelL1 n z)).ae_eq (coeFn_polydiskPoissonKernelL1 n z)
    exact (((Lp.memLp g).integrable_mul hmem1).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)).norm
  calc ‖∫ ζ : Fin n → Circle,
          (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * g ζ
          ∂(torusCircleMeasure n)‖
      ≤ ∫ ζ : Fin n → Circle,
          ‖(polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * g ζ‖
          ∂(torusCircleMeasure n) := norm_integral_le_integral_norm _
    _ ≤ ∫ ζ : Fin n → Circle,
          polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) * ‖g‖
          ∂(torusCircleMeasure n) := integral_mono_ae hint_lhs hint_ker hae_bound
    _ = (∫ ζ : Fin n → Circle,
          polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1))
          ∂(torusCircleMeasure n)) * ‖g‖ := integral_mul_const _ _
    _ = ‖g‖ := by rw [integral_polydiskPoissonKernelCircle_real_iso z, one_mul]

/-- The polydisk Poisson integral of $g \in L^\infty(\mathbb{T}^n)$ as an element of
$h^\infty_{\mathbb{C}}(\mathbb{D}^n)$. -/
def polydiskPoissonIntegralBoundedNHarmonic (n : ℕ)
    (g : Lp ℂ ∞ (torusCircleMeasure n)) : BoundedNHarmonicPolydisk n :=
  let F : ball (0 : Fin n → ℂ) 1 →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z : ball (0 : Fin n → ℂ) 1 ↦
        ∫ ζ : Fin n → Circle,
          (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * g ζ
          ∂(torusCircleMeasure n))
      (by
        have hcont : ContinuousOn (polydiskPoissonIntegral n (linftyToL1Polydisk n g))
            (ball (0 : Fin n → ℂ) 1) :=
          continuousOn_polydiskPoissonIntegral n (linftyToL1Polydisk n g)
        have hfun : (fun z : ball (0 : Fin n → ℂ) 1 ↦
            ∫ ζ : Fin n → Circle,
              (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * g ζ
              ∂(torusCircleMeasure n)) =
            (ball (0 : Fin n → ℂ) 1).domRestrict
              (polydiskPoissonIntegral n (linftyToL1Polydisk n g)) := by
          ext z
          exact integral_polydiskPoissonKernelCircle_mul_eq_polydiskPoissonIntegral g z.1
        rw [hfun]
        exact continuousOn_iff_continuous_domRestrict.mp hcont)
      ‖g‖ (norm_integral_polydiskPoissonKernelCircle_mul_le g)
  ⟨F, mem_BoundedNHarmonicPolydisk_iff.mpr fun i z w hw ↦ by
    have heq :
        (fun t : ℂ ↦
          bcfZeroExtendOn (ball (0 : Fin n → ℂ) 1) F (Function.update z.1 i t)) =ᶠ[𝓝 w]
        fun t : ℂ ↦
          polydiskPoissonIntegral n (linftyToL1Polydisk n g) (Function.update z.1 i t) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with t ht
      rw [bcfZeroExtendOn_of_mem _ F (update_mem_polydisk_iso z i ht)]
      exact integral_polydiskPoissonKernelCircle_mul_eq_polydiskPoissonIntegral g
        (Function.update z.1 i t)
    exact (harmonicAt_congr_nhds heq).mpr
      (harmonicOnNhd_polydiskPoissonIntegral n (linftyToL1Polydisk n g) i z w hw)⟩

/-- Pointwise evaluation of `polydiskPoissonIntegralBoundedNHarmonic n g` on $\mathbb{D}^n$. -/
@[simp, grind =]
theorem coe_polydiskPoissonIntegralBoundedNHarmonic (n : ℕ)
    (g : Lp ℂ ∞ (torusCircleMeasure n)) (z : ball (0 : Fin n → ℂ) 1) :
    (polydiskPoissonIntegralBoundedNHarmonic n g).1 z =
      ∫ ζ : Fin n → Circle,
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * g ζ
        ∂(torusCircleMeasure n) := by
  rw [polydiskPoissonIntegralBoundedNHarmonic]
  rfl

/-- Applying `polydiskHarmonicBoundaryLinearIsometry n` to the Poisson integral of
$g \in L^\infty(\mathbb{T}^n)$ recovers $g$. -/
@[simp]
theorem polydiskHarmonicBoundaryLinearIsometry_poissonIntegralBoundedNHarmonic (n : ℕ)
    (g : Lp ℂ ∞ (torusCircleMeasure n)) :
    polydiskHarmonicBoundaryLinearIsometry n (polydiskPoissonIntegralBoundedNHarmonic n g) = g := by
  refine eq_of_integral_polydiskPoissonKernelCircle_mul_eq fun z ↦ ?_
  rw [integral_polydiskPoissonKernelCircle_mul_boundaryLinearIsometry,
    coe_polydiskPoissonIntegralBoundedNHarmonic]

/-- Surjectivity of `polydiskHarmonicBoundaryLinearIsometry n` onto $L^\infty(\mathbb{T}^n)$. -/
theorem surjective_polydiskHarmonicBoundaryLinearIsometry (n : ℕ) :
    Function.Surjective (polydiskHarmonicBoundaryLinearIsometry n) := fun g ↦
  ⟨polydiskPoissonIntegralBoundedNHarmonic n g,
    polydiskHarmonicBoundaryLinearIsometry_poissonIntegralBoundedNHarmonic n g⟩

/-- **Polydisk Theorem 2 (`\label{isometria h(D)}` on $\mathbb{D}^n$)**: mapping
$u \in h^\infty_{\mathbb{C}}(\mathbb{D}^n)$ to its unique radial boundary function
$u^* \in L^\infty(\mathbb{T}^n)$ is a surjective complex-linear isometry whose inverse is the
polydisk Poisson integral. -/
def hInftyPolydiskHarmonicBoundaryEquiv (n : ℕ) :
    BoundedNHarmonicPolydisk n ≃ₗᵢ[ℂ] Lp ℂ ∞ (torusCircleMeasure n) :=
  LinearIsometryEquiv.ofSurjective (polydiskHarmonicBoundaryLinearIsometry n)
    (surjective_polydiskHarmonicBoundaryLinearIsometry n)

@[simp]
theorem hInftyPolydiskHarmonicBoundaryEquiv_apply (n : ℕ) (u : BoundedNHarmonicPolydisk n) :
    hInftyPolydiskHarmonicBoundaryEquiv n u = polydiskHarmonicBoundaryLinearIsometry n u := by
  rw [hInftyPolydiskHarmonicBoundaryEquiv, LinearIsometryEquiv.coe_ofSurjective]

@[simp]
theorem hInftyPolydiskHarmonicBoundaryEquiv_symm_apply (n : ℕ)
    (g : Lp ℂ ∞ (torusCircleMeasure n)) :
    (hInftyPolydiskHarmonicBoundaryEquiv n).symm g =
      polydiskPoissonIntegralBoundedNHarmonic n g :=
  (hInftyPolydiskHarmonicBoundaryEquiv n).injective (by simp)

/-- On $H^\infty(\mathbb{D}^n)$, `hInftyPolydiskHarmonicBoundaryEquiv n` restricts to the
isometric $\mathbb{C}$-algebra homomorphism `hInftyPolydiskBoundaryHom n`. -/
theorem hInftyPolydiskHarmonicBoundaryEquiv_comp_hInftyPolydiskToBoundedNHarmonic (n : ℕ)
    (f : HInftyAlg (ball (0 : Fin n → ℂ) 1)) :
    hInftyPolydiskHarmonicBoundaryEquiv n (hInftyPolydiskToBoundedNHarmonic n f) =
      hInftyPolydiskBoundaryHom n f := by
  rw [hInftyPolydiskHarmonicBoundaryEquiv_apply, hInftyPolydiskBoundaryHom_def]

/-- Compatibility of `hInftyPolydiskHarmonicBoundaryEquiv n` with complex conjugation on
$h^\infty_{\mathbb{C}}(\mathbb{D}^n)$ and $L^\infty(\mathbb{T}^n)$. -/
theorem hInftyPolydiskHarmonicBoundaryEquiv_star (n : ℕ) (u : BoundedNHarmonicPolydisk n) :
    hInftyPolydiskHarmonicBoundaryEquiv n (starBoundedNHarmonicPolydisk n u) =
      star (hInftyPolydiskHarmonicBoundaryEquiv n u) := by
  refine eq_of_integral_polydiskPoissonKernelCircle_mul_eq fun z ↦ ?_
  rw [hInftyPolydiskHarmonicBoundaryEquiv_apply,
    integral_polydiskPoissonKernelCircle_mul_boundaryLinearIsometry,
    coe_starBoundedNHarmonicPolydisk, hInftyPolydiskHarmonicBoundaryEquiv_apply]
  let ustar := polydiskHarmonicBoundaryLinearIsometry n u
  have hint : Integrable
      (fun ζ : Fin n → Circle ↦
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * ustar ζ)
      (torusCircleMeasure n) := by
    have hmem : MemLp (fun ζ : Fin n → Circle ↦
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ)) 1
        (torusCircleMeasure n) :=
      (Lp.memLp (polydiskPoissonKernelL1 n z)).ae_eq (coeFn_polydiskPoissonKernelL1 n z)
    exact ((Lp.memLp ustar).integrable_mul hmem).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hcomm : conjCLE (∫ ζ : Fin n → Circle,
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) * ustar ζ
        ∂(torusCircleMeasure n)) =
      ∫ ζ : Fin n → Circle,
        conjCLE ((polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
          ustar ζ)
        ∂(torusCircleMeasure n) :=
    (conjCLE.toContinuousLinearMap.integral_comp_comm hint).symm
  have hcongr :
      (∫ ζ : Fin n → Circle,
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
          (star ustar) ζ
        ∂(torusCircleMeasure n)) =
      ∫ ζ : Fin n → Circle,
        conjCLE ((polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
          ustar ζ)
        ∂(torusCircleMeasure n) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_star ustar] with ζ hζ
    have hζ' : (star ustar) ζ = star (ustar ζ) := hζ
    rw [hζ']
    change (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
        star (ustar ζ) =
      star ((polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
        ustar ζ)
    simp
  rw [hcongr, ← hcomm, integral_polydiskPoissonKernelCircle_mul_boundaryLinearIsometry]
  rfl

/-- Complete Polydisk Theorem 2 (`\label{isometria h(D)}` on $\mathbb{D}^n$) summary:
every $u \in h^\infty_{\mathbb{C}}(\mathbb{D}^n)$ is uniquely represented via the polydisk Poisson
integral of $u^* = \mathrm{hInftyPolydiskHarmonicBoundaryEquiv}\,n\,u \in L^\infty(\mathbb{T}^n)$,
`hInftyPolydiskHarmonicBoundaryEquiv n` is a conjugation-preserving surjective complex-linear
isometry onto $L^\infty(\mathbb{T}^n)$, and it restricts on $H^\infty(\mathbb{D}^n)$ to
`hInftyPolydiskBoundaryHom n`. -/
theorem boundedNHarmonicPolydisk_boundary_isometry (n : ℕ) :
    (∀ u : BoundedNHarmonicPolydisk n, ∃! ustar : Lp ℂ ∞ (torusCircleMeasure n),
      ∀ z : ball (0 : Fin n → ℂ) 1,
        u.1 z =
          ∫ ζ : Fin n → Circle,
            (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
              ustar ζ
            ∂(torusCircleMeasure n)) ∧
      (∀ (u : BoundedNHarmonicPolydisk n) (z : ball (0 : Fin n → ℂ) 1),
        u.1 z =
          ∫ ζ : Fin n → Circle,
            (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) *
              hInftyPolydiskHarmonicBoundaryEquiv n u ζ
            ∂(torusCircleMeasure n)) ∧
      Function.Bijective (hInftyPolydiskHarmonicBoundaryEquiv n) ∧
      Isometry (hInftyPolydiskHarmonicBoundaryEquiv n) ∧
      (∀ u : BoundedNHarmonicPolydisk n,
        hInftyPolydiskHarmonicBoundaryEquiv n (starBoundedNHarmonicPolydisk n u) =
          star (hInftyPolydiskHarmonicBoundaryEquiv n u)) ∧
      (∀ f : HInftyAlg (ball (0 : Fin n → ℂ) 1),
        hInftyPolydiskHarmonicBoundaryEquiv n (hInftyPolydiskToBoundedNHarmonic n f) =
          hInftyPolydiskBoundaryHom n f) :=
  ⟨existsUnique_boundaryLinfty_of_boundedNHarmonicPolydisk n,
    fun u z ↦ by
      rw [hInftyPolydiskHarmonicBoundaryEquiv_apply]
      exact (integral_polydiskPoissonKernelCircle_mul_boundaryLinearIsometry n u z).symm,
    (hInftyPolydiskHarmonicBoundaryEquiv n).bijective,
    (hInftyPolydiskHarmonicBoundaryEquiv n).isometry,
    hInftyPolydiskHarmonicBoundaryEquiv_star n,
    hInftyPolydiskHarmonicBoundaryEquiv_comp_hInftyPolydiskToBoundedNHarmonic n⟩

/-- The first coordinate projection $\zeta \mapsto \zeta_0$ in $L^\infty(\mathbb{T}^2)$. -/
def torusTwoCoordZeroLp : Lp ℂ ∞ (torusCircleMeasure 2) :=
  ContinuousMap.toLp ∞ (torusCircleMeasure 2) ℂ
    ⟨fun ζ : Fin 2 → Circle ↦ (ζ 0 : ℂ), continuous_subtype_val.comp (continuous_apply 0)⟩

/-- Explicit definition of `torusTwoCoordZeroLp`. -/
theorem torusTwoCoordZeroLp_def :
    torusTwoCoordZeroLp =
      ContinuousMap.toLp ∞ (torusCircleMeasure 2) ℂ
        ⟨fun ζ : Fin 2 → Circle ↦ (ζ 0 : ℂ),
          continuous_subtype_val.comp (continuous_apply 0)⟩ := by
  rw [torusTwoCoordZeroLp]

/-- The conjugate first coordinate projection $\zeta \mapsto \overline{\zeta_0}$ in
$L^\infty(\mathbb{T}^2)$. -/
def torusTwoCoordZeroConjLp : Lp ℂ ∞ (torusCircleMeasure 2) :=
  star torusTwoCoordZeroLp

/-- Explicit definition of `torusTwoCoordZeroConjLp`. -/
theorem torusTwoCoordZeroConjLp_def :
    torusTwoCoordZeroConjLp = star torusTwoCoordZeroLp := by
  rw [torusTwoCoordZeroConjLp]

private lemma torusTwoCoordZeroLp_mul_conj :
    torusTwoCoordZeroLp * torusTwoCoordZeroConjLp = 1 := by
  let fCont : C(Fin 2 → Circle, ℂ) :=
    ⟨fun ζ : Fin 2 → Circle ↦ (ζ 0 : ℂ), continuous_subtype_val.comp (continuous_apply 0)⟩
  have hcoe : ⇑torusTwoCoordZeroLp =ᵐ[torusCircleMeasure 2] fun ζ : Fin 2 → Circle ↦ (ζ 0 : ℂ) := by
    rw [torusTwoCoordZeroLp_def]
    exact ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (torusCircleMeasure 2) fCont
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul torusTwoCoordZeroLp torusTwoCoordZeroConjLp,
    Lp.coeFn_star torusTwoCoordZeroLp, hcoe,
    Lp.coeFn_one (E := ℂ) (μ := torusCircleMeasure 2)] with ζ hmul hstar hζ hone
  have hmul' : (torusTwoCoordZeroLp * torusTwoCoordZeroConjLp) ζ =
      torusTwoCoordZeroLp ζ * torusTwoCoordZeroConjLp ζ := hmul
  have hstar' : torusTwoCoordZeroConjLp ζ = star (torusTwoCoordZeroLp ζ) := hstar
  have hζ' : torusTwoCoordZeroLp ζ = (ζ 0 : ℂ) := hζ
  have hone' : (1 : Lp ℂ ∞ (torusCircleMeasure 2)) ζ = 1 := hone
  rw [hmul', hstar', hζ', hone']
  have hunit : (ζ 0 : ℂ) * star (ζ 0 : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    norm_num
  exact hunit

private lemma hInftyPolydiskHarmonicBoundaryEquiv_two_symm_coordZero (z : ball (0 : Fin 2 → ℂ) 1) :
    ((hInftyPolydiskHarmonicBoundaryEquiv 2).symm torusTwoCoordZeroLp).1 z = z.1 0 := by
  have hcoord :
      hInftyPolydiskHarmonicBoundaryEquiv 2
          (hInftyPolydiskToBoundedNHarmonic 2 (HInftyAlg.coord isBounded_ball 0)) =
        torusTwoCoordZeroLp := by
    rw [hInftyPolydiskHarmonicBoundaryEquiv_comp_hInftyPolydiskToBoundedNHarmonic,
      hInftyPolydiskBoundaryHom_coord, torusTwoCoordZeroLp_def]
  have hsymm :
      (hInftyPolydiskHarmonicBoundaryEquiv 2).symm torusTwoCoordZeroLp =
        hInftyPolydiskToBoundedNHarmonic 2 (HInftyAlg.coord isBounded_ball 0) :=
    (hInftyPolydiskHarmonicBoundaryEquiv 2).symm_apply_eq.mpr hcoord.symm
  rw [hsymm]
  exact (DFunLike.congr_fun
    (coe_hInftyPolydiskToBoundedNHarmonic 2 (HInftyAlg.coord isBounded_ball 0)) z).trans
    (HInftyAlg.coord_apply isBounded_ball 0 z)

private lemma hInftyPolydiskHarmonicBoundaryEquiv_two_symm_coordZeroConj
    (z : ball (0 : Fin 2 → ℂ) 1) :
    ((hInftyPolydiskHarmonicBoundaryEquiv 2).symm torusTwoCoordZeroConjLp).1 z = star (z.1 0) := by
  have hstar :
      hInftyPolydiskHarmonicBoundaryEquiv 2
          (starBoundedNHarmonicPolydisk 2
            (hInftyPolydiskToBoundedNHarmonic 2 (HInftyAlg.coord isBounded_ball 0))) =
        torusTwoCoordZeroConjLp := by
    rw [hInftyPolydiskHarmonicBoundaryEquiv_star,
      hInftyPolydiskHarmonicBoundaryEquiv_comp_hInftyPolydiskToBoundedNHarmonic,
      hInftyPolydiskBoundaryHom_coord, torusTwoCoordZeroConjLp_def, torusTwoCoordZeroLp_def]
  have hsymm :
      (hInftyPolydiskHarmonicBoundaryEquiv 2).symm torusTwoCoordZeroConjLp =
        starBoundedNHarmonicPolydisk 2
          (hInftyPolydiskToBoundedNHarmonic 2 (HInftyAlg.coord isBounded_ball 0)) :=
    (hInftyPolydiskHarmonicBoundaryEquiv 2).symm_apply_eq.mpr hstar.symm
  rw [hsymm, coe_starBoundedNHarmonicPolydisk]
  exact congrArg star
    ((DFunLike.congr_fun
      (coe_hInftyPolydiskToBoundedNHarmonic 2 (HInftyAlg.coord isBounded_ball 0)) z).trans
      (HInftyAlg.coord_apply isBounded_ball 0 z))

/-- Non-multiplicativity witness on the bidisk $\mathbb{D}^2$: for every $z \in \mathbb{D}^2$,
`(hInftyPolydiskHarmonicBoundaryEquiv 2).symm (torusTwoCoordZeroLp * torusTwoCoordZeroConjLp)`
evaluates to $1$, whereas the pointwise product of the pullbacks of `torusTwoCoordZeroLp` and
`torusTwoCoordZeroConjLp` evaluates to $|z_0|^2 < 1$. -/
theorem hInftyPolydiskHarmonicBoundaryEquiv_two_symm_mul_ne_mul
    (z : ball (0 : Fin 2 → ℂ) 1) :
    ((hInftyPolydiskHarmonicBoundaryEquiv 2).symm
        (torusTwoCoordZeroLp * torusTwoCoordZeroConjLp)).1 z = 1 ∧
      ((hInftyPolydiskHarmonicBoundaryEquiv 2).symm
          (torusTwoCoordZeroLp * torusTwoCoordZeroConjLp)).1 z ≠
        ((hInftyPolydiskHarmonicBoundaryEquiv 2).symm torusTwoCoordZeroLp).1 z *
          ((hInftyPolydiskHarmonicBoundaryEquiv 2).symm torusTwoCoordZeroConjLp).1 z := by
  have h_one :
      (hInftyPolydiskHarmonicBoundaryEquiv 2).symm
          (torusTwoCoordZeroLp * torusTwoCoordZeroConjLp) =
        hInftyPolydiskToBoundedNHarmonic 2 1 := by
    rw [torusTwoCoordZeroLp_mul_conj]
    refine (hInftyPolydiskHarmonicBoundaryEquiv 2).symm_apply_eq.mpr ?_
    rw [hInftyPolydiskHarmonicBoundaryEquiv_comp_hInftyPolydiskToBoundedNHarmonic, map_one]
  have hval_one :
      ((hInftyPolydiskHarmonicBoundaryEquiv 2).symm
          (torusTwoCoordZeroLp * torusTwoCoordZeroConjLp)).1 z = 1 := by
    rw [h_one]
    exact congrArg (fun u : ball (0 : Fin 2 → ℂ) 1 →ᵇ ℂ ↦ u z)
      (coe_hInftyPolydiskToBoundedNHarmonic 2 1)
  refine ⟨hval_one, ?_⟩
  rw [hval_one, hInftyPolydiskHarmonicBoundaryEquiv_two_symm_coordZero,
    hInftyPolydiskHarmonicBoundaryEquiv_two_symm_coordZeroConj]
  have hmul : z.1 0 * star (z.1 0) = ((‖z.1 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul]
  intro h
  have hnorm : 1 = ‖z.1 0‖ ^ 2 := by exact_mod_cast h
  have hz1 : ‖z.1 0‖ < 1 := mem_ball_zero_iff.mp (mem_polydisk_iff_iso.mp z.2 0)
  nlinarith [norm_nonneg (z.1 0)]

end Papers.arxiv_2511_16489
