module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Dallas, "Anderson Acceleration For
   Perturbed Newton Methods", arXiv:2508.12513, https://arxiv.org/abs/2508.12513, DOI:
   https://doi.org/10.3934/acse.2025024. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12513.Algorithms
public import PaperLib.Analysis.Calculus.TwoRegularity.Convergence

/-!
# Perturbed Newton Methods and 2-Regular Assumptions

Formalizes Section 2 (`lem:izmailov1`, `eq:starlike-domain`), the 2-regularity standing assumptions
(`Assumption \ref{assumptions}`) and error expansions (`eq:pnm_exp`, `eq:w_exp`) of Section 4.1,
and the Erratum 1 counterexample for Matt Dallas, *Anderson Acceleration For Perturbed Newton
Methods* (`arXiv:2508.12513`) under standard Lean axioms. The main local linear convergence theorem
(`Theorem \ref{thm:main}`) is proved in `LinearConvergence.lean`.

## Main declarations

- `twoRegular_equiv_nullSpace_compression`: equivalence between `IsTwoRegularAt`,
  invertibility of $f'(x^*) + P_N f''(x^*)(v^*, \cdot)$, invertibility of
  $f'(x^*) + P_N f''(x^*)(v^*, P_N \cdot)$, and invertibility of the compression
  $P_N f''(x^*)(v^*, \cdot)|_N : N \to N$.
- `starlikeDomain`, `izmailov_lemma1`, `izmailov_lemma1_within`,
  `unaccelerated_pnm_starlike_convergence`: starlike domain $\hat{W}$,
  `[IzKuSo18-1, Lemma 1]`, and `[IzKuSo18-1, Theorem 1]`.
- `PaperTwoRegularAssumptions`, `PaperTwoRegularAssumptions.of_null_bigO_within`,
  `PaperTwoRegularAssumptions.of_null_bigO`, `exists_paperTwoRegularAssumptions_witness`:
  standing 2-regularity assumptions (`Assumption \ref{assumptions}`) and non-vacuity witness.
- `pnm_error_decomposition`: error expansions `eq:pnm_exp` and `eq:w_exp`.
- `erratum1_unsafeguarded_gain_counterexample`,
  `erratum1_unsafeguarded_gain_local_counterexample`: counterexamples showing the unsafeguarded
  gain bound $\|P_N e_{k+1}\| \le \kappa \theta_{k+1} \|P_N e_k\|$ can fail while the safeguarded
  gain $\tilde{\theta}_{k+1}$ succeeds.

## Source correspondence

- Section 2 (line 141): `twoRegular_equiv_nullSpace_compression`.
- Section 2 (`lem:izmailov1`, lines 142–154; `eq:starlike-domain`, lines 155–160):
  `starlikeDomain`, `izmailov_lemma1`, `izmailov_lemma1_within`,
  `unaccelerated_pnm_starlike_convergence`.
- Section 4.1 (`Assumption \ref{assumptions}`, lines 245–255; `eq:pnm_exp` line 261;
  `eq:w_exp` line 269): `PaperTwoRegularAssumptions`, `pnm_error_decomposition`.
- Section 4.1 (`Theorem \ref{thm:main}`, line 281): `erratum1_unsafeguarded_gain_counterexample`,
  `erratum1_unsafeguarded_gain_local_counterexample`.

## Formalization Notes

In `Theorem \ref{thm:main}` (line 281), the paper states $\|P_N e_{k+1}\| \le \kappa \theta_{k+1}
\|P_N e_k\|$ using the unsafeguarded optimization gain $\theta_{k+1} = \|w_{k+1} - F_k
\gamma_{k+1}\| / \|w_{k+1}\|$. On $f(x) = \frac{1}{2} x^2$ in $\mathbb{R}^1$ with $x_0 = 1$,
$\gamma_2 = -1$ gives $\theta_2 = 0$ while safeguarding enforces $\lambda_2 < 1$ and $P_N e_2 =
x_2 \ne 0$. Replacing $\theta_{k+1}$ with the safeguarded optimization gain $\tilde{\theta}_{k+1}
= \|w_{k+1} - \lambda_{k+1} F_k \gamma_{k+1}\| / \|w_{k+1}\|$ restores the bound; see
`LinearConvergence.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2508_12513

open Filter Topology FixedPoint
open scoped InnerProductSpace

section Section2StarlikeAndIzmailov

variable {n : ℕ}

/-- Operator equivalences for $2$-regularity: when
$\mathrm{range} f'(x^*) = (\ker f'(x^*))^\perp$, `IsTwoRegularAt f xStar vStar` is equivalent
to invertibility of $f'(x^*) + P_N f''(x^*)(v^*, \cdot)$, invertibility of
$f'(x^*) + P_N f''(x^*)(v^*, P_N \cdot)$, and invertibility of the compression
$P_N f''(x^*)(v^*, \cdot)|_N : N \to N$. -/
theorem twoRegular_equiv_nullSpace_compression
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar vStar : EuclideanSpace ℝ (Fin n)}
    (hRN : rangeSpace f xStar = orthComplement (nullSpace f xStar)) :
    List.TFAE [
      TwoRegularity.IsTwoRegularAt f xStar vStar,
      (fderiv ℝ f xStar +
        (nullSpace f xStar).starProjection ∘L fderiv ℝ (fderiv ℝ f) xStar vStar).IsInvertible,
      (fderiv ℝ f xStar +
        (nullSpace f xStar).starProjection ∘L fderiv ℝ (fderiv ℝ f) xStar vStar ∘L
          (nullSpace f xStar).starProjection).IsInvertible,
      ((nullSpace f xStar).orthogonalProjectionOnto ∘L
        fderiv ℝ (fderiv ℝ f) xStar vStar ∘L
        (nullSpace f xStar).subtypeL).IsInvertible
    ] := by
  have hRN' : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ := by
    simpa only [rangeSpace_def, orthComplement_def, nullSpace_def] using hRN
  rw [nullSpace_def]
  exact TwoRegularity.isTwoRegularAt_tfae hRN'

/-- Starlike domain $\hat{W} = \{x : \|x - x^*\| < \varepsilon,\, \|(x - x^*)/\|x - x^*\| - v^*\|
< \delta\}$. -/
noncomputable def starlikeDomain (xStar vStar : EuclideanSpace ℝ (Fin n)) (ε δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  TwoRegularity.starlikeSector xStar vStar ε δ

theorem starlikeDomain_def (xStar vStar : EuclideanSpace ℝ (Fin n)) (ε δ : ℝ) :
    starlikeDomain xStar vStar ε δ = TwoRegularity.starlikeSector xStar vStar ε δ := rfl

@[simp]
theorem mem_starlikeDomain_iff {xStar vStar x : EuclideanSpace ℝ (Fin n)} {ε δ : ℝ} :
    x ∈ starlikeDomain xStar vStar ε δ ↔
      x ≠ xStar ∧ ‖x - xStar‖ < ε ∧ ‖‖x - xStar‖⁻¹ • (x - xStar) - vStar‖ < δ :=
  TwoRegularity.mem_starlikeSector_iff

/-- Starlike-sector variant of the Izmailov–Kurennoy–Solodov perturbed Newton bounds assuming
the perturbation bounds $\Omega(x) = O(\|x - x^*\|)$ and $\omega(x) = O(\|x - x^*\|^2)$ on a
starlike sector around $x^*$ along $v^*$. -/
theorem izmailov_lemma1_within
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar vStar : EuclideanSpace ℝ (Fin n)}
    {Ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf0 : f xStar = 0) (hf2 : ContDiff ℝ 2 f)
    (hf'' : (fun x ↦ fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) xStar) =O[𝓝 xStar]
      fun x ↦ x - xStar)
    (hRN : rangeSpace f xStar = orthComplement (nullSpace f xStar))
    (hv1 : ‖vStar‖ = 1)
    (htwo : TwoRegularity.IsTwoRegularAt f xStar vStar)
    (hΩ : ∃ εs > 0, ∃ δs > 0,
      Ω =O[𝓝[starlikeDomain xStar vStar εs δs] xStar] fun x ↦ x - xStar)
    (hΩN : ∀ Δ > 0, ∃ ε > 0, ∃ δ > 0, ∀ x ∈ starlikeDomain xStar vStar ε δ,
      ‖(nullSpace f xStar).starProjection ∘L Ω x‖ ≤ Δ * ‖x - xStar‖)
    (hω : ∃ εs > 0, ∃ δs > 0,
      ω =O[𝓝[starlikeDomain xStar vStar εs δs] xStar] fun x ↦ ‖x - xStar‖ ^ 2) :
    ∃ εBar > 0, ∃ δBar > 0, ∃ C > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0, ∃ C₄ > 0,
      (starlikeDomain xStar vStar εBar δBar).Nonempty ∧
      ∀ x ∈ starlikeDomain xStar vStar εBar δBar,
        let e := errorVec xStar x
        let w := pnmUpdateStep f (Ω x) (ω x) x
        let R := rangeSpace f xStar
        let N := nullSpace f xStar
        (fderiv ℝ f x + Ω x).IsInvertible ∧
        (∀ d, d = w ↔ (fderiv ℝ f x + Ω x) d = -f x + ω x) ∧
        ‖R.starProjection (x + w - xStar)‖ ≤ C * ‖e‖ ^ 2 ∧
        ‖N.starProjection (x + w - xStar) - (1 / 2 : ℝ) • N.starProjection e‖ ≤
          C₁ * ‖R.starProjection e‖ + C₂ * (‖e‖⁻¹ * ‖N.starProjection (ω x)‖) +
            C₃ * ‖N.starProjection ∘L Ω x‖ + C₄ * ‖e‖ ^ 2 := by
  have hRN' : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ := by
    simpa only [rangeSpace_def, orthComplement_def, nullSpace_def] using hRN
  have hΩ' : ∃ εs > 0, ∃ δs > 0,
      Ω =O[𝓝[TwoRegularity.starlikeSector xStar vStar εs δs] xStar] fun x ↦ x - xStar := by
    simpa only [starlikeDomain_def] using hΩ
  have hΩN' : ∀ Δ > 0, ∃ ε > 0, ∃ δ > 0, ∀ x ∈ TwoRegularity.starlikeSector xStar vStar ε δ,
      ‖(fderiv ℝ f xStar).ker.starProjection ∘L Ω x‖ ≤ Δ * ‖x - xStar‖ := by
    simpa only [starlikeDomain_def, nullSpace_def] using hΩN
  have hω' : ∃ εs > 0, ∃ δs > 0,
      ω =O[𝓝[TwoRegularity.starlikeSector xStar vStar εs δs] xStar] fun x ↦ ‖x - xStar‖ ^ 2 := by
    simpa only [starlikeDomain_def] using hω
  obtain ⟨εBar, hεBar, δBar, hδBar, C, hC, C₁, hC₁, C₂, hC₂, C₃, hC₃, C₄, hC₄, hne, hb⟩ :=
    TwoRegularity.exists_starlikeSector_isInvertible_and_pnm_bounds_within
      hf0 hf2.contDiffAt hf'' hRN' hv1 htwo hΩ' hΩN' hω'
  refine ⟨εBar, hεBar, δBar, hδBar, C, hC, C₁, hC₁, C₂, hC₂, C₃, hC₃, C₄, hC₄, hne, fun x hx ↦ ?_⟩
  obtain ⟨hinv, _, _, _, hR, hN⟩ := hb x hx
  refine ⟨hinv, fun d ↦ pnmUpdate_iff hinv, ?_, ?_⟩
  · simpa only [errorVec_def, pnmUpdateStep_def, rangeSpace_def] using hR
  · simpa only [errorVec_def, pnmUpdateStep_def, rangeSpace_def, nullSpace_def] using hN

/-- Izmailov–Kurennoy–Solodov perturbed Newton invertibility and step bounds under full-neighborhood
perturbation hypotheses around $x^*$ along $v^*$. -/
theorem izmailov_lemma1
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar vStar : EuclideanSpace ℝ (Fin n)}
    {Ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf0 : f xStar = 0) (hf2 : ContDiff ℝ 2 f)
    (hf'' : (fun x ↦ fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) xStar) =O[𝓝 xStar]
      fun x ↦ x - xStar)
    (hRN : rangeSpace f xStar = orthComplement (nullSpace f xStar))
    (hv1 : ‖vStar‖ = 1)
    (htwo : TwoRegularity.IsTwoRegularAt f xStar vStar)
    (hΩ : Ω =O[𝓝 xStar] fun x ↦ x - xStar)
    (hΩN : ∀ Δ > 0, ∃ ε > 0, ∃ δ > 0, ∀ x ∈ starlikeDomain xStar vStar ε δ,
      ‖(nullSpace f xStar).starProjection ∘L Ω x‖ ≤ Δ * ‖x - xStar‖)
    (hω : ω =O[𝓝 xStar] fun x ↦ ‖x - xStar‖ ^ 2) :
    ∃ εBar > 0, ∃ δBar > 0, ∃ C > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0, ∃ C₄ > 0,
      (starlikeDomain xStar vStar εBar δBar).Nonempty ∧
      ∀ x ∈ starlikeDomain xStar vStar εBar δBar,
        let e := errorVec xStar x
        let w := pnmUpdateStep f (Ω x) (ω x) x
        let R := rangeSpace f xStar
        let N := nullSpace f xStar
        (fderiv ℝ f x + Ω x).IsInvertible ∧
        (∀ d, d = w ↔ (fderiv ℝ f x + Ω x) d = -f x + ω x) ∧
        ‖R.starProjection (x + w - xStar)‖ ≤ C * ‖e‖ ^ 2 ∧
        ‖N.starProjection (x + w - xStar) - (1 / 2 : ℝ) • N.starProjection e‖ ≤
          C₁ * ‖R.starProjection e‖ + C₂ * (‖e‖⁻¹ * ‖N.starProjection (ω x)‖) +
            C₃ * ‖N.starProjection ∘L Ω x‖ + C₄ * ‖e‖ ^ 2 :=
  izmailov_lemma1_within hf0 hf2 hf'' hRN hv1 htwo
    ⟨1, one_pos, 1, one_pos, hΩ.mono nhdsWithin_le_nhds⟩ hΩN
    ⟨1, one_pos, 1, one_pos, hω.mono nhdsWithin_le_nhds⟩

/-- Unaccelerated pNM sequence with state-dependent perturbations $\Omega(x_k), \omega(x_k)$. -/
noncomputable def statePnmIter
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 =>
      let xk := statePnmIter f Ω ω x₀ k
      xk + pnmUpdateStep f (Ω xk) (ω xk) xk

@[simp]
theorem statePnmIter_zero
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) : statePnmIter f Ω ω x₀ 0 = x₀ := rfl

@[simp]
theorem statePnmIter_succ
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    statePnmIter f Ω ω x₀ (k + 1) =
      statePnmIter f Ω ω x₀ k +
        pnmUpdateStep f (Ω (statePnmIter f Ω ω x₀ k)) (ω (statePnmIter f Ω ω x₀ k))
          (statePnmIter f Ω ω x₀ k) := rfl

/-- Identification of `statePnmIter` with `pnmIter` along $\Omega_k = \Omega(x_k)$ and
$\omega_k = \omega(x_k)$. -/
theorem statePnmIter_eq_pnmIter
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    let xSeq := statePnmIter f Ω ω x₀
    xSeq = pnmIter f (fun k ↦ Ω (xSeq k)) (fun k ↦ ω (xSeq k)) x₀ := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => rw [statePnmIter_succ, pnmIter_succ, ih]

/-- Local linear convergence of unaccelerated perturbed Newton methods on a starlike domain
(Izmailov–Kurennoy–Solodov) when $\dim \ker f'(x^*) = 1$. -/
theorem unaccelerated_pnm_starlike_convergence
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar vStar : EuclideanSpace ℝ (Fin n)}
    {Ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf0 : f xStar = 0) (hf2 : ContDiff ℝ 2 f)
    (hf'' : (fun x ↦ fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) xStar) =O[𝓝 xStar]
      fun x ↦ x - xStar)
    (hRN : rangeSpace f xStar = orthComplement (nullSpace f xStar))
    (hfin : Module.finrank ℝ (nullSpace f xStar) = 1)
    (hv : vStar ∈ nullSpace f xStar) (hv1 : ‖vStar‖ = 1)
    (htwo : TwoRegularity.IsTwoRegularAt f xStar vStar)
    (hΩ : Ω =O[𝓝 xStar] fun x ↦ x - xStar) (hω : ω =O[𝓝 xStar] fun x ↦ ‖x - xStar‖ ^ 2)
    (hΩN : (fun x ↦ (nullSpace f xStar).starProjection ∘L Ω x) =O[𝓝 xStar]
      fun x ↦ ‖(rangeSpace f xStar).starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 2)
    (hωN : (fun x ↦ (nullSpace f xStar).starProjection (ω x)) =O[𝓝 xStar]
      fun x ↦ ‖x - xStar‖ * ‖(rangeSpace f xStar).starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 3)
    {q : ℝ} (hq1 : 1 / 2 < q) (hq2 : q < 1) :
    ∃ ε > 0, ∃ δ > 0, ∀ x₀ ∈ starlikeDomain xStar vStar ε δ,
      let xSeq := statePnmIter f Ω ω x₀
      xSeq = pnmIter f (fun k ↦ Ω (xSeq k)) (fun k ↦ ω (xSeq k)) x₀ ∧
      (∀ k, xSeq k ∈ starlikeDomain xStar vStar ε δ) ∧
      (∀ k, (fderiv ℝ f (xSeq k) + Ω (xSeq k)).IsInvertible) ∧
      (∀ k, ‖errorVec xStar (xSeq (k + 1))‖ ≤ q * ‖errorVec xStar (xSeq k)‖) ∧
      (∀ k, ‖errorVec xStar (xSeq k)‖ ≤ q ^ k * ‖errorVec xStar x₀‖) ∧
      Tendsto xSeq atTop (𝓝 xStar) := by
  have hRN' : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ := by
    simpa only [rangeSpace_def, orthComplement_def, nullSpace_def] using hRN
  have hΩN' : (fun x ↦ (fderiv ℝ f xStar).ker.starProjection ∘L Ω x) =O[𝓝 xStar]
      fun x ↦ ‖(fderiv ℝ f xStar).range.starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 2 := by
    simpa only [nullSpace_def, rangeSpace_def] using hΩN
  have hωN' : (fun x ↦ (fderiv ℝ f xStar).ker.starProjection (ω x)) =O[𝓝 xStar]
      fun x ↦ ‖x - xStar‖ * ‖(fderiv ℝ f xStar).range.starProjection (x - xStar)‖ +
        ‖x - xStar‖ ^ 3 := by
    simpa only [nullSpace_def, rangeSpace_def] using hωN
  obtain ⟨ε, hε, δ, hδ, hconv⟩ :=
    TwoRegularity.exists_starlikeSector_pnm_convergence_of_finrank_ker_eq_one
      hf0 hf2.contDiffAt hf'' hRN' hfin hv hv1 htwo hΩ hω hΩN' hωN' hq1 hq2
  refine ⟨ε, hε, δ, hδ, fun x₀ hx₀ ↦ ?_⟩
  have hseq_eq : statePnmIter f Ω ω x₀ =
      Nat.rec x₀ (fun _ xk ↦ xk + TwoRegularity.pnmStep f (Ω xk) (ω xk) xk) := by
    funext k
    induction k with
    | zero => rfl
    | succ k ih => simp only [statePnmIter_succ, pnmUpdateStep_def, ih]
  obtain ⟨hm, hi, hb, hpow, ht⟩ := hconv x₀ hx₀
  rw [← hseq_eq] at hm hi hb hpow ht
  exact ⟨statePnmIter_eq_pnmIter f Ω ω x₀, hm, hi, hb, hpow, ht⟩

end Section2StarlikeAndIzmailov

section Section4AssumptionsAndExpansions

variable {n : ℕ}

/-- Standing assumptions for local linear convergence in the singular $2$-regular regime, with
perturbation estimates scoped to starlike sectors around $x^*$ along $v^*$ (covering
state-dependent perturbations such as Levenberg–Marquardt where $f'(x)^T$ is invertible inside
$\hat{W}$). -/
structure PaperTwoRegularAssumptions
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar vStar : EuclideanSpace ℝ (Fin n))
    (Ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop where
  root_eq : f xStar = 0
  contDiff_two : ContDiff ℝ 2 f
  hessian_lip :
    (fun x ↦ fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) xStar) =O[𝓝 xStar]
      fun x ↦ x - xStar
  finrank_nullSpace : Module.finrank ℝ (nullSpace f xStar) = 1
  dir_mem_nullSpace : vStar ∈ nullSpace f xStar
  dir_norm : ‖vStar‖ = 1
  range_eq_orth_nullSpace : rangeSpace f xStar = orthComplement (nullSpace f xStar)
  twoRegular : TwoRegularity.IsTwoRegularAt f xStar vStar
  pertOp_bigO :
    ∃ ε > 0, ∃ δ > 0, Ω =O[𝓝[starlikeDomain xStar vStar ε δ] xStar] fun x ↦ x - xStar
  pertOp_null_sector :
    ∀ Δ > 0, ∃ ε > 0, ∃ δ > 0, ∀ x ∈ starlikeDomain xStar vStar ε δ,
      ‖(nullSpace f xStar).starProjection ∘L Ω x‖ ≤ Δ * ‖x - xStar‖
  pertRhs_bigO :
    ∃ ε > 0, ∃ δ > 0, ω =O[𝓝[starlikeDomain xStar vStar ε δ] xStar] fun x ↦ ‖x - xStar‖ ^ 2
  pertOp_null_bigO :
    ∃ ε > 0, ∃ δ > 0,
      (fun x ↦ (nullSpace f xStar).starProjection ∘L Ω x) =O[𝓝[starlikeDomain xStar vStar ε δ]
        xStar] fun x ↦ ‖(rangeSpace f xStar).starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 2
  pertRhs_null_bigO :
    ∃ ε > 0, ∃ δ > 0,
      (fun x ↦ (nullSpace f xStar).starProjection (ω x)) =O[𝓝[starlikeDomain xStar vStar ε δ]
        xStar] fun x ↦
          ‖x - xStar‖ * ‖(rangeSpace f xStar).starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 3

/-- Helper constructor deriving the sector estimate `pertOp_null_sector` automatically from
starlike-sector-scoped `pertOp_null_bigO` and `range_eq_orth_nullSpace`. -/
theorem PaperTwoRegularAssumptions.of_null_bigO_within
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar vStar : EuclideanSpace ℝ (Fin n)}
    {Ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (root_eq : f xStar = 0)
    (contDiff_two : ContDiff ℝ 2 f)
    (hessian_lip :
      (fun x ↦ fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) xStar) =O[𝓝 xStar]
        fun x ↦ x - xStar)
    (finrank_nullSpace : Module.finrank ℝ (nullSpace f xStar) = 1)
    (dir_mem_nullSpace : vStar ∈ nullSpace f xStar)
    (dir_norm : ‖vStar‖ = 1)
    (range_eq_orth_nullSpace : rangeSpace f xStar = orthComplement (nullSpace f xStar))
    (twoRegular : TwoRegularity.IsTwoRegularAt f xStar vStar)
    (pertOp_bigO :
      ∃ ε > 0, ∃ δ > 0, Ω =O[𝓝[starlikeDomain xStar vStar ε δ] xStar] fun x ↦ x - xStar)
    (pertRhs_bigO :
      ∃ ε > 0, ∃ δ > 0, ω =O[𝓝[starlikeDomain xStar vStar ε δ] xStar] fun x ↦ ‖x - xStar‖ ^ 2)
    (pertOp_null_bigO :
      ∃ ε > 0, ∃ δ > 0,
        (fun x ↦ (nullSpace f xStar).starProjection ∘L Ω x) =O[𝓝[starlikeDomain xStar vStar ε δ]
          xStar] fun x ↦ ‖(rangeSpace f xStar).starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 2)
    (pertRhs_null_bigO :
      ∃ ε > 0, ∃ δ > 0,
        (fun x ↦ (nullSpace f xStar).starProjection (ω x)) =O[𝓝[starlikeDomain xStar vStar ε δ]
          xStar] fun x ↦
            ‖x - xStar‖ * ‖(rangeSpace f xStar).starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 3) :
    PaperTwoRegularAssumptions f xStar vStar Ω ω where
  root_eq := root_eq
  contDiff_two := contDiff_two
  hessian_lip := hessian_lip
  finrank_nullSpace := finrank_nullSpace
  dir_mem_nullSpace := dir_mem_nullSpace
  dir_norm := dir_norm
  range_eq_orth_nullSpace := range_eq_orth_nullSpace
  twoRegular := twoRegular
  pertOp_bigO := pertOp_bigO
  pertOp_null_sector := by
    intro Δ hΔ
    have hRN' : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ := by
      simpa only [rangeSpace_def, orthComplement_def, nullSpace_def] using range_eq_orth_nullSpace
    obtain ⟨ε₁, hε₁, δ₁, hδ₁, hO₁⟩ := pertOp_null_bigO
    obtain ⟨C₀, hC₀⟩ := hO₁.bound
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC₀
    obtain ⟨r₀, hr₀, hr₀_ball⟩ := hC₀
    let C := max C₀ 1
    have hC_pos : 0 < C := by positivity
    let δ := min δ₁ (Δ / (2 * C))
    let ε := min ε₁ (min r₀ (Δ / (2 * C)))
    refine ⟨ε, lt_min hε₁ (lt_min hr₀ (by positivity)), δ, lt_min hδ₁ (by positivity),
      fun x hx ↦ ?_⟩
    have hball : dist x xStar < r₀ :=
      (dist_eq_norm x xStar ▸ hx.2.1).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hx₁ : x ∈ starlikeDomain xStar vStar ε₁ δ₁ :=
      TwoRegularity.starlikeSector_mono (min_le_left _ _) (min_le_left _ _) hx
    have hbound := hr₀_ball hball hx₁
    simp only [Real.norm_eq_abs] at hbound
    have hnonneg : 0 ≤ ‖(rangeSpace f xStar).starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 2 := by
      positivity
    rw [abs_of_nonneg hnonneg] at hbound
    have hPR : ‖(rangeSpace f xStar).starProjection (x - xStar)‖ < δ * ‖x - xStar‖ := by
      simpa only [rangeSpace_def] using
        TwoRegularity.norm_starProjection_range_lt_of_mem_starlikeSector hRN' dir_mem_nullSpace hx
    have he_sq : ‖x - xStar‖ ^ 2 ≤ ε * ‖x - xStar‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hx.2.1.le (norm_nonneg _)
    calc ‖(nullSpace f xStar).starProjection ∘L Ω x‖
        ≤ C₀ * (‖(rangeSpace f xStar).starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 2) := hbound
      _ ≤ C * (δ * ‖x - xStar‖ + ε * ‖x - xStar‖) := by
          gcongr
          exact le_max_left _ _
      _ ≤ C * (Δ / (2 * C) * ‖x - xStar‖ + Δ / (2 * C) * ‖x - xStar‖) := by
          gcongr
          · exact min_le_right _ _
          · exact (min_le_right _ _).trans (min_le_right _ _)
      _ = Δ * ‖x - xStar‖ := by field_simp [hC_pos.ne']; ring
  pertRhs_bigO := pertRhs_bigO
  pertOp_null_bigO := pertOp_null_bigO
  pertRhs_null_bigO := pertRhs_null_bigO

/-- Helper constructor deriving `PaperTwoRegularAssumptions` from full-neighborhood `𝓝 xStar`
perturbation estimates. -/
theorem PaperTwoRegularAssumptions.of_null_bigO
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar vStar : EuclideanSpace ℝ (Fin n)}
    {Ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (root_eq : f xStar = 0)
    (contDiff_two : ContDiff ℝ 2 f)
    (hessian_lip :
      (fun x ↦ fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) xStar) =O[𝓝 xStar]
        fun x ↦ x - xStar)
    (finrank_nullSpace : Module.finrank ℝ (nullSpace f xStar) = 1)
    (dir_mem_nullSpace : vStar ∈ nullSpace f xStar)
    (dir_norm : ‖vStar‖ = 1)
    (range_eq_orth_nullSpace : rangeSpace f xStar = orthComplement (nullSpace f xStar))
    (twoRegular : TwoRegularity.IsTwoRegularAt f xStar vStar)
    (pertOp_bigO : Ω =O[𝓝 xStar] fun x ↦ x - xStar)
    (pertRhs_bigO : ω =O[𝓝 xStar] fun x ↦ ‖x - xStar‖ ^ 2)
    (pertOp_null_bigO :
      (fun x ↦ (nullSpace f xStar).starProjection ∘L Ω x) =O[𝓝 xStar]
        fun x ↦ ‖(rangeSpace f xStar).starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 2)
    (pertRhs_null_bigO :
      (fun x ↦ (nullSpace f xStar).starProjection (ω x)) =O[𝓝 xStar]
        fun x ↦ ‖x - xStar‖ * ‖(rangeSpace f xStar).starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 3) :
    PaperTwoRegularAssumptions f xStar vStar Ω ω :=
  PaperTwoRegularAssumptions.of_null_bigO_within root_eq contDiff_two hessian_lip
    finrank_nullSpace dir_mem_nullSpace dir_norm range_eq_orth_nullSpace twoRegular
    ⟨1, one_pos, 1, one_pos, pertOp_bigO.mono nhdsWithin_le_nhds⟩
    ⟨1, one_pos, 1, one_pos, pertRhs_bigO.mono nhdsWithin_le_nhds⟩
    ⟨1, one_pos, 1, one_pos, pertOp_null_bigO.mono nhdsWithin_le_nhds⟩
    ⟨1, one_pos, 1, one_pos, pertRhs_null_bigO.mono nhdsWithin_le_nhds⟩

/-- Concrete non-vacuity witness for `PaperTwoRegularAssumptions` on `EuclideanSpace ℝ (Fin 2)`
using `TwoRegularity.twoRegWitnessPos` at `0` along `e₂` with `Ω = 0` and `ω = 0`. -/
theorem exists_paperTwoRegularAssumptions_witness :
    PaperTwoRegularAssumptions TwoRegularity.twoRegWitnessPos 0
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 0 := by
  obtain ⟨hf0, hcd, hRN, hfin, hv_mem, he1_norm, htwo, _⟩ :=
    TwoRegularity.twoRegWitnessPos_pnm_witness
  have hf'' : (fun x ↦ fderiv ℝ (fderiv ℝ TwoRegularity.twoRegWitnessPos) x -
      fderiv ℝ (fderiv ℝ TwoRegularity.twoRegWitnessPos) 0) =O[𝓝 0] fun x ↦ x - 0 := by
    have hcd1 : ContDiff ℝ ⊤ (fderiv ℝ TwoRegularity.twoRegWitnessPos) :=
      hcd.fderiv_right (m := ⊤) (by simp)
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ TwoRegularity.twoRegWitnessPos)) 0 :=
      ((hcd1.contDiffAt (x := 0)).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    exact DifferentiableAt.isBigO_sub hdiff
  refine PaperTwoRegularAssumptions.of_null_bigO hf0 (hcd.of_le (by norm_num)) hf''
    hfin hv_mem he1_norm hRN htwo (Asymptotics.isBigO_zero _ _) (Asymptotics.isBigO_zero _ _) ?_ ?_
  · simpa only [Pi.zero_apply, ContinuousLinearMap.comp_zero] using Asymptotics.isBigO_zero _ _
  · simpa only [Pi.zero_apply, map_zero] using Asymptotics.isBigO_zero _ _

/-- Perturbed Newton null-space and range error expansions on a nonempty starlike domain under
`PaperTwoRegularAssumptions`. -/
theorem pnm_error_decomposition
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar vStar : EuclideanSpace ℝ (Fin n)}
    {Ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hassump : PaperTwoRegularAssumptions f xStar vStar Ω ω) :
    ∃ ε > 0, ∃ δ > 0, ∃ K_B > 0, ∃ K_C > 0,
      (starlikeDomain xStar vStar ε δ).Nonempty ∧
      ∀ x ∈ starlikeDomain xStar vStar ε δ,
        let e := errorVec xStar x
        let w := pnmUpdateStep f (Ω x) (ω x) x
        let R := rangeSpace f xStar
        let N := nullSpace f xStar
        let B := N.starProjection (x + w - xStar) - (1 / 2 : ℝ) • N.starProjection e
        let C := R.starProjection (x + w - xStar)
        (fderiv ℝ f x + Ω x).IsInvertible ∧
        R.starProjection B = 0 ∧
        N.starProjection C = 0 ∧
        ‖B‖ ≤ K_B * (‖R.starProjection e‖ + ‖e‖ ^ 2) ∧
        ‖C‖ ≤ K_C * ‖e‖ ^ 2 ∧
        x + w - xStar = (1 / 2 : ℝ) • N.starProjection e + B + C ∧
        w = -(1 / 2 : ℝ) • N.starProjection e + (B - R.starProjection e) + C := by
  have hRN' : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ := by
    simpa only [rangeSpace_def, orthComplement_def, nullSpace_def] using
      hassump.range_eq_orth_nullSpace
  obtain ⟨_, _, hPR_add_PN, hPR_PN, hPN_PR, _, _, _, _⟩ :=
    TwoRegularity.starProjection_splitting_of_range_eq_ker_orthogonal hRN'
  obtain ⟨εBar, hεBar, δBar, hδBar, C₀, hC₀, C₁, hC₁, C₂, hC₂, C₃, hC₃, C₄, hC₄, -, hIz⟩ :=
    izmailov_lemma1_within hassump.root_eq hassump.contDiff_two hassump.hessian_lip
      hassump.range_eq_orth_nullSpace hassump.dir_norm hassump.twoRegular
      hassump.pertOp_bigO hassump.pertOp_null_sector hassump.pertRhs_bigO
  obtain ⟨ε₁, hε₁, δ₁, hδ₁, hO₁⟩ := hassump.pertOp_null_bigO
  obtain ⟨M₁₀, hM₁₀⟩ := hO₁.bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hM₁₀
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := hM₁₀
  obtain ⟨ε₂, hε₂, δ₂, hδ₂, hO₂⟩ := hassump.pertRhs_null_bigO
  obtain ⟨M₂₀, hM₂₀⟩ := hO₂.bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hM₂₀
  obtain ⟨r₂, hr₂, hr₂_ball⟩ := hM₂₀
  let M₁ := max M₁₀ 0
  let M₂ := max M₂₀ 0
  let ε := min εBar (min (min ε₁ ε₂) (min r₁ r₂))
  let δ := min δBar (min δ₁ δ₂)
  have hε : 0 < ε := lt_min hεBar (lt_min (lt_min hε₁ hε₂) (lt_min hr₁ hr₂))
  have hδ : 0 < δ := lt_min hδBar (lt_min hδ₁ hδ₂)
  let K_B := C₁ + C₂ * M₂ + C₃ * M₁ + C₄
  have hKB : 0 < K_B := by positivity
  refine ⟨ε, hε, δ, hδ, K_B, hKB, C₀, hC₀,
    TwoRegularity.starlikeSector_nonempty hassump.dir_norm hε hδ, fun x hx ↦ ?_⟩
  have hxBar : x ∈ starlikeDomain xStar vStar εBar δBar :=
    TwoRegularity.starlikeSector_mono (min_le_left _ _) (min_le_left _ _) hx
  have hxSec1 : x ∈ starlikeDomain xStar vStar ε₁ δ₁ :=
    TwoRegularity.starlikeSector_mono ((min_le_right _ _).trans ((min_le_left _ _).trans
      (min_le_left _ _))) ((min_le_right _ _).trans (min_le_left _ _)) hx
  have hxSec2 : x ∈ starlikeDomain xStar vStar ε₂ δ₂ :=
    TwoRegularity.starlikeSector_mono ((min_le_right _ _).trans ((min_le_left _ _).trans
      (min_le_right _ _))) ((min_le_right _ _).trans (min_le_right _ _)) hx
  obtain ⟨hinv, _, hR_bd, hN_bd⟩ := hIz x hxBar
  have hx_r₁ : dist x xStar < r₁ :=
    (dist_eq_norm x xStar ▸ hx.2.1).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hx_r₂ : dist x xStar < r₂ :=
    (dist_eq_norm x xStar ▸ hx.2.1).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  set e := errorVec xStar x
  set w := pnmUpdateStep f (Ω x) (ω x) x
  set R := rangeSpace f xStar
  set N := nullSpace f xStar
  set B := N.starProjection (x + w - xStar) - (1 / 2 : ℝ) • N.starProjection e
  set C := R.starProjection (x + w - xStar)
  have hΩN_bd : ‖N.starProjection ∘L Ω x‖ ≤ M₁ * (‖R.starProjection e‖ + ‖e‖ ^ 2) := by
    have hb := hr₁_ball hx_r₁ hxSec1
    simp only [Real.norm_eq_abs] at hb
    rw [abs_of_nonneg (by positivity)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hωN_bd : ‖N.starProjection (ω x)‖ ≤
      M₂ * (‖e‖ * ‖R.starProjection e‖ + ‖e‖ ^ 3) := by
    have hb := hr₂_ball hx_r₂ hxSec2
    simp only [Real.norm_eq_abs] at hb
    rw [abs_of_nonneg (by positivity)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have he_ne : ‖e‖ ≠ 0 := (norm_pos_iff.mpr (sub_ne_zero.mpr hx.1)).ne'
  have hωN_inv : ‖e‖⁻¹ * ‖N.starProjection (ω x)‖ ≤ M₂ * (‖R.starProjection e‖ + ‖e‖ ^ 2) := by
    calc ‖e‖⁻¹ * ‖N.starProjection (ω x)‖
        ≤ ‖e‖⁻¹ * (M₂ * (‖e‖ * ‖R.starProjection e‖ + ‖e‖ ^ 3)) :=
          mul_le_mul_of_nonneg_left hωN_bd (inv_nonneg.mpr (norm_nonneg _))
      _ = M₂ * ((‖e‖⁻¹ * ‖e‖) * ‖R.starProjection e‖ + (‖e‖⁻¹ * ‖e‖) * ‖e‖ ^ 2) := by ring
      _ = M₂ * (‖R.starProjection e‖ + ‖e‖ ^ 2) := by rw [inv_mul_cancel₀ he_ne]; ring
  have hB_bd : ‖B‖ ≤ K_B * (‖R.starProjection e‖ + ‖e‖ ^ 2) := by
    calc ‖B‖ ≤ C₁ * ‖R.starProjection e‖ + C₂ * (‖e‖⁻¹ * ‖N.starProjection (ω x)‖) +
          C₃ * ‖N.starProjection ∘L Ω x‖ + C₄ * ‖e‖ ^ 2 := hN_bd
      _ ≤ C₁ * ‖R.starProjection e‖ + C₂ * (M₂ * (‖R.starProjection e‖ + ‖e‖ ^ 2)) +
          C₃ * (M₁ * (‖R.starProjection e‖ + ‖e‖ ^ 2)) + C₄ * ‖e‖ ^ 2 := by gcongr
      _ ≤ K_B * (‖R.starProjection e‖ + ‖e‖ ^ 2) := by
          have : 0 ≤ C₁ * ‖e‖ ^ 2 := by positivity
          have : 0 ≤ C₄ * ‖R.starProjection e‖ := by positivity
          dsimp only [K_B]; linarith
  have hB_mem : B ∈ N := N.sub_mem (N.starProjection_apply_mem _)
    (N.smul_mem _ (N.starProjection_apply_mem _))
  have hPR_B : R.starProjection B = 0 := by
    have hB_eq : (fderiv ℝ f xStar).ker.starProjection B = B :=
      Submodule.starProjection_eq_self_iff.mpr hB_mem
    have hcomp := DFunLike.congr_fun hPR_PN B
    change (fderiv ℝ f xStar).range.starProjection B = 0
    rw [← hB_eq]
    simpa only [ContinuousLinearMap.comp_apply, zero_apply] using hcomp
  have hPN_C : N.starProjection C = 0 := by
    have hcomp := DFunLike.congr_fun hPN_PR (x + w - xStar)
    change (fderiv ℝ f xStar).ker.starProjection ((fderiv ℝ f xStar).range.starProjection _) = 0
    simpa only [ContinuousLinearMap.comp_apply, zero_apply] using hcomp
  have hsplit : ∀ u : EuclideanSpace ℝ (Fin n), R.starProjection u + N.starProjection u = u := by
    intro u
    have h := DFunLike.congr_fun hPR_add_PN u
    change (fderiv ℝ f xStar).range.starProjection u +
      (fderiv ℝ f xStar).ker.starProjection u = u
    simpa only [add_apply, ContinuousLinearMap.id_apply] using h
  have hexp1 : x + w - xStar = (1 / 2 : ℝ) • N.starProjection e + B + C := by
    calc x + w - xStar = R.starProjection (x + w - xStar) + N.starProjection (x + w - xStar) :=
          (hsplit _).symm
      _ = (1 / 2 : ℝ) • N.starProjection e + B + C := by dsimp only [B, C]; abel
  have hexp2 : w = -(1 / 2 : ℝ) • N.starProjection e + (B - R.starProjection e) + C := by
    calc w = (x + w - xStar) - e := by simp only [e, errorVec_def]; abel
      _ = ((1 / 2 : ℝ) • N.starProjection e + B + C) -
          (R.starProjection e + N.starProjection e) := by
          rw [hexp1, hsplit e]
      _ = -(1 / 2 : ℝ) • N.starProjection e + (B - R.starProjection e) + C := by module
  exact ⟨hinv, hPR_B, hPN_C, hB_bd, hR_bd, hexp1, hexp2⟩

end Section4AssumptionsAndExpansions

section Erratum1Counterexample

/-- Auxiliary 1D quadratic map $x \mapsto \frac{1}{2} x^2$ on $\mathbb{R}^1$ used in the Erratum 1
counterexamples. -/
noncomputable def halfSq1D (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  ((1 / 2 : ℝ) * (x 0) ^ 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

theorem halfSq1D_def (x : EuclideanSpace ℝ (Fin 1)) :
    halfSq1D x = ((1 / 2 : ℝ) * (x 0) ^ 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := rfl

private lemma halfSq1D_hasFDerivAt (x : EuclideanSpace ℝ (Fin 1)) :
    let e0 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    HasFDerivAt halfSq1D ((x 0 • p0).smulRight e0) x := by
  intro e0 p0
  have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ p0 z) p0 x := p0.hasFDerivAt
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 ^ 2) ((2 * x 0) • p0) x := by
    have h := hp0.mul hp0
    have hf : ((fun z : EuclideanSpace ℝ (Fin 1) ↦ p0 z) * fun z ↦ p0 z) = fun z ↦ z 0 ^ 2 := by
      ext z; simp [p0, pow_two]
    have hl : p0 x • p0 + p0 x • p0 = (2 * x 0) • p0 := by ext u; simp [p0]; ring
    rwa [hf, hl] at h
  have hhalf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * z 0 ^ 2)
      (x 0 • p0) x := by
    have hsm := hsq.const_mul (1 / 2 : ℝ)
    have hf : (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * z 0 ^ 2) =
        fun z ↦ (1 / 2 : ℝ) * z 0 ^ 2 := rfl
    have hl : ((1 / 2 : ℝ) • ((2 * x 0) • p0)) = x 0 • p0 := by ext u; simp [smul_smul]
    rwa [hf, hl] at hsm
  exact hhalf.smul_const e0

private lemma halfSq1D_fderiv (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ halfSq1D x =
      ((x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0)).smulRight
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
  (halfSq1D_hasFDerivAt x).fderiv

private lemma halfSq1D_assumptions :
    PaperTwoRegularAssumptions halfSq1D 0 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 0 := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hf0 : halfSq1D 0 = 0 := by simp [halfSq1D]
  have hcd : ContDiff ℝ ⊤ halfSq1D :=
    (((p0.contDiff.pow 2).const_smul (1 / 2 : ℝ)).smul contDiff_const)
  have hf'0 : fderiv ℝ halfSq1D 0 = 0 := by
    rw [halfSq1D_fderiv]; ext u i; fin_cases i; simp
  have hker : nullSpace halfSq1D 0 = ⊤ := by
    rw [nullSpace_def, hf'0]; exact LinearMap.ker_zero
  have hrange : rangeSpace halfSq1D 0 = ⊥ := by
    rw [rangeSpace_def, hf'0]; exact LinearMap.range_zero
  have hRN : rangeSpace halfSq1D 0 = orthComplement (nullSpace halfSq1D 0) := by
    rw [hrange, orthComplement_def, hker, Submodule.top_orthogonal_eq_bot]
  have hfin : Module.finrank ℝ (nullSpace halfSq1D 0) = 1 := by
    rw [hker, finrank_top, finrank_euclideanSpace_fin]
  have hv_mem : e0 ∈ nullSpace halfSq1D 0 := by rw [hker]; exact Submodule.mem_top
  have hf''0 : fderiv ℝ (fderiv ℝ halfSq1D) 0 e0 = p0.smulRight e0 := by
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ]
        (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
      p0.smulRight (p0.smulRight e0)
    have hfd_eq : fderiv ℝ halfSq1D = fun x ↦ L x := by
      ext x u i; rw [halfSq1D_fderiv]; fin_cases i; simp [L, p0, e0]
    have hfd2 : fderiv ℝ (fderiv ℝ halfSq1D) 0 = L := by
      rw [hfd_eq]; exact L.hasFDerivAt.fderiv
    rw [hfd2]; ext u i; fin_cases i; simp [L, p0, e0]
  have htwo : TwoRegularity.IsTwoRegularAt halfSq1D 0 e0 := by
    rw [TwoRegularity.isTwoRegularAt_iff]
    have hR_orth : (fderiv ℝ halfSq1D 0).rangeᗮ = ⊤ := by
      rw [hf'0]
      change (0 : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)).rangeᗮ = ⊤
      rw [LinearMap.range_zero, Submodule.bot_orthogonal_eq_top]
    have hT_eq : fderiv ℝ halfSq1D 0 +
        (fderiv ℝ halfSq1D 0).rangeᗮ.starProjection ∘L fderiv ℝ (fderiv ℝ halfSq1D) 0 e0 =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      ext u i
      have hmem : (p0.smulRight e0) u ∈ (fderiv ℝ halfSq1D 0).rangeᗮ := by
        rw [hR_orth]; exact Submodule.mem_top
      rw [add_apply, ContinuousLinearMap.comp_apply, hf''0,
        Submodule.starProjection_eq_self_iff.mpr hmem, hf'0, zero_apply, zero_add]
      fin_cases i; simp [p0, e0]
    rw [hT_eq]
    exact ContinuousLinearMap.IsInvertible.of_inverse (g := ContinuousLinearMap.id ℝ _)
      (by ext u; simp) (by ext u; simp)
  have hf'' : (fun x ↦ fderiv ℝ (fderiv ℝ halfSq1D) x - fderiv ℝ (fderiv ℝ halfSq1D) 0) =O[𝓝 0]
      fun x ↦ x - 0 := by
    have hcd1 : ContDiff ℝ ⊤ (fderiv ℝ halfSq1D) := hcd.fderiv_right (m := ⊤) (by simp)
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ halfSq1D)) 0 :=
      ((hcd1.contDiffAt (x := 0)).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    exact DifferentiableAt.isBigO_sub hdiff
  refine PaperTwoRegularAssumptions.of_null_bigO hf0 (hcd.of_le (by norm_num)) hf''
    hfin hv_mem he0_norm hRN htwo (Asymptotics.isBigO_zero _ _) (Asymptotics.isBigO_zero _ _) ?_ ?_
  · simpa only [Pi.zero_apply, ContinuousLinearMap.comp_zero] using Asymptotics.isBigO_zero _ _
  · simpa only [Pi.zero_apply, map_zero] using Asymptotics.isBigO_zero _ _

private lemma halfSq1D_pnmStep_smul {c : ℝ} (hc : c ≠ 0) :
    let e0 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    pnmUpdateStep halfSq1D 0 0 (c • e0) = -((c / 2) • e0) := by
  intro e0
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hinv : (fderiv ℝ halfSq1D (c • e0) + 0).IsInvertible := by
    rw [add_zero, halfSq1D_fderiv]
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := (c⁻¹ • p0).smulRight e0) ?_ ?_
    · ext u i; fin_cases i; simp [p0, e0]; field_simp [hc]
    · ext u i; fin_cases i; simp [p0, e0]; field_simp [hc]
  rw [eq_comm, pnmUpdate_iff hinv, add_zero, halfSq1D_fderiv]
  ext i; fin_cases i
  simp [halfSq1D, e0]
  ring

private lemma halfSq1D_scaled_trajectory {r t : ℝ} (hr0 : 0 < r) (ht : 0 < t) :
    let e0 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let xSeq := gammaAApNMIter halfSq1D 0 0 r (t • e0)
    let w1 := pnmUpdateStep halfSq1D 0 0 (xSeq 0)
    let w2 := pnmUpdateStep halfSq1D 0 0 (xSeq 1)
    let γ2 := gammaDepthOne w2 w1
    let θ2 := optimizationGain (fun _ : Fin 1 ↦ w2 - w1) w2 (fun _ ↦ γ2)
    xSeq 1 = (t / 2) • e0 ∧
    w1 = -((t / 2) • e0) ∧
    w2 = -((t / 4) • e0) ∧
    γ2 = -1 ∧
    θ2 = 0 ∧
    (nullSpace halfSq1D 0).starProjection (errorVec 0 (xSeq 2)) = xSeq 2 ∧
    xSeq 2 ≠ 0 := by
  intro e0 xSeq w1 w2 γ2 θ2
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hw1 : w1 = -((t / 2) • e0) := by
    dsimp only [w1, xSeq]; rw [gammaAApNMIter_zero]; exact halfSq1D_pnmStep_smul ht.ne'
  have hx1 : xSeq 1 = (t / 2) • e0 := by
    dsimp only [xSeq]; rw [gammaAApNMIter_one]
    change t • e0 + w1 = (t / 2) • e0
    rw [hw1, ← neg_smul, ← add_smul]; congr 1; ring
  have hw2 : w2 = -((t / 4) • e0) := by
    dsimp only [w2]; rw [hx1, halfSq1D_pnmStep_smul (half_pos ht).ne']
    congr 2; ring
  have hdiff : w2 - w1 = (t / 4) • e0 := by
    rw [hw2, hw1, ← neg_smul, ← neg_smul, ← sub_smul]; congr 1; ring
  have hγ2 : γ2 = -1 := by
    dsimp only [γ2]; rw [gammaDepthOne_def, hdiff, hw2, ← neg_smul, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, he0_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < t / 4), he0_norm, mul_one]
    have ht_ne : (t / 4) ^ 2 ≠ 0 := (sq_pos_of_pos (by positivity)).ne'
    calc (t / 4) * (-(t / 4) * 1 ^ 2) / (t / 4) ^ 2 = -((t / 4) ^ 2) / (t / 4) ^ 2 := by ring
      _ = -1 := by rw [neg_div, div_self ht_ne]
  have hθ2 : θ2 = 0 := by
    dsimp only [θ2]; rw [optimizationGain_def, aaLinearComb_def, Fin.sum_univ_one, hγ2, hdiff, hw2]
    have hsub : -((t / 4) • e0) - (-1 : ℝ) • ((t / 4) • e0) = 0 := by module
    rw [hsub, norm_zero, zero_div]
  have hker : nullSpace halfSq1D 0 = ⊤ := by
    rw [nullSpace_def, halfSq1D_fderiv]
    have h0 : ((0 : EuclideanSpace ℝ (Fin 1)) 0 •
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).smulRight e0 = 0 := by
      ext u i; fin_cases i; simp
    rw [h0]
    exact LinearMap.ker_zero
  have hPN_x2 : (nullSpace halfSq1D 0).starProjection (errorVec 0 (xSeq 2)) = xSeq 2 := by
    rw [errorVec_def, sub_zero]
    exact Submodule.starProjection_eq_self_iff.mpr (hker ▸ Submodule.mem_top)
  have hw1_norm : ‖w1‖ = t / 2 := by
    rw [hw1, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos ht), he0_norm, mul_one]
  have hw2_norm : ‖w2‖ = t / 4 := by
    rw [hw2, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he0_norm, mul_one]
  have hη2 : ‖w2‖ / ‖w1‖ = 1 / 2 := by
    rw [hw2_norm, hw1_norm]; field_simp [ht.ne']; ring
  set β := min (1 / 2 : ℝ) r * (1 / 2 : ℝ)
  have hβ_pos : 0 < β := mul_pos (lt_min (by norm_num) hr0) (by norm_num)
  have hβ_le : β ≤ 1 / 4 := by
    have hm : min (1 / 2 : ℝ) r ≤ 1 / 2 := min_le_left _ _
    dsimp only [β]
    nlinarith
  have hlam : adaptiveGammaSafeguarding γ2 w2 w1 r = β / (1 - β) := by
    rw [adaptiveGammaSafeguarding_def, hη2, hγ2, adaptiveGamma_def, adaptiveGammaPow_def]
    have hnot : ¬ ((-1 : ℝ) = 0 ∨ (1 : ℝ) ≤ -1) := by norm_num
    have hcond : |(-1 : ℝ)| / |1 - (-1 : ℝ)| > β := by norm_num at *; linarith
    have hsgn : (if (0 : ℝ) < -1 then (1 : ℝ) else -1) = -1 := ite_eq_right (by norm_num)
    have hβ_eq : min (1 / 2 : ℝ) r * (1 / 2 : ℝ) ^ ((2 : ℝ) - 1) = β := by
      dsimp only [β]; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rw [hβ_eq, ite_eq_right hnot, ite_eq_left hcond, hsgn,
      show (-1 : ℝ) * (β + -1) = 1 - β by ring]
  have hx2_eq : xSeq 2 = (t * (1 - 2 * β) / (4 * (1 - β))) • e0 := by
    dsimp only [xSeq]
    rw [gammaAApNMIter_succ_succ, gammaAApNMStep_def]
    change xSeq 1 + w2 - (adaptiveGammaSafeguarding γ2 w2 w1 r * γ2) •
      (xSeq 1 - xSeq 0 + w2 - w1) = _
    have hx0 : xSeq 0 = t • e0 := rfl
    rw [hlam, hγ2, hx1, hx0, hw2, hw1]
    have hid : (t / 2) • e0 + -((t / 4) • e0) - (β / (1 - β) * -1) •
        ((t / 2) • e0 - t • e0 + -((t / 4) • e0) - -((t / 2) • e0)) =
        ((t / 2 - t / 4) - (β / (1 - β) * -1) * (t / 2 - t - t / 4 + t / 2)) • e0 := by
      module
    rw [hid]
    congr 1
    have hβ1 : 1 - β ≠ 0 := by linarith
    field_simp [hβ1]; ring
  have hx2_ne : xSeq 2 ≠ 0 := by
    rw [hx2_eq]
    intro h0
    have hcoeff : t * (1 - 2 * β) / (4 * (1 - β)) = 0 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h0
      simpa [e0] using this
    have hnum : 0 < t * (1 - 2 * β) := mul_pos ht (by linarith)
    have hden : 0 < 4 * (1 - β) := by linarith
    linarith [div_pos hnum hden]
  exact ⟨hx1, hw1, hw2, hγ2, hθ2, hPN_x2, hx2_ne⟩

/-- **Erratum 1 Disproof**: on $f(x) = \frac{1}{2} x^2$ in $\mathbb{R}^1$ with $x^* = 0$,
$v^* = 1$, $\Omega = 0$, $\omega = 0$, $r > 0$ (in particular $r \in (0, 1)$), and $x_0 = 1$,
`PaperTwoRegularAssumptions` holds, while $\gamma_2 = -1$ gives unsafeguarded optimization gain
$\theta_2 = 0$ and $P_N e_2 = x_2 \ne 0$, refuting
$\|P_N e_{k+1}\| \le \kappa \theta_{k+1} \|P_N e_k\|$ for every $\kappa \in \mathbb{R}$. -/
theorem erratum1_unsafeguarded_gain_counterexample {r : ℝ} (hr0 : 0 < r) :
    let vStar := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let xSeq := gammaAApNMIter halfSq1D 0 0 r vStar
    let w1 := pnmUpdateStep halfSq1D 0 0 (xSeq 0)
    let w2 := pnmUpdateStep halfSq1D 0 0 (xSeq 1)
    let γ2 := gammaDepthOne w2 w1
    let θ2 := optimizationGain (fun _ : Fin 1 ↦ w2 - w1) w2 (fun _ ↦ γ2)
    PaperTwoRegularAssumptions halfSq1D 0 vStar 0 0 ∧
    xSeq 1 = (1 / 2 : ℝ) • vStar ∧
    w1 = -((1 / 2 : ℝ) • vStar) ∧
    w2 = -((1 / 4 : ℝ) • vStar) ∧
    γ2 = -1 ∧
    θ2 = 0 ∧
    (nullSpace halfSq1D 0).starProjection (errorVec 0 (xSeq 2)) = xSeq 2 ∧
    xSeq 2 ≠ 0 ∧
    ∀ κ : ℝ, ¬ (‖(nullSpace halfSq1D 0).starProjection (errorVec 0 (xSeq 2))‖ ≤
      κ * θ2 * ‖(nullSpace halfSq1D 0).starProjection (errorVec 0 (xSeq 1))‖) := by
  intro vStar xSeq w1 w2 γ2 θ2
  have htraj := halfSq1D_scaled_trajectory hr0 zero_lt_one
  simp only [one_smul] at htraj
  obtain ⟨hx1, hw1, hw2, hγ2, hθ2, hPN_x2, hx2_ne⟩ := htraj
  refine ⟨halfSq1D_assumptions, hx1, hw1, hw2, hγ2, hθ2, hPN_x2, hx2_ne, fun κ hle ↦ ?_⟩
  rw [hPN_x2] at hle
  dsimp only [θ2] at hle
  rw [hθ2] at hle
  simp only [mul_zero, zero_mul] at hle
  exact hx2_ne (norm_le_zero_iff.mp hle)

/-- **Local Erratum 1 Disproof inside every starlike domain**: for every $r > 0$,
$\varepsilon > 0$, $\delta > 0$, and $\kappa \in \mathbb{R}$, there exists
$x_0 \in \mathrm{starlikeDomain}\, 0\, v^*\, \varepsilon\, \delta$ where the unsafeguarded
optimization gain vanishes ($\theta_2 = 0$) while
$\|P_N e_2\| > \kappa \theta_2 \|P_N e_1\|$. -/
theorem erratum1_unsafeguarded_gain_local_counterexample {r : ℝ} (hr0 : 0 < r)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let vStar := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    ∃ x₀ ∈ starlikeDomain 0 vStar ε δ,
      let xSeq := gammaAApNMIter halfSq1D 0 0 r x₀
      let w1 := pnmUpdateStep halfSq1D 0 0 (xSeq 0)
      let w2 := pnmUpdateStep halfSq1D 0 0 (xSeq 1)
      let γ2 := gammaDepthOne w2 w1
      let θ2 := optimizationGain (fun _ : Fin 1 ↦ w2 - w1) w2 (fun _ ↦ γ2)
      θ2 = 0 ∧
      ∀ κ : ℝ, κ * θ2 * ‖(nullSpace halfSq1D 0).starProjection (errorVec 0 (xSeq 1))‖ <
        ‖(nullSpace halfSq1D 0).starProjection (errorVec 0 (xSeq 2))‖ := by
  intro vStar
  let t := ε / 2
  have ht : 0 < t := half_pos hε
  have hv1 : ‖vStar‖ = 1 := by simp [vStar]
  refine ⟨t • vStar, ?_, ?_⟩
  · rw [mem_starlikeDomain_iff, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hv1, mul_one]
    refine ⟨?_, half_lt_self hε, ?_⟩
    · intro h0
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h0
      simp [vStar] at this; linarith
    · rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, sub_self, norm_zero]
      exact hδ
  · obtain ⟨_, _, _, _, hθ2, hPN_x2, hx2_ne⟩ := halfSq1D_scaled_trajectory hr0 ht
    refine ⟨hθ2, fun κ ↦ ?_⟩
    rw [hθ2, hPN_x2]
    simp only [mul_zero, zero_mul]
    exact norm_pos_iff.mpr hx2_ne

end Erratum1Counterexample

end Papers.arxiv_2508_12513

end
