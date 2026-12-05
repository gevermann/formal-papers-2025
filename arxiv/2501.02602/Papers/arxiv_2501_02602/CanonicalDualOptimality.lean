module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Chen and Martin Schmoll,
   "Probabilistic frames and Wasserstein distances", arXiv:2501.02602 (2025-06-16),
   https://arxiv.org/abs/2501.02602. Original paper copyright (c) 2025 Dongwei Chen and
   Martin Schmoll, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2501_02602.FiberHomeomorphism
public import Papers.arxiv_2501_02602.TransportDuals

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Canonical-Dual Wasserstein Optimality, Spectral Bounds, and Fiber-Distance Characterizations

Quadratic Wasserstein distance formulas for the canonical dual $\mu_c = (S_\mu^{-1})_\# \mu$ of a
probabilistic frame $\mu$, uniqueness of the canonical dual in $\mathcal{P}_{S_\mu^{-1}}$ and of its
deterministic dual coupling, strict transport-cost inequalities for non-canonical dual couplings,
the repaired fiber-distance bound $W_2(\nu, \mu) \ge W_2(\mathcal{P}_{S_\nu}, \mathcal{P}_{S_\mu})$
together with its exact optimal-pushforward equality criterion and positive-dimensional
non-canonical equality counterexample, spectral lower bounds for transport-dual frame matrices,
hyperplane projection comparisons and sub-unit $W_2$-optimality of $\mu_c$, and a non-degenerate
anisotropic `Fin 2` benchmark.

## Main declarations

- **Canonical-dual distance formulas & uniqueness**:
  `MeasureTheory.measureOptimalPushMatrix_canonicalDual`,
  `MeasureTheory.wasserstein_canonicalDual_sq_eq_frameBuresDist_sq`,
  `MeasureTheory.wasserstein_canonicalDual_sq_eq_trace`,
  `MeasureTheory.wasserstein_canonicalDual_eq_frameBuresDist`,
  `MeasureTheory.wasserstein_canonicalDual_left_eq_frameFiberDist`,
  `MeasureTheory.integral_norm_inv_mulVec_sub_sq_of_isMDualCoupling`,
  `MeasureTheory.isMDualCoupling_canonicalDual_iff`,
  `MeasureTheory.eq_graphPlan_iff_eq_canonicalDual_of_isMDualCoupling`,
  `MeasureTheory.probFrameMatrix_eq_inv_iff_eq_canonicalDual`,
  `MeasureTheory.mem_transportDuals_and_probFrameMatrix_eq_inv_iff`.
- **Strict coupling-cost bounds for non-canonical dual couplings**:
  `MeasureTheory.wasserstein_canonicalDual_sq_lt_integral_of_ne_canonicalDual`,
  `MeasureTheory.wasserstein_canonicalDual_sq_lt_integral_of_ne_graphPlan`,
  `MeasureTheory.frameFiberDist_sq_lt_integral_of_ne_canonicalDual`,
  `MeasureTheory.frameFiberDist_sq_lt_integral_of_ne_graphPlan`.
- **Repaired fiber-distance bound, equality criterion & counterexample**:
  `MeasureTheory.frameFiberDist_le_wasserstein_of_mem_transportDuals`,
  `MeasureTheory.wasserstein_eq_frameFiberDist_iff_of_isProbFrame`,
  `MeasureTheory.wasserstein_eq_frameFiberDist_iff_of_mem_transportDuals`,
  `MeasureTheory.symmetricParsevalFrame`,
  `MeasureTheory.isParsevalProbFrame_symmetricParsevalFrame`,
  `MeasureTheory.probFrameMatrix_symmetricParsevalFrame`,
  `MeasureTheory.canonicalDual_symmetricParsevalFrame`,
  `MeasureTheory.exists_noncanonical_transportDual_wasserstein_eq_frameFiberDist`.
- **Spectral bounds on transport-dual frame matrices**:
  `MeasureTheory.one_le_spectrum_sqrt_conj_of_mem_transportDualPairs`,
  `MeasureTheory.one_le_spectrum_mul_of_mem_transportDualPairs`,
  `MeasureTheory.exists_one_lt_spectrum_of_mem_transportDualPairs_of_probFrameMatrix_ne`,
  `MeasureTheory.exists_one_lt_spectrum_of_mem_transportDualPairs_of_ne_canonicalDual`.
- **Hyperplane comparison, sub-unit canonical-dual optimality & sharpness**:
  `MeasureTheory.wasserstein_orthoProjCompl_canonicalDual_le`,
  `MeasureTheory.wasserstein_canonicalDual_le_of_orthoProjCompl_le_one`,
  `MeasureTheory.exists_mem_transportDuals_wasserstein_lt_canonicalDual`.
- **Summary of quadratic-definite $M$-duals & anisotropic `Fin 2` benchmark**:
  `MeasureTheory.mDual_nondegeneracy_and_bijection`,
  `MeasureTheory.anisotropicProbFrameFinTwo`,
  `MeasureTheory.anisotropicProbFrameFinTwo_benchmark`.

## Source correspondence

`Wasserstein2.tex` (`arXiv:2501.02602`, lines `231–239`,
`1148–1209`):
- `231–236`: `mDual_nondegeneracy_and_bijection`.
- `236–239`, `1148–1175`: `wasserstein_canonicalDual_sq_eq_trace`,
  `wasserstein_canonicalDual_eq_frameBuresDist`, `wasserstein_canonicalDual_left_eq_frameFiberDist`,
  `probFrameMatrix_eq_inv_iff_eq_canonicalDual`, `isMDualCoupling_canonicalDual_iff`,
  `wasserstein_canonicalDual_sq_lt_integral_of_ne_canonicalDual`,
  `frameFiberDist_sq_lt_integral_of_ne_canonicalDual`,
  `frameFiberDist_le_wasserstein_of_mem_transportDuals`,
  `wasserstein_eq_frameFiberDist_iff_of_mem_transportDuals`,
  `exists_noncanonical_transportDual_wasserstein_eq_frameFiberDist`,
  `one_le_spectrum_sqrt_conj_of_mem_transportDualPairs`,
  `one_le_spectrum_mul_of_mem_transportDualPairs`,
  `exists_one_lt_spectrum_of_mem_transportDualPairs_of_probFrameMatrix_ne`,
  `exists_one_lt_spectrum_of_mem_transportDualPairs_of_ne_canonicalDual`.
- `1177–1209`: `wasserstein_orthoProjCompl_canonicalDual_le`,
  `wasserstein_canonicalDual_le_of_orthoProjCompl_le_one`,
  `exists_mem_transportDuals_wasserstein_lt_canonicalDual`,
  `anisotropicProbFrameFinTwo_benchmark`.

## Formalization notes

- On `Wasserstein2.tex:236–238` and `Wasserstein2.tex:1155`, the preprint states that for all
  transport duals $\nu$ of a probabilistic frame $\mu$, equality in
  $W_2(\nu, \mu) \ge W_2(\mathcal{P}_{S_\nu}, \mathcal{P}_{S_\mu})$ holds if and only if
  $\nu = \mu_c$ (equivalently $W_2(\nu, \mu) > W_2(\mathcal{P}_{S_\nu}, \mathcal{P}_{S_\mu})$ for
  every non-canonical dual pair). The proof on lines `1169–1171` establishes strict inequality for
  the quadratic displacement integral $\int \|x - y\|^2 \, d\gamma(x, y)$ of any non-canonical
  *dual coupling* $\gamma$ (`frameFiberDist_sq_lt_integral_of_ne_canonicalDual`), whereas
  $W_2(\nu, \mu)$ infimizes over *all* couplings in $\Gamma(\mu, \nu)$ and attains
  $W_2(\mathcal{P}_{S_\nu}, \mathcal{P}_{S_\mu})$ if and only if
  $\nu = A(S_\mu, S_\nu)_\# \mu$ (`wasserstein_eq_frameFiberDist_iff_of_mem_transportDuals`). In
  every positive dimension $n \ge 1$, the symmetric Parseval frame $\mu$ and its pushforward
  $\nu = 2_\# \mu$ form a non-canonical transport-dual pair via the mixed coupling
  $\frac{3}{4}(\mathrm{id}, 2\,\mathrm{id})_\# \mu +
   \frac{1}{4}(\mathrm{id}, -2\,\mathrm{id})_\# \mu$ while simultaneously satisfying
  $W_2(\nu, \mu) = W_2(\mathcal{P}_{S_\nu}, \mathcal{P}_{S_\mu})$ via the deterministic optimal
  coupling $(\mathrm{id}, 2\,\mathrm{id})_\# \mu$
  (`exists_noncanonical_transportDual_wasserstein_eq_frameFiberDist`).
-/

@[expose] public section

noncomputable section

open Filter Matrix _root_.MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2501_02602

namespace MeasureTheory

/-! ### 1. Canonical-Dual Distance Formulas, Uniqueness, and Strict Coupling Costs -/

section CanonicalDualOptimality
variable {n : ℕ}

private def toWasserstein (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.WassersteinSpace.mk (⟨μ, inferInstance⟩ : ProbabilityMeasure _) hμ

private lemma toWasserstein_toMeasure (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    ((toWasserstein μ hμ).toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))) = μ :=
  (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
    (ProbabilityMeasure.coe_mk _ _)

private lemma toWasserstein_mem_frameFiber (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    toWasserstein μ hμ ∈ frameFiber (probFrameMatrix μ) := by
  rw [mem_frameFiber_iff, wassersteinFrameMap_apply, toWasserstein_toMeasure]

private lemma dist_toWasserstein {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    dist (toWasserstein μ hμ) (toWasserstein ν hν) = (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  rw [TauCeti.WassersteinSpace.dist_def, toWasserstein_toMeasure, toWasserstein_toMeasure]

private lemma pos_trace_of_posSemidef_of_ne_zero {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosSemidef) (hne : D ≠ 0) : 0 < D.trace := by
  set Q := CFC.sqrt D
  have hQ : Q.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)
  have hQt : Qᵀ = Q := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hne <| by
    rw [← CFC.sqrt_mul_sqrt_self D hD.nonneg, show CFC.sqrt D = Q from rfl, h0, Matrix.mul_zero]
  have hex : ∃ i j : Fin n, Q i j ≠ 0 := by
    by_contra! hall
    exact hQ_ne (Matrix.ext hall)
  rcases hex with ⟨i₀, j₀, hij⟩
  have htr : D.trace = ∑ i : Fin n, ∑ j : Fin n, (Q i j) ^ 2 := by
    rw [← CFC.sqrt_mul_sqrt_self D hD.nonneg, show CFC.sqrt D = Q from rfl, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym : Q j i = Q i j :=
      (congrFun (congrFun hQt j) i).symm.trans (Matrix.transpose_apply Q j i)
    rw [hsym, sq]
  rw [htr]
  have hrow : (Q i₀ j₀) ^ 2 ≤ ∑ j : Fin n, (Q i₀ j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (Q i₀ j)) (Finset.mem_univ j₀)
  have hsum : (∑ j : Fin n, (Q i₀ j) ^ 2) ≤ ∑ i : Fin n, ∑ j : Fin n, (Q i j) ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (Q i j))
      (Finset.mem_univ i₀)
  exact (sq_pos_of_ne_zero hij).trans_le (hrow.trans hsum)

private lemma optimalPushMatrix_inv_self_of_posDef {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    Matrix.optimalPushMatrix S S⁻¹ = S⁻¹ := by
  let _ : Invertible S := hS.isUnit.invertible
  have hmul : S⁻¹ * S * S⁻¹ = S⁻¹ := by rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
  simpa only [hmul] using Matrix.optimalPushMatrix_mul_self_mul_of_posDef hS hS.inv.posSemidef

/-- For a probabilistic frame `μ`, the optimal linear pushforward matrix from `μ` to
`canonicalDual μ` is `(probFrameMatrix μ)⁻¹`. -/
theorem measureOptimalPushMatrix_canonicalDual {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsProbFrame μ) :
    measureOptimalPushMatrix μ (canonicalDual μ) = (probFrameMatrix μ)⁻¹ := by
  have hS : (probFrameMatrix μ).PosDef :=
    (posDef_probFrameMatrix_iff hμ.isProbabilityMeasure hμ.hasFiniteMoment).mpr hμ
  rw [canonicalDual_def]
  exact measureOptimalPushMatrix_map_of_isProbFrame hμ hS.inv.posSemidef

/-- For a probabilistic frame `μ`, the squared 2-Wasserstein distance between `μ` and
`canonicalDual μ` equals `Matrix.frameBuresDist (probFrameMatrix μ) (probFrameMatrix μ)⁻¹ ^ 2`. -/
theorem wasserstein_canonicalDual_sq_eq_frameBuresDist_sq {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsProbFrame μ) :
    (TauCeti.wassersteinEDist 2 μ (canonicalDual μ)).toReal ^ 2 =
      Matrix.frameBuresDist (probFrameMatrix μ) (probFrameMatrix μ)⁻¹ ^ 2 := by
  have heq : canonicalDual μ =
      μ.map (measureOptimalPushMatrix μ (canonicalDual μ)).toEuclideanLin := by
    rw [measureOptimalPushMatrix_canonicalDual hμ, ← canonicalDual_def]
  rw [wasserstein_sq_eq_frameBuresDist_sq_of_eq_map hμ (isProbFrame_canonicalDual hμ) heq,
    probFrameMatrix_canonicalDual hμ]

/-- Explicit trace formula `W_2(μ, μ_c)² = tr(S_μ + S_μ⁻¹ - 2 • 1)` for a probabilistic frame `μ`.
-/
theorem wasserstein_canonicalDual_sq_eq_trace {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsProbFrame μ) :
    (TauCeti.wassersteinEDist 2 μ (canonicalDual μ)).toReal ^ 2 =
      (probFrameMatrix μ + (probFrameMatrix μ)⁻¹ - (2 : ℝ) • 1).trace := by
  set S := probFrameMatrix μ
  have hS : S.PosDef :=
    (posDef_probFrameMatrix_iff hμ.isProbabilityMeasure hμ.hasFiniteMoment).mpr hμ
  let _ : Invertible S := hS.isUnit.invertible
  rw [wasserstein_canonicalDual_sq_eq_frameBuresDist_sq hμ,
    Matrix.frameBuresDist_sq_eq_trace_one_sub_sq hS hS.inv,
    optimalPushMatrix_inv_self_of_posDef hS]
  congr 1
  have hS1 : S * (1 - S⁻¹) = S - 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_inv_of_invertible]
  calc S * (1 - S⁻¹) ^ 2
      = (S * (1 - S⁻¹)) * (1 - S⁻¹) := by rw [sq, ← Matrix.mul_assoc]
    _ = (S - 1) * (1 - S⁻¹) := by rw [hS1]
    _ = (S - 1) - (S - 1) * S⁻¹ := by rw [Matrix.mul_sub, Matrix.mul_one]
    _ = (S - 1) - (1 - S⁻¹) := by
        rw [Matrix.sub_mul, Matrix.mul_inv_of_invertible, Matrix.one_mul]
    _ = S + S⁻¹ - (2 : ℝ) • 1 := by ext i j; simp; ring

/-- Exact Bures–Wasserstein distance formula `W_2(μ, μ_c) = d_W(S_μ, S_μ⁻¹)` for a probabilistic
frame `μ`. -/
theorem wasserstein_canonicalDual_eq_frameBuresDist {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsProbFrame μ) :
    (TauCeti.wassersteinEDist 2 μ (canonicalDual μ)).toReal =
      Matrix.frameBuresDist (probFrameMatrix μ) (probFrameMatrix μ)⁻¹ := by
  have hS : (probFrameMatrix μ).PosDef :=
    (posDef_probFrameMatrix_iff hμ.isProbabilityMeasure hμ.hasFiniteMoment).mpr hμ
  exact (sq_eq_sq₀ ENNReal.toReal_nonneg
    (Matrix.frameBuresDist_nonneg hS.posSemidef hS.inv.posSemidef)).mp
    (wasserstein_canonicalDual_sq_eq_frameBuresDist_sq hμ)

/-- For a probabilistic frame `μ`, `W_2(μ_c, μ) = W_2(P_{S_{μ_c}}, P_{S_μ})`. -/
theorem wasserstein_canonicalDual_left_eq_frameFiberDist {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsProbFrame μ) :
    (TauCeti.wassersteinEDist 2 (canonicalDual μ) μ).toReal =
      frameFiberDist (probFrameMatrix (canonicalDual μ)) (probFrameMatrix μ) := by
  have hS : (probFrameMatrix μ).PosDef :=
    (posDef_probFrameMatrix_iff hμ.isProbabilityMeasure hμ.hasFiniteMoment).mpr hμ
  rw [TauCeti.wassersteinEDist_comm measurable_edist,
    wasserstein_canonicalDual_eq_frameBuresDist hμ, probFrameMatrix_canonicalDual hμ,
    frameFiberDist_eq_frameBuresDist hS.inv.posSemidef hS.posSemidef,
    Matrix.frameBuresDist_comm hS.posSemidef hS.inv.posSemidef]

/-- Graph-deviation identity for any transport-dual coupling `IsMDualCoupling 1 γ μ ν`:
`∫ ‖S_μ⁻¹ x - y‖² dγ(x, y) = tr(S_ν - S_μ⁻¹)`. -/
theorem integral_norm_inv_mulVec_sub_sq_of_isMDualCoupling
    {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hγ : IsMDualCoupling 1 γ μ ν) :
    ∫ z, ‖(probFrameMatrix μ)⁻¹.toEuclideanLin z.1 - z.2‖ ^ 2 ∂γ =
      (probFrameMatrix ν - (probFrameMatrix μ)⁻¹).trace := by
  have hμ : IsProbFrame μ := (isProbFrame_of_mem_transportDualPairs ⟨γ, hγ⟩).1
  have := hγ.isProbabilityMeasure_left; have := hγ.isProbabilityMeasure_right
  set S := probFrameMatrix μ
  have hS : S.PosDef :=
    (posDef_probFrameMatrix_iff hγ.isProbabilityMeasure_left hγ.hasFiniteMoment_left).mpr hμ
  let _ : Invertible S := hS.isUnit.invertible
  have hSt : (S⁻¹)ᵀ = S⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.inv.isHermitian.eq
  have hm := secondMomentMatrix_marginals_of_isCoupling
    hγ.hasFiniteMoment_left hγ.hasFiniteMoment_right hγ.isCoupling
  have hid := ProbabilityTheory.integral_norm_mulVec_sub_sq hγ.memLp_fst hγ.memLp_snd
    S⁻¹ (1 : Matrix (Fin n) (Fin n) ℝ)
  have h1 : S⁻¹ * S⁻¹ * probFrameMatrix μ = S⁻¹ := by
    change S⁻¹ * S⁻¹ * S = S⁻¹
    rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
  simp only [Matrix.toLpLin_one, LinearMap.id_apply, hm.1, hm.2, hSt, transpose_one,
    Matrix.one_mul, Matrix.mul_one,
    ← ProbabilityTheory.crossSecondMomentMatrix_transpose γ Prod.fst Prod.snd,
    hγ.crossSecondMomentMatrix_eq] at hid
  rw [h1] at hid
  rw [hid, trace_sub]
  ring

private lemma eq_graphPlan_of_isMDualCoupling_of_trace_sub_eq_zero
    {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hγ : IsMDualCoupling 1 γ μ ν)
    (htr : (probFrameMatrix ν - (probFrameMatrix μ)⁻¹).trace = 0) :
    γ = TauCeti.graphPlan (probFrameMatrix μ)⁻¹.toEuclideanLin μ := by
  have := hγ.isProbabilityMeasure_coupling
  set A := (probFrameMatrix μ)⁻¹
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin n) × _ ↦
      ‖A.toEuclideanLin z.1 - z.2‖ ^ 2) γ :=
    ((A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hγ.memLp_fst).sub
      hγ.memLp_snd).norm.integrable_sq
  have h0 : ∫ z, ‖A.toEuclideanLin z.1 - z.2‖ ^ 2 ∂γ = 0 := by
    rw [integral_norm_inv_mulVec_sub_sq_of_isMDualCoupling hγ, htr]
  have hae : (id : EuclideanSpace ℝ (Fin n) × _ → _) =ᵐ[γ]
      ((fun x ↦ (x, A.toEuclideanLin x)) ∘ Prod.fst) := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp h0] with z hz
    have hsub : A.toEuclideanLin z.1 = z.2 :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
    exact Prod.ext rfl hsub.symm
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x, A.toEuclideanLin x)) :=
    measurable_id.prodMk A.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  calc γ = γ.map id := Measure.map_id.symm
    _ = γ.map ((fun x ↦ (x, A.toEuclideanLin x)) ∘ Prod.fst) := Measure.map_congr hae
    _ = (γ.map Prod.fst).map (fun x ↦ (x, A.toEuclideanLin x)) :=
        (Measure.map_map hmeas measurable_fst).symm
    _ = TauCeti.graphPlan A.toEuclideanLin μ := by
        rw [hγ.isCoupling.measurePreserving_fst.map_eq, TauCeti.graphPlan_def]

/-- Uniqueness of the canonical dual coupling: for a probabilistic frame `μ`, a measure `γ` is a
transport-dual coupling between `μ` and `canonicalDual μ` if and only if `γ` is the deterministic
graph plan of `(probFrameMatrix μ)⁻¹.toEuclideanLin`. -/
theorem isMDualCoupling_canonicalDual_iff {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hμ : IsProbFrame μ) :
    IsMDualCoupling 1 γ μ (canonicalDual μ) ↔
      γ = TauCeti.graphPlan (probFrameMatrix μ)⁻¹.toEuclideanLin μ := by
  refine ⟨fun hγ ↦ eq_graphPlan_of_isMDualCoupling_of_trace_sub_eq_zero hγ ?_,
    fun h ↦ h ▸ isMDualCoupling_graphPlan_canonicalDual hμ⟩
  rw [probFrameMatrix_canonicalDual hμ, sub_self, trace_zero]

/-- For any transport-dual coupling `hγ : IsMDualCoupling 1 γ μ ν`, `γ` equals the canonical graph
plan if and only if `ν = canonicalDual μ`. -/
theorem eq_graphPlan_iff_eq_canonicalDual_of_isMDualCoupling
    {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hγ : IsMDualCoupling 1 γ μ ν) :
    γ = TauCeti.graphPlan (probFrameMatrix μ)⁻¹.toEuclideanLin μ ↔ ν = canonicalDual μ := by
  have hμ : IsProbFrame μ := (isProbFrame_of_mem_transportDualPairs ⟨γ, hγ⟩).1
  refine ⟨fun h ↦ ?_, fun h ↦ (isMDualCoupling_canonicalDual_iff hμ).mp (h ▸ hγ)⟩
  have h1 := hγ.isCoupling.measurePreserving_snd.map_eq
  have h2 := (isMDualCoupling_graphPlan_canonicalDual hμ).isCoupling.measurePreserving_snd.map_eq
  exact h1.symm.trans (h ▸ h2)

/-- Uniqueness of the canonical dual in `frameFiber (probFrameMatrix μ)⁻¹`: among transport duals
`ν ∈ transportDuals μ`, `probFrameMatrix ν = (probFrameMatrix μ)⁻¹` holds if and only if
`ν = canonicalDual μ`. -/
theorem probFrameMatrix_eq_inv_iff_eq_canonicalDual
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : ν ∈ transportDuals μ) :
    probFrameMatrix ν = (probFrameMatrix μ)⁻¹ ↔ ν = canonicalDual μ := by
  have hμ : IsProbFrame μ := (isProbFrame_of_mem_transportDualPairs hν).1
  refine ⟨fun hmat ↦ ?_, fun h ↦ h ▸ probFrameMatrix_canonicalDual hμ⟩
  obtain ⟨γ, hγ⟩ := hν
  have hγ_eq := eq_graphPlan_of_isMDualCoupling_of_trace_sub_eq_zero hγ
    (by rw [hmat, sub_self, trace_zero])
  exact (eq_graphPlan_iff_eq_canonicalDual_of_isMDualCoupling hγ).mp hγ_eq

/-- Joint characterization of `canonicalDual μ` for a probabilistic frame `μ`: `ν` is a transport
dual of `μ` with frame matrix `(probFrameMatrix μ)⁻¹` if and only if `ν = canonicalDual μ`. -/
theorem mem_transportDuals_and_probFrameMatrix_eq_inv_iff
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsProbFrame μ) :
    ν ∈ transportDuals μ ∧ probFrameMatrix ν = (probFrameMatrix μ)⁻¹ ↔ ν = canonicalDual μ :=
  ⟨fun ⟨hν, hmat⟩ ↦ (probFrameMatrix_eq_inv_iff_eq_canonicalDual hν).mp hmat,
   fun h ↦ h ▸ ⟨canonicalDual_mem_transportDuals hμ, probFrameMatrix_canonicalDual hμ⟩⟩

/-- Strict quadratic transport-cost inequality `W_2(μ, μ_c)² < ∫ ‖x - y‖² dγ` for every
transport-dual coupling `γ` whose second marginal `ν` is not `canonicalDual μ`. -/
theorem wasserstein_canonicalDual_sq_lt_integral_of_ne_canonicalDual
    {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hγ : IsMDualCoupling 1 γ μ ν)
    (hne : ν ≠ canonicalDual μ) :
    (TauCeti.wassersteinEDist 2 μ (canonicalDual μ)).toReal ^ 2 < ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ := by
  have hμ : IsProbFrame μ := (isProbFrame_of_mem_transportDualPairs ⟨γ, hγ⟩).1
  have hmat_ne : probFrameMatrix ν ≠ (probFrameMatrix μ)⁻¹ := fun hmat ↦
    hne ((probFrameMatrix_eq_inv_iff_eq_canonicalDual ⟨γ, hγ⟩).mp hmat)
  have hpsd : (probFrameMatrix ν - (probFrameMatrix μ)⁻¹).PosSemidef :=
    posSemidef_probFrameMatrix_sub_inv_of_mem_transportDualPairs ⟨γ, hγ⟩
  have htr_pos : 0 < (probFrameMatrix ν - (probFrameMatrix μ)⁻¹).trace :=
    pos_trace_of_posSemidef_of_ne_zero hpsd (sub_ne_zero.mpr hmat_ne)
  rw [trace_sub] at htr_pos
  rw [wasserstein_canonicalDual_sq_eq_trace hμ, hγ.integral_norm_sub_sq, trace_sub, trace_add,
    trace_smul, smul_eq_mul]
  linarith

/-- Strict quadratic transport-cost inequality `W_2(μ, μ_c)² < ∫ ‖x - y‖² dγ` for every
non-canonical transport-dual coupling `γ ≠ graphPlan (probFrameMatrix μ)⁻¹.toEuclideanLin μ`. -/
theorem wasserstein_canonicalDual_sq_lt_integral_of_ne_graphPlan
    {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hγ : IsMDualCoupling 1 γ μ ν)
    (hne : γ ≠ TauCeti.graphPlan (probFrameMatrix μ)⁻¹.toEuclideanLin μ) :
    (TauCeti.wassersteinEDist 2 μ (canonicalDual μ)).toReal ^ 2 < ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ :=
  wasserstein_canonicalDual_sq_lt_integral_of_ne_canonicalDual hγ fun hν ↦
    hne ((eq_graphPlan_iff_eq_canonicalDual_of_isMDualCoupling hγ).mpr hν)

private lemma one_lt_trace_cfc_sqrt_conj_of_ne_inv {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hT : T.PosDef) (hdiff : (T - S⁻¹).PosSemidef) (hne : T ≠ S⁻¹) :
    (1 : Matrix (Fin n) (Fin n) ℝ).trace < (CFC.sqrt (CFC.sqrt T * S * CFC.sqrt T)).trace := by
  let _ := Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℝ)
  open scoped _root_.Matrix.Norms.L2Operator in
  set R := CFC.sqrt T
  set M := R * S * R
  set K := CFC.sqrt M
  have hR_pd : R.PosDef :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T)).posDef_iff_isUnit.mpr
      (hT.isStrictlyPositive.isUnit_cfcSqrt T)
  have hM_psd : M.PosSemidef := by
    simpa only [M, hR_pd.isHermitian.eq] using hS.posSemidef.conjTranspose_mul_mul_same R
  have hK_psd : K.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hK_sa : IsSelfAdjoint K := hK_psd.isHermitian.isSelfAdjoint
  have hK_spec : ∀ lam ∈ spectrum ℝ K, 1 ≤ lam := by
    intro lam hlam
    have hK_cfc : K = cfc Real.sqrt M := cfc_sqrt_eq_cfc_real_sqrt hM_psd
    rw [hK_cfc, cfc_map_spectrum Real.sqrt M] at hlam
    rcases hlam with ⟨x, hx, rfl⟩
    exact Real.one_le_sqrt.mpr (Matrix.one_le_of_mem_spectrum_sqrt_conj hS hT hdiff hx)
  have h1_le_K : (1 : Matrix (Fin n) (Fin n) ℝ) ≤ K := by
    simpa using (algebraMap_le_iff_le_spectrum (ha := hK_sa)).mpr hK_spec
  have hK_sub_psd : (K - 1).PosSemidef := Matrix.le_iff.mp h1_le_K
  have hK_ne_one : K ≠ 1 := by
    intro hK1
    have hM1 : M = 1 := by
      rw [← CFC.sqrt_mul_sqrt_self M hM_psd.nonneg, show CFC.sqrt M = K from rfl, hK1,
        Matrix.mul_one]
    let _ : Invertible R := hR_pd.isUnit.invertible
    let _ : Invertible S := hS.isUnit.invertible
    let _ : Invertible T := hT.isUnit.invertible
    have hSeq : S = T⁻¹ := by
      calc S = R⁻¹ * M * R⁻¹ := by
            simp only [M, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul,
              Matrix.mul_assoc _ R R⁻¹, Matrix.mul_inv_of_invertible, Matrix.mul_one]
        _ = R⁻¹ * R⁻¹ := by rw [hM1, Matrix.mul_one]
        _ = T⁻¹ := by
            rw [← CFC.sqrt_mul_sqrt_self T hT.posSemidef.nonneg, show CFC.sqrt T = R from rfl,
              Matrix.mul_inv_rev]
    exact hne (by rw [hSeq, Matrix.inv_inv_of_invertible])
  have htr := pos_trace_of_posSemidef_of_ne_zero hK_sub_psd (sub_ne_zero.mpr hK_ne_one)
  rw [trace_sub] at htr
  linarith

/-- Strict fiber-distance coupling-cost inequality `W_2(P_{S_ν}, P_{S_μ})² < ∫ ‖x - y‖² dγ` for
every transport-dual coupling `γ` with `ν ≠ canonicalDual μ`. -/
theorem frameFiberDist_sq_lt_integral_of_ne_canonicalDual
    {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hγ : IsMDualCoupling 1 γ μ ν)
    (hne : ν ≠ canonicalDual μ) :
    frameFiberDist (probFrameMatrix ν) (probFrameMatrix μ) ^ 2 < ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ := by
  obtain ⟨hμ, hν⟩ := isProbFrame_of_mem_transportDualPairs ⟨γ, hγ⟩
  have hS : (probFrameMatrix μ).PosDef :=
    (posDef_probFrameMatrix_iff hμ.isProbabilityMeasure hμ.hasFiniteMoment).mpr hμ
  have hT : (probFrameMatrix ν).PosDef :=
    (posDef_probFrameMatrix_iff hν.isProbabilityMeasure hν.hasFiniteMoment).mpr hν
  have hmat_ne : probFrameMatrix ν ≠ (probFrameMatrix μ)⁻¹ := fun hmat ↦
    hne ((probFrameMatrix_eq_inv_iff_eq_canonicalDual ⟨γ, hγ⟩).mp hmat)
  have hdiff := posSemidef_probFrameMatrix_sub_inv_of_mem_transportDualPairs ⟨γ, hγ⟩
  have htr_lt := one_lt_trace_cfc_sqrt_conj_of_ne_inv hS hT hdiff hmat_ne
  rw [frameFiberDist_eq_frameBuresDist hT.posSemidef hS.posSemidef,
    Matrix.frameBuresDist_sq hT.posSemidef hS.posSemidef, hγ.integral_norm_sub_sq]
  linarith

/-- Strict fiber-distance coupling-cost inequality `W_2(P_{S_ν}, P_{S_μ})² < ∫ ‖x - y‖² dγ` for
every non-canonical transport-dual coupling `γ ≠ graphPlan (probFrameMatrix μ)⁻¹.toEuclideanLin μ`.
-/
theorem frameFiberDist_sq_lt_integral_of_ne_graphPlan
    {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hγ : IsMDualCoupling 1 γ μ ν)
    (hne : γ ≠ TauCeti.graphPlan (probFrameMatrix μ)⁻¹.toEuclideanLin μ) :
    frameFiberDist (probFrameMatrix ν) (probFrameMatrix μ) ^ 2 < ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ :=
  frameFiberDist_sq_lt_integral_of_ne_canonicalDual hγ fun hν ↦
    hne ((eq_graphPlan_iff_eq_canonicalDual_of_isMDualCoupling hγ).mpr hν)

end CanonicalDualOptimality

/-! ### 2. Repaired Fiber-Distance Bound, Equality Characterization, and Counterexample -/

section FiberBoundAndCounterexample
variable {n : ℕ}

/-- For every transport dual `ν ∈ transportDuals μ`, the set-to-set fiber distance
`frameFiberDist (probFrameMatrix ν) (probFrameMatrix μ)` is bounded above by `W_2(ν, μ)`. -/
theorem frameFiberDist_le_wasserstein_of_mem_transportDuals
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : ν ∈ transportDuals μ) :
    frameFiberDist (probFrameMatrix ν) (probFrameMatrix μ) ≤
      (TauCeti.wassersteinEDist 2 ν μ).toReal := by
  obtain ⟨hμ_f, hν_f⟩ := isProbFrame_of_mem_transportDualPairs hν
  have := hμ_f.isProbabilityMeasure; have := hν_f.isProbabilityMeasure
  rw [frameFiberDist_eq_frameBuresDist (posSemidef_probFrameMatrix ν)
    (posSemidef_probFrameMatrix μ)]
  exact frameBuresDist_probFrameMatrix_le hν_f.hasFiniteMoment hμ_f.hasFiniteMoment

/-- Exact fiber-distance equality characterization for probabilistic frames: `W_2(ν, μ)` equals
`frameFiberDist (probFrameMatrix ν) (probFrameMatrix μ)` if and only if `ν` is the pushforward of
`μ` by `Matrix.optimalPushMatrix (probFrameMatrix μ) (probFrameMatrix ν)`. -/
theorem wasserstein_eq_frameFiberDist_iff_of_isProbFrame
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hμ : IsProbFrame μ) (hν : IsProbFrame ν) :
    (TauCeti.wassersteinEDist 2 ν μ).toReal =
      frameFiberDist (probFrameMatrix ν) (probFrameMatrix μ) ↔
      ν = μ.map (Matrix.optimalPushMatrix (probFrameMatrix μ) (probFrameMatrix ν)).toEuclideanLin
    := by
  have := hμ.isProbabilityMeasure; have := hν.isProbabilityMeasure
  set S := probFrameMatrix μ
  set T := probFrameMatrix ν
  have hS : S.PosDef := (posDef_probFrameMatrix_iff hμ.isProbabilityMeasure hμ.hasFiniteMoment).mpr
    hμ
  have hT : T.PosDef := (posDef_probFrameMatrix_iff hν.isProbabilityMeasure hν.hasFiniteMoment).mpr
    hν
  set μW := toWasserstein μ hμ.hasFiniteMoment
  set νW := toWasserstein ν hν.hasFiniteMoment
  have hμW : μW ∈ frameFiber S := toWasserstein_mem_frameFiber μ hμ.hasFiniteMoment
  have hνW : νW ∈ frameFiber T := toWasserstein_mem_frameFiber ν hν.hasFiniteMoment
  have hdist_opt := (dist_optimalPushMatrix_and_unique_minimizer hS hT hμW).1
  have hνW_asa : νW ∈ frameFiber
      (Matrix.optimalPushMatrix S T * S * Matrix.optimalPushMatrix S T) := by
    rwa [Matrix.optimalPushMatrix_mul_mul_self hS hT.posSemidef]
  have hiff := dist_eq_dist_wassersteinLinearMap_iff (Matrix.posDef_optimalPushMatrix hS hT)
    hμW hνW_asa
  rw [TauCeti.wassersteinEDist_comm measurable_edist,
    ← dist_toWasserstein hμ.hasFiniteMoment hν.hasFiniteMoment,
    frameFiberDist_eq_frameBuresDist hT.posSemidef hS.posSemidef,
    Matrix.frameBuresDist_comm hT.posSemidef hS.posSemidef, ← hdist_opt, hiff]
  refine ⟨fun hνW_eq ↦ ?_, fun hmap ↦ ?_⟩
  · have hmeas := congrArg
      (fun η : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin n)) ↦
        (η.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n)))) hνW_eq
    rwa [toWasserstein_toMeasure, wassersteinLinearMap_toMeasure, toWasserstein_toMeasure] at hmeas
  · apply TauCeti.WassersteinSpace.ext
    apply ProbabilityMeasure.toMeasure_injective
    rwa [toWasserstein_toMeasure, wassersteinLinearMap_toMeasure, toWasserstein_toMeasure]

/-- Exact equality characterization for transport duals: for `ν ∈ transportDuals μ`,
`W_2(ν, μ) = frameFiberDist (probFrameMatrix ν) (probFrameMatrix μ)` holds if and only if
`ν = μ.map (Matrix.optimalPushMatrix (probFrameMatrix μ) (probFrameMatrix ν)).toEuclideanLin`. -/
theorem wasserstein_eq_frameFiberDist_iff_of_mem_transportDuals
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : ν ∈ transportDuals μ) :
    (TauCeti.wassersteinEDist 2 ν μ).toReal =
      frameFiberDist (probFrameMatrix ν) (probFrameMatrix μ) ↔
      ν = μ.map (Matrix.optimalPushMatrix (probFrameMatrix μ) (probFrameMatrix ν)).toEuclideanLin
    :=
  let ⟨hμ_f, hν_f⟩ := isProbFrame_of_mem_transportDualPairs hν
  wasserstein_eq_frameFiberDist_iff_of_isProbFrame hμ_f hν_f

/-- Symmetric uniform Parseval probabilistic frame on `EuclideanSpace ℝ (Fin n)` supported equally
on the `2 n` points `± √n e_i` (`i : Fin n`). -/
def symmetricParsevalFrame (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  uniformProbMeasure (fun p : Bool × Fin n ↦
    (if p.1 then Real.sqrt n else -Real.sqrt n) • EuclideanSpace.basisFun (Fin n) ℝ p.2)

/-- Definitional expansion of `MeasureTheory.symmetricParsevalFrame`. -/
theorem symmetricParsevalFrame_def (n : ℕ) :
    symmetricParsevalFrame n =
      uniformProbMeasure (fun p : Bool × Fin n ↦
        (if p.1 then Real.sqrt n else -Real.sqrt n) • EuclideanSpace.basisFun (Fin n) ℝ p.2) :=
  rfl

/-- In every positive dimension `[NeZero n]`, `symmetricParsevalFrame n` is a Parseval
probabilistic frame. -/
theorem isParsevalProbFrame_symmetricParsevalFrame [NeZero n] :
    IsParsevalProbFrame (symmetricParsevalFrame n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let Φ : Bool × Fin n → EuclideanSpace ℝ (Fin n) := fun p ↦
    (if p.1 then Real.sqrt n else -Real.sqrt n) • EuclideanSpace.basisFun (Fin n) ℝ p.2
  have hprob : IsProbabilityMeasure (symmetricParsevalFrame n) := by
    rw [symmetricParsevalFrame_def]; exact isProbabilityMeasure_uniformProbMeasure Φ
  have hmom : TauCeti.HasFiniteMoment 2 (symmetricParsevalFrame n) := by
    rw [symmetricParsevalFrame_def, uniformProbMeasure_def]
    exact hasFiniteMoment_finiteProbMeasure 2 Φ _
  refine ⟨hprob, hmom, fun x ↦ ?_⟩
  rw [symmetricParsevalFrame_def, integral_uniformProbMeasure, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, smul_eq_mul,
    Fintype.sum_prod_type_right]
  have hbool (i : Fin n) :
      (∑ b : Bool, ⟪x, Φ (b, i)⟫_ℝ ^ 2) =
        2 * (n : ℝ) * ⟪x, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ ^ 2 := by
    simp only [Fintype.sum_bool, Φ, ite_true, Bool.false_eq_true, ite_false,
      inner_smul_right, mul_pow, neg_sq, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hbool i, ← Finset.mul_sum]
  have hparseval : (∑ i : Fin n, ⟪x, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ ^ 2) = ‖x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_sq_norm_inner_right x
  rw [hparseval]
  field_simp [hn_pos.ne']

/-- In positive dimension `[NeZero n]`, `probFrameMatrix (symmetricParsevalFrame n) = 1`. -/
@[simp]
theorem probFrameMatrix_symmetricParsevalFrame [NeZero n] :
    probFrameMatrix (symmetricParsevalFrame n) = 1 := by
  have hP := isParsevalProbFrame_symmetricParsevalFrame (n := n)
  have hop : probFrameOp (symmetricParsevalFrame n) = 1 :=
    (isParsevalProbFrame_iff_probFrameOp_eq_one.mp hP).2.2
  ext i j
  have h := dotProduct_probFrameMatrix_mulVec (symmetricParsevalFrame n)
    (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)
  rw [hop, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at h
  have h1 : (EuclideanSpace.basisFun (Fin n) ℝ i).ofLp ⬝ᵥ
      (probFrameMatrix (symmetricParsevalFrame n) *ᵥ
        (EuclideanSpace.basisFun (Fin n) ℝ j).ofLp) =
      probFrameMatrix (symmetricParsevalFrame n) i j := by
    simp [EuclideanSpace.basisFun_apply, dotProduct, Matrix.mulVec]
  rw [h1] at h
  rw [h, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    rw [real_inner_self_eq_norm_sq,
      (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one i, one_pow]
  · simp only [hij, ite_false]
    exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.2 hij

/-- In positive dimension `[NeZero n]`, `symmetricParsevalFrame n` equals its own canonical dual. -/
@[simp]
theorem canonicalDual_symmetricParsevalFrame [NeZero n] :
    canonicalDual (symmetricParsevalFrame n) = symmetricParsevalFrame n := by
  have hid : ((1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = id := by
    ext x i; simp
  rw [canonicalDual_def, probFrameMatrix_symmetricParsevalFrame, inv_one, hid, Measure.map_id]

private lemma map_neg_one_symmetricParsevalFrame :
    (symmetricParsevalFrame n).map ((-1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin) =
      symmetricParsevalFrame n := by
  let Φ : Bool × Fin n → EuclideanSpace ℝ (Fin n) := fun p ↦
    (if p.1 then Real.sqrt n else -Real.sqrt n) • EuclideanSpace.basisFun (Fin n) ℝ p.2
  have hmeasNeg : Measurable
      ((-1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin : EuclideanSpace ℝ (Fin n) → _) :=
    (-1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap.continuous.measurable
  change (uniformProbMeasure Φ).map ((-1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin) =
    uniformProbMeasure Φ
  rw [map_uniformProbMeasure Φ hmeasNeg, uniformProbMeasure_def, uniformProbMeasure_def,
    finiteProbMeasure_def, finiteProbMeasure_def]
  let σ : Bool × Fin n ≃ Bool × Fin n :=
    ⟨fun p ↦ (!p.1, p.2), fun p ↦ (!p.1, p.2),
      fun ⟨b, _⟩ ↦ by cases b <;> rfl, fun ⟨b, _⟩ ↦ by cases b <;> rfl⟩
  refine (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
  congr 2
  rw [Function.comp_apply]
  have hneg : (-1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (Φ (σ p)) = -Φ (σ p) := by
    ext k; simp
  rw [hneg]
  rcases p with ⟨b, i⟩
  cases b <;> simp [σ, Φ]

private lemma two_smul_mem_transportDuals_symmetricParsevalFrame [NeZero n] :
    (symmetricParsevalFrame n).map ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin ∈
      transportDuals (symmetricParsevalFrame n) := by
  set μ := symmetricParsevalFrame n
  have hP : IsParsevalProbFrame μ := isParsevalProbFrame_symmetricParsevalFrame
  have hμ : IsProbFrame μ := hP.isProbFrame
  have := hμ.isProbabilityMeasure
  set A : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • 1
  set B : Matrix (Fin n) (Fin n) ℝ := (-2 : ℝ) • 1
  set ν := μ.map A.toEuclideanLin
  have hmeasA : Measurable (A.toEuclideanLin : EuclideanSpace ℝ (Fin n) → _) :=
    A.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hmeasB : Measurable (B.toEuclideanLin : EuclideanSpace ℝ (Fin n) → _) :=
    B.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hmeasNeg : Measurable
      ((-1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin : EuclideanSpace ℝ (Fin n) → _) :=
    (-1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hB_eq : B = A * (-1 : Matrix (Fin n) (Fin n) ℝ) := by ext i j; simp [A, B]
  have hmapB : μ.map B.toEuclideanLin = ν := by
    have hcomp : (B.toEuclideanLin : EuclideanSpace ℝ (Fin n) → _) =
        A.toEuclideanLin ∘ (-1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin := by
      ext x i; rw [hB_eq, Matrix.toLpLin_mul_same]; rfl
    rw [hcomp, ← Measure.map_map hmeasA hmeasNeg, map_neg_one_symmetricParsevalFrame]
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmeasA.aemeasurable).mpr hμ.isProbabilityMeasure
  have hν_mom : TauCeti.HasFiniteMoment 2 ν :=
    hasFiniteMoment_map_clm hμ.hasFiniteMoment A.toEuclideanLin.toContinuousLinearMap
  set γ₁ := TauCeti.graphPlan A.toEuclideanLin μ
  set γ₂ := TauCeti.graphPlan B.toEuclideanLin μ
  have hc₁ : IsMDualCoupling A γ₁ μ ν := by
    refine ⟨hμ.isProbabilityMeasure, hν_prob, hμ.hasFiniteMoment, hν_mom,
      TauCeti.isCoupling_graphPlan_map hmeasA.aemeasurable, ?_⟩
    rw [crossSecondMomentMatrix_graphPlan hmeasA.aemeasurable,
      crossSecondMomentMatrix_id_toEuclideanLin hμ.hasFiniteMoment A,
      probFrameMatrix_symmetricParsevalFrame, Matrix.one_mul]
    dsimp only [A]
    rw [transpose_smul, transpose_one]
  have hc₂ : IsMDualCoupling B γ₂ μ ν := by
    refine ⟨hμ.isProbabilityMeasure, hν_prob, hμ.hasFiniteMoment, hν_mom,
      hmapB ▸ TauCeti.isCoupling_graphPlan_map hmeasB.aemeasurable, ?_⟩
    rw [crossSecondMomentMatrix_graphPlan hmeasB.aemeasurable,
      crossSecondMomentMatrix_id_toEuclideanLin hμ.hasFiniteMoment B,
      probFrameMatrix_symmetricParsevalFrame, Matrix.one_mul]
    dsimp only [B]
    rw [transpose_smul, transpose_one]
  let w₁ : ℝ≥0 := 3 / 4
  let w₂ : ℝ≥0 := 1 / 4
  have hw : w₁ + w₂ = 1 := by norm_num
  have hw_enn : (w₁ : ℝ≥0∞) + (w₂ : ℝ≥0∞) = 1 := by exact_mod_cast hw
  refine ⟨w₁ • γ₁ + w₂ • γ₂, hμ.isProbabilityMeasure, hν_prob,
    hμ.hasFiniteMoment, hν_mom, ?_, ?_⟩
  · have hcoup := (hc₁.isCoupling.smul (w₁ : ℝ≥0∞)).add (hc₂.isCoupling.smul (w₂ : ℝ≥0∞))
    rw [← add_smul, hw_enn, one_smul, ← add_smul, hw_enn, one_smul] at hcoup
    simpa only [Measure.coe_nnreal_smul] using hcoup
  · ext i j
    have hint₁ : Integrable
        (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.1 i * z.2 j)
        (w₁ • γ₁) := by
      rw [← Measure.coe_nnreal_smul]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hc₁.memLp_fst).integrable_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hc₁.memLp_snd)).smul_measure
        ENNReal.coe_ne_top
    have hint₂ : Integrable
        (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.1 i * z.2 j)
        (w₂ • γ₂) := by
      rw [← Measure.coe_nnreal_smul]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hc₂.memLp_fst).integrable_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hc₂.memLp_snd)).smul_measure
        ENNReal.coe_ne_top
    rw [ProbabilityTheory.crossSecondMomentMatrix_apply, integral_add_measure hint₁ hint₂,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    change (w₁ : ℝ) * ProbabilityTheory.crossSecondMomentMatrix γ₁ Prod.fst Prod.snd i j +
      (w₂ : ℝ) * ProbabilityTheory.crossSecondMomentMatrix γ₂ Prod.fst Prod.snd i j =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j
    rw [hc₁.crossSecondMomentMatrix_eq, hc₂.crossSecondMomentMatrix_eq]
    simp only [w₁, w₂, A, B, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one,
      Matrix.smul_apply, smul_eq_mul]
    ring

private lemma probFrameMatrix_map_two_smul_symmetricParsevalFrame [NeZero n] :
    probFrameMatrix
      ((symmetricParsevalFrame n).map ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin) =
      (4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hμ : IsProbFrame (symmetricParsevalFrame n) :=
    isParsevalProbFrame_symmetricParsevalFrame.isProbFrame
  have := hμ.isProbabilityMeasure
  rw [probFrameMatrix_map_toEuclideanLin hμ.hasFiniteMoment,
    probFrameMatrix_symmetricParsevalFrame, Matrix.mul_one]
  ext i j; simp; ring

private lemma optimalPushMatrix_one_four_smul :
    Matrix.optimalPushMatrix (1 : Matrix (Fin n) (Fin n) ℝ) ((4 : ℝ) • 1) =
      (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.optimalPushMatrix_smul_right PosSemidef.one (by norm_num),
    Matrix.optimalPushMatrix_self PosDef.one, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- In every positive dimension `[NeZero n]`, there exist a Parseval probabilistic frame `μ` and a
non-canonical transport dual `ν ∈ transportDuals μ` (`ν ≠ canonicalDual μ` and
`probFrameMatrix ν ≠ (probFrameMatrix μ)⁻¹`) achieving equality
`W_2(ν, μ) = frameFiberDist (probFrameMatrix ν) (probFrameMatrix μ)`. -/
theorem exists_noncanonical_transportDual_wasserstein_eq_frameFiberDist [NeZero n] :
    ∃ μ ν : Measure (EuclideanSpace ℝ (Fin n)),
      IsParsevalProbFrame μ ∧ IsProbFrame μ ∧
      ν ∈ transportDuals μ ∧ ν ≠ canonicalDual μ ∧
      probFrameMatrix ν ≠ (probFrameMatrix μ)⁻¹ ∧
      (TauCeti.wassersteinEDist 2 ν μ).toReal =
        frameFiberDist (probFrameMatrix ν) (probFrameMatrix μ) := by
  set μ := symmetricParsevalFrame n
  set A : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • 1
  set ν := μ.map A.toEuclideanLin
  have hP : IsParsevalProbFrame μ := isParsevalProbFrame_symmetricParsevalFrame
  have hν_mem : ν ∈ transportDuals μ := two_smul_mem_transportDuals_symmetricParsevalFrame
  have hSν : probFrameMatrix ν = (4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    probFrameMatrix_map_two_smul_symmetricParsevalFrame
  have hmat_ne : probFrameMatrix ν ≠ (probFrameMatrix μ)⁻¹ := by
    rw [hSν, probFrameMatrix_symmetricParsevalFrame, inv_one]
    intro heq; have h00 := congrFun (congrFun heq 0) 0; simp at h00
  have hν_ne : ν ≠ canonicalDual μ := fun h ↦
    hmat_ne ((probFrameMatrix_eq_inv_iff_eq_canonicalDual hν_mem).mpr h)
  refine ⟨μ, ν, hP, hP.isProbFrame, hν_mem, hν_ne, hmat_ne,
    (wasserstein_eq_frameFiberDist_iff_of_mem_transportDuals hν_mem).mpr ?_⟩
  rw [probFrameMatrix_symmetricParsevalFrame, hSν, optimalPushMatrix_one_four_smul]

end FiberBoundAndCounterexample

/-! ### 3. Spectral Bounds for Transport-Dual Frame Matrices -/

section SpectralBounds
variable {n : ℕ}

/-- For any transport-dual pair `(μ, ν) ∈ transportDualPairs n`, every real spectral value of
`CFC.sqrt (probFrameMatrix ν) * probFrameMatrix μ * CFC.sqrt (probFrameMatrix ν)` is at least `1`.
-/
theorem one_le_spectrum_sqrt_conj_of_mem_transportDualPairs
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (h : (μ, ν) ∈ transportDualPairs n)
    {lam : ℝ}
    (hlam : lam ∈ spectrum ℝ
      (CFC.sqrt (probFrameMatrix ν) * probFrameMatrix μ * CFC.sqrt (probFrameMatrix ν))) :
    1 ≤ lam := by
  obtain ⟨hμ, hν⟩ := isProbFrame_of_mem_transportDualPairs h
  exact Matrix.one_le_of_mem_spectrum_sqrt_conj
    ((posDef_probFrameMatrix_iff hμ.isProbabilityMeasure hμ.hasFiniteMoment).mpr hμ)
    ((posDef_probFrameMatrix_iff hν.isProbabilityMeasure hν.hasFiniteMoment).mpr hν)
    (posSemidef_probFrameMatrix_sub_inv_of_mem_transportDualPairs h) hlam

/-- For any transport-dual pair `(μ, ν) ∈ transportDualPairs n`, every real spectral value of
`probFrameMatrix μ * probFrameMatrix ν` is at least `1`. -/
theorem one_le_spectrum_mul_of_mem_transportDualPairs
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (h : (μ, ν) ∈ transportDualPairs n)
    {lam : ℝ} (hlam : lam ∈ spectrum ℝ (probFrameMatrix μ * probFrameMatrix ν)) :
    1 ≤ lam := by
  obtain ⟨hμ, hν⟩ := isProbFrame_of_mem_transportDualPairs h
  exact Matrix.one_le_of_mem_spectrum_mul
    ((posDef_probFrameMatrix_iff hμ.isProbabilityMeasure hμ.hasFiniteMoment).mpr hμ)
    ((posDef_probFrameMatrix_iff hν.isProbabilityMeasure hν.hasFiniteMoment).mpr hν)
    (posSemidef_probFrameMatrix_sub_inv_of_mem_transportDualPairs h) hlam

/-- If `(μ, ν) ∈ transportDualPairs n` and `probFrameMatrix ν ≠ (probFrameMatrix μ)⁻¹`, then both
`CFC.sqrt (probFrameMatrix ν) * probFrameMatrix μ * CFC.sqrt (probFrameMatrix ν)` and
`probFrameMatrix μ * probFrameMatrix ν` admit a real eigenvalue strictly greater than `1`. -/
theorem exists_one_lt_spectrum_of_mem_transportDualPairs_of_probFrameMatrix_ne
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (h : (μ, ν) ∈ transportDualPairs n)
    (hne : probFrameMatrix ν ≠ (probFrameMatrix μ)⁻¹) :
    (∃ lam ∈ spectrum ℝ
        (CFC.sqrt (probFrameMatrix ν) * probFrameMatrix μ * CFC.sqrt (probFrameMatrix ν)),
        1 < lam) ∧
      (∃ lam ∈ spectrum ℝ (probFrameMatrix μ * probFrameMatrix ν), 1 < lam) := by
  obtain ⟨hμ, hν⟩ := isProbFrame_of_mem_transportDualPairs h
  exact Matrix.exists_one_lt_spectrum_of_ne_inv
    ((posDef_probFrameMatrix_iff hμ.isProbabilityMeasure hμ.hasFiniteMoment).mpr hμ)
    ((posDef_probFrameMatrix_iff hν.isProbabilityMeasure hν.hasFiniteMoment).mpr hν)
    (posSemidef_probFrameMatrix_sub_inv_of_mem_transportDualPairs h) hne

/-- If `(μ, ν) ∈ transportDualPairs n` is non-canonical (`ν ≠ canonicalDual μ`), then both
`CFC.sqrt (probFrameMatrix ν) * probFrameMatrix μ * CFC.sqrt (probFrameMatrix ν)` and
`probFrameMatrix μ * probFrameMatrix ν` admit a real eigenvalue strictly greater than `1`. -/
theorem exists_one_lt_spectrum_of_mem_transportDualPairs_of_ne_canonicalDual
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (h : (μ, ν) ∈ transportDualPairs n)
    (hne : ν ≠ canonicalDual μ) :
    (∃ lam ∈ spectrum ℝ
        (CFC.sqrt (probFrameMatrix ν) * probFrameMatrix μ * CFC.sqrt (probFrameMatrix ν)),
        1 < lam) ∧
      (∃ lam ∈ spectrum ℝ (probFrameMatrix μ * probFrameMatrix ν), 1 < lam) :=
  exists_one_lt_spectrum_of_mem_transportDualPairs_of_probFrameMatrix_ne h fun hmat ↦
    hne ((probFrameMatrix_eq_inv_iff_eq_canonicalDual h).mp hmat)

end SpectralBounds

/-! ### 4. Hyperplane Comparison, Sub-Unit Canonical-Dual Optimality, and Sharpness -/

section HyperplaneAndSubUnitOptimality
variable {n : ℕ}

/-- For every transport dual `ν ∈ transportDuals μ` and unit direction `x ∈ S^{n-1}`, the
hyperplane 2-Wasserstein distance of `canonicalDual μ` is at most that of `ν`:
`W_2(μ_c, (π_{x^⊥})_# μ_c) ≤ W_2(ν, (π_{x^⊥})_# ν)`. -/
theorem wasserstein_orthoProjCompl_canonicalDual_le
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : ν ∈ transportDuals μ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (TauCeti.wassersteinEDist 2 (canonicalDual μ)
        ((canonicalDual μ).map (orthoProjCompl x))).toReal ≤
      (TauCeti.wassersteinEDist 2 ν (ν.map (orthoProjCompl x))).toReal := by
  obtain ⟨hμ_f, hν_f⟩ := isProbFrame_of_mem_transportDualPairs hν
  have hμc_f := isProbFrame_canonicalDual hμ_f
  have := hν_f.isProbabilityMeasure; have := hμc_f.isProbabilityMeasure
  have hdiff := posSemidef_probFrameMatrix_sub_inv_of_mem_transportDualPairs hν
  have hquad : 0 ≤ x.ofLp ⬝ᵥ ((probFrameMatrix ν - (probFrameMatrix μ)⁻¹) *ᵥ x.ofLp) := by
    simpa only [star_trivial] using hdiff.dotProduct_mulVec_nonneg x.ofLp
  rw [sub_mulVec, dotProduct_sub] at hquad
  have hsq : (TauCeti.wassersteinEDist 2 (canonicalDual μ)
        ((canonicalDual μ).map (orthoProjCompl x))).toReal ^ 2 ≤
      (TauCeti.wassersteinEDist 2 ν (ν.map (orthoProjCompl x))).toReal ^ 2 := by
    rw [wasserstein_two_orthoProjCompl_sq_eq_quadForm hμc_f.hasFiniteMoment hx,
      wasserstein_two_orthoProjCompl_sq_eq_quadForm hν_f.hasFiniteMoment hx,
      probFrameMatrix_canonicalDual hμ_f]
    linarith
  exact (sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hsq

/-- If `W_2(μ, (π_{x^⊥})_# μ) ≤ 1` for every unit vector `x ∈ S^{n-1}`, then `canonicalDual μ`
minimizes the 2-Wasserstein distance to `μ` among all transport duals `ν ∈ transportDuals μ`:
`W_2(μ, μ_c) ≤ W_2(μ, ν)`. -/
theorem wasserstein_canonicalDual_le_of_orthoProjCompl_le_one
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : ν ∈ transportDuals μ)
    (hbound : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl x))).toReal ≤ 1) :
    (TauCeti.wassersteinEDist 2 μ (canonicalDual μ)).toReal ≤
      (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  obtain ⟨hμ_f, hν_f⟩ := isProbFrame_of_mem_transportDualPairs hν
  have hμc_f := isProbFrame_canonicalDual hμ_f
  have := hμ_f.isProbabilityMeasure
  have := hν_f.isProbabilityMeasure
  have := hμc_f.isProbabilityMeasure
  set S := probFrameMatrix μ
  have hS : S.PosDef :=
    (posDef_probFrameMatrix_iff hμ_f.isProbabilityMeasure hμ_f.hasFiniteMoment).mpr hμ_f
  let _ : Invertible S := hS.isUnit.invertible
  have hsym := (isSelfAdjoint_probFrameOp μ).isSymmetric
  let e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    hsym.eigenvectorBasis finrank_euclideanSpace_fin
  have he_sphere (i : Fin n) : e i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm]; exact e.orthonormal.norm_eq_one i
  have heig_inv (i : Fin n) : ∃ c : ℝ, 0 ≤ c ∧ S⁻¹.toEuclideanLin (e i) = c • e i := by
    set lam : ℝ := hsym.eigenvalues finrank_euclideanSpace_fin i
    have hSe : S.toEuclideanLin (e i) = lam • e i := by
      rw [toEuclideanLin_probFrameMatrix]
      exact hsym.apply_eigenvectorBasis finrank_euclideanSpace_fin i
    have hlam_eq : lam =
        (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl (e i)))).toReal ^ 2 :=
      eigenvalue_eq_wasserstein_two_orthoProjCompl_sq hμ_f.hasFiniteMoment (he_sphere i)
        (hsym.apply_eigenvectorBasis finrank_euclideanSpace_fin i)
    have hlam_pos : 0 < lam := by
      have hp := one_le_wasserstein_orthoProjCompl_mul_of_mem_transportDualPairs hν (he_sphere i)
      have hne : (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl (e i)))).toReal ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hp; linarith
      rw [hlam_eq]
      exact sq_pos_of_ne_zero hne
    refine ⟨lam⁻¹, inv_nonneg.mpr hlam_pos.le, ?_⟩
    have happ := congrArg S⁻¹.toEuclideanLin hSe
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.inv_mul_of_invertible,
      Matrix.toLpLin_one, LinearMap.id_apply, map_smul] at happ
    have happ' := congrArg (lam⁻¹ • ·) happ
    rw [smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul] at happ'
    exact happ'.symm
  have heq_c := sum_sq_sub_wasserstein_orthoProjCompl_eq_of_posSemidef_diag
    hμ_f.hasFiniteMoment hμc_f.hasFiniteMoment e hS.inv.posSemidef heig_inv (canonicalDual_def μ)
  have hle_ν := sum_sq_sub_wasserstein_orthoProjCompl_le
    hμ_f.hasFiniteMoment hν_f.hasFiniteMoment e
  have hterm (i : Fin n) :
      ((TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl (e i)))).toReal -
        (TauCeti.wassersteinEDist 2 (canonicalDual μ)
          ((canonicalDual μ).map (orthoProjCompl (e i)))).toReal) ^ 2 ≤
      ((TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl (e i)))).toReal -
        (TauCeti.wassersteinEDist 2 ν (ν.map (orthoProjCompl (e i)))).toReal) ^ 2 := by
    have hb_nn : 0 ≤ (TauCeti.wassersteinEDist 2 (canonicalDual μ)
        ((canonicalDual μ).map (orthoProjCompl (e i)))).toReal := ENNReal.toReal_nonneg
    have ha1 := hbound (e i) (he_sphere i)
    have hab := one_le_wasserstein_orthoProjCompl_mul_of_mem_transportDualPairs
      (canonicalDual_mem_transportDuals hμ_f) (he_sphere i)
    have hb1 : 1 ≤ (TauCeti.wassersteinEDist 2 (canonicalDual μ)
        ((canonicalDual μ).map (orthoProjCompl (e i)))).toReal := by
      linarith [mul_le_mul_of_nonneg_right ha1 hb_nn]
    have hbc := wasserstein_orthoProjCompl_canonicalDual_le hν (he_sphere i)
    nlinarith
  have hsq : (TauCeti.wassersteinEDist 2 μ (canonicalDual μ)).toReal ^ 2 ≤
      (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 :=
    heq_c ▸ (Finset.sum_le_sum fun i _ ↦ hterm i).trans hle_ν
  exact (sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hsq

/-- Sharpness of the sub-unit hyperplane hypothesis in
`wasserstein_canonicalDual_le_of_orthoProjCompl_le_one`: in every positive dimension `[NeZero n]`,
there exist a probabilistic frame `μ` and a non-canonical transport dual `ν ∈ transportDuals μ`
such that `W_2(μ, ν) < W_2(μ, canonicalDual μ)`. -/
theorem exists_mem_transportDuals_wasserstein_lt_canonicalDual [NeZero n] :
    ∃ μ ν : Measure (EuclideanSpace ℝ (Fin n)),
      IsProbFrame μ ∧ ν ∈ transportDuals μ ∧ ν ≠ canonicalDual μ ∧
      (TauCeti.wassersteinEDist 2 μ ν).toReal <
        (TauCeti.wassersteinEDist 2 μ (canonicalDual μ)).toReal := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set μ₀ := symmetricParsevalFrame n
  set A : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • 1
  set μ := μ₀.map A.toEuclideanLin
  have hν_mem : μ₀ ∈ transportDuals μ :=
    mem_transportDuals_comm.mp two_smul_mem_transportDuals_symmetricParsevalFrame
  obtain ⟨hμ_f, hμ₀_f⟩ := isProbFrame_of_mem_transportDualPairs hν_mem
  have := hμ_f.isProbabilityMeasure; have := hμ₀_f.isProbabilityMeasure
  have hSμ : probFrameMatrix μ = (4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    probFrameMatrix_map_two_smul_symmetricParsevalFrame
  have hinv_4 : ((4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      (4⁻¹ : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hmulL : ((4⁻¹ : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * ((4 : ℝ) • 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
    have hmulR : ((4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * ((4⁻¹ : ℝ) • 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
    let _ : Invertible ((4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := ⟨(4⁻¹ : ℝ) • 1, hmulL, hmulR⟩
    calc ((4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
        = (((4⁻¹ : ℝ) • 1) * ((4 : ℝ) • 1)) * ((4 : ℝ) • 1)⁻¹ := by rw [hmulL, Matrix.one_mul]
      _ = ((4⁻¹ : ℝ) • 1) * (((4 : ℝ) • 1) * ((4 : ℝ) • 1)⁻¹) := Matrix.mul_assoc _ _ _
      _ = (4⁻¹ : ℝ) • 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
  have hmat_ne : probFrameMatrix μ₀ ≠ (probFrameMatrix μ)⁻¹ := by
    rw [probFrameMatrix_symmetricParsevalFrame, hSμ, hinv_4]
    intro heq; have h00 := congrFun (congrFun heq 0) 0; simp at h00
  have hne : μ₀ ≠ canonicalDual μ := fun h ↦
    hmat_ne ((probFrameMatrix_eq_inv_iff_eq_canonicalDual hν_mem).mpr h)
  have hd_ν : (TauCeti.wassersteinEDist 2 μ μ₀).toReal ^ 2 = n := by
    have heq := (wasserstein_eq_frameFiberDist_iff_of_isProbFrame hμ₀_f hμ_f).mpr <| by
      rw [probFrameMatrix_symmetricParsevalFrame, hSμ, optimalPushMatrix_one_four_smul]
    rw [heq, frameFiberDist_eq_frameBuresDist (posSemidef_probFrameMatrix μ)
      (posSemidef_probFrameMatrix μ₀), Matrix.frameBuresDist_comm (posSemidef_probFrameMatrix μ)
      (posSemidef_probFrameMatrix μ₀), probFrameMatrix_symmetricParsevalFrame, hSμ,
      Matrix.frameBuresDist_sq_eq_trace_one_sub_sq PosDef.one (PosDef.one.smul (by norm_num)),
      optimalPushMatrix_one_four_smul, Matrix.one_mul]
    have h1A : 1 - A = (-1 : Matrix (Fin n) (Fin n) ℝ) := by ext i j; simp [A]; ring
    rw [h1A, neg_one_sq, trace_one, Fintype.card_fin]
  have hd_c : (TauCeti.wassersteinEDist 2 μ (canonicalDual μ)).toReal ^ 2 = (9 / 4 : ℝ) * n := by
    rw [wasserstein_canonicalDual_sq_eq_trace hμ_f, hSμ, hinv_4, trace_sub, trace_add,
      trace_smul, trace_smul, trace_smul, trace_one, Fintype.card_fin,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨μ, μ₀, hμ_f, hν_mem, hne, ?_⟩
  refine (sq_lt_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp ?_
  rw [hd_ν, hd_c]
  linarith

end HyperplaneAndSubUnitOptimality

/-! ### 5. Quadratic-Definite `M`-Dual Summary and Anisotropic `Fin 2` Benchmark -/

section SummaryAndBenchmark
variable {n : ℕ}

/-- Combined nondegeneracy and bijection theorem for quadratic-definite `M`-duals: every pair
`(μ, ν) ∈ mDualPairs M` has strictly positive hyperplane Wasserstein product in all unit directions
and consists of probabilistic frames, `mDualPairs M` is in bijection with `transportDualPairs n`,
and `mDualPairs M` is nonempty. -/
theorem mDual_nondegeneracy_and_bijection {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsQuadraticDefinite M) :
    (∀ ⦃μ ν : Measure (EuclideanSpace ℝ (Fin n))⦄, (μ, ν) ∈ mDualPairs M →
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        0 < (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl x))).toReal *
          (TauCeti.wassersteinEDist 2 ν (ν.map (orthoProjCompl x))).toReal) ∧
        IsProbFrame μ ∧ IsProbFrame ν) ∧
    Nonempty (mDualPairs M ≃ transportDualPairs n) ∧
    (mDualPairs M).Nonempty :=
  ⟨fun _ _ h ↦ ⟨fun _ hx ↦ wasserstein_orthoProjCompl_mul_pos_of_mem_mDualPairs hM h hx,
      isProbFrame_of_mem_mDualPairs hM h⟩,
   ⟨(transportDualToMDualEquiv hM.isUnit).symm⟩,
   hM.mDualPairs_nonempty⟩

/-- Concrete non-degenerate anisotropic probabilistic frame on `EuclideanSpace ℝ (Fin 2)` assigning
weight `1/2` to `(1/2) • e₀` and weight `1/2` to `(3/4) • e₁`, with distinct positive eigenvalues
`1/8` and `9/32` strictly below `1`. -/
def anisotropicProbFrameFinTwo : Measure (EuclideanSpace ℝ (Fin 2)) :=
  uniformProbMeasure
    ![(2 : ℝ)⁻¹ • EuclideanSpace.basisFun (Fin 2) ℝ 0,
      (3 / 4 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 1]

/-- Definitional expansion of `MeasureTheory.anisotropicProbFrameFinTwo`. -/
theorem anisotropicProbFrameFinTwo_def :
    anisotropicProbFrameFinTwo =
      uniformProbMeasure
        ![(2 : ℝ)⁻¹ • EuclideanSpace.basisFun (Fin 2) ℝ 0,
          (3 / 4 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 1] :=
  rfl

/-- Intended-domain benchmark on `EuclideanSpace ℝ (Fin 2)`: `anisotropicProbFrameFinTwo` has
anisotropic diagonal frame matrix `diag(1/8, 9/32)`, satisfies `HasProbFrameBounds (1/8) (9/32)`,
is neither tight, Parseval, nor a Dirac point mass, satisfies the sub-unit hyperplane Wasserstein
bound `W_2(μ, (π_{x^⊥})_# μ) ≤ 1` on `S¹`, and minimizes `W_2(μ, ν)` across all
`ν ∈ transportDuals μ` at `canonicalDual μ` with squared distance `2293 / 288`. -/
theorem anisotropicProbFrameFinTwo_benchmark :
    let μ := anisotropicProbFrameFinTwo
    probFrameMatrix μ = Matrix.diagonal ![(1 / 8 : ℝ), 9 / 32] ∧
    HasProbFrameBounds (1 / 8) (9 / 32) μ ∧
    IsProbFrame μ ∧
    (∀ A : ℝ, ¬ IsTightProbFrame A μ) ∧
    ¬ IsParsevalProbFrame μ ∧
    (∀ v : EuclideanSpace ℝ (Fin 2), μ ≠ Measure.dirac v) ∧
    (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl x))).toReal ≤ 1) ∧
    probFrameMatrix (canonicalDual μ) = Matrix.diagonal ![(8 : ℝ), 32 / 9] ∧
    (TauCeti.wassersteinEDist 2 μ (canonicalDual μ)).toReal ^ 2 = 2293 / 288 ∧
    (∀ ν ∈ transportDuals μ,
      (TauCeti.wassersteinEDist 2 μ (canonicalDual μ)).toReal ≤
        (TauCeti.wassersteinEDist 2 μ ν).toReal) := by
  dsimp only
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let Φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![(2 : ℝ)⁻¹ • e 0, (3 / 4 : ℝ) • e 1]
  have hprob : IsProbabilityMeasure anisotropicProbFrameFinTwo := by
    rw [anisotropicProbFrameFinTwo_def]; exact isProbabilityMeasure_uniformProbMeasure Φ
  have hmom : TauCeti.HasFiniteMoment 2 anisotropicProbFrameFinTwo := by
    rw [anisotropicProbFrameFinTwo_def, uniformProbMeasure_def]
    exact hasFiniteMoment_finiteProbMeasure 2 Φ _
  have hint_sq (x : EuclideanSpace ℝ (Fin 2)) :
      ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂anisotropicProbFrameFinTwo =
        (1 / 8 : ℝ) * (x 0) ^ 2 + (9 / 32 : ℝ) * (x 1) ^ 2 := by
    rw [anisotropicProbFrameFinTwo_def, integral_uniformProbMeasure, Fintype.card_fin,
      Fin.sum_univ_two, smul_eq_mul]
    have hx0 : ⟪x, EuclideanSpace.basisFun (Fin 2) ℝ 0⟫_ℝ = x 0 := by
      simp [PiLp.inner_apply, EuclideanSpace.basisFun_apply]
    have hx1 : ⟪x, EuclideanSpace.basisFun (Fin 2) ℝ 1⟫_ℝ = x 1 := by
      simp [PiLp.inner_apply, EuclideanSpace.basisFun_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_smul_right, hx0, hx1]
    ring
  have hnorm_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  have hS : probFrameMatrix anisotropicProbFrameFinTwo =
      Matrix.diagonal ![(1 / 8 : ℝ), 9 / 32] := by
    rw [probFrameMatrix_eq_secondMomentMatrix hmom]
    ext i j
    have hij : ProbabilityTheory.secondMomentMatrix anisotropicProbFrameFinTwo id i j =
        ∫ ω, ω i * ω j ∂anisotropicProbFrameFinTwo := by
      rw [ProbabilityTheory.secondMomentMatrix_apply]; rfl
    rw [hij, anisotropicProbFrameFinTwo_def, integral_uniformProbMeasure, Fintype.card_fin,
      Fin.sum_univ_two, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp [EuclideanSpace.basisFun_apply] <;> norm_num
  have hbounds : HasProbFrameBounds (1 / 8) (9 / 32) anisotropicProbFrameFinTwo := by
    refine ⟨hprob, hmom, by norm_num, by norm_num, fun x ↦ ?_⟩
    rw [hint_sq x, hnorm_sq x]
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hframe : IsProbFrame anisotropicProbFrameFinTwo := hbounds.isProbFrame
  have hnot_tight (A : ℝ) : ¬ IsTightProbFrame A anisotropicProbFrameFinTwo := by
    intro hT
    have h0 := (isTightProbFrame_iff A anisotropicProbFrameFinTwo).mp hT |>.2.2.2 (e 0)
    have h1 := (isTightProbFrame_iff A anisotropicProbFrameFinTwo).mp hT |>.2.2.2 (e 1)
    rw [hint_sq, e.orthonormal.norm_eq_one 0] at h0
    rw [hint_sq, e.orthonormal.norm_eq_one 1] at h1
    have he00 : (e 0) 0 = 1 := by simp [e, EuclideanSpace.basisFun_apply]
    have he01 : (e 0) 1 = 0 := by simp [e, EuclideanSpace.basisFun_apply]
    have he10 : (e 1) 0 = 0 := by simp [e, EuclideanSpace.basisFun_apply]
    have he11 : (e 1) 1 = 1 := by simp [e, EuclideanSpace.basisFun_apply]
    rw [he00, he01] at h0
    rw [he10, he11] at h1
    linarith
  have hnot_parseval : ¬ IsParsevalProbFrame anisotropicProbFrameFinTwo := fun hP ↦
    hnot_tight 1 ⟨hP.1, hP.2.1, zero_lt_one, fun x ↦ by rw [one_mul]; exact hP.2.2 x⟩
  have hnot_dirac (v : EuclideanSpace ℝ (Fin 2)) :
      anisotropicProbFrameFinTwo ≠ Measure.dirac v := by
    intro hdir
    have h0 := congrArg (fun ν : Measure _ ↦ ν {Φ 0}) hdir
    have hne01 : Φ 0 ≠ Φ 1 := by
      intro heq
      have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
      simp [Φ, e, EuclideanSpace.basisFun_apply] at hc
    have hmeas0 : anisotropicProbFrameFinTwo {Φ 0} = ENNReal.ofReal (2 : ℝ)⁻¹ := by
      change uniformProbMeasure Φ {Φ 0} = ENNReal.ofReal (2 : ℝ)⁻¹
      rw [uniformProbMeasure_def, finiteProbMeasure_apply_of_measurableSingletonClass,
        Fin.sum_univ_two, Set.indicator_of_mem (Set.mem_singleton _),
        Set.indicator_of_notMem (show Φ 1 ∉ ({Φ 0} : Set _) from hne01.symm)]
      simp
    rw [hmeas0, Measure.dirac_apply' v (measurableSet_singleton _)] at h0
    by_cases hv : v = Φ 0
    · rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hv), Pi.one_apply] at h0
      have h0' := congrArg ENNReal.toReal h0
      rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_one] at h0'
      norm_num at h0'
    · rw [Set.indicator_of_notMem (show v ∉ ({Φ 0} : Set _) from hv)] at h0
      have h0' := congrArg ENNReal.toReal h0
      rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_zero] at h0'
      norm_num at h0'
  have hsub_one (x : EuclideanSpace ℝ (Fin 2))
      (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      (TauCeti.wassersteinEDist 2 anisotropicProbFrameFinTwo
        (anisotropicProbFrameFinTwo.map (orthoProjCompl x))).toReal ≤ 1 := by
    have hsq : (TauCeti.wassersteinEDist 2 anisotropicProbFrameFinTwo
        (anisotropicProbFrameFinTwo.map (orthoProjCompl x))).toReal ^ 2 ≤ 1 ^ 2 := by
      rw [wasserstein_two_orthoProjCompl_sq_eq_quadForm hmom hx, hS]
      have hx1 : (x 0) ^ 2 + (x 1) ^ 2 = 1 := by
        rw [← hnorm_sq x, mem_sphere_zero_iff_norm.mp hx, one_pow]
      simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact (sq_le_sq₀ ENNReal.toReal_nonneg zero_le_one).mp hsq
  have hS_inv : (Matrix.diagonal ![(1 / 8 : ℝ), 9 / 32])⁻¹ =
      Matrix.diagonal ![(8 : ℝ), 32 / 9] := by
    let D₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 / 8 : ℝ), 9 / 32]
    let D₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(8 : ℝ), 32 / 9]
    have hmulL : D₂ * D₁ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [D₁, D₂]
    have hmulR : D₁ * D₂ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [D₁, D₂]
    let _ : Invertible D₁ := ⟨D₂, hmulL, hmulR⟩
    calc D₁⁻¹ = (D₂ * D₁) * D₁⁻¹ := by rw [hmulL, Matrix.one_mul]
      _ = D₂ * (D₁ * D₁⁻¹) := Matrix.mul_assoc _ _ _
      _ = D₂ := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
  have hSc : probFrameMatrix (canonicalDual anisotropicProbFrameFinTwo) =
      Matrix.diagonal ![(8 : ℝ), 32 / 9] := by
    rw [probFrameMatrix_canonicalDual hframe, hS, hS_inv]
  have hdist_c : (TauCeti.wassersteinEDist 2 anisotropicProbFrameFinTwo
      (canonicalDual anisotropicProbFrameFinTwo)).toReal ^ 2 = 2293 / 288 := by
    rw [wasserstein_canonicalDual_sq_eq_trace hframe, hS, hS_inv]
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  refine ⟨hS, hbounds, hframe, hnot_tight, hnot_parseval, hnot_dirac, hsub_one, hSc, hdist_c,
    fun ν hν ↦ wasserstein_canonicalDual_le_of_orthoProjCompl_le_one hν hsub_one⟩

end SummaryAndBenchmark

end MeasureTheory

end Papers.arxiv_2501_02602

end
