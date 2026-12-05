module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valentinian Lungu, Joni Shaska, Ioannis Kontoyiannis, and Urbashi Mitra, "Bayesian causal
discovery: Posterior concentration and optimal detection", arXiv:2507.16529,
https://arxiv.org/abs/2507.16529. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_16529/README.md. -/

public import Papers.arxiv_2507_16529.Posterior

/-!
# Bayesian Edge Detection and Neyman–Pearson Optimal Detector Equivalence

Formalization of the undirected support matrix `χ(S) = S + Sᵀ`, edge-absence events `𝒞_{ij}`,
composite Neyman–Pearson false positive and false negative error rates, mixture likelihood
representations, posterior threshold equivalence (Proposition 3), and the three-node maximal and
non-maximal Gaussian SEM examples from Sections 5 and 6.2 of Lungu, Shaska, Kontoyiannis, and
Mitra (`arXiv:2507.16529v1`).

## Source correspondence

- `\label{sec:edge_detection}` (Section 5): `undirectedSupport`, `edgeAbsentSet`,
  `edgePresentSet`, `priorNullEdgeWeight`, `priorAltEdgeWeight`,
  `lintegral_nullEdgeMixtureDensity_eq`, `lintegral_altEdgeMixtureDensity_eq`,
  `falsePositiveRate`, `falseNegativeRate`,
  `falsePositiveRate_eq_sum_priorNullEdgeWeight`, `falseNegativeRate_eq_sum_priorAltEdgeWeight`,
  `optimalDetector_iff_posteriorEdgeAbsentProb`.
- Section 6.2: `exampleMaximalDAG3`, `exampleMaximalWeights3`,
  `exampleNonMaximalDAG3`, `exampleNonMaximalWeights3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_16529

noncomputable section

open Digraph MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators CausalDAG Matrix

section EdgeDetection

variable {d n : ℕ}

/-! ### 1. Undirected Support Matrix and Edge-Absence Events -/

/-- The undirected support matrix `χ(S) = S + Sᵀ` of a DAG `D : CausalDAG d`. -/
@[expose] def undirectedSupport (D : CausalDAG d) : Matrix (Fin d) (Fin d) ℝ :=
  D.adjMatrix + D.adjMatrixᵀ

lemma undirectedSupport_def (D : CausalDAG d) :
    undirectedSupport D = D.adjMatrix + D.adjMatrixᵀ := rfl

/-- Entry evaluation of `undirectedSupport D`. -/
theorem undirectedSupport_apply (D : CausalDAG d) [DecidableRel D.1.Adj] (i j : Fin d) :
    undirectedSupport D i j = (if D.1.Adj j i then 1 else 0) + (if D.1.Adj i j then 1 else 0) := by
  simp [undirectedSupport_def]

/-- Entry `(i, j)` of `undirectedSupport D` vanishes iff neither `i → j` nor `j → i` is an arc of
`D`. -/
theorem undirectedSupport_apply_eq_zero_iff (D : CausalDAG d) (i j : Fin d) :
    undirectedSupport D i j = 0 ↔ ¬ D.1.Adj i j ∧ ¬ D.1.Adj j i := by
  classical
  rw [undirectedSupport_apply]
  split_ifs <;> simp_all

/-- Entry `(i, j)` of `undirectedSupport D` is nonzero iff `i` and `j` are adjacent in at least one
direction in `D`. -/
theorem undirectedSupport_apply_ne_zero_iff (D : CausalDAG d) (i j : Fin d) :
    undirectedSupport D i j ≠ 0 ↔ D.1.Adj i j ∨ D.1.Adj j i := by
  rw [ne_eq, undirectedSupport_apply_eq_zero_iff]
  tauto

/-- The event `𝒞_{ij}` of all DAGs `D : CausalDAG d` with no undirected edge between `i` and `j`.
-/
@[expose] def edgeAbsentSet (d : ℕ) (i j : Fin d) : Finset (CausalDAG d) :=
  Finset.univ.filter fun D : CausalDAG d ↦ undirectedSupport D i j = 0

lemma edgeAbsentSet_def (d : ℕ) (i j : Fin d) :
    edgeAbsentSet d i j = Finset.univ.filter fun D : CausalDAG d ↦ undirectedSupport D i j = 0 :=
  rfl

/-- Membership characterization for `edgeAbsentSet`. -/
@[simp]
theorem mem_edgeAbsentSet_iff {D : CausalDAG d} {i j : Fin d} :
    D ∈ edgeAbsentSet d i j ↔ undirectedSupport D i j = 0 := by
  simp [edgeAbsentSet_def]

/-- The complementary event `𝒞_{ij}^c` of all DAGs `D : CausalDAG d` having an edge between `i`
and `j`. -/
@[expose] def edgePresentSet (d : ℕ) (i j : Fin d) : Finset (CausalDAG d) :=
  Finset.univ.filter fun D : CausalDAG d ↦ undirectedSupport D i j ≠ 0

lemma edgePresentSet_def (d : ℕ) (i j : Fin d) :
    edgePresentSet d i j = Finset.univ.filter fun D : CausalDAG d ↦ undirectedSupport D i j ≠ 0 :=
  rfl

/-- Membership characterization for `edgePresentSet`. -/
@[simp]
theorem mem_edgePresentSet_iff {D : CausalDAG d} {i j : Fin d} :
    D ∈ edgePresentSet d i j ↔ undirectedSupport D i j ≠ 0 := by
  simp [edgePresentSet_def]

/-- `edgeAbsentSet d i j` and `edgePresentSet d i j` are disjoint. -/
theorem edgeAbsentSet_disjoint_edgePresentSet (d : ℕ) (i j : Fin d) :
    Disjoint (edgeAbsentSet d i j) (edgePresentSet d i j) := by
  rw [Finset.disjoint_left]
  intro D h0 h1
  exact (mem_edgePresentSet_iff.mp h1) (mem_edgeAbsentSet_iff.mp h0)

/-- `edgeAbsentSet d i j` and `edgePresentSet d i j` partition `Finset.univ`. -/
theorem edgeAbsentSet_union_edgePresentSet (d : ℕ) (i j : Fin d) :
    edgeAbsentSet d i j ∪ edgePresentSet d i j = Finset.univ := by
  ext D
  simp only [Finset.mem_union, mem_edgeAbsentSet_iff, mem_edgePresentSet_iff, Finset.mem_univ,
    iff_true]
  exact eq_or_ne _ 0

/-- Cardinality partition `(edgeAbsentSet d i j).card + (edgePresentSet d i j).card = |𝒢_d|`. -/
theorem card_edgeAbsentSet_add_card_edgePresentSet (d : ℕ) (i j : Fin d) :
    (edgeAbsentSet d i j).card + (edgePresentSet d i j).card = Fintype.card (CausalDAG d) := by
  rw [← Finset.card_union_of_disjoint (edgeAbsentSet_disjoint_edgePresentSet d i j),
    edgeAbsentSet_union_edgePresentSet, Finset.card_univ]

/-- The empty DAG `⊥` belongs to `edgeAbsentSet d i j`, so `edgeAbsentSet d i j` is nonempty. -/
theorem edgeAbsentSet_nonempty (d : ℕ) (i j : Fin d) : (edgeAbsentSet d i j).Nonempty :=
  ⟨⊥, mem_edgeAbsentSet_iff.mpr ((undirectedSupport_apply_eq_zero_iff ⊥ i j).mpr ⟨id, id⟩)⟩

private def singleEdgeDAG {i j : Fin d} (hij : i ≠ j) : CausalDAG d :=
  ⟨⟨fun a b ↦ a = j ∧ b = i⟩, by
    intro v hvv
    have hstep : ∀ {x y : Fin d},
        Relation.TransGen (fun a b : Fin d ↦ a = j ∧ b = i) x y → x = j ∧ y = i := by
      intro x y hxy
      induction hxy with
      | single h => exact h
      | tail _ h ih => exact ⟨ih.1, h.2⟩
    obtain ⟨rfl, rfl⟩ := hstep hvv
    exact hij rfl⟩

/-- Whenever `i ≠ j`, the single-edge DAG `j → i` lies in `edgePresentSet d i j`, so
`edgePresentSet d i j` is nonempty. -/
theorem edgePresentSet_nonempty {i j : Fin d} (hij : i ≠ j) : (edgePresentSet d i j).Nonempty := by
  refine ⟨singleEdgeDAG hij, mem_edgePresentSet_iff.mpr ?_⟩
  rw [undirectedSupport_apply_ne_zero_iff]
  exact .inr ⟨rfl, rfl⟩

/-! ### 2. Uniform Model Prior, Mixture Densities, and Neyman–Pearson Error Rates -/

/-- The uniform prior probability `π(S) = 1 / |𝒢_d|` on `CausalDAG d`. -/
@[expose] def uniformDagPrior (d : ℕ) : ℝ :=
  ((Fintype.card (CausalDAG d) : ℝ))⁻¹

lemma uniformDagPrior_def (d : ℕ) :
    uniformDagPrior d = ((Fintype.card (CausalDAG d) : ℝ))⁻¹ := rfl

/-- `uniformDagPrior d` is strictly positive for all `d`. -/
theorem uniformDagPrior_pos (d : ℕ) : 0 < uniformDagPrior d := by
  rw [uniformDagPrior_def]
  have hpos : 0 < Fintype.card (CausalDAG d) := Fintype.card_pos
  positivity

/-- The prior probability `π(𝒞_{ij})` that no undirected edge exists between `i` and `j`. -/
@[expose] def priorEdgeAbsentProb (d : ℕ) (i j : Fin d) : ℝ :=
  (edgeAbsentSet d i j).card * uniformDagPrior d

lemma priorEdgeAbsentProb_def (d : ℕ) (i j : Fin d) :
    priorEdgeAbsentProb d i j = (edgeAbsentSet d i j).card * uniformDagPrior d := rfl

/-- The prior probability `π(𝒞_{ij}^c)` that an undirected edge exists between `i` and `j`. -/
@[expose] def priorEdgePresentProb (d : ℕ) (i j : Fin d) : ℝ :=
  (edgePresentSet d i j).card * uniformDagPrior d

lemma priorEdgePresentProb_def (d : ℕ) (i j : Fin d) :
    priorEdgePresentProb d i j = (edgePresentSet d i j).card * uniformDagPrior d := rfl

/-- `priorEdgeAbsentProb d i j` is strictly positive for every pair `(i, j)`. -/
theorem priorEdgeAbsentProb_pos (d : ℕ) (i j : Fin d) : 0 < priorEdgeAbsentProb d i j := by
  rw [priorEdgeAbsentProb_def]
  exact mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr (edgeAbsentSet_nonempty d i j)))
    (uniformDagPrior_pos d)

/-- `priorEdgePresentProb d i j` is strictly positive whenever `i ≠ j`. -/
theorem priorEdgePresentProb_pos {i j : Fin d} (hij : i ≠ j) : 0 < priorEdgePresentProb d i j := by
  rw [priorEdgePresentProb_def]
  exact mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr (edgePresentSet_nonempty hij)))
    (uniformDagPrior_pos d)

/-- For every pair `(i, j)`, `π(𝒞_{ij}) + π(𝒞_{ij}^c) = 1`. -/
theorem priorEdgeAbsentProb_add_priorEdgePresentProb (d : ℕ) (i j : Fin d) :
    priorEdgeAbsentProb d i j + priorEdgePresentProb d i j = 1 := by
  rw [priorEdgeAbsentProb_def, priorEdgePresentProb_def, ← add_mul, ← Nat.cast_add,
    card_edgeAbsentSet_add_card_edgePresentSet, uniformDagPrior_def]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

/-- The set of strictly lower-triangular index pairs `(i, j)` with `j < i` (matching `i > j`). -/
@[expose] def upperPairs (d : ℕ) : Finset (Fin d × Fin d) :=
  Finset.univ.filter fun p : Fin d × Fin d ↦ p.2 < p.1

lemma upperPairs_def (d : ℕ) :
    upperPairs d = Finset.univ.filter fun p : Fin d × Fin d ↦ p.2 < p.1 := rfl

/-- Membership characterization for `upperPairs`. -/
@[simp]
theorem mem_upperPairs_iff {p : Fin d × Fin d} : p ∈ upperPairs d ↔ p.2 < p.1 := by
  simp [upperPairs_def]

/-- Whenever `2 ≤ d`, `upperPairs d` is nonempty. -/
theorem upperPairs_nonempty {d : ℕ} (hd : 2 ≤ d) : (upperPairs d).Nonempty :=
  ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), mem_upperPairs_iff.mpr Nat.zero_lt_one⟩

/-- Pair weight `u_{ij}^+ = π(𝒞_{ij}) / ∑_{k > l} π(𝒞_{kl})` in the false positive rate. -/
@[expose] def priorNullEdgeWeight (d : ℕ) (i j : Fin d) : ℝ :=
  priorEdgeAbsentProb d i j / ∑ p ∈ upperPairs d, priorEdgeAbsentProb d p.1 p.2

lemma priorNullEdgeWeight_def (d : ℕ) (i j : Fin d) :
    priorNullEdgeWeight d i j =
      priorEdgeAbsentProb d i j / ∑ p ∈ upperPairs d, priorEdgeAbsentProb d p.1 p.2 := rfl

/-- Pair weight `u_{ij}^- = π(𝒞_{ij}^c) / ∑_{k > l} π(𝒞_{kl}^c)` in the false negative rate. -/
@[expose] def priorAltEdgeWeight (d : ℕ) (i j : Fin d) : ℝ :=
  priorEdgePresentProb d i j / ∑ p ∈ upperPairs d, priorEdgePresentProb d p.1 p.2

lemma priorAltEdgeWeight_def (d : ℕ) (i j : Fin d) :
    priorAltEdgeWeight d i j =
      priorEdgePresentProb d i j / ∑ p ∈ upperPairs d, priorEdgePresentProb d p.1 p.2 := rfl

private lemma sum_priorEdgeAbsentProb_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < ∑ p ∈ upperPairs d, priorEdgeAbsentProb d p.1 p.2 :=
  Finset.sum_pos (fun _ _ ↦ priorEdgeAbsentProb_pos d _ _) (upperPairs_nonempty hd)

private lemma sum_priorEdgePresentProb_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < ∑ p ∈ upperPairs d, priorEdgePresentProb d p.1 p.2 :=
  Finset.sum_pos
    (fun _ hp ↦ priorEdgePresentProb_pos (ne_of_gt (mem_upperPairs_iff.mp hp)))
    (upperPairs_nonempty hd)

/-- Whenever `2 ≤ d`, `priorNullEdgeWeight d i j` is strictly positive. -/
theorem priorNullEdgeWeight_pos {d : ℕ} (hd : 2 ≤ d) (i j : Fin d) :
    0 < priorNullEdgeWeight d i j :=
  div_pos (priorEdgeAbsentProb_pos d i j) (sum_priorEdgeAbsentProb_pos hd)

/-- Whenever `2 ≤ d` and `i ≠ j`, `priorAltEdgeWeight d i j` is strictly positive. -/
theorem priorAltEdgeWeight_pos {d : ℕ} (hd : 2 ≤ d) {i j : Fin d} (hij : i ≠ j) :
    0 < priorAltEdgeWeight d i j :=
  div_pos (priorEdgePresentProb_pos hij) (sum_priorEdgePresentProb_pos hd)

/-- The marginal data law `ρ(· | S)` on `Fin n → EuclideanSpace ℝ (Fin d)` induced by DAG `D`
after integrating out the Gaussian edge weights `w ~ N(0, σ_w^2 I)`. -/
@[expose] def semLawMixture (n : ℕ) (D : CausalDAG d) (σ σw : ℝ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun xs ↦ ENNReal.ofReal (semMarginalLikelihood D σ σw xs)

lemma semLawMixture_def (n : ℕ) (D : CausalDAG d) (σ σw : ℝ) :
    semLawMixture n D σ σw =
      volume.withDensity fun xs ↦ ENNReal.ofReal (semMarginalLikelihood D σ σw xs) := rfl

private lemma measurable_semLikelihood (A : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    Measurable (fun xs : Fin n → EuclideanSpace ℝ (Fin d) ↦ semLikelihood A σ xs) := by
  simp only [semLikelihood_def]
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x - A.toEuclideanLin x) :=
    continuous_id.sub (LinearMap.continuous_of_finiteDimensional _)
  exact (measurable_multivariateGaussianPDFReal _ _).comp
    (hcont.measurable.comp (measurable_pi_apply i))

private lemma lintegral_semLikelihood_eq_one (D : CausalDAG d) {σ : ℝ} (hσ : 0 < σ)
    (w : ∀ j : Fin d, D.ParentIdx j → ℝ) :
    ∫⁻ xs : Fin n → EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (semLikelihood (D.semMatrix w) σ xs) = 1 := by
  have heq : (fun xs : Fin n → EuclideanSpace ℝ (Fin d) ↦ semLikelihood (D.semMatrix w) σ xs) =
      fun xs ↦ ∏ i : Fin n, multivariateGaussianPDFReal 0 (semCov (D.semMatrix w) σ) (xs i) :=
    funext (semLikelihood_eq_prod_multivariateGaussianPDFReal
      (fun _ _ h ↦ D.semMatrix_supported w h) hσ)
  have hpd : (semCov (D.semMatrix w) σ).PosDef :=
    posDef_semCov (fun _ _ h ↦ D.semMatrix_supported w h) hσ
  have hlint_i : ∀ _ : Fin n,
      ∫⁻ x, ENNReal.ofReal (multivariateGaussianPDFReal 0 (semCov (D.semMatrix w) σ) x) = 1 :=
    fun _ ↦ by
      have hwd : (volume.withDensity
          (multivariateGaussianPDF 0 (semCov (D.semMatrix w) σ))) Set.univ = 1 := by
        rw [← multivariateGaussian_eq_withDensity hpd 0]; exact measure_univ
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hwd
      simpa [multivariateGaussianPDF_def] using hwd
  have hint_i : ∀ _ : Fin n,
      Integrable (multivariateGaussianPDFReal 0 (semCov (D.semMatrix w) σ)) volume := fun i ↦ by
    refine ⟨(measurable_multivariateGaussianPDFReal _ _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq' : (fun x ↦ ‖multivariateGaussianPDFReal 0 (semCov (D.semMatrix w) σ) x‖ₑ) =
        fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal 0 (semCov (D.semMatrix w) σ) x) :=
      funext fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (multivariateGaussianPDFReal_nonneg _ _ x)]
    rw [heq', hlint_i i]; exact ENNReal.one_lt_top
  have hint_prod : Integrable
      (fun xs : Fin n → EuclideanSpace ℝ (Fin d) ↦ semLikelihood (D.semMatrix w) σ xs) volume := by
    rw [heq]; exact Integrable.fintype_prod hint_i
  have hint_eq_one :
      ∫ xs : Fin n → EuclideanSpace ℝ (Fin d), semLikelihood (D.semMatrix w) σ xs = 1 := by
    rw [heq, integral_fintype_prod_volume_eq_prod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hof : ENNReal.ofReal
        (∫ x, multivariateGaussianPDFReal 0 (semCov (D.semMatrix w) σ) x) = ENNReal.ofReal 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal (hint_i i)
        (.of_forall (multivariateGaussianPDFReal_nonneg _ _)), hlint_i i, ENNReal.ofReal_one]
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg (multivariateGaussianPDFReal_nonneg _ _)) zero_le_one).mp hof
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod (.of_forall (semLikelihood_nonneg _ _)),
    hint_eq_one, ENNReal.ofReal_one]

private lemma measurable_uncurry_semLikelihood_mul_weightPriorPDF (D : CausalDAG d) (σ σw : ℝ) :
    Measurable (Function.uncurry fun (xs : Fin n → EuclideanSpace ℝ (Fin d))
      (w : (j : Fin d) → D.ParentIdx j → ℝ) ↦
      ENNReal.ofReal (semLikelihood (D.semMatrix w) σ xs * weightPriorPDF D σw w)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  have hm_lik : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) ×
      ((j : Fin d) → D.ParentIdx j → ℝ) ↦ semLikelihood (D.semMatrix p.2) σ p.1) := by
    simp only [semLikelihood_def]
    refine Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_multivariateGaussianPDFReal _ _).comp
        (((measurable_pi_apply i).comp measurable_fst).sub ?_)
    have hvec : (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) ×
        ((j : Fin d) → D.ParentIdx j → ℝ) ↦
        (D.semMatrix p.2).toEuclideanLin (p.1 i)) =
        fun p ↦ WithLp.toLp 2 fun k : Fin d ↦
          ∑ r : Fin d, D.semMatrix p.2 k r * (p.1 i).ofLp r := by
      funext p; ext k
      have hmul : ((D.semMatrix p.2).toEuclideanLin (p.1 i)).ofLp =
          (D.semMatrix p.2).mulVec (p.1 i).ofLp := by
        simpa only [Matrix.toLin'_apply] using
          Matrix.ofLp_toLpLin (p := 2) (q := 2) (D.semMatrix p.2) (p.1 i)
      exact congrFun hmul k
    rw [hvec]
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun k ↦ ?_)
    refine Finset.measurable_sum Finset.univ fun r _ ↦ Measurable.mul ?_ ?_
    · classical
      have hmat_entry : (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) ×
          ((j : Fin d) → D.ParentIdx j → ℝ) ↦ D.semMatrix p.2 k r) =
          fun p ↦ if h : D.1.Adj r k then p.2 k ⟨r, h⟩ else 0 := by
        funext p; by_cases hrk : D.1.Adj r k
        · rw [CausalDAG.semMatrix_apply_of_adj p.2 hrk]; simp [hrk]
        · rw [CausalDAG.semMatrix_apply_of_not_adj p.2 hrk]; simp [hrk]
      rw [hmat_entry]
      by_cases hrk : D.1.Adj r k
      · simp only [hrk, ↓reduceDIte]
        exact (measurable_pi_apply (⟨r, hrk⟩ : D.ParentIdx k)).comp
          ((measurable_pi_apply k).comp measurable_snd)
      · simp only [hrk, ↓reduceDIte]; exact measurable_const
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r).measurable.comp
        ((measurable_pi_apply i).comp measurable_fst))
  have hm_pr : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) ×
      ((j : Fin d) → D.ParentIdx j → ℝ) ↦ weightPriorPDF D σw p.2) := by
    simp only [weightPriorPDF_def]
    refine Finset.measurable_prod Finset.univ fun j _ ↦
      Finset.measurable_prod Finset.univ fun q _ ↦ ?_
    exact (measurable_gaussianPDFReal 0 _).comp
      ((measurable_pi_apply q).comp ((measurable_pi_apply j).comp measurable_snd))
  exact hm_lik.mul hm_pr

private lemma ofReal_semMarginalLikelihood_eq_lintegral (D : CausalDAG d) {σ σw : ℝ}
    (hσ : 0 < σ) (hσw : 0 < σw) (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (semMarginalLikelihood D σ σw xs) =
      ∫⁻ w : (j : Fin d) → D.ParentIdx j → ℝ,
        ENNReal.ofReal (semLikelihood (D.semMatrix w) σ xs * weightPriorPDF D σw w) := by
  rw [semMarginalLikelihood_def, ofReal_integral_eq_lintegral_ofReal
    (integrable_semLikelihood_mul_weightPriorPDF D hσ hσw xs)
    (.of_forall fun w ↦
      mul_nonneg (semLikelihood_nonneg _ _ _) (weightPriorPDF_nonneg _ _ _))]

private lemma measurable_ofReal_semMarginalLikelihood (D : CausalDAG d) {σ σw : ℝ}
    (hσ : 0 < σ) (hσw : 0 < σw) :
    Measurable (fun xs : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (semMarginalLikelihood D σ σw xs)) := by
  have hrew : (fun xs : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (semMarginalLikelihood D σ σw xs)) =
      fun xs ↦ ∫⁻ w : (j : Fin d) → D.ParentIdx j → ℝ,
        ENNReal.ofReal (semLikelihood (D.semMatrix w) σ xs * weightPriorPDF D σw w) :=
    funext (ofReal_semMarginalLikelihood_eq_lintegral D hσ hσw)
  rw [hrew]
  exact (measurable_uncurry_semLikelihood_mul_weightPriorPDF D σ σw).lintegral_prod_right'

/-- Whenever `0 < σ` and `0 < σw`, `semLawMixture n D σ σw` is a probability measure. -/
theorem isProbabilityMeasure_semLawMixture (n : ℕ) (D : CausalDAG d) {σ σw : ℝ} (hσ : 0 < σ)
    (hσw : 0 < σw) : IsProbabilityMeasure (semLawMixture n D σ σw) where
  measure_univ := by
    rw [semLawMixture_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hrew : (fun xs : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (semMarginalLikelihood D σ σw xs)) =
        fun xs ↦ ∫⁻ w : (j : Fin d) → D.ParentIdx j → ℝ,
          ENNReal.ofReal (semLikelihood (D.semMatrix w) σ xs * weightPriorPDF D σw w) :=
      funext (ofReal_semMarginalLikelihood_eq_lintegral D hσ hσw)
    rw [hrew,
      lintegral_lintegral_swap
        (measurable_uncurry_semLikelihood_mul_weightPriorPDF D σ σw).aemeasurable]
    have hinner : ∀ w : (j : Fin d) → D.ParentIdx j → ℝ,
        (∫⁻ xs : Fin n → EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (semLikelihood (D.semMatrix w) σ xs * weightPriorPDF D σw w)) =
        ENNReal.ofReal (weightPriorPDF D σw w) := fun w ↦ by
      have hmul : (fun xs : Fin n → EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (semLikelihood (D.semMatrix w) σ xs * weightPriorPDF D σw w)) =
          fun xs ↦ ENNReal.ofReal (semLikelihood (D.semMatrix w) σ xs) *
            ENNReal.ofReal (weightPriorPDF D σw w) :=
        funext fun xs ↦ ENNReal.ofReal_mul (semLikelihood_nonneg _ _ _)
      have hm_xs : Measurable (fun xs : Fin n → EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (semLikelihood (D.semMatrix w) σ xs)) :=
        ENNReal.measurable_ofReal.comp (measurable_semLikelihood (D.semMatrix w) σ)
      rw [hmul, lintegral_mul_const _ hm_xs, lintegral_semLikelihood_eq_one D hσ w, one_mul]
    simp_rw [hinner]
    have hint_w : Integrable (weightPriorPDF D σw) volume := by
      have hdef : weightPriorPDF D σw = fun w ↦
          ∏ j : Fin d, ∏ p : D.ParentIdx j, gaussianPDFReal 0 (σw ^ 2).toNNReal (w j p) :=
        funext (weightPriorPDF_def D σw)
      have hvol : (volume : Measure ((j : Fin d) → D.ParentIdx j → ℝ)) =
          Measure.pi (fun j : Fin d ↦ (volume : Measure (D.ParentIdx j → ℝ))) :=
        volume_pi.symm
      rw [hdef, hvol]
      refine Integrable.fintype_prod_dep (f := fun j (wj : D.ParentIdx j → ℝ) ↦
        ∏ p : D.ParentIdx j, gaussianPDFReal 0 (σw ^ 2).toNNReal (wj p)) fun j ↦ ?_
      have hvol_j : (volume : Measure (D.ParentIdx j → ℝ)) =
          Measure.pi (fun _ : D.ParentIdx j ↦ (volume : Measure ℝ)) := volume_pi.symm
      rw [hvol_j]
      exact Integrable.fintype_prod fun _ ↦ integrable_gaussianPDFReal 0 _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_w (.of_forall (weightPriorPDF_nonneg D σw)),
      integral_weightPriorPDF D hσw, ENNReal.ofReal_one]

/-- The null conditional mixture probability `𝒫̄_{ij,n}(E)` of event `E` given `χ_{ij}(S) = 0`. -/
@[expose] def nullEdgeMixtureProb (σ σw : ℝ) (i j : Fin d)
    (E : Set (Fin n → EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ D ∈ edgeAbsentSet d i j,
    ((semLawMixture n D σ σw).real E / priorEdgeAbsentProb d i j) * uniformDagPrior d

lemma nullEdgeMixtureProb_def (σ σw : ℝ) (i j : Fin d)
    (E : Set (Fin n → EuclideanSpace ℝ (Fin d))) :
    nullEdgeMixtureProb σ σw i j E =
      ∑ D ∈ edgeAbsentSet d i j,
        ((semLawMixture n D σ σw).real E / priorEdgeAbsentProb d i j) * uniformDagPrior d := rfl

/-- The alternative conditional mixture probability `𝒬̄_{ij,n}(E)` of event `E` given
`χ_{ij}(S) ≠ 0`. -/
@[expose] def altEdgeMixtureProb (σ σw : ℝ) (i j : Fin d)
    (E : Set (Fin n → EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ D ∈ edgePresentSet d i j,
    ((semLawMixture n D σ σw).real E / priorEdgePresentProb d i j) * uniformDagPrior d

lemma altEdgeMixtureProb_def (σ σw : ℝ) (i j : Fin d)
    (E : Set (Fin n → EuclideanSpace ℝ (Fin d))) :
    altEdgeMixtureProb σ σw i j E =
      ∑ D ∈ edgePresentSet d i j,
        ((semLawMixture n D σ σw).real E / priorEdgePresentProb d i j) * uniformDagPrior d := rfl

/-- The null mixture density `p_{ij,n}(X^n)` of `𝒫̄_{ij,n}`. -/
@[expose] def nullEdgeMixtureDensity (σ σw : ℝ) (i j : Fin d)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ D ∈ edgeAbsentSet d i j,
    (semMarginalLikelihood D σ σw xs / priorEdgeAbsentProb d i j) * uniformDagPrior d

lemma nullEdgeMixtureDensity_def (σ σw : ℝ) (i j : Fin d)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    nullEdgeMixtureDensity σ σw i j xs =
      ∑ D ∈ edgeAbsentSet d i j,
        (semMarginalLikelihood D σ σw xs / priorEdgeAbsentProb d i j) * uniformDagPrior d := rfl

/-- The alternative mixture density `q_{ij,n}(X^n)` of `𝒬̄_{ij,n}`. -/
@[expose] def altEdgeMixtureDensity (σ σw : ℝ) (i j : Fin d)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ D ∈ edgePresentSet d i j,
    (semMarginalLikelihood D σ σw xs / priorEdgePresentProb d i j) * uniformDagPrior d

lemma altEdgeMixtureDensity_def (σ σw : ℝ) (i j : Fin d)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    altEdgeMixtureDensity σ σw i j xs =
      ∑ D ∈ edgePresentSet d i j,
        (semMarginalLikelihood D σ σw xs / priorEdgePresentProb d i j) * uniformDagPrior d := rfl

private lemma lintegral_sum_semMarginalLikelihood (S : Finset (CausalDAG d)) {c σ σw : ℝ}
    (hc : 0 < c) (hσ : 0 < σ) (hσw : 0 < σw)
    {E : Set (Fin n → EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    ∫⁻ xs in E, ENNReal.ofReal
      (∑ D ∈ S, (semMarginalLikelihood D σ σw xs / c) * uniformDagPrior d) =
      ENNReal.ofReal
        (∑ D ∈ S, ((semLawMixture n D σ σw).real E / c) * uniformDagPrior d) := by
  have hpi : 0 < uniformDagPrior d := uniformDagPrior_pos d
  have hlhs : (fun xs : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (∑ D ∈ S, (semMarginalLikelihood D σ σw xs / c) * uniformDagPrior d)) =
      fun xs ↦ ∑ D ∈ S, ENNReal.ofReal (semMarginalLikelihood D σ σw xs) *
        ENNReal.ofReal (c⁻¹ * uniformDagPrior d) := by
    funext xs
    rw [ENNReal.ofReal_sum_of_nonneg fun D _ ↦
      mul_nonneg (div_nonneg (semMarginalLikelihood_pos D hσ hσw xs).le hc.le) hpi.le]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [div_eq_mul_inv, mul_assoc, ENNReal.ofReal_mul (semMarginalLikelihood_pos D hσ hσw xs).le]
  rw [hlhs, lintegral_finsetSum _ fun D _ ↦
      (measurable_ofReal_semMarginalLikelihood D hσ hσw).mul_const _,
    ENNReal.ofReal_sum_of_nonneg fun D _ ↦
      mul_nonneg (div_nonneg measureReal_nonneg hc.le) hpi.le]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  have _ : IsProbabilityMeasure (semLawMixture n D σ σw) :=
    isProbabilityMeasure_semLawMixture n D hσ hσw
  rw [lintegral_mul_const _ (measurable_ofReal_semMarginalLikelihood D hσ hσw),
    ← withDensity_apply _ hE, ← semLawMixture_def,
    div_eq_mul_inv, mul_assoc, ENNReal.ofReal_mul measureReal_nonneg,
    Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- `nullEdgeMixtureDensity` is the Lebesgue density of `nullEdgeMixtureProb` (Section 5). -/
theorem lintegral_nullEdgeMixtureDensity_eq {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    (i j : Fin d) {E : Set (Fin n → EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    ∫⁻ xs in E, ENNReal.ofReal (nullEdgeMixtureDensity σ σw i j xs) =
      ENNReal.ofReal (nullEdgeMixtureProb σ σw i j E) := by
  simpa only [nullEdgeMixtureDensity_def, nullEdgeMixtureProb_def] using
    lintegral_sum_semMarginalLikelihood (edgeAbsentSet d i j) (priorEdgeAbsentProb_pos d i j)
      hσ hσw hE

/-- `altEdgeMixtureDensity` is the Lebesgue density of `altEdgeMixtureProb` (Section 5). -/
theorem lintegral_altEdgeMixtureDensity_eq {i j : Fin d} (hij : i ≠ j)
    {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    {E : Set (Fin n → EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    ∫⁻ xs in E, ENNReal.ofReal (altEdgeMixtureDensity σ σw i j xs) =
      ENNReal.ofReal (altEdgeMixtureProb σ σw i j E) := by
  simpa only [altEdgeMixtureDensity_def, altEdgeMixtureProb_def] using
    lintegral_sum_semMarginalLikelihood (edgePresentSet d i j) (priorEdgePresentProb_pos hij)
      hσ hσw hE

/-- The false positive detection rate `ε_n^+(χ̂)` under the uniform DAG prior and Gaussian SEM
likelihood. -/
@[expose] def falsePositiveRate
    (χ_hat : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin d → Fin d → Bool) (σ σw : ℝ) : ℝ :=
  (∑ D : CausalDAG d, ∑ p ∈ upperPairs d,
      if D ∈ edgeAbsentSet d p.1 p.2 then
        uniformDagPrior d * (semLawMixture n D σ σw).real {xs | χ_hat xs p.1 p.2 = true}
      else 0) /
    ∑ p ∈ upperPairs d, priorEdgeAbsentProb d p.1 p.2

lemma falsePositiveRate_def (χ_hat : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin d → Fin d → Bool)
    (σ σw : ℝ) :
    falsePositiveRate χ_hat σ σw =
      (∑ D : CausalDAG d, ∑ p ∈ upperPairs d,
          if D ∈ edgeAbsentSet d p.1 p.2 then
            uniformDagPrior d * (semLawMixture n D σ σw).real {xs | χ_hat xs p.1 p.2 = true}
          else 0) /
        ∑ p ∈ upperPairs d, priorEdgeAbsentProb d p.1 p.2 := rfl

/-- The false negative detection rate `ε_n^-(χ̂)` under the uniform DAG prior and Gaussian SEM
likelihood. -/
@[expose] def falseNegativeRate
    (χ_hat : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin d → Fin d → Bool) (σ σw : ℝ) : ℝ :=
  (∑ D : CausalDAG d, ∑ p ∈ upperPairs d,
      if D ∈ edgePresentSet d p.1 p.2 then
        uniformDagPrior d * (semLawMixture n D σ σw).real {xs | χ_hat xs p.1 p.2 = false}
      else 0) /
    ∑ p ∈ upperPairs d, priorEdgePresentProb d p.1 p.2

lemma falseNegativeRate_def (χ_hat : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin d → Fin d → Bool)
    (σ σw : ℝ) :
    falseNegativeRate χ_hat σ σw =
      (∑ D : CausalDAG d, ∑ p ∈ upperPairs d,
          if D ∈ edgePresentSet d p.1 p.2 then
            uniformDagPrior d * (semLawMixture n D σ σw).real {xs | χ_hat xs p.1 p.2 = false}
          else 0) /
        ∑ p ∈ upperPairs d, priorEdgePresentProb d p.1 p.2 := rfl

/-- Mixture decomposition of the false positive rate:
`ε_n^+(χ̂) = ∑_{i > j} u_{ij}^+ 𝒫̄_{ij,n}(χ̂_{ij} = 1)`. -/
theorem falsePositiveRate_eq_sum_priorNullEdgeWeight
    (χ_hat : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin d → Fin d → Bool) (σ σw : ℝ) :
    falsePositiveRate χ_hat σ σw =
      ∑ p ∈ upperPairs d,
        priorNullEdgeWeight d p.1 p.2 *
          nullEdgeMixtureProb σ σw p.1 p.2 {xs | χ_hat xs p.1 p.2 = true} := by
  rw [falsePositiveRate_def, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hpi : priorEdgeAbsentProb d p.1 p.2 ≠ 0 := (priorEdgeAbsentProb_pos d p.1 p.2).ne'
  rw [priorNullEdgeWeight_def, nullEdgeMixtureProb_def, ← Finset.sum_filter, div_mul_eq_mul_div,
    mul_comm (priorEdgeAbsentProb d p.1 p.2), Finset.sum_mul]
  congr 1
  refine Finset.sum_congr (by ext D; simp) fun D _ ↦ ?_
  calc
    uniformDagPrior d * (semLawMixture n D σ σw).real {xs | χ_hat xs p.1 p.2 = true}
      = ((semLawMixture n D σ σw).real {xs | χ_hat xs p.1 p.2 = true} *
          (priorEdgeAbsentProb d p.1 p.2 / priorEdgeAbsentProb d p.1 p.2)) * uniformDagPrior d := by
        rw [div_self hpi, mul_one, mul_comm]
    _ = ((semLawMixture n D σ σw).real {xs | χ_hat xs p.1 p.2 = true} /
          priorEdgeAbsentProb d p.1 p.2) *
        uniformDagPrior d * priorEdgeAbsentProb d p.1 p.2 := by ring

/-- Mixture decomposition of the false negative rate:
`ε_n^-(χ̂) = ∑_{i > j} u_{ij}^- 𝒬̄_{ij,n}(χ̂_{ij} = 0)`. -/
theorem falseNegativeRate_eq_sum_priorAltEdgeWeight
    (χ_hat : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin d → Fin d → Bool) (σ σw : ℝ) :
    falseNegativeRate χ_hat σ σw =
      ∑ p ∈ upperPairs d,
        priorAltEdgeWeight d p.1 p.2 *
          altEdgeMixtureProb σ σw p.1 p.2 {xs | χ_hat xs p.1 p.2 = false} := by
  rw [falseNegativeRate_def, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hij : p.1 ≠ p.2 := ne_of_gt (mem_upperPairs_iff.mp hp)
  have hpi : priorEdgePresentProb d p.1 p.2 ≠ 0 := (priorEdgePresentProb_pos hij).ne'
  rw [priorAltEdgeWeight_def, altEdgeMixtureProb_def, ← Finset.sum_filter, div_mul_eq_mul_div,
    mul_comm (priorEdgePresentProb d p.1 p.2), Finset.sum_mul]
  congr 1
  refine Finset.sum_congr (by ext D; simp) fun D _ ↦ ?_
  calc
    uniformDagPrior d * (semLawMixture n D σ σw).real {xs | χ_hat xs p.1 p.2 = false}
      = ((semLawMixture n D σ σw).real {xs | χ_hat xs p.1 p.2 = false} *
          (priorEdgePresentProb d p.1 p.2 / priorEdgePresentProb d p.1 p.2)) *
        uniformDagPrior d := by rw [div_self hpi, mul_one, mul_comm]
    _ = ((semLawMixture n D σ σw).real {xs | χ_hat xs p.1 p.2 = false} /
          priorEdgePresentProb d p.1 p.2) *
        uniformDagPrior d * priorEdgePresentProb d p.1 p.2 := by ring

/-! ### 3. Posterior Edge-Absence Probability and Optimal Detector Equivalence -/

/-- The total marginal data density `f(X^n) = ∑_S f(X^n | S) π(S)` under the uniform DAG prior. -/
@[expose] def evidenceMarginalLikelihood (σ σw : ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ D : CausalDAG d, semMarginalLikelihood D σ σw xs * uniformDagPrior d

lemma evidenceMarginalLikelihood_def (σ σw : ℝ) (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    evidenceMarginalLikelihood σ σw xs =
      ∑ D : CausalDAG d, semMarginalLikelihood D σ σw xs * uniformDagPrior d := rfl

private lemma evidenceMarginalLikelihood_mul_semPosterior_eq (D : CausalDAG d) {σ σw : ℝ}
    (hσ : 0 < σ) (hσw : 0 < σw) (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    evidenceMarginalLikelihood σ σw xs * semPosterior D σ σw xs =
      semMarginalLikelihood D σ σw xs * uniformDagPrior d := by
  rw [evidenceMarginalLikelihood_def, semPosterior_def, ← Finset.sum_mul]
  have hden : ∑ D' : CausalDAG d, semMarginalLikelihood D' σ σw xs ≠ 0 :=
    (Finset.sum_pos (fun D' _ ↦ semMarginalLikelihood_pos D' hσ hσw xs)
      (CausalDAG.univ_nonempty d)).ne'
  calc
    (∑ D' : CausalDAG d, semMarginalLikelihood D' σ σw xs) * uniformDagPrior d *
        (semMarginalLikelihood D σ σw xs / ∑ D' : CausalDAG d, semMarginalLikelihood D' σ σw xs)
      = ((∑ D' : CausalDAG d, semMarginalLikelihood D' σ σw xs) /
          ∑ D' : CausalDAG d, semMarginalLikelihood D' σ σw xs) *
        (semMarginalLikelihood D σ σw xs * uniformDagPrior d) := by ring
    _ = semMarginalLikelihood D σ σw xs * uniformDagPrior d := by rw [div_self hden, one_mul]

/-- The posterior probability `π(χ_{ij}(S) = 0 | X^n)` that no undirected edge exists between
`i` and `j`. -/
@[expose] def posteriorEdgeAbsentProb (σ σw : ℝ) (i j : Fin d)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ D ∈ edgeAbsentSet d i j, semPosterior D σ σw xs

lemma posteriorEdgeAbsentProb_def (σ σw : ℝ) (i j : Fin d)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    posteriorEdgeAbsentProb σ σw i j xs =
      ∑ D ∈ edgeAbsentSet d i j, semPosterior D σ σw xs := rfl

/-- `posteriorEdgeAbsentProb σ σw i j xs` is strictly positive whenever `0 < σ` and `0 < σw`. -/
theorem posteriorEdgeAbsentProb_pos {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw) (i j : Fin d)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) : 0 < posteriorEdgeAbsentProb σ σw i j xs :=
  Finset.sum_pos (fun D _ ↦ semPosterior_pos D hσ hσw xs) (edgeAbsentSet_nonempty d i j)

/-- Complementary posterior probability identity
`1 - π(χ_{ij}(S) = 0 | X^n) = ∑_{S ∈ 𝒞_{ij}^c} π(S | X^n)`. -/
theorem one_sub_posteriorEdgeAbsentProb_eq {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw) (i j : Fin d)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    1 - posteriorEdgeAbsentProb σ σw i j xs =
      ∑ D ∈ edgePresentSet d i j, semPosterior D σ σw xs := by
  have hsum : ∑ D : CausalDAG d, semPosterior D σ σw xs = 1 := sum_semPosterior_eq_one hσ hσw xs
  rw [← hsum, posteriorEdgeAbsentProb_def, ← edgeAbsentSet_union_edgePresentSet d i j,
    Finset.sum_union (edgeAbsentSet_disjoint_edgePresentSet d i j)]
  ring

/-- `posteriorEdgeAbsentProb σ σw i j xs` is strictly less than `1` whenever `i ≠ j`, `0 < σ`, and
`0 < σw`. -/
theorem posteriorEdgeAbsentProb_lt_one {i j : Fin d} (hij : i ≠ j) {σ σw : ℝ} (hσ : 0 < σ)
    (hσw : 0 < σw) (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    posteriorEdgeAbsentProb σ σw i j xs < 1 := by
  have hpos : 0 < ∑ D ∈ edgePresentSet d i j, semPosterior D σ σw xs :=
    Finset.sum_pos (fun D _ ↦ semPosterior_pos D hσ hσw xs) (edgePresentSet_nonempty hij)
  linarith [one_sub_posteriorEdgeAbsentProb_eq hσ hσw i j xs]

/-- Exact Bayes factorization `p_{ij,n}(X^n) = (f(X^n) / π(𝒞_{ij})) π(χ_{ij}(S) = 0 | X^n)`. -/
theorem nullEdgeMixtureDensity_eq {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw) (i j : Fin d)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    nullEdgeMixtureDensity σ σw i j xs =
      (evidenceMarginalLikelihood σ σw xs / priorEdgeAbsentProb d i j) *
        posteriorEdgeAbsentProb σ σw i j xs := by
  rw [nullEdgeMixtureDensity_def, posteriorEdgeAbsentProb_def, div_mul_eq_mul_div,
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [div_mul_eq_mul_div, evidenceMarginalLikelihood_mul_semPosterior_eq D hσ hσw xs]

/-- Exact Bayes factorization
`q_{ij,n}(X^n) = (f(X^n) / π(𝒞_{ij}^c)) (1 - π(χ_{ij}(S) = 0 | X^n))`. -/
theorem altEdgeMixtureDensity_eq {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw) (i j : Fin d)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    altEdgeMixtureDensity σ σw i j xs =
      (evidenceMarginalLikelihood σ σw xs / priorEdgePresentProb d i j) *
        (1 - posteriorEdgeAbsentProb σ σw i j xs) := by
  rw [altEdgeMixtureDensity_def, one_sub_posteriorEdgeAbsentProb_eq hσ hσw i j xs,
    div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [div_mul_eq_mul_div, evidenceMarginalLikelihood_mul_semPosterior_eq D hσ hσw xs]

/-- **Proposition 3**: The Neyman–Pearson likelihood-ratio edge
detector `p_{ij,n}(X^n) / q_{ij,n}(X^n) ≥ (u_{ij}^- / u_{ij}^+) γ` is equivalent to the posterior
threshold test `π(χ_{ij}(S) = 0 | X^n) ≥ γ' / (1 + γ')`, where
`γ' = (u_{ij}^- π(𝒞_{ij})) / (u_{ij}^+ π(𝒞_{ij}^c)) γ`. -/
theorem optimalDetector_iff_posteriorEdgeAbsentProb {i j : Fin d} (hij : i ≠ j)
    {σ σw γ : ℝ} (hσ : 0 < σ) (hσw : 0 < σw) (hγ : 0 ≤ γ)
    (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    let γ' := (priorAltEdgeWeight d i j * priorEdgeAbsentProb d i j) /
      (priorNullEdgeWeight d i j * priorEdgePresentProb d i j) * γ
    nullEdgeMixtureDensity σ σw i j xs / altEdgeMixtureDensity σ σw i j xs ≥
      (priorAltEdgeWeight d i j / priorNullEdgeWeight d i j) * γ ↔
      posteriorEdgeAbsentProb σ σw i j xs ≥ γ' / (1 + γ') := by
  dsimp only
  have hd : 2 ≤ d := by
    have hlt : 1 < d := by
      simpa using (Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩ : 1 < Fintype.card (Fin d))
    omega
  have hf : 0 < evidenceMarginalLikelihood σ σw xs := Finset.sum_pos
    (fun D _ ↦ mul_pos (semMarginalLikelihood_pos D hσ hσw xs) (uniformDagPrior_pos d))
    (CausalDAG.univ_nonempty d)
  have hpi0 : 0 < priorEdgeAbsentProb d i j := priorEdgeAbsentProb_pos d i j
  have hpi1 : 0 < priorEdgePresentProb d i j := priorEdgePresentProb_pos hij
  have hu0 : 0 < priorNullEdgeWeight d i j := priorNullEdgeWeight_pos hd i j
  have hu1 : 0 < priorAltEdgeWeight d i j := priorAltEdgeWeight_pos hd hij
  have hp : 0 < posteriorEdgeAbsentProb σ σw i j xs := posteriorEdgeAbsentProb_pos hσ hσw i j xs
  have h1mp : 0 < 1 - posteriorEdgeAbsentProb σ σw i j xs := by
    linarith [posteriorEdgeAbsentProb_lt_one hij hσ hσw xs]
  set p := posteriorEdgeAbsentProb σ σw i j xs
  set γ' := (priorAltEdgeWeight d i j * priorEdgeAbsentProb d i j) /
    (priorNullEdgeWeight d i j * priorEdgePresentProb d i j) * γ
  have hγ' : 0 ≤ γ' := by positivity
  have hratio : nullEdgeMixtureDensity σ σw i j xs / altEdgeMixtureDensity σ σw i j xs =
      (priorEdgePresentProb d i j / priorEdgeAbsentProb d i j) * (p / (1 - p)) := by
    rw [nullEdgeMixtureDensity_eq hσ hσw i j xs, altEdgeMixtureDensity_eq hσ hσw i j xs]
    change ((evidenceMarginalLikelihood σ σw xs / priorEdgeAbsentProb d i j) * p) /
      ((evidenceMarginalLikelihood σ σw xs / priorEdgePresentProb d i j) * (1 - p)) =
      (priorEdgePresentProb d i j / priorEdgeAbsentProb d i j) * (p / (1 - p))
    field_simp [hf.ne', hpi0.ne', hpi1.ne', h1mp.ne']
  rw [ge_iff_le, ge_iff_le, hratio]
  have hstep1 : (priorAltEdgeWeight d i j / priorNullEdgeWeight d i j) * γ ≤
      (priorEdgePresentProb d i j / priorEdgeAbsentProb d i j) * (p / (1 - p)) ↔
      γ' ≤ p / (1 - p) := by
    have hident : (priorEdgePresentProb d i j / priorEdgeAbsentProb d i j) * γ' =
        (priorAltEdgeWeight d i j / priorNullEdgeWeight d i j) * γ := by
      dsimp only [γ']; field_simp [hpi0.ne', hpi1.ne', hu0.ne']
    rw [← hident]
    exact mul_le_mul_iff_right₀ (div_pos hpi1 hpi0)
  have hstep2 : γ' ≤ p / (1 - p) ↔ γ' / (1 + γ') ≤ p := by
    rw [le_div_iff₀ h1mp, div_le_iff₀ (by linarith)]
    constructor <;> intro h <;> linarith
  exact hstep1.trans hstep2

/-! ### 4. Concrete Three-Node Maximal and Non-Maximal DAG Witnesses -/

/-- The three-node maximal DAG `S_1^*` (`1 → 0`, `2 → 0`, `1 → 2`) from Section 6.2. -/
@[expose] def exampleMaximalDAG3 : CausalDAG 3 :=
  ⟨⟨fun a b ↦ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 2)⟩, by
    let rank : Fin 3 → ℕ := fun v ↦ if v = 1 then 0 else if v = 2 then 1 else 2
    have hstep : ∀ {x y : Fin 3},
        Relation.TransGen
          (fun a b : Fin 3 ↦ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 2))
          x y → rank x < rank y := by
      intro x y hxy
      induction hxy with
      | single h => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h ih =>
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ih.trans (by decide)
    intro v hvv
    exact Nat.lt_irrefl _ (hstep hvv)⟩

/-- The edge weights `(1.77, -0.35, 0.26)` of `A_1^*` on `exampleMaximalDAG3`. -/
@[expose] def exampleMaximalWeights3 (j : Fin 3) (p : exampleMaximalDAG3.ParentIdx j) : ℝ :=
  if j = 0 ∧ p.1 = 1 then 1.77 else if j = 0 ∧ p.1 = 2 then -0.35 else 0.26

lemma exampleMaximalWeights3_def (j : Fin 3) (p : exampleMaximalDAG3.ParentIdx j) :
    exampleMaximalWeights3 j p =
      if j = 0 ∧ p.1 = 1 then 1.77 else if j = 0 ∧ p.1 = 2 then -0.35 else 0.26 := rfl

/-- The adjacency matrix of `exampleMaximalDAG3` equals `S_1^*` in Section 6.2. -/
theorem exampleMaximalDAG3_adjMatrix_eq :
    exampleMaximalDAG3.adjMatrix = !![0, 1, 1; 0, 0, 0; 0, 1, 0] := by
  ext j i; fin_cases j <;> fin_cases i <;> simp [exampleMaximalDAG3]

/-- The weighted SEM matrix of `(exampleMaximalDAG3, exampleMaximalWeights3)` equals `A_1^*`. -/
theorem exampleMaximalDAG3_semMatrix_eq :
    exampleMaximalDAG3.semMatrix exampleMaximalWeights3 =
      !![0, 1.77, -0.35; 0, 0, 0; 0, 0.26, 0] := by
  ext j i
  fin_cases j <;> fin_cases i <;>
    first
    | (rw [CausalDAG.semMatrix_apply_of_not_adj _ (by simp [exampleMaximalDAG3])]; simp; done)
    | (rw [CausalDAG.semMatrix_apply_of_adj _ (by simp [exampleMaximalDAG3])]
       simp [exampleMaximalWeights3])

/-- `exampleMaximalDAG3` (`S_1^*`) is a maximal DAG on `Fin 3`. -/
theorem exampleMaximalDAG3_isMaximal : exampleMaximalDAG3.IsMaximal := by
  rw [CausalDAG.isMaximal_iff_forall_adj_or_adj_symm]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [exampleMaximalDAG3]

/-- `(exampleMaximalDAG3, exampleMaximalWeights3)` is causally minimal at noise level `σ = 1`. -/
theorem exampleMaximalDAG3_isCausallyMinimal :
    IsCausallyMinimal exampleMaximalDAG3 exampleMaximalWeights3 1 := by
  rw [isCausallyMinimal_iff_forall_ne_zero zero_lt_one]
  intro j p; rcases p with ⟨i, hij⟩
  fin_cases j <;> fin_cases i <;> simp_all [exampleMaximalWeights3] <;> norm_num

/-- The three-node non-maximal DAG `S_2^*` (single arc `0 → 2`) from Section 6.2. -/
@[expose] def exampleNonMaximalDAG3 : CausalDAG 3 :=
  ⟨⟨fun a b ↦ a = 0 ∧ b = 2⟩, by
    have hstep : ∀ {x y : Fin 3},
        Relation.TransGen (fun a b : Fin 3 ↦ a = 0 ∧ b = 2) x y → x = 0 ∧ y = 2 := by
      intro x y hxy
      induction hxy with
      | single h => exact h
      | tail _ h ih => exact ⟨ih.1, h.2⟩
    intro v hvv
    obtain ⟨rfl, h02⟩ := hstep hvv
    exact absurd h02 (by decide)⟩

/-- The edge weight `1.25` on arc `0 → 2` of `A_2^*` on `exampleNonMaximalDAG3`. -/
@[expose] def exampleNonMaximalWeights3 (_j : Fin 3)
    (_p : exampleNonMaximalDAG3.ParentIdx _j) : ℝ :=
  1.25

lemma exampleNonMaximalWeights3_def (j : Fin 3) (p : exampleNonMaximalDAG3.ParentIdx j) :
    exampleNonMaximalWeights3 j p = 1.25 := rfl

/-- The adjacency matrix of `exampleNonMaximalDAG3` equals `S_2^*` in Section 6.2. -/
theorem exampleNonMaximalDAG3_adjMatrix_eq :
    exampleNonMaximalDAG3.adjMatrix = !![0, 0, 0; 0, 0, 0; 1, 0, 0] := by
  ext j i; fin_cases j <;> fin_cases i <;> simp [exampleNonMaximalDAG3]

/-- The weighted SEM matrix of `(exampleNonMaximalDAG3, exampleNonMaximalWeights3)` equals `A_2^*`.
-/
theorem exampleNonMaximalDAG3_semMatrix_eq :
    exampleNonMaximalDAG3.semMatrix exampleNonMaximalWeights3 =
      !![0, 0, 0; 0, 0, 0; 1.25, 0, 0] := by
  ext j i
  fin_cases j <;> fin_cases i <;>
    first
    | (rw [CausalDAG.semMatrix_apply_of_not_adj _ (by simp [exampleNonMaximalDAG3])]; simp; done)
    | (rw [CausalDAG.semMatrix_apply_of_adj _ (by simp [exampleNonMaximalDAG3])]
       simp [exampleNonMaximalWeights3])

/-- `exampleNonMaximalDAG3` (`S_2^*`) is not maximal on `Fin 3` (no edge connects `0` and `1`). -/
theorem exampleNonMaximalDAG3_not_isMaximal : ¬ exampleNonMaximalDAG3.IsMaximal := by
  rw [CausalDAG.isMaximal_iff_forall_adj_or_adj_symm]
  push Not
  refine ⟨0, 1, by decide, ?_, ?_⟩ <;> simp [exampleNonMaximalDAG3]

/-- `(exampleNonMaximalDAG3, exampleNonMaximalWeights3)` is causally minimal at noise level `σ = 1`.
-/
theorem exampleNonMaximalDAG3_isCausallyMinimal :
    IsCausallyMinimal exampleNonMaximalDAG3 exampleNonMaximalWeights3 1 := by
  rw [isCausallyMinimal_iff_forall_ne_zero zero_lt_one]
  intro j p; rw [exampleNonMaximalWeights3_def]; norm_num

end EdgeDetection

end

end Papers.arxiv_2507_16529
