module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Mackenzie, "Sparse Random Matrices
   for Dimensionality Reduction", arXiv:2512.23756, https://arxiv.org/abs/2512.23756. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2512_23756.Preliminaries
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import TauCeti.Probability.Distributions.Hypergeometric.Moments
import TauCeti.Probability.Distributions.Hypergeometric.Sampling
import TauCeti.Probability.Moments.HansonWright

/-!
# Kane–Nelson Graph Construction Sparser Johnson–Lindenstrauss Transform

This module formalizes Section 2.3 (`sec:sparser`) of Pierre Mackenzie,
*Sparse Random Matrices for Dimensionality Reduction* (`arXiv:2512.23756`), covering the
graph construction (`def:graph_construction`), the hypergeometric upper-tail Chernoff bound
(`main.tex:455-457`), the collision bound (`lemma:collision_bound`), the Frobenius and operator
norm bounds on the block-diagonal collision matrix (`lemma:norm_bounds`), and the Sparser JL
theorem (`thm:sparser_jl`).

## Main definitions

* `Papers.arxiv_2512_23756.rowIndicator`: indicator `η_{r, i} ∈ {0, 1}` of `r ∈ S_i`.
* `Papers.arxiv_2512_23756.graphConstructionMatrix`: random matrix `R` with `s` nonzero
  entries `± 1 / √s` per column (`def:graph_construction`, `main.tex:360-372`).
* `Papers.arxiv_2512_23756.uniformPowersetCard`: uniform distribution on `s`-element subsets
  of `Fin k`.
* `Papers.arxiv_2512_23756.graphConstructionMeasure`: canonical product probability measure
  for the graph construction.
* `Papers.arxiv_2512_23756.collisionMatrix`: block-diagonal symmetric matrix `A` with
  zero diagonal representing `‖R v‖² - 1 = σᵀ A σ` (`main.tex:410`).

## Main results

* `Papers.arxiv_2512_23756.norm_sq_graphConstructionMatrix_sub_one`: quadratic-form
  representation `‖R v‖² - 1 = σᵀ A σ` (`main.tex:391-400`).
* `Papers.arxiv_2512_23756.hypergeometricMeasure_real_gt_two_mul_mean_le`: one-sided
  Chernoff bound for the hypergeometric distribution (`main.tex:455-457`).
* `Papers.arxiv_2512_23756.collision_bound_of_le` and
  `Papers.arxiv_2512_23756.collision_bound`: high-probability pairwise collision bound
  (`lemma:collision_bound`, `main.tex:419-421`).
* `Papers.arxiv_2512_23756.collisionMatrix_frobeniusNorm_sq_le` and
  `Papers.arxiv_2512_23756.collisionMatrix_operatorNorm_le`: Frobenius and operator norm
  bounds (`lemma:norm_bounds`, `main.tex:423-431`).
* `Papers.arxiv_2512_23756.sparser_jl`: Sparser Johnson–Lindenstrauss theorem
  (`thm:sparser_jl`, `main.tex:376-381`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix Nat

namespace Papers.arxiv_2512_23756

/-! ### Graph construction (`def:graph_construction`) and quadratic-form representation -/

/-- Column-support indicator `η_{r, i} ∈ {0, 1}` recording whether row `r` belongs to `S i`. -/
def rowIndicator {k d : ℕ} (S : Fin d → Finset (Fin k)) (r : Fin k) (i : Fin d) : ℝ :=
  if r ∈ S i then 1 else 0

/-- The **graph construction matrix** (`def:graph_construction`, `main.tex:360-372`):
for column supports `S : Fin d → Finset (Fin k)` and signs `σ : Fin k × Fin d → ℝ`,
`R_{r, i} = σ(r, i) / √s` if `r ∈ S i`, and `0` otherwise. -/
def graphConstructionMatrix {k d : ℕ} (s : ℕ) (S : Fin d → Finset (Fin k))
    (σ : Fin k × Fin d → ℝ) : Matrix (Fin k) (Fin d) ℝ :=
  Matrix.of fun r i ↦ if r ∈ S i then σ (r, i) / Real.sqrt s else 0

/-- Uniform distribution on the `s`-element subsets of `Fin k`. -/
def uniformPowersetCard (k s : ℕ) [MeasurableSpace (Finset (Fin k))] :
    Measure (Finset (Fin k)) :=
  uniformOn ((Finset.univ : Finset (Fin k)).powersetCard s : Set (Finset (Fin k)))

/-- `uniformPowersetCard k s` is a probability measure whenever `s ≤ k`. -/
theorem isProbabilityMeasure_uniformPowersetCard {k s : ℕ} (hsk : s ≤ k)
    [MeasurableSpace (Finset (Fin k))] [MeasurableSingletonClass (Finset (Fin k))] :
    IsProbabilityMeasure (uniformPowersetCard k s) := by
  dsimp [uniformPowersetCard]
  have hne : ((Finset.univ : Finset (Fin k)).powersetCard s : Set (Finset (Fin k))).Nonempty := by
    obtain ⟨t, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin k)))
      (by simpa using hsk)
    exact ⟨t, Finset.mem_powersetCard.mpr ht⟩
  exact isProbabilityMeasure_uniformOn
    ((Finset.univ : Finset (Fin k)).powersetCard s).finite_toSet hne

/-- Samples from `uniformPowersetCard k s` lie almost surely in `powersetCard s`. -/
private theorem ae_mem_powersetCard_uniformPowersetCard {k s : ℕ} (hsk : s ≤ k)
    [MeasurableSpace (Finset (Fin k))] [MeasurableSingletonClass (Finset (Fin k))] :
    ∀ᵐ t ∂(uniformPowersetCard k s),
      t ∈ ((Finset.univ : Finset (Fin k)).powersetCard s : Set (Finset (Fin k))) := by
  have hfin : ((Finset.univ : Finset (Fin k)).powersetCard s : Set (Finset (Fin k))).Finite :=
    Finset.finite_toSet _
  have hne : ((Finset.univ : Finset (Fin k)).powersetCard s : Set (Finset (Fin k))).Nonempty := by
    obtain ⟨t, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin k)))
      (by simpa using hsk)
    exact ⟨t, Finset.mem_powersetCard.mpr ht⟩
  have : IsProbabilityMeasure (uniformPowersetCard k s) :=
    isProbabilityMeasure_uniformPowersetCard hsk
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff (Set.to_countable _).measurableSet).mpr
    (uniformOn_self hfin hne)

/-- Canonical product probability measure for the graph construction (`def:graph_construction`):
independent uniform `s`-element row subsets per column and independent Rademacher signs. -/
def graphConstructionMeasure (k d s : ℕ) [MeasurableSpace (Finset (Fin k))] :
    Measure ((Fin d → Finset (Fin k)) × (Fin k × Fin d → ℝ)) :=
  (Measure.pi fun _ : Fin d ↦ uniformPowersetCard k s).prod
    (Measure.pi fun _ : Fin k × Fin d ↦ TauCeti.Probability.rademacherMeasure)

/-- `graphConstructionMeasure k d s` is a probability measure whenever `s ≤ k`. -/
theorem isProbabilityMeasure_graphConstructionMeasure {k d s : ℕ} (hsk : s ≤ k)
    [MeasurableSpace (Finset (Fin k))] [MeasurableSingletonClass (Finset (Fin k))] :
    IsProbabilityMeasure (graphConstructionMeasure k d s) := by
  have : IsProbabilityMeasure (uniformPowersetCard k s) :=
    isProbabilityMeasure_uniformPowersetCard hsk
  dsimp [graphConstructionMeasure]
  infer_instance

/-- Under `graphConstructionMeasure`, each column support `ω.1 i` has law
`uniformPowersetCard k s`. -/
theorem hasLaw_fst_graphConstructionMeasure {k d s : ℕ} (hsk : s ≤ k)
    [MeasurableSpace (Finset (Fin k))] [MeasurableSingletonClass (Finset (Fin k))] (i : Fin d) :
    HasLaw (fun ω : (Fin d → Finset (Fin k)) × (Fin k × Fin d → ℝ) ↦ ω.1 i)
      (uniformPowersetCard k s) (graphConstructionMeasure k d s) := by
  have : IsProbabilityMeasure (uniformPowersetCard k s) :=
    isProbabilityMeasure_uniformPowersetCard hsk
  refine ⟨((measurable_pi_apply i).comp measurable_fst).aemeasurable, ?_⟩
  dsimp [graphConstructionMeasure]
  have hcomp : (fun ω : (Fin d → Finset (Fin k)) × (Fin k × Fin d → ℝ) ↦ ω.1 i) =
      (fun f : Fin d → Finset (Fin k) ↦ f i) ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_fst, measurePreserving_fst.map_eq,
    (measurePreserving_eval _ i).map_eq]

/-- Under `graphConstructionMeasure`, the column supports `ω.1 i` are mutually independent. -/
theorem iIndepFun_fst_graphConstructionMeasure {k d s : ℕ} (hsk : s ≤ k)
    [MeasurableSpace (Finset (Fin k))] [MeasurableSingletonClass (Finset (Fin k))] :
    iIndepFun (fun (i : Fin d) (ω : (Fin d → Finset (Fin k)) × (Fin k × Fin d → ℝ)) ↦ ω.1 i)
      (graphConstructionMeasure k d s) := by
  have : IsProbabilityMeasure (uniformPowersetCard k s) :=
    isProbabilityMeasure_uniformPowersetCard hsk
  have : IsProbabilityMeasure (graphConstructionMeasure k d s) :=
    isProbabilityMeasure_graphConstructionMeasure hsk
  rw [iIndepFun_iff_map_fun_eq_pi_map
    fun i ↦ (hasLaw_fst_graphConstructionMeasure hsk i).aemeasurable]
  simp_rw [(hasLaw_fst_graphConstructionMeasure hsk _).map_eq]
  exact measurePreserving_fst.map_eq

/-- Under `graphConstructionMeasure`, each sign `ω.2 p` is Rademacher `±1`. -/
theorem hasLaw_snd_graphConstructionMeasure {k d s : ℕ} (hsk : s ≤ k)
    [MeasurableSpace (Finset (Fin k))] [MeasurableSingletonClass (Finset (Fin k))]
    (p : Fin k × Fin d) :
    HasLaw (fun ω : (Fin d → Finset (Fin k)) × (Fin k × Fin d → ℝ) ↦ ω.2 p)
      TauCeti.Probability.rademacherMeasure (graphConstructionMeasure k d s) := by
  have : IsProbabilityMeasure (uniformPowersetCard k s) :=
    isProbabilityMeasure_uniformPowersetCard hsk
  refine ⟨((measurable_pi_apply p).comp measurable_snd).aemeasurable, ?_⟩
  dsimp [graphConstructionMeasure]
  have hcomp : (fun ω : (Fin d → Finset (Fin k)) × (Fin k × Fin d → ℝ) ↦ ω.2 p) =
      (fun f : Fin k × Fin d → ℝ ↦ f p) ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply p) measurable_snd, measurePreserving_snd.map_eq,
    (measurePreserving_eval _ p).map_eq]

/-- Under `graphConstructionMeasure`, the signs `ω.2 p` are mutually independent. -/
theorem iIndepFun_snd_graphConstructionMeasure {k d s : ℕ} (hsk : s ≤ k)
    [MeasurableSpace (Finset (Fin k))] [MeasurableSingletonClass (Finset (Fin k))] :
    iIndepFun
      (fun (p : Fin k × Fin d) (ω : (Fin d → Finset (Fin k)) × (Fin k × Fin d → ℝ)) ↦ ω.2 p)
      (graphConstructionMeasure k d s) := by
  have : IsProbabilityMeasure (uniformPowersetCard k s) :=
    isProbabilityMeasure_uniformPowersetCard hsk
  have : IsProbabilityMeasure (graphConstructionMeasure k d s) :=
    isProbabilityMeasure_graphConstructionMeasure hsk
  rw [iIndepFun_iff_map_fun_eq_pi_map
    fun p ↦ (hasLaw_snd_graphConstructionMeasure hsk p).aemeasurable]
  simp_rw [(hasLaw_snd_graphConstructionMeasure hsk _).map_eq]
  exact measurePreserving_snd.map_eq

/-- Under `graphConstructionMeasure`, the column supports and Rademacher signs are independent. -/
theorem indepFun_fst_snd_graphConstructionMeasure {k d s : ℕ} (hsk : s ≤ k)
    [MeasurableSpace (Finset (Fin k))] [MeasurableSingletonClass (Finset (Fin k))] :
    IndepFun (fun ω : (Fin d → Finset (Fin k)) × (Fin k × Fin d → ℝ) ↦ ω.1)
      (fun ω ↦ ω.2) (graphConstructionMeasure k d s) := by
  have : IsProbabilityMeasure (uniformPowersetCard k s) :=
    isProbabilityMeasure_uniformPowersetCard hsk
  have : IsProbabilityMeasure (graphConstructionMeasure k d s) :=
    isProbabilityMeasure_graphConstructionMeasure hsk
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
  dsimp [graphConstructionMeasure]
  rw [measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]
  exact Measure.map_id

/-- The **block-diagonal collision matrix** `A ∈ ℝ^{(kd) × (kd)}` (`main.tex:410`):
`A_{(r₁, i), (r₂, j)} = η_{r₁, i} η_{r₁, j} v_i v_j / s` when `r₁ = r₂` and `i ≠ j`, and `0`
otherwise. -/
def collisionMatrix {k d : ℕ} (s : ℕ) (S : Fin d → Finset (Fin k))
    (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 ∧ p.2 ≠ q.2 then
      rowIndicator S p.1 p.2 * rowIndicator S p.1 q.2 * v p.2 * v q.2 / s
    else 0

/-- `collisionMatrix` is symmetric. -/
theorem collisionMatrix_isSymm {k d : ℕ} (s : ℕ) (S : Fin d → Finset (Fin k))
    (v : EuclideanSpace ℝ (Fin d)) :
    (collisionMatrix s S v).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, collisionMatrix, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · rw [h1.1]; ring
  · exact (h2 ⟨h1.1.symm, h1.2.symm⟩).elim
  · exact (h1 ⟨h2.1.symm, h2.2.symm⟩).elim
  · rfl

/-- `collisionMatrix` vanishes on its diagonal. -/
theorem collisionMatrix_diag_eq_zero {k d : ℕ} (s : ℕ) (S : Fin d → Finset (Fin k))
    (v : EuclideanSpace ℝ (Fin d)) (p : Fin k × Fin d) :
    collisionMatrix s S v p p = 0 := by
  unfold collisionMatrix
  simp

/-- `rowIndicator` is idempotent: `η_{r, i}^2 = η_{r, i}`. -/
private theorem rowIndicator_sq {k d : ℕ} (S : Fin d → Finset (Fin k)) (r : Fin k) (i : Fin d) :
    rowIndicator S r i ^ 2 = rowIndicator S r i := by
  unfold rowIndicator
  split_ifs <;> norm_num

/-- Sum of column indicators equals column support size. -/
private theorem sum_rowIndicator {k d : ℕ} (S : Fin d → Finset (Fin k)) (i : Fin d) :
    ∑ r : Fin k, rowIndicator S r i = ((S i).card : ℝ) := by
  unfold rowIndicator
  simp

/-- Pairwise indicator inner product equals intersection cardinality (`main.tex:450`). -/
theorem sum_rowIndicator_mul_eq_card_inter {k d : ℕ} (S : Fin d → Finset (Fin k)) (i j : Fin d) :
    ∑ r : Fin k, rowIndicator S r i * rowIndicator S r j = (((S i ∩ S j).card : ℕ) : ℝ) := by
  have hterm (r : Fin k) :
      rowIndicator S r i * rowIndicator S r j = if r ∈ S i ∩ S j then (1 : ℝ) else 0 := by
    unfold rowIndicator
    by_cases hi : r ∈ S i <;> by_cases hj : r ∈ S j <;> simp [hi, hj]
  simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Squared Euclidean coordinates of a unit vector sum to `1`. -/
private theorem sum_sq_eq_one_of_norm_eq_one {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) : ∑ i : Fin d, v i ^ 2 = 1 := by
  have := EuclideanSpace.real_norm_sq_eq v
  rw [hv, one_pow] at this
  exact this.symm

/-- **Quadratic-form representation** (`main.tex:391-400`): when each column support `S i` has
size `s > 0`, every sign satisfies `σ p ^ 2 = 1`, and `‖v‖ = 1`, we have
`‖R v‖² - 1 = σᵀ A σ` where `A = collisionMatrix s S v`. -/
theorem norm_sq_graphConstructionMatrix_sub_one {k d s : ℕ} (hs : 0 < s)
    (S : Fin d → Finset (Fin k)) (hcard : ∀ i, (S i).card = s)
    (σ : Fin k × Fin d → ℝ) (hσ : ∀ p, σ p ^ 2 = 1)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ‖Matrix.toEuclideanLin (graphConstructionMatrix s S σ) v‖ ^ 2 - 1 =
      σ ⬝ᵥ collisionMatrix s S v *ᵥ σ := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hv_sq : ∑ i : Fin d, v i ^ 2 = 1 := sum_sq_eq_one_of_norm_eq_one hv
  have hrow_apply (r : Fin k) :
      (Matrix.toEuclideanLin (graphConstructionMatrix s S σ) v) r =
        (Real.sqrt s)⁻¹ * ∑ i : Fin d, σ (r, i) * rowIndicator S r i * v i := by
    simp only [Matrix.toEuclideanLin, graphConstructionMatrix, Matrix.mulVec, dotProduct,
      Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold rowIndicator
    split_ifs <;> ring
  have hnorm_expand :
      ‖Matrix.toEuclideanLin (graphConstructionMatrix s S σ) v‖ ^ 2 =
        (s : ℝ)⁻¹ * ∑ r : Fin k, ∑ i : Fin d, ∑ j : Fin d,
          σ (r, i) * σ (r, j) * rowIndicator S r i * rowIndicator S r j * v i * v j := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [hrow_apply, mul_pow, inv_pow, Real.sq_sqrt hs_pos.le, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsplit (r : Fin k) :
      ∑ i : Fin d, ∑ j : Fin d,
          σ (r, i) * σ (r, j) * rowIndicator S r i * rowIndicator S r j * v i * v j =
        (∑ i : Fin d, rowIndicator S r i * v i ^ 2) +
        (∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then σ (r, i) * σ (r, j) * rowIndicator S r i * rowIndicator S r j * v i * v j
          else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag : rowIndicator S r i * v i ^ 2 =
        ∑ j : Fin d, if i = j then
          σ (r, i) * σ (r, j) * rowIndicator S r i * rowIndicator S r j * v i * v j
        else 0 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have h1 : σ (r, i) * σ (r, i) = 1 := by rw [← sq, hσ]
      have h2 : rowIndicator S r i * rowIndicator S r i = rowIndicator S r i := by
        rw [← sq, rowIndicator_sq]
      calc rowIndicator S r i * v i ^ 2
          = 1 * rowIndicator S r i * v i ^ 2 := by ring
        _ = (σ (r, i) * σ (r, i)) * (rowIndicator S r i * rowIndicator S r i) * (v i * v i) := by
            rw [h1, h2, sq]
        _ = σ (r, i) * σ (r, i) * rowIndicator S r i * rowIndicator S r i * v i * v i := by ring
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j <;> simp [hij]
  have hdiag_sum :
      (s : ℝ)⁻¹ * ∑ r : Fin k, ∑ i : Fin d, rowIndicator S r i * v i ^ 2 = 1 := by
    rw [Finset.sum_comm]
    have hinner (i : Fin d) : ∑ r : Fin k, rowIndicator S r i * v i ^ 2 = (s : ℝ) * v i ^ 2 := by
      rw [← Finset.sum_mul, sum_rowIndicator, hcard i]
    simp_rw [hinner, ← Finset.mul_sum, hv_sq, mul_one, inv_mul_cancel₀ hs_pos.ne']
  have hoff_sum :
      (s : ℝ)⁻¹ * ∑ r : Fin k, ∑ i : Fin d, ∑ j : Fin d,
          (if i ≠ j then σ (r, i) * σ (r, j) * rowIndicator S r i * rowIndicator S r j * v i * v j
          else 0) =
        σ ⬝ᵥ collisionMatrix s S v *ᵥ σ := by
    simp only [dotProduct, Matrix.mulVec, collisionMatrix, Matrix.of_apply,
      Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    have hcollapse : ∑ r₂ : Fin k, ∑ j : Fin d,
        (if r = r₂ ∧ i ≠ j then
          rowIndicator S r i * rowIndicator S r j * v i * v j / s else 0) * σ (r₂, j) =
        ∑ j : Fin d,
          (if i ≠ j then rowIndicator S r i * rowIndicator S r j * v i * v j / s else 0) *
            σ (r, j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm (r₂ : Fin k) :
          (if r = r₂ ∧ i ≠ j then
            rowIndicator S r i * rowIndicator S r j * v i * v j / s else 0) * σ (r₂, j) =
          if r = r₂ then
            (if i ≠ j then rowIndicator S r i * rowIndicator S r j * v i * v j / s else 0) *
              σ (r₂, j)
          else 0 := by
        by_cases hr : r = r₂ <;> simp [hr]
      simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hcollapse, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rw [div_eq_inv_mul]; ring
    · ring
  rw [hnorm_expand]
  simp_rw [hsplit, Finset.sum_add_distrib, mul_add]
  rw [hdiag_sum, hoff_sum]
  ring

/-- Zero-distortion property on `1`-sparse unit vectors (`main.tex:507`): if `v` is supported
on a single coordinate `i₀` with `‖v‖ = 1`, then `‖R v‖² = 1` deterministically. -/
theorem norm_sq_graphConstructionMatrix_one_sparse {k d s : ℕ} (hs : 0 < s)
    (S : Fin d → Finset (Fin k)) (hcard : ∀ i, (S i).card = s)
    (σ : Fin k × Fin d → ℝ) (hσ : ∀ p, σ p ^ 2 = 1)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    {i₀ : Fin d} (hsupp : ∀ i, i ≠ i₀ → v i = 0) :
    ‖Matrix.toEuclideanLin (graphConstructionMatrix s S σ) v‖ ^ 2 = 1 := by
  have hsub := norm_sq_graphConstructionMatrix_sub_one hs S hcard σ hσ hv
  have hA0 : collisionMatrix s S v = 0 := by
    ext p q
    simp only [collisionMatrix, Matrix.of_apply, Matrix.zero_apply]
    split_ifs with h
    · by_cases hp : p.2 = i₀
      · have hq : q.2 ≠ i₀ := fun hqi ↦ h.2 (hp.trans hqi.symm)
        simp [hsupp q.2 hq]
      · simp [hsupp p.2 hp]
    · rfl
  rw [hA0, Matrix.zero_mulVec, dotProduct_zero] at hsub
  linarith

/-! ### Norm bounds on the collision matrix (`lemma:norm_bounds`) -/

/-- **Frobenius norm bound** (`lemma:norm_bounds`, `main.tex:423-431`):
if every distinct pair of columns `i ≠ j` has at most `M * (s² / k)` row collisions, then
`‖A‖_F² ≤ M / k`. -/
theorem collisionMatrix_frobeniusNorm_sq_le {k d s : ℕ} (hs : 0 < s)
    (S : Fin d → Finset (Fin k)) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    {M : ℝ} (hM : 0 ≤ M)
    (hcoll : ∀ i j : Fin d, i ≠ j →
      ∑ r : Fin k, rowIndicator S r i * rowIndicator S r j ≤ M * ((s : ℝ) ^ 2 / k)) :
    frobeniusNorm (collisionMatrix s S v) ^ 2 ≤ M / k := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hv_sq : ∑ i : Fin d, v i ^ 2 = 1 := sum_sq_eq_one_of_norm_eq_one hv
  rw [frobeniusNorm_sq]
  simp only [collisionMatrix, Matrix.of_apply, Fintype.sum_prod_type]
  have hinner (r₁ : Fin k) (i : Fin d) :
      ∑ r₂ : Fin k, ∑ j : Fin d,
          (if r₁ = r₂ ∧ i ≠ j then
            rowIndicator S r₁ i * rowIndicator S r₁ j * v i * v j / s else 0) ^ 2 =
        ∑ j : Fin d, if i ≠ j then
          (rowIndicator S r₁ i * rowIndicator S r₁ j) * (v i ^ 2 * v j ^ 2) / (s : ℝ) ^ 2
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm (r₂ : Fin k) :
        (if r₁ = r₂ ∧ i ≠ j then
          rowIndicator S r₁ i * rowIndicator S r₁ j * v i * v j / s else 0) ^ 2 =
        if r₁ = r₂ then
          if i ≠ j then
            (rowIndicator S r₁ i * rowIndicator S r₁ j) * (v i ^ 2 * v j ^ 2) / (s : ℝ) ^ 2
          else 0
        else 0 := by
      rcases eq_or_ne r₁ r₂ with rfl | hr
      · by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          have h1 : rowIndicator S r₁ i ^ 2 = rowIndicator S r₁ i := rowIndicator_sq S r₁ i
          have h2 : rowIndicator S r₁ j ^ 2 = rowIndicator S r₁ j := rowIndicator_sq S r₁ j
          calc (rowIndicator S r₁ i * rowIndicator S r₁ j * v i * v j / s) ^ 2
              = (rowIndicator S r₁ i ^ 2 * rowIndicator S r₁ j ^ 2) * (v i ^ 2 * v j ^ 2) /
                  (s : ℝ) ^ 2 := by ring
            _ = (rowIndicator S r₁ i * rowIndicator S r₁ j) * (v i ^ 2 * v j ^ 2) /
                  (s : ℝ) ^ 2 := by rw [h1, h2]
      · simp [hr]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hswap :
      ∑ i : Fin d, ∑ r₁ : Fin k, ∑ j : Fin d,
          (if i ≠ j then
            (rowIndicator S r₁ i * rowIndicator S r₁ j) * (v i ^ 2 * v j ^ 2) / (s : ℝ) ^ 2
          else 0) =
        ∑ i : Fin d, ∑ j : Fin d,
          if i ≠ j then
            (∑ r₁ : Fin k, rowIndicator S r₁ i * rowIndicator S r₁ j) *
              (v i ^ 2 * v j ^ 2) / (s : ℝ) ^ 2
          else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, ← Finset.sum_div, ← Finset.sum_mul]
  rw [hswap]
  calc ∑ i : Fin d, ∑ j : Fin d,
          (if i ≠ j then
            (∑ r₁ : Fin k, rowIndicator S r₁ i * rowIndicator S r₁ j) *
              (v i ^ 2 * v j ^ 2) / (s : ℝ) ^ 2
          else 0)
      ≤ ∑ i : Fin d, ∑ j : Fin d,
          (M * ((s : ℝ) ^ 2 / k)) * (v i ^ 2 * v j ^ 2) / (s : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs with hij
        · exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hcoll i j hij) (by positivity)) (by positivity)
        · positivity
    _ = (M / k) * (∑ i : Fin d, v i ^ 2) * (∑ j : Fin d, v j ^ 2) := by
        have hterm (i j : Fin d) :
            (M * ((s : ℝ) ^ 2 / k)) * (v i ^ 2 * v j ^ 2) / (s : ℝ) ^ 2 =
              (M / k) * v i ^ 2 * v j ^ 2 := by
          field_simp [hs_pos.ne']
        simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = M / k := by rw [hv_sq, mul_one, mul_one]

/-- **Operator norm bound** (`lemma:norm_bounds`, `main.tex:423-431`):
for any column supports `S`, `s > 0`, and any unit vector `v`, `‖A‖_2 ≤ 1 / s`. -/
theorem collisionMatrix_operatorNorm_le {k d s : ℕ} (hs : 0 < s)
    (S : Fin d → Finset (Fin k)) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    operatorNorm (collisionMatrix s S v) ≤ 1 / (s : ℝ) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hv_sq : ∑ i : Fin d, v i ^ 2 = 1 := sum_sq_eq_one_of_norm_eq_one hv
  refine operatorNorm_le_of_symm_abs_quad_le (collisionMatrix_isSymm s S v)
    (by positivity) fun x ↦ ?_
  -- Express `xᵀ A x` as a block sum over `r : Fin k`.
  have hquad : x ⬝ᵥ collisionMatrix s S v *ᵥ x =
      (1 / (s : ℝ)) * ∑ r : Fin k,
        ((∑ i : Fin d, rowIndicator S r i * v i * x (r, i)) ^ 2 -
          ∑ i : Fin d, (rowIndicator S r i * v i) ^ 2 * x (r, i) ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, collisionMatrix, Matrix.of_apply,
      Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hblock :
        ∑ i : Fin d, x (r, i) * ∑ r₂ : Fin k, ∑ j : Fin d,
            (if r = r₂ ∧ i ≠ j then
              rowIndicator S r i * rowIndicator S r j * v i * v j / s else 0) * x (r₂, j) =
          (1 / (s : ℝ)) * ∑ i : Fin d, ∑ j : Fin d,
            if i ≠ j then
              (rowIndicator S r i * v i * x (r, i)) * (rowIndicator S r j * v j * x (r, j))
            else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcollapse : ∑ r₂ : Fin k, ∑ j : Fin d,
          (if r = r₂ ∧ i ≠ j then
            rowIndicator S r i * rowIndicator S r j * v i * v j / s else 0) * x (r₂, j) =
          ∑ j : Fin d,
            (if i ≠ j then rowIndicator S r i * rowIndicator S r j * v i * v j / s else 0) *
              x (r, j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have ht (r₂ : Fin k) :
            (if r = r₂ ∧ i ≠ j then
              rowIndicator S r i * rowIndicator S r j * v i * v j / s else 0) * x (r₂, j) =
            if r = r₂ then
              (if i ≠ j then rowIndicator S r i * rowIndicator S r j * v i * v j / s else 0) *
                x (r₂, j)
            else 0 := by
          by_cases hr : r = r₂ <;> simp [hr]
        simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hcollapse, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · ring
      · ring
    rw [hblock]
    congr 1
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag : (rowIndicator S r i * v i) ^ 2 * x (r, i) ^ 2 =
        ∑ j : Fin d, if i = j then
          (rowIndicator S r i * v i * x (r, i)) * (rowIndicator S r j * v j * x (r, j))
        else 0 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    rw [hdiag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j <;> simp [hij]
  -- Bound each block `r` in magnitude by `∑ i, x (r, i) ^ 2`.
  have hblock_abs (r : Fin k) :
      |(∑ i : Fin d, rowIndicator S r i * v i * x (r, i)) ^ 2 -
          ∑ i : Fin d, (rowIndicator S r i * v i) ^ 2 * x (r, i) ^ 2| ≤
        ∑ i : Fin d, x (r, i) ^ 2 := by
    have hw_sq_le (i : Fin d) : (rowIndicator S r i * v i) ^ 2 ≤ v i ^ 2 := by
      unfold rowIndicator
      split_ifs <;> simp [sq_nonneg]
    have hw_sum_le : ∑ i : Fin d, (rowIndicator S r i * v i) ^ 2 ≤ 1 := by
      calc ∑ i : Fin d, (rowIndicator S r i * v i) ^ 2
          ≤ ∑ i : Fin d, v i ^ 2 := Finset.sum_le_sum fun i _ ↦ hw_sq_le i
        _ = 1 := hv_sq
    have hcs : (∑ i : Fin d, rowIndicator S r i * v i * x (r, i)) ^ 2 ≤
        ∑ i : Fin d, x (r, i) ^ 2 := by
      calc (∑ i : Fin d, (rowIndicator S r i * v i) * x (r, i)) ^ 2
          ≤ (∑ i : Fin d, (rowIndicator S r i * v i) ^ 2) * (∑ i : Fin d, x (r, i) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ ≤ 1 * ∑ i : Fin d, x (r, i) ^ 2 :=
            mul_le_mul_of_nonneg_right hw_sum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = ∑ i : Fin d, x (r, i) ^ 2 := one_mul _
    have hdiag_le : ∑ i : Fin d, (rowIndicator S r i * v i) ^ 2 * x (r, i) ^ 2 ≤
        ∑ i : Fin d, x (r, i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hwi_le_one : (rowIndicator S r i * v i) ^ 2 ≤ 1 :=
        (hw_sq_le i).trans ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j))
          (Finset.mem_univ i)).trans_eq hv_sq)
      nlinarith [sq_nonneg (x (r, i))]
    have hdiag_nn : 0 ≤ ∑ i : Fin d, (rowIndicator S r i * v i) ^ 2 * x (r, i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (∑ i : Fin d, rowIndicator S r i * v i * x (r, i))]
  rw [hquad, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (s : ℝ)),
    Fintype.sum_prod_type]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ hblock_abs r)

/-! ### Hypergeometric upper-tail Chernoff bound (`main.tex:455-457`) -/

/-- Ratio of falling factorials is bounded by the corresponding power:
`K^{\underline m} / N^{\underline m} ≤ (K / N)^m` for `K ≤ N`, `0 < N`, `m ≤ N`. -/
private theorem descFactorial_div_le_pow {N K : ℕ} (hN : 0 < N) (hK : K ≤ N) :
    ∀ {m : ℕ}, m ≤ N →
      (K.descFactorial m : ℝ) / (N.descFactorial m : ℝ) ≤ ((K : ℝ) / (N : ℝ)) ^ m := by
  intro m hm
  induction m with
  | zero => simp
  | succ j ih =>
    have hj : j < N := by omega
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hNj_pos : (0 : ℝ) < (N - j : ℕ) := Nat.cast_pos.mpr (by omega)
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_comm, pow_succ']
    by_cases hKj : K ≤ j
    · have hsub0 : K - j = 0 := Nat.sub_eq_zero_of_le hKj
      rw [hsub0, Nat.cast_zero, zero_div, zero_mul]
      positivity
    · have hfrac : ((K - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ) ≤ (K : ℝ) / (N : ℝ) := by
        rw [div_le_div_iff₀ hNj_pos hN_pos]
        have h1 : ((K - j : ℕ) : ℝ) = (K : ℝ) - j := Nat.cast_sub (by omega)
        have h2 : ((N - j : ℕ) : ℝ) = (N : ℝ) - j := Nat.cast_sub (by omega)
        rw [h1, h2]
        have hKN : (K : ℝ) ≤ N := by exact_mod_cast hK
        nlinarith
      exact mul_le_mul hfrac (ih (by omega)) (by positivity) (by positivity)

/-- **Hypergeometric upper-tail Chernoff bound** (`main.tex:455-457`):
for `X ~ Hypergeometric(N, K, n)` with `K, n ≤ N` and `N > 0`, letting `μ = n K / N`,
`P(X > 2 μ) ≤ exp (-(2 log 2 - 1) μ)`. -/
theorem hypergeometricMeasure_real_gt_two_mul_mean_le {N K n : ℕ}
    (hN : 0 < N) (hK : K ≤ N) (hn : n ≤ N) :
    (TauCeti.Probability.hypergeometricMeasure N K n).real
        {j : ℕ | 2 * ((n : ℝ) * K / N) < (j : ℝ)} ≤
      Real.exp (-(2 * Real.log 2 - 1) * ((n : ℝ) * K / N)) := by
  set ν := TauCeti.Probability.hypergeometricMeasure N K n
  have hν_prob : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hK hn
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  -- Step 1: Bound `E[2^j]` by `exp (n K / N)` via falling factorials.
  have hexp_two_le : ∫ j, (2 : ℝ) ^ j ∂ν ≤ Real.exp ((n : ℝ) * K / N) := by
    have hpow_eq (j : ℕ) (hj : j ≤ n) :
        (2 : ℝ) ^ j = ∑ m ∈ Finset.range (n + 1), (j.descFactorial m : ℝ) / (m ! : ℝ) := by
      have hterm (m : ℕ) :
          (j.descFactorial m : ℝ) / (m ! : ℝ) = (j.choose m : ℝ) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
          mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
      simp_rw [hterm]
      rw [← Nat.cast_sum]
      have hsum : ∑ m ∈ Finset.range (n + 1), j.choose m =
          ∑ m ∈ Finset.range (j + 1), j.choose m := by
        refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hj)) ?_).symm
        intro m _ hm
        exact Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hm; omega)
      rw [hsum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    have hint_eq : ∫ j, (2 : ℝ) ^ j ∂ν =
        ∑ m ∈ Finset.range (n + 1),
          (∫ j, (j.descFactorial m : ℝ) ∂ν) / (m ! : ℝ) := by
      rw [TauCeti.Probability.integral_hypergeometricMeasure _ hK]
      have h1 : ∑ j ∈ Finset.range (n + 1),
            (TauCeti.Probability.hypergeometricWeight N K n j).toReal • (2 : ℝ) ^ j =
          ∑ j ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
            (TauCeti.Probability.hypergeometricWeight N K n j).toReal *
              ((j.descFactorial m : ℝ) / (m ! : ℝ)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [smul_eq_mul, hpow_eq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), Finset.mul_sum]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [TauCeti.Probability.integral_hypergeometricMeasure _ hK, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_div_assoc]
    have hsum_le :
        ∑ m ∈ Finset.range (n + 1), (∫ j, (j.descFactorial m : ℝ) ∂ν) / (m ! : ℝ) ≤
          ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * ((K : ℝ) / (N : ℝ)) ^ m := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [TauCeti.Probability.integral_descFactorial_hypergeometricMeasure hK hn m]
      have hchoose : (n.descFactorial m : ℝ) / (m ! : ℝ) = (n.choose m : ℝ) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
          mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
      have hrearr :
          (n.descFactorial m : ℝ) * (K.descFactorial m : ℝ) / (N.descFactorial m : ℝ) / (m ! : ℝ) =
            ((n.descFactorial m : ℝ) / (m ! : ℝ)) *
              ((K.descFactorial m : ℝ) / (N.descFactorial m : ℝ)) := by ring
      rw [hrearr, hchoose]
      exact mul_le_mul_of_nonneg_left (descFactorial_div_le_pow hN hK (hm_le.trans hn))
        (Nat.cast_nonneg _)
    have hbinom :
        ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * ((K : ℝ) / (N : ℝ)) ^ m =
          (1 + (K : ℝ) / (N : ℝ)) ^ n := by
      rw [add_comm (1 : ℝ), add_pow]
      refine Finset.sum_congr rfl fun m _ ↦ by rw [one_pow, mul_one, mul_comm]
    calc ∫ j, (2 : ℝ) ^ j ∂ν
        = ∑ m ∈ Finset.range (n + 1), (∫ j, (j.descFactorial m : ℝ) ∂ν) / (m ! : ℝ) := hint_eq
      _ ≤ (1 + (K : ℝ) / (N : ℝ)) ^ n := hsum_le.trans_eq hbinom
      _ ≤ Real.exp ((K : ℝ) / (N : ℝ)) ^ n := by
          gcongr
          linarith [Real.add_one_le_exp ((K : ℝ) / (N : ℝ))]
      _ = Real.exp ((n : ℝ) * K / N) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  -- Step 2: Apply Markov's inequality to `2^j`.
  let μ : ℝ := (n : ℝ) * K / N
  have hsub : {j : ℕ | 2 * μ < (j : ℝ)} ⊆
      {j : ℕ | Real.exp (2 * Real.log 2 * μ) ≤ (2 : ℝ) ^ j} := by
    intro j hj
    simp only [Set.mem_ofPred_eq] at hj ⊢
    have hpow : (2 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, mul_comm]
    rw [hpow, Real.exp_le_exp]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    nlinarith
  have hm := markov_inequality (P := ν) (X := fun j : ℕ ↦ (2 : ℝ) ^ j)
    (.of_forall fun _ ↦ by positivity)
    (TauCeti.Probability.integrable_hypergeometricMeasure _ N K n)
    (a := Real.exp (2 * Real.log 2 * μ)) (Real.exp_pos _)
  calc ν.real {j : ℕ | 2 * μ < (j : ℝ)}
      ≤ ν.real {j : ℕ | Real.exp (2 * Real.log 2 * μ) ≤ (2 : ℝ) ^ j} := measureReal_mono hsub
    _ ≤ (∫ j, (2 : ℝ) ^ j ∂ν) / Real.exp (2 * Real.log 2 * μ) := hm
    _ ≤ Real.exp μ / Real.exp (2 * Real.log 2 * μ) :=
        div_le_div_of_nonneg_right hexp_two_le (Real.exp_pos _).le
    _ = Real.exp (-(2 * Real.log 2 - 1) * μ) := by
        rw [← Real.exp_sub]; congr 1; ring

/-! ### Pairwise collision law and Collision Bound (`lemma:collision_bound`) -/

/-- For two independent uniform `s`-element subsets of `Fin k`, their intersection cardinality
follows `Hypergeometric(k, s, s)` (`main.tex:452`). -/
theorem hasLaw_card_inter_of_indep {k s : ℕ} (hsk : s ≤ k)
    [MeasurableSpace (Finset (Fin k))] [MeasurableSingletonClass (Finset (Fin k))]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S₁ S₂ : Ω → Finset (Fin k)}
    (hind : IndepFun S₁ S₂ P)
    (hS₁ : HasLaw S₁ (uniformPowersetCard k s) P)
    (hS₂ : HasLaw S₂ (uniformPowersetCard k s) P) :
    HasLaw (fun ω ↦ (S₁ ω ∩ S₂ ω).card)
      (TauCeti.Probability.hypergeometricMeasure k s s) P := by
  have hμ_prob : IsProbabilityMeasure (uniformPowersetCard k s) :=
    isProbabilityMeasure_uniformPowersetCard hsk
  have hmeas_inter : Measurable (fun p : Finset (Fin k) × Finset (Fin k) ↦ (p.1 ∩ p.2).card) :=
    measurable_of_countable _
  have hprod_law :
      P.map (fun ω ↦ (S₁ ω, S₂ ω)) = (uniformPowersetCard k s).prod (uniformPowersetCard k s) := by
    rw [hind.map_prod_eq_prod_map_map hS₁.aemeasurable hS₂.aemeasurable, hS₁.map_eq, hS₂.map_eq]
  refine ⟨hmeas_inter.comp_aemeasurable (hS₁.aemeasurable.prodMk hS₂.aemeasurable), ?_⟩
  have hcomp : (fun ω ↦ (S₁ ω ∩ S₂ ω).card) =
      (fun p : Finset (Fin k) × Finset (Fin k) ↦ (p.1 ∩ p.2).card) ∘ (fun ω ↦ (S₁ ω, S₂ ω)) := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmeas_inter.aemeasurable
    (hS₁.aemeasurable.prodMk hS₂.aemeasurable), hprod_law]
  ext E hE
  rw [Measure.map_apply hmeas_inter hE, Measure.prod_apply (hmeas_inter hE)]
  have hae := ae_mem_powersetCard_uniformPowersetCard hsk
  have hcongr :
      ∫⁻ t, uniformPowersetCard k s
        (Prod.mk t ⁻¹' ((fun p : Finset (Fin k) × Finset (Fin k) ↦ (p.1 ∩ p.2).card) ⁻¹' E))
        ∂(uniformPowersetCard k s) =
      ∫⁻ _t, TauCeti.Probability.hypergeometricMeasure k s s E ∂(uniformPowersetCard k s) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with t ht
    have ht_card : t.card = s := (Finset.mem_powersetCard.mp ht).2
    have hslice :
        Prod.mk t ⁻¹' ((fun p : Finset (Fin k) × Finset (Fin k) ↦ (p.1 ∩ p.2).card) ⁻¹' E) =
        (fun u : Finset (Fin k) ↦ (u ∩ t).card) ⁻¹' E := by
      ext u; simp [Finset.inter_comm]
    rw [hslice, ← Measure.map_apply (measurable_of_countable _) hE]
    have hmap := Finset.map_card_inter_uniformOn_powersetCard (Finset.univ : Finset (Fin k)) t s
    simpa [uniformPowersetCard, ht_card] using congrArg (fun m : Measure ℕ ↦ m E) hmap
  simpa only [lintegral_const, measure_univ, mul_one] using hcongr

/-- Elementary bound: `1 / 2 < log 2`. -/
private theorem one_half_lt_log_two_sparser : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [one_div, Real.log_inv] at h
  linarith

/-- **Collision Bound (explicit threshold)** (`lemma:collision_bound`, `main.tex:419-421`,
`447-464`): for `0 < k`, `s ≤ k`, `0 < δ`, if either `s = k` or
`k * log (2 d² / δ) / (2 log 2 - 1) ≤ s²`, then with probability at least `1 - δ / 2`, every
pair of distinct columns `i ≠ j` has at most `2 s² / k` row collisions. -/
theorem collision_bound_of_le {k d s : ℕ} (hk : 0 < k) (hsk : s ≤ k) {δ : ℝ} (hδ : 0 < δ)
    (hs_cond : s = k ∨
      (k : ℝ) * Real.log (2 * (d : ℝ) ^ 2 / δ) / (2 * Real.log 2 - 1) ≤ (s : ℝ) ^ 2)
    [MeasurableSpace (Finset (Fin k))] [MeasurableSingletonClass (Finset (Fin k))]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Fin d → Ω → Finset (Fin k)}
    (hindep : iIndepFun S P)
    (hlaw : ∀ i, HasLaw (S i) (uniformPowersetCard k s) P) :
    1 - δ / 2 ≤
      P.real {ω | ∀ i j : Fin d, i ≠ j →
        ∑ r : Fin k, rowIndicator (fun l ↦ S l ω) r i * rowIndicator (fun l ↦ S l ω) r j ≤
          2 * (s : ℝ) ^ 2 / k} := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hS_aemeas : AEMeasurable (fun ω i ↦ S i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hlaw i).aemeasurable
  have hgood_meas : NullMeasurableSet
      {ω | ∀ i j : Fin d, i ≠ j →
        ∑ r : Fin k, rowIndicator (fun l ↦ S l ω) r i * rowIndicator (fun l ↦ S l ω) r j ≤
          2 * (s : ℝ) ^ 2 / k} P := by
    have hmeas_pred : MeasurableSet
        {T : Fin d → Finset (Fin k) | ∀ i j : Fin d, i ≠ j →
          ∑ r : Fin k, rowIndicator T r i * rowIndicator T r j ≤ 2 * (s : ℝ) ^ 2 / k} :=
      (Set.to_countable _).measurableSet
    exact hmeas_pred.nullMeasurableSet.preimage hS_aemeas.quasiMeasurePreserving
  have hcompl := probReal_compl_eq_one_sub₀ hgood_meas
  -- Bound the probability of the bad event `{∃ i ≠ j, collisions > 2 s² / k}` by `δ / 2`.
  suffices hbad :
      P.real ({ω | ∀ i j : Fin d, i ≠ j →
        ∑ r : Fin k, rowIndicator (fun l ↦ S l ω) r i * rowIndicator (fun l ↦ S l ω) r j ≤
          2 * (s : ℝ) ^ 2 / k}ᶜ) ≤ δ / 2 by
    linarith
  rcases hs_cond with hsk_eq | hthresh
  · -- When `s = k`, every `S i ω = Finset.univ` a.s., so collisions equal `k ≤ 2 k² / k`.
    subst s
    have hae_univ : ∀ᵐ ω ∂P, ∀ i : Fin d, S i ω = Finset.univ := by
      rw [ae_all_iff]
      intro i
      have hcard_ae : ∀ᵐ ω ∂P, (S i ω).card = k := by
        have hmem := ae_mem_powersetCard_uniformPowersetCard (k := k) (s := k) le_rfl
        have hpull : ∀ᵐ ω ∂P,
            S i ω ∈ ((Finset.univ : Finset (Fin k)).powersetCard k : Set (Finset (Fin k))) := by
          rw [← (hlaw i).map_eq] at hmem
          exact ae_of_ae_map (hlaw i).aemeasurable hmem
        exact hpull.mono fun _ hω ↦ (Finset.mem_powersetCard.mp hω).2
      exact hcard_ae.mono fun _ hω ↦ Finset.eq_univ_of_card _ (by simpa using hω)
    have hzero : P.real ({ω | ∀ i j : Fin d, i ≠ j →
        ∑ r : Fin k, rowIndicator (fun l ↦ S l ω) r i * rowIndicator (fun l ↦ S l ω) r j ≤
          2 * (k : ℝ) ^ 2 / k}ᶜ) = 0 := by
      have hnull : P ({ω | ∀ i j : Fin d, i ≠ j →
          ∑ r : Fin k, rowIndicator (fun l ↦ S l ω) r i * rowIndicator (fun l ↦ S l ω) r j ≤
            2 * (k : ℝ) ^ 2 / k}ᶜ) = 0 := by
        rw [Set.compl_ofPred, ← ae_iff]
        filter_upwards [hae_univ] with ω hω
        intro i j _
        rw [sum_rowIndicator_mul_eq_card_inter, hω i, hω j, Finset.inter_self, Finset.card_univ,
          Fintype.card_fin]
        have h2k : 2 * (k : ℝ) ^ 2 / k = 2 * (k : ℝ) := by field_simp [hk_pos.ne']
        rw [h2k]
        linarith
      simp [Measure.real, hnull]
    rw [hzero]
    positivity
  · -- When `s < k` and `s² ≥ k log(2 d² / δ) / (2 log 2 - 1)`, apply hypergeometric Chernoff
    -- and a union bound over all `d²` ordered pairs.
    by_cases hd0 : d = 0
    · subst hd0
      have hempty : ({ω | ∀ i j : Fin 0, i ≠ j →
          ∑ r : Fin k, rowIndicator (fun l ↦ S l ω) r i * rowIndicator (fun l ↦ S l ω) r j ≤
            2 * (s : ℝ) ^ 2 / k}ᶜ : Set Ω) = ∅ := by
        ext ω; simp
      rw [hempty, measureReal_empty]; positivity
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hc_pos : 0 < 2 * Real.log 2 - 1 := by linarith [one_half_lt_log_two_sparser]
    let B : Fin d → Fin d → Set Ω := fun i j ↦
      if i = j then ∅
      else {ω | 2 * (s : ℝ) ^ 2 / k <
        ∑ r : Fin k, rowIndicator (fun l ↦ S l ω) r i * rowIndicator (fun l ↦ S l ω) r j}
    have hsub : {ω | ∀ i j : Fin d, i ≠ j →
        ∑ r : Fin k, rowIndicator (fun l ↦ S l ω) r i * rowIndicator (fun l ↦ S l ω) r j ≤
          2 * (s : ℝ) ^ 2 / k}ᶜ ⊆ ⋃ i : Fin d, ⋃ j : Fin d, B i j := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨i, j, hij, hgt⟩ := hω
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, by simpa [B, hij] using hgt⟩⟩
    have hpair_le (i j : Fin d) :
        P.real (B i j) ≤ Real.exp (-(2 * Real.log 2 - 1) * ((s : ℝ) ^ 2 / k)) := by
      by_cases hij : i = j
      · simp only [B, hij, ↓reduceIte, measureReal_empty]
        positivity
      · simp only [B, hij, ↓reduceIte]
        have hlaw_inter := hasLaw_card_inter_of_indep hsk (hindep.indepFun hij) (hlaw i) (hlaw j)
        have hpre : {ω | 2 * (s : ℝ) ^ 2 / k <
            ∑ r : Fin k, rowIndicator (fun l ↦ S l ω) r i * rowIndicator (fun l ↦ S l ω) r j} =
            (fun ω ↦ (S i ω ∩ S j ω).card) ⁻¹' {m : ℕ | 2 * ((s : ℝ) * s / k) < (m : ℝ)} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, sum_rowIndicator_mul_eq_card_inter, sq]
          ring_nf
        rw [hpre, ← map_measureReal_apply_of_aemeasurable hlaw_inter.aemeasurable
          (Set.to_countable _).measurableSet, hlaw_inter.map_eq]
        simpa only [sq] using hypergeometricMeasure_real_gt_two_mul_mean_le hk hsk hsk
    have hexp_le :
        (d : ℝ) ^ 2 * Real.exp (-(2 * Real.log 2 - 1) * ((s : ℝ) ^ 2 / k)) ≤ δ / 2 := by
      have harg : -(2 * Real.log 2 - 1) * ((s : ℝ) ^ 2 / k) ≤ -Real.log (2 * (d : ℝ) ^ 2 / δ) := by
        rw [div_le_iff₀ hc_pos] at hthresh
        have h1 : Real.log (2 * (d : ℝ) ^ 2 / δ) ≤ (2 * Real.log 2 - 1) * ((s : ℝ) ^ 2 / k) := by
          rw [mul_div_assoc', le_div_iff₀ hk_pos, mul_comm _ (k : ℝ), mul_comm (2 * Real.log 2 - 1)]
          exact hthresh
        linarith only [h1]
      calc (d : ℝ) ^ 2 * Real.exp (-(2 * Real.log 2 - 1) * ((s : ℝ) ^ 2 / k))
          ≤ (d : ℝ) ^ 2 * Real.exp (-Real.log (2 * (d : ℝ) ^ 2 / δ)) := by gcongr
        _ = (d : ℝ) ^ 2 * (2 * (d : ℝ) ^ 2 / δ)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ / 2 := by field_simp [hd_pos.ne', hδ.ne']
    calc P.real ({ω | ∀ i j : Fin d, i ≠ j →
            ∑ r : Fin k, rowIndicator (fun l ↦ S l ω) r i * rowIndicator (fun l ↦ S l ω) r j ≤
              2 * (s : ℝ) ^ 2 / k}ᶜ)
        ≤ P.real (⋃ i : Fin d, ⋃ j : Fin d, B i j) := measureReal_mono hsub
      _ ≤ ∑ i : Fin d, P.real (⋃ j : Fin d, B i j) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, P.real (B i j) :=
          Finset.sum_le_sum fun i _ ↦ measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, Real.exp (-(2 * Real.log 2 - 1) * ((s : ℝ) ^ 2 / k)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair_le i j
      _ = (d : ℝ) ^ 2 * Real.exp (-(2 * Real.log 2 - 1) * ((s : ℝ) ^ 2 / k)) := by
          simp [sq, mul_assoc]
      _ ≤ δ / 2 := hexp_le

/-- Elementary logarithm comparison `log (2 d² / δ) ≤ 2 log (2 d / δ)` for `d ≥ 1`, `δ ∈ (0, 1)`. -/
private theorem log_two_mul_sq_div_le {d : ℕ} {δ : ℝ} (hd : 0 < d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.log (2 * (d : ℝ) ^ 2 / δ) ≤ 2 * Real.log (2 * d / δ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hδsq : δ ^ 2 ≤ δ := by nlinarith only [hδ0, hδ1]
  have h1 : 2 * (d : ℝ) ^ 2 / δ ≤ (2 * d / δ) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]
    have hd2 : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg _
    nlinarith only [hd2, hδ0, hδsq]
  calc Real.log (2 * (d : ℝ) ^ 2 / δ)
      ≤ Real.log ((2 * d / δ) ^ 2) := Real.log_le_log (by positivity) h1
    _ = 2 * Real.log (2 * d / δ) := by rw [Real.log_pow]; norm_num

/-- Shared asymptotic upper bound on `√(k log(2 d² / δ) / (2 log 2 - 1)) + 1` whenever
`k ≤ C_k log(2 / δ) / ε²`. -/
private theorem sqrt_col_add_one_le {d k : ℕ} {C_k ε δ : ℝ}
    (hCk : 0 < C_k) (hd : 0 < d) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hk_le : (k : ℝ) ≤ C_k * Real.log (2 / δ) / ε ^ 2) :
    Real.sqrt ((k : ℝ) * Real.log (2 * (d : ℝ) ^ 2 / δ) / (2 * Real.log 2 - 1)) + 1 ≤
      4 * (Real.sqrt (2 * C_k / (2 * Real.log 2 - 1)) + 1) *
        Real.log (2 / δ) * Real.log (2 * d / δ) / ε := by
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc_pos : 0 < 2 * Real.log 2 - 1 := by linarith [one_half_lt_log_two_sparser]
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := one_half_lt_log_two_sparser
  have hlogδ_ge : Real.log 2 ≤ Real.log (2 / δ) :=
    Real.log_le_log zero_lt_two (by rw [le_div_iff₀ hδ0]; linarith only [hδ0, hδ1])
  have hlogdδ_ge : Real.log 2 ≤ Real.log (2 * d / δ) :=
    Real.log_le_log zero_lt_two (by rw [le_div_iff₀ hδ0]; nlinarith only [hd_ge1, hδ0, hδ1])
  have hlogδ_pos : 0 < Real.log (2 / δ) := by linarith only [hlog2_gt, hlogδ_ge]
  have hlogdδ_pos : 0 < Real.log (2 * d / δ) := by linarith only [hlog2_gt, hlogdδ_ge]
  have hlog2d2_nn : 0 ≤ Real.log (2 * (d : ℝ) ^ 2 / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ0]; nlinarith only [hd_ge1, hδ0, hδ1])
  have hlog2d2_le := log_two_mul_sq_div_le hd hδ0 hδ1
  set L : ℝ := Real.log (2 / δ) * Real.log (2 * d / δ)
  have hL_ge : (1 / 4 : ℝ) ≤ L := by nlinarith only [hlog2_gt, hlogδ_ge, hlogdδ_ge]
  have hL_pos : 0 < L := by linarith only [hL_ge]
  have hsqrtL_le : Real.sqrt L ≤ 2 * L :=
    Real.sqrt_le_iff.mpr ⟨by linarith only [hL_pos], by nlinarith only [hL_ge]⟩
  have hinside : (k : ℝ) * Real.log (2 * (d : ℝ) ^ 2 / δ) / (2 * Real.log 2 - 1) ≤
      (2 * C_k / (2 * Real.log 2 - 1)) * L / ε ^ 2 := by
    have h1 : (k : ℝ) * Real.log (2 * (d : ℝ) ^ 2 / δ) ≤
        (C_k * Real.log (2 / δ) / ε ^ 2) * (2 * Real.log (2 * d / δ)) :=
      mul_le_mul hk_le hlog2d2_le hlog2d2_nn (by positivity)
    calc (k : ℝ) * Real.log (2 * (d : ℝ) ^ 2 / δ) / (2 * Real.log 2 - 1)
        ≤ (C_k * Real.log (2 / δ) / ε ^ 2) * (2 * Real.log (2 * d / δ)) /
            (2 * Real.log 2 - 1) := div_le_div_of_nonneg_right h1 hc_pos.le
      _ = (2 * C_k / (2 * Real.log 2 - 1)) * L / ε ^ 2 := by dsimp [L]; ring
  set A : ℝ := Real.sqrt (2 * C_k / (2 * Real.log 2 - 1))
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hsqrt_le :
      Real.sqrt ((k : ℝ) * Real.log (2 * (d : ℝ) ^ 2 / δ) / (2 * Real.log 2 - 1)) ≤
        2 * A * (L / ε) := by
    calc Real.sqrt ((k : ℝ) * Real.log (2 * (d : ℝ) ^ 2 / δ) / (2 * Real.log 2 - 1))
        ≤ Real.sqrt ((2 * C_k / (2 * Real.log 2 - 1)) * L / ε ^ 2) := Real.sqrt_le_sqrt hinside
      _ = A * Real.sqrt L / ε := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hε0.le]
      _ ≤ A * (2 * L) / ε := by gcongr
      _ = 2 * A * (L / ε) := by ring
  have h1_le : (1 : ℝ) ≤ 4 * (L / ε) := by
    rw [← mul_div_assoc, one_le_div hε0]
    nlinarith only [hL_ge, hε0, hε1]
  have hrhs : 4 * (A + 1) * Real.log (2 / δ) * Real.log (2 * d / δ) / ε =
      4 * A * (L / ε) + 4 * (L / ε) := by dsimp [L]; ring
  rw [hrhs]
  have hLε_nn : 0 ≤ L / ε := by positivity
  nlinarith only [hsqrt_le, h1_le, hA_nn, hLε_nn]

/-- **Collision Bound (asymptotic form)** (`lemma:collision_bound`, `main.tex:419-421`):
given any target-dimension constant `C_k > 0`, there is a constant `C_s > 0` such that for all
`d ≥ 1`, `ε, δ ∈ (0, 1)`, and `k ≥ 1` with `k ≤ C_k log(2/δ) / ε²`, there exists `1 ≤ s ≤ k`
with `s ≤ C_s ε⁻¹ log(2/δ) log(2d/δ)` such that with probability at least `1 - δ / 2`, every
pair of distinct columns has at most `2 s² / k` collisions. -/
theorem collision_bound {C_k : ℝ} (hCk : 0 < C_k) :
    ∃ C_s : ℝ, 0 < C_s ∧
      ∀ {d k : ℕ} {ε δ : ℝ}, 0 < d → 0 < k → 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        (k : ℝ) ≤ C_k * Real.log (2 / δ) / ε ^ 2 →
        ∃ s : ℕ, 0 < s ∧ s ≤ k ∧
          (s : ℝ) ≤ C_s * Real.log (2 / δ) * Real.log (2 * d / δ) / ε ∧
          ∀ [MeasurableSpace (Finset (Fin k))] [MeasurableSingletonClass (Finset (Fin k))]
            {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
            {S : Fin d → Ω → Finset (Fin k)},
            iIndepFun S P →
            (∀ i, HasLaw (S i) (uniformPowersetCard k s) P) →
            1 - δ / 2 ≤ P.real {ω | ∀ i j : Fin d, i ≠ j →
              ∑ r : Fin k, rowIndicator (fun l ↦ S l ω) r i * rowIndicator (fun l ↦ S l ω) r j ≤
                2 * (s : ℝ) ^ 2 / k} := by
  have hc_pos : 0 < 2 * Real.log 2 - 1 := by linarith [one_half_lt_log_two_sparser]
  let C_s : ℝ := 4 * (Real.sqrt (2 * C_k / (2 * Real.log 2 - 1)) + 1)
  refine ⟨C_s, by positivity, ?_⟩
  intro d k ε δ hd hk hε0 hε1 hδ0 hδ1 hk_le
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let req : ℝ := Real.sqrt ((k : ℝ) * Real.log (2 * (d : ℝ) ^ 2 / δ) / (2 * Real.log 2 - 1))
  let s : ℕ := min k (max 1 (Nat.ceil req))
  have hs_pos : 0 < s := lt_min hk (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hsk : s ≤ k := min_le_left _ _
  have hs_le : (s : ℝ) ≤ C_s * Real.log (2 / δ) * Real.log (2 * d / δ) / ε := by
    have hs_max : (s : ℝ) ≤ max (1 : ℝ) (Nat.ceil req : ℝ) := by
      have h1 : s ≤ max 1 (Nat.ceil req) := min_le_right _ _
      exact_mod_cast h1
    have hceil : (Nat.ceil req : ℝ) ≤ req + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
    have hreq1 : max (1 : ℝ) (Nat.ceil req : ℝ) ≤ req + 1 :=
      max_le (by linarith [Real.sqrt_nonneg ((k : ℝ) * Real.log (2 * (d : ℝ) ^ 2 / δ) /
        (2 * Real.log 2 - 1))]) hceil
    exact hs_max.trans (hreq1.trans (sqrt_col_add_one_le hCk hd hε0 hε1 hδ0 hδ1 hk_le))
  refine ⟨s, hs_pos, hsk, hs_le, ?_⟩
  intro _ _ Ω _ P _ S hindep hlaw
  have hcond : s = k ∨
      (k : ℝ) * Real.log (2 * (d : ℝ) ^ 2 / δ) / (2 * Real.log 2 - 1) ≤ (s : ℝ) ^ 2 := by
    by_cases hmin : k ≤ max 1 (Nat.ceil req)
    · left; exact min_eq_left hmin
    · right
      have hs_eq : s = max 1 (Nat.ceil req) := min_eq_right (le_of_not_ge hmin)
      have hreq_le_s : req ≤ (s : ℝ) := by
        rw [hs_eq]
        exact (Nat.le_ceil req).trans (by exact_mod_cast le_max_right 1 (Nat.ceil req))
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hreq_le_s 2
      have harg_nn : 0 ≤ (k : ℝ) * Real.log (2 * (d : ℝ) ^ 2 / δ) / (2 * Real.log 2 - 1) := by
        have h1 : 0 ≤ Real.log (2 * (d : ℝ) ^ 2 / δ) :=
          Real.log_nonneg (by rw [one_le_div hδ0]; nlinarith only [hd_ge1, hδ0, hδ1])
        positivity
      rwa [Real.sq_sqrt harg_nn] at hsq
  exact collision_bound_of_le hk hsk hδ0 hcond hindep hlaw

/-! ### Sparser JL Theorem (`thm:sparser_jl`) -/

/-- Conditional Hanson–Wright moment bound for fixed column supports `S` satisfying the
`2 s² / k` collision bound (`main.tex:404-441`). -/
private theorem sparser_jl_conditional_tail {C_HW : ℝ} (hC_pos : 0 < C_HW)
    {k d s m : ℕ}
    (hHW : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {z : Fin k × Fin d → Ω → ℝ}, iIndepFun z P →
      (∀ i, HasLaw (z i) TauCeti.Probability.rademacherMeasure P) →
      ∀ (B : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ) {t : ℝ}, 2 ≤ t →
        Integrable (fun ω ↦ |(fun i ↦ z i ω) ⬝ᵥ B *ᵥ (fun i ↦ z i ω) -
          ∫ ω', (fun i ↦ z i ω') ⬝ᵥ B *ᵥ (fun i ↦ z i ω') ∂P| ^ t) P ∧
        ∫ ω, |(fun i ↦ z i ω) ⬝ᵥ B *ᵥ (fun i ↦ z i ω) -
          ∫ ω', (fun i ↦ z i ω') ⬝ᵥ B *ᵥ (fun i ↦ z i ω') ∂P| ^ t ∂P ≤
            C_HW ^ t * (max (Real.sqrt t * frobeniusNorm B) (t * operatorNorm B)) ^ t)
    (hk : 0 < k) (hs : 0 < s) (hm : 2 ≤ m)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ_m : (1 / 2 : ℝ) ^ m ≤ δ / 2)
    (hk_m : 8 * C_HW ^ 2 * (m : ℝ) / ε ^ 2 ≤ k)
    (hs_m : 2 * C_HW * (m : ℝ) / ε ≤ s)
    (S : Fin d → Finset (Fin k)) (hcard : ∀ i, (S i).card = s)
    (hcoll : ∀ i j : Fin d, i ≠ j →
      ∑ r : Fin k, rowIndicator S r i * rowIndicator S r j ≤ 2 * (s : ℝ) ^ 2 / k)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : Fin k × Fin d → Ω → ℝ}
    (hσ_indep : iIndepFun σ P)
    (hσ_law : ∀ p, HasLaw (σ p) TauCeti.Probability.rademacherMeasure P) :
    P.real {ω | ‖Matrix.toEuclideanLin (graphConstructionMatrix s S (fun p ↦ σ p ω)) v‖ ^ 2 ∉
        Set.Ioo (1 - ε) (1 + ε)} ≤ δ / 2 := by
  let A := collisionMatrix s S v
  let Z : Ω → ℝ := fun ω ↦ (fun p ↦ σ p ω) ⬝ᵥ A *ᵥ (fun p ↦ σ p ω)
  have hsub (p : Fin k × Fin d) : HasSubgaussianMGF (σ p) 1 P :=
    hasSubgaussianMGF_of_hasLaw_rademacherMeasure (hσ_law p)
  have hmean : ∫ ω, (fun p ↦ σ p ω) ⬝ᵥ A *ᵥ (fun p ↦ σ p ω) ∂P = 0 := by
    have hdiag := (hσ_indep.integral_dotProduct_mulVec_eq_sum_diag hsub A).2
    have hsum0 : ∑ p : Fin k × Fin d, A p p * ∫ ω, σ p ω ^ 2 ∂P = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      dsimp only [A]
      rw [collisionMatrix_diag_eq_zero, zero_mul]
    exact hdiag.trans hsum0
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  obtain ⟨hint_m, hmom_m⟩ := hHW hσ_indep hσ_law A hm_real
  simp only [hmean, sub_zero] at hint_m hmom_m
  -- Norm bounds on `A`.
  have hF_sq : frobeniusNorm A ^ 2 ≤ 2 / (k : ℝ) :=
    collisionMatrix_frobeniusNorm_sq_le hs S hv zero_le_two fun i j hij ↦
      (hcoll i j hij).trans_eq (mul_div_assoc _ _ _)
  have hF : frobeniusNorm A ≤ Real.sqrt (2 / (k : ℝ)) := by
    rw [Real.le_sqrt (frobeniusNorm_nonneg A) (by positivity)]
    exact hF_sq
  have hM : operatorNorm A ≤ 1 / (s : ℝ) :=
    collisionMatrix_operatorNorm_le hs S hv
  -- Both terms inside `max` satisfy `C_HW / ε * (...) ≤ 1 / 2`.
  have hterm1 : C_HW / ε * (Real.sqrt (m : ℝ) * frobeniusNorm A) ≤ 1 / 2 := by
    have hsq1 :
        (C_HW / ε * (Real.sqrt (m : ℝ) * Real.sqrt (2 / (k : ℝ)))) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg m),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / (k : ℝ))]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      rw [div_le_iff₀ (sq_pos_of_pos hε0)] at hk_m
      have hgoal : C_HW ^ 2 / ε ^ 2 * ((m : ℝ) * (2 / (k : ℝ))) =
          2 * C_HW ^ 2 * (m : ℝ) / (ε ^ 2 * k) := by ring
      rw [hgoal, div_le_iff₀ (by positivity)]
      linarith
    have hle1 : C_HW / ε * (Real.sqrt (m : ℝ) * Real.sqrt (2 / (k : ℝ))) ≤ 1 / 2 := by
      nlinarith [sq_nonneg (C_HW / ε * (Real.sqrt (m : ℝ) * Real.sqrt (2 / (k : ℝ))) - 1 / 2),
        show (0 : ℝ) ≤ C_HW / ε * (Real.sqrt (m : ℝ) * Real.sqrt (2 / (k : ℝ))) by positivity]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hF (Real.sqrt_nonneg _)) (by positivity)).trans hle1
  have hterm2 : C_HW / ε * ((m : ℝ) * operatorNorm A) ≤ 1 / 2 := by
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    rw [div_le_iff₀ hε0] at hs_m
    have hle2 : C_HW / ε * ((m : ℝ) * (1 / (s : ℝ))) ≤ 1 / 2 := by
      have heq : C_HW / ε * ((m : ℝ) * (1 / (s : ℝ))) = C_HW * (m : ℝ) / (ε * s) := by ring
      rw [heq, div_le_iff₀ (by positivity)]
      linarith
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg m)) (by positivity)).trans hle2
  have hmax_le : C_HW / ε * max (Real.sqrt (m : ℝ) * frobeniusNorm A)
      ((m : ℝ) * operatorNorm A) ≤ 1 / 2 := by
    rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ C_HW / ε)]
    exact max_le hterm1 hterm2
  -- Relating `‖R v‖² ∉ (1 - ε, 1 + ε)` to `ε ^ m ≤ |Z| ^ m` a.s.
  have hae_sq : ∀ᵐ ω ∂P, ∀ p : Fin k × Fin d, σ p ω ^ 2 = 1 := by
    rw [ae_all_iff]
    intro p
    have hae_pm := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hσ_law p).map_eq
    exact hae_pm.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h]
  have hae_eq : ∀ᵐ ω ∂P,
      ‖Matrix.toEuclideanLin (graphConstructionMatrix s S (fun p ↦ σ p ω)) v‖ ^ 2 - 1 = Z ω :=
    hae_sq.mono fun ω hω ↦ norm_sq_graphConstructionMatrix_sub_one hs S hcard _ hω hv
  have hbad_ae_le :
      P.real {ω | ‖Matrix.toEuclideanLin (graphConstructionMatrix s S (fun p ↦ σ p ω)) v‖ ^ 2 ∉
          Set.Ioo (1 - ε) (1 + ε)} ≤
        P.real {ω | ε ^ (m : ℝ) ≤ |Z ω| ^ (m : ℝ)} := by
    have hle_ae :
        P {ω | ‖Matrix.toEuclideanLin (graphConstructionMatrix s S (fun p ↦ σ p ω)) v‖ ^ 2 ∉
            Set.Ioo (1 - ε) (1 + ε)} ≤
          P {ω | ε ^ (m : ℝ) ≤ |Z ω| ^ (m : ℝ)} := by
      refine measure_mono_ae ?_
      filter_upwards [hae_eq] with ω hω hnot
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot ⊢
      have habs : ε ≤ |Z ω| := by
        rw [← hω, le_abs]
        rcases hnot with h1 | h2
        · right; linarith
        · left; linarith
      exact Real.rpow_le_rpow hε0.le habs (Nat.cast_nonneg m)
    exact ENNReal.toReal_mono (measure_ne_top P _) hle_ae
  have hmk := markov_inequality (P := P) (X := fun ω ↦ |Z ω| ^ (m : ℝ))
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint_m
    (a := ε ^ (m : ℝ)) (Real.rpow_pos_of_pos hε0 _)
  have hmax_nn : 0 ≤ max (Real.sqrt (m : ℝ) * frobeniusNorm A) ((m : ℝ) * operatorNorm A) :=
    le_trans (mul_nonneg (Nat.cast_nonneg m) (operatorNorm_nonneg A)) (le_max_right _ _)
  calc P.real {ω | ‖Matrix.toEuclideanLin (graphConstructionMatrix s S (fun p ↦ σ p ω)) v‖ ^ 2 ∉
          Set.Ioo (1 - ε) (1 + ε)}
      ≤ P.real {ω | ε ^ (m : ℝ) ≤ |Z ω| ^ (m : ℝ)} := hbad_ae_le
    _ ≤ (∫ ω, |Z ω| ^ (m : ℝ) ∂P) / ε ^ (m : ℝ) := hmk
    _ ≤ (C_HW ^ (m : ℝ) *
          (max (Real.sqrt (m : ℝ) * frobeniusNorm A) ((m : ℝ) * operatorNorm A)) ^ (m : ℝ)) /
          ε ^ (m : ℝ) := div_le_div_of_nonneg_right hmom_m (Real.rpow_nonneg hε0.le _)
    _ = (C_HW / ε *
          max (Real.sqrt (m : ℝ) * frobeniusNorm A) ((m : ℝ) * operatorNorm A)) ^ (m : ℝ) := by
        rw [Real.mul_rpow (by positivity) hmax_nn, Real.div_rpow hC_pos.le hε0.le]
        ring
    _ ≤ (1 / 2 : ℝ) ^ (m : ℝ) :=
        Real.rpow_le_rpow (mul_nonneg (by positivity) hmax_nn) hmax_le (Nat.cast_nonneg m)
    _ = (1 / 2 : ℝ) ^ m := Real.rpow_natCast _ m
    _ ≤ δ / 2 := hδ_m

/-- Parameter selection for `sparser_jl`: constructs `m, k, s` satisfying all Hanson–Wright and
collision thresholds together with the asymptotic upper bounds on `k` and `s`. -/
private theorem sparser_jl_choose_params {C_HW : ℝ} (hC_ge1 : 1 ≤ C_HW)
    {d : ℕ} {ε δ : ℝ} (hd : 0 < d) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ m k s : ℕ, 2 ≤ m ∧ 0 < k ∧ 0 < s ∧ s ≤ k ∧
      (1 / 2 : ℝ) ^ m ≤ δ / 2 ∧
      8 * C_HW ^ 2 * (m : ℝ) / ε ^ 2 ≤ k ∧
      2 * C_HW * (m : ℝ) / ε ≤ s ∧
      (s = k ∨ (k : ℝ) * Real.log (2 * (d : ℝ) ^ 2 / δ) / (2 * Real.log 2 - 1) ≤ (s : ℝ) ^ 2) ∧
      (k : ℝ) ≤ (50 * C_HW ^ 2) * Real.log (2 / δ) / ε ^ 2 ∧
      (s : ℝ) ≤
        max (30 * C_HW) (4 * (Real.sqrt (2 * (50 * C_HW ^ 2) / (2 * Real.log 2 - 1)) + 1)) *
          Real.log (2 / δ) * Real.log (2 * d / δ) / ε := by
  have hC_pos : 0 < C_HW := lt_of_lt_of_le zero_lt_one hC_ge1
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc_pos : 0 < 2 * Real.log 2 - 1 := by linarith [one_half_lt_log_two_sparser]
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := one_half_lt_log_two_sparser
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogδ_ge : Real.log 2 ≤ Real.log (2 / δ) :=
    Real.log_le_log zero_lt_two (by rw [le_div_iff₀ hδ0]; linarith only [hδ0, hδ1])
  have hlogdδ_ge : Real.log 2 ≤ Real.log (2 * d / δ) :=
    Real.log_le_log zero_lt_two (by rw [le_div_iff₀ hδ0]; nlinarith only [hd_ge1, hδ0, hδ1])
  have hlogδ_pos : 0 < Real.log (2 / δ) := by linarith only [hlog2_gt, hlogδ_ge]
  have hlogdδ_pos : 0 < Real.log (2 * d / δ) := by linarith only [hlog2_gt, hlogdδ_ge]
  let C_k : ℝ := 50 * C_HW ^ 2
  let C_s : ℝ := max (30 * C_HW) (4 * (Real.sqrt (2 * C_k / (2 * Real.log 2 - 1)) + 1))
  let m : ℕ := max 2 (Nat.ceil (Real.log (2 / δ) / Real.log 2))
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_ge_log : Real.log (2 / δ) / Real.log 2 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  have hδ_m : (1 / 2 : ℝ) ^ m ≤ δ / 2 := by
    have h1 : Real.log (2 / δ) ≤ (m : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp hm_ge_log
    have hpow : (1 / 2 : ℝ) ^ m = Real.exp (-((m : ℝ) * Real.log 2)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two,
        ← Real.exp_neg]; congr 1; ring
    rw [hpow]
    calc Real.exp (-((m : ℝ) * Real.log 2))
        ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith only [h1])
      _ = (2 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / 2 := by field_simp [hδ0.ne']
  have hm_le : (m : ℝ) ≤ 6 * Real.log (2 / δ) := by
    have hceil : (Nat.ceil (Real.log (2 / δ) / Real.log 2) : ℝ) ≤
        Real.log (2 / δ) / Real.log 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hdiv_le : Real.log (2 / δ) / Real.log 2 ≤ 2 * Real.log (2 / δ) := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith only [hlog2_gt, hlogδ_pos]
    have hm_max : (m : ℝ) = max (2 : ℝ) (Nat.ceil (Real.log (2 / δ) / Real.log 2) : ℝ) := by
      dsimp [m]; push_cast; rfl
    rw [hm_max]
    exact max_le (by linarith only [hlog2_gt, hlogδ_ge])
      (by linarith only [hceil, hdiv_le, hlog2_gt, hlogδ_ge])
  let k_req : ℝ := 8 * C_HW ^ 2 * (m : ℝ) / ε ^ 2
  let k : ℕ := Nat.ceil k_req
  have hk_m : k_req ≤ (k : ℝ) := Nat.le_ceil k_req
  have hk_req_pos : 0 < k_req := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    dsimp [k_req]; positivity
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by
    have : k_req ≤ 0 := Nat.ceil_eq_zero.mp h0
    linarith only [this, hk_req_pos]
  have hk_le : (k : ℝ) ≤ C_k * Real.log (2 / δ) / ε ^ 2 := by
    have hceil : (k : ℝ) ≤ k_req + 1 := (Nat.ceil_lt_add_one hk_req_pos.le).le
    have h1_le : (1 : ℝ) ≤ 2 * C_HW ^ 2 * Real.log (2 / δ) / ε ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hε0)]
      have hεsq : ε ^ 2 < 1 := by nlinarith only [hε0, hε1]
      have hCsq : 1 ≤ C_HW ^ 2 := by nlinarith only [hC_ge1]
      have h2log : 1 ≤ 2 * Real.log (2 / δ) := by linarith only [hlog2_gt, hlogδ_ge]
      nlinarith only [hεsq, hCsq, h2log]
    have hk_req_le : k_req ≤ 48 * C_HW ^ 2 * Real.log (2 / δ) / ε ^ 2 := by
      dsimp [k_req]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
      have hCsq_nn : 0 ≤ C_HW ^ 2 := sq_nonneg _
      nlinarith only [hm_le, hCsq_nn]
    have hsum : 48 * C_HW ^ 2 * Real.log (2 / δ) / ε ^ 2 +
        2 * C_HW ^ 2 * Real.log (2 / δ) / ε ^ 2 = C_k * Real.log (2 / δ) / ε ^ 2 := by
      dsimp [C_k]; ring
    linarith only [hceil, hk_req_le, h1_le, hsum]
  let s_hw : ℝ := 2 * C_HW * (m : ℝ) / ε
  let s_col : ℝ := Real.sqrt ((k : ℝ) * Real.log (2 * (d : ℝ) ^ 2 / δ) / (2 * Real.log 2 - 1))
  let s : ℕ := min k (max (Nat.ceil s_hw) (Nat.ceil s_col))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hs_hw_pos : 0 < s_hw := by dsimp [s_hw]; positivity
  have hceil_hw_pos : 0 < Nat.ceil s_hw := Nat.pos_of_ne_zero fun h0 ↦ by
    have : s_hw ≤ 0 := Nat.ceil_eq_zero.mp h0; linarith only [this, hs_hw_pos]
  have hs_pos : 0 < s := lt_min hk_pos (lt_of_lt_of_le hceil_hw_pos (le_max_left _ _))
  have hsk : s ≤ k := min_le_left _ _
  have hs_hw_le_k : s_hw ≤ (k : ℝ) := by
    have h1 : s_hw ≤ k_req := by
      dsimp [s_hw, k_req]
      rw [div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]
      have hCsq : C_HW ≤ C_HW ^ 2 := by nlinarith only [hC_ge1]
      have h2 : 2 * C_HW * (m : ℝ) * ε ^ 2 ≤ 8 * C_HW ^ 2 * (m : ℝ) * ε := by
        have hε2 : ε ^ 2 ≤ ε := by nlinarith only [hε0, hε1]
        have hCm : 0 ≤ C_HW * (m : ℝ) := by positivity
        have h1' : 2 * C_HW * (m : ℝ) * ε ^ 2 ≤ 2 * C_HW * (m : ℝ) * ε := by
          nlinarith only [hCm, hε2]
        have h2' : 2 * C_HW * (m : ℝ) * ε ≤ 8 * C_HW ^ 2 * (m : ℝ) * ε := by
          have hmε : 0 ≤ (m : ℝ) * ε := by positivity
          nlinarith only [hCsq, hC_pos, hmε]
        linarith only [h1', h2']
      exact h2
    exact h1.trans hk_m
  have hs_m : s_hw ≤ (s : ℝ) := by
    by_cases hmin : k ≤ max (Nat.ceil s_hw) (Nat.ceil s_col)
    · rw [show s = k from min_eq_left hmin]
      exact hs_hw_le_k
    · rw [show s = max (Nat.ceil s_hw) (Nat.ceil s_col) from min_eq_right (le_of_not_ge hmin)]
      exact (Nat.le_ceil s_hw).trans (by exact_mod_cast le_max_left _ _)
  have hcoll_cond : s = k ∨
      (k : ℝ) * Real.log (2 * (d : ℝ) ^ 2 / δ) / (2 * Real.log 2 - 1) ≤ (s : ℝ) ^ 2 := by
    by_cases hmin : k ≤ max (Nat.ceil s_hw) (Nat.ceil s_col)
    · left; exact min_eq_left hmin
    · right
      have hs_eq : s = max (Nat.ceil s_hw) (Nat.ceil s_col) := min_eq_right (le_of_not_ge hmin)
      have hcol_le_s : s_col ≤ (s : ℝ) := by
        rw [hs_eq]
        exact (Nat.le_ceil s_col).trans (by exact_mod_cast le_max_right _ _)
      have harg_nn : 0 ≤ (k : ℝ) * Real.log (2 * (d : ℝ) ^ 2 / δ) / (2 * Real.log 2 - 1) := by
        have h1 : 0 ≤ Real.log (2 * (d : ℝ) ^ 2 / δ) :=
          Real.log_nonneg (by rw [one_le_div hδ0]; nlinarith only [hd_ge1, hδ0, hδ1])
        positivity
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcol_le_s 2
      rwa [Real.sq_sqrt harg_nn] at hsq
  have hs_le : (s : ℝ) ≤ C_s * Real.log (2 / δ) * Real.log (2 * d / δ) / ε := by
    have hs_max : (s : ℝ) ≤ max (Nat.ceil s_hw : ℝ) (Nat.ceil s_col : ℝ) := by
      have h1 : s ≤ max (Nat.ceil s_hw) (Nat.ceil s_col) := min_le_right _ _
      exact_mod_cast h1
    refine hs_max.trans (max_le ?_ ?_)
    · have hceil : (Nat.ceil s_hw : ℝ) ≤ s_hw + 1 := (Nat.ceil_lt_add_one hs_hw_pos.le).le
      have hs_hw_le : s_hw ≤ 12 * C_HW * Real.log (2 / δ) / ε := by
        dsimp [s_hw]
        exact div_le_div_of_nonneg_right (by nlinarith only [hm_le, hC_pos]) hε0.le
      have hprod_ge : (1 / 4 : ℝ) ≤ Real.log (2 / δ) * Real.log (2 * d / δ) := by
        nlinarith only [hlog2_gt, hlogδ_ge, hlogdδ_ge]
      have h1_le : (1 : ℝ) ≤ 4 * C_HW * Real.log (2 / δ) * Real.log (2 * d / δ) / ε := by
        rw [one_le_div hε0]
        have h4 : 1 ≤ 4 * (Real.log (2 / δ) * Real.log (2 * d / δ)) := by linarith only [hprod_ge]
        nlinarith only [h4, hC_ge1, hε0, hε1]
      have h24 : 12 * C_HW * Real.log (2 / δ) / ε ≤
          24 * C_HW * Real.log (2 / δ) * Real.log (2 * d / δ) / ε := by
        refine div_le_div_of_nonneg_right ?_ hε0.le
        have h2d : 1 ≤ 2 * Real.log (2 * d / δ) := by linarith only [hlog2_gt, hlogdδ_ge]
        have hClog : 0 ≤ C_HW * Real.log (2 / δ) := by positivity
        nlinarith only [h2d, hClog]
      have h28 : 28 * C_HW * Real.log (2 / δ) * Real.log (2 * d / δ) / ε ≤
          C_s * Real.log (2 / δ) * Real.log (2 * d / δ) / ε := by
        have hCs_ge : 30 * C_HW ≤ C_s := le_max_left _ _
        have hcoef : 28 * C_HW ≤ C_s := by linarith only [hCs_ge, hC_pos]
        refine div_le_div_of_nonneg_right ?_ hε0.le
        have hL_nn : 0 ≤ Real.log (2 / δ) * Real.log (2 * d / δ) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hcoef hL_nn
        linarith only [hmul]
      have hadd : 24 * C_HW * Real.log (2 / δ) * Real.log (2 * d / δ) / ε +
          4 * C_HW * Real.log (2 / δ) * Real.log (2 * d / δ) / ε =
          28 * C_HW * Real.log (2 / δ) * Real.log (2 * d / δ) / ε := by ring
      linarith only [hceil, hs_hw_le, h24, h1_le, hadd, h28]
    · have hceil : (Nat.ceil s_col : ℝ) ≤ s_col + 1 :=
        (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
      have hbound := sqrt_col_add_one_le (C_k := C_k) (by positivity) hd hε0 hε1 hδ0 hδ1 hk_le
      have hCs_ge : 4 * (Real.sqrt (2 * C_k / (2 * Real.log 2 - 1)) + 1) ≤ C_s := le_max_right _ _
      have hstep : 4 * (Real.sqrt (2 * C_k / (2 * Real.log 2 - 1)) + 1) *
            Real.log (2 / δ) * Real.log (2 * d / δ) / ε ≤
          C_s * Real.log (2 / δ) * Real.log (2 * d / δ) / ε := by
        refine div_le_div_of_nonneg_right ?_ hε0.le
        have hL_nn : 0 ≤ Real.log (2 / δ) * Real.log (2 * d / δ) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hCs_ge hL_nn
        linarith only [hmul]
      exact hceil.trans (hbound.trans hstep)
  exact ⟨m, k, s, hm2, hk_pos, hs_pos, hsk, hδ_m, hk_m, hs_m, hcoll_cond, hk_le, hs_le⟩

/-- **Sparser Johnson–Lindenstrauss Theorem** (`thm:sparser_jl`, `main.tex:376-381`):
there exist universal constants `C_k, C_s > 0` such that for any dimension `d ≥ 1` and
`ε, δ ∈ (0, 1)`, there exist `k ≤ C_k log(2/δ) / ε²` and `1 ≤ s ≤ k` with
`s ≤ C_s ε⁻¹ log(2/δ) log(2d/δ)` such that for any random matrix `R` built via the graph
construction (`def:graph_construction`) and any unit vector `v ∈ ℝ^d`,
`P(‖R v‖² ∉ (1 - ε, 1 + ε)) ≤ δ`. -/
theorem sparser_jl :
    ∃ C_k C_s : ℝ, 0 < C_k ∧ 0 < C_s ∧
      ∀ {d : ℕ} {ε δ : ℝ}, 0 < d → 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        ∃ k s : ℕ, 0 < s ∧ s ≤ k ∧
          (k : ℝ) ≤ C_k * Real.log (2 / δ) / ε ^ 2 ∧
          (s : ℝ) ≤ C_s * Real.log (2 / δ) * Real.log (2 * d / δ) / ε ∧
          ∀ [MeasurableSpace (Finset (Fin k))] [MeasurableSingletonClass (Finset (Fin k))]
            {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
            {S : Fin d → Ω → Finset (Fin k)} {σ : Fin k × Fin d → Ω → ℝ},
            iIndepFun S P →
            (∀ i, HasLaw (S i) (uniformPowersetCard k s) P) →
            iIndepFun σ P →
            (∀ p, HasLaw (σ p) TauCeti.Probability.rademacherMeasure P) →
            IndepFun (fun ω i ↦ S i ω) (fun ω p ↦ σ p ω) P →
            ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
              P.real {ω | ‖Matrix.toEuclideanLin
                  (graphConstructionMatrix s (fun i ↦ S i ω) (fun p ↦ σ p ω)) v‖ ^ 2 ∉
                Set.Ioo (1 - ε) (1 + ε)} ≤ δ := by
  obtain ⟨C_HW0, hC_HW0_pos, hHW0⟩ := hanson_wright_moment_bound.{0, 0}
  let C_HW : ℝ := max 1 C_HW0
  have hC_ge1 : 1 ≤ C_HW := le_max_left _ _
  have hC_pos : 0 < C_HW := lt_of_lt_of_le zero_lt_one hC_ge1
  have hc_pos : 0 < 2 * Real.log 2 - 1 := by linarith [one_half_lt_log_two_sparser]
  let C_k : ℝ := 50 * C_HW ^ 2
  let C_s : ℝ := max (30 * C_HW) (4 * (Real.sqrt (2 * C_k / (2 * Real.log 2 - 1)) + 1))
  refine ⟨C_k, C_s, by positivity, by positivity, ?_⟩
  intro d ε δ hd hε0 hε1 hδ0 hδ1
  obtain ⟨m, k, s, hm2, hk_pos, hs_pos, hsk, hδ_m, hk_m, hs_m, hcoll_cond, hk_le, hs_le⟩ :=
    sparser_jl_choose_params hC_ge1 hd hε0 hε1 hδ0 hδ1
  have hHW : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {z : Fin k × Fin d → Ω → ℝ}, iIndepFun z P →
      (∀ i, HasLaw (z i) TauCeti.Probability.rademacherMeasure P) →
      ∀ (B : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ) {t : ℝ}, 2 ≤ t →
        Integrable (fun ω ↦ |(fun i ↦ z i ω) ⬝ᵥ B *ᵥ (fun i ↦ z i ω) -
          ∫ ω', (fun i ↦ z i ω') ⬝ᵥ B *ᵥ (fun i ↦ z i ω') ∂P| ^ t) P ∧
        ∫ ω, |(fun i ↦ z i ω) ⬝ᵥ B *ᵥ (fun i ↦ z i ω) -
          ∫ ω', (fun i ↦ z i ω') ⬝ᵥ B *ᵥ (fun i ↦ z i ω') ∂P| ^ t ∂P ≤
            C_HW ^ t * (max (Real.sqrt t * frobeniusNorm B) (t * operatorNorm B)) ^ t := by
    intro Ω _ P _ z hind hlaw B t ht
    obtain ⟨hint, hmom⟩ := hHW0 hind hlaw B ht
    have hmax_nn : 0 ≤ max (Real.sqrt t * frobeniusNorm B) (t * operatorNorm B) :=
      le_trans (mul_nonneg (by linarith) (operatorNorm_nonneg B)) (le_max_right _ _)
    refine ⟨hint, hmom.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hC_HW0_pos.le (le_max_right (1 : ℝ) C_HW0) (by linarith))
      (Real.rpow_nonneg hmax_nn _)
  refine ⟨k, s, hs_pos, hsk, hk_le, hs_le, ?_⟩
  intro _ _ Ω _ P _ S σ hS_indep hS_law hσ_indep hσ_law hSσ_indep v hv
  -- Product-measure Fubini combining `collision_bound_of_le` and `sparser_jl_conditional_tail`.
  let Svec : Ω → (Fin d → Finset (Fin k)) := fun ω i ↦ S i ω
  let σvec : Ω → (Fin k × Fin d → ℝ) := fun ω p ↦ σ p ω
  have hSvec_meas : AEMeasurable Svec P := AEMeasurable.of_eval fun i ↦ (hS_law i).aemeasurable
  have hσvec_meas : AEMeasurable σvec P := AEMeasurable.of_eval fun p ↦ (hσ_law p).aemeasurable
  let μS : Measure (Fin d → Finset (Fin k)) := P.map Svec
  let μσ : Measure (Fin k × Fin d → ℝ) := P.map σvec
  have : IsProbabilityMeasure μS :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hSvec_meas MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure μσ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hσvec_meas MeasurableSet.univ]; simp⟩
  let E : Set ((Fin d → Finset (Fin k)) × (Fin k × Fin d → ℝ)) :=
    {q | ‖Matrix.toEuclideanLin (graphConstructionMatrix s q.1 q.2) v‖ ^ 2 ∉
      Set.Ioo (1 - ε) (1 + ε)}
  have hE_meas : MeasurableSet E := by
    have hcont_slice (T : Fin d → Finset (Fin k)) :
        Continuous (fun τ : Fin k × Fin d → ℝ ↦
          ‖Matrix.toEuclideanLin (graphConstructionMatrix s T τ) v‖ ^ 2) := by
      have hlin : Continuous (fun τ : Fin k × Fin d → ℝ ↦
          Matrix.toEuclideanLin (graphConstructionMatrix s T τ) v) := by
        have heq : (fun τ : Fin k × Fin d → ℝ ↦
            Matrix.toEuclideanLin (graphConstructionMatrix s T τ) v) =
            fun τ ↦ WithLp.toLp 2 (fun r : Fin k ↦
              ∑ i : Fin d, τ (r, i) * (rowIndicator T r i * v i / Real.sqrt s)) := by
          ext τ r
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, graphConstructionMatrix,
            Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.toLp_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          unfold rowIndicator
          split_ifs <;> ring
        rw [heq]
        fun_prop
      exact hlin.norm.pow 2
    have hE_eq : E = ⋃ T : Fin d → Finset (Fin k),
        ({T} : Set (Fin d → Finset (Fin k))) ×ˢ
        {τ : Fin k × Fin d → ℝ |
          ‖Matrix.toEuclideanLin (graphConstructionMatrix s T τ) v‖ ^ 2 ∉
            Set.Ioo (1 - ε) (1 + ε)} := by
      ext ⟨T, τ⟩
      simp [E]
    rw [hE_eq]
    refine MeasurableSet.iUnion fun T ↦ MeasurableSet.prod ((Set.to_countable _).measurableSet) ?_
    exact measurableSet_Ioo.compl.preimage (hcont_slice T).measurable
  -- Good set of column-support configurations `Good`.
  let Good : Set (Fin d → Finset (Fin k)) :=
    {T | (∀ i, (T i).card = s) ∧
      ∀ i j : Fin d, i ≠ j →
        ∑ r : Fin k, rowIndicator T r i * rowIndicator T r j ≤ 2 * (s : ℝ) ^ 2 / k}
  have hGood_meas : MeasurableSet Good := (Set.to_countable _).measurableSet
  -- Bound `μS Goodᶜ ≤ ENNReal.ofReal (δ / 2)`.
  have hμS_bad : μS Goodᶜ ≤ ENNReal.ofReal (δ / 2) := by
    have hcard_ae : ∀ᵐ ω ∂P, ∀ i : Fin d, (S i ω).card = s := by
      rw [ae_all_iff]
      intro i
      have hmem := ae_mem_powersetCard_uniformPowersetCard hsk
      rw [← (hS_law i).map_eq] at hmem
      exact (ae_of_ae_map (hS_law i).aemeasurable hmem).mono fun _ hω ↦
        (Finset.mem_powersetCard.mp hω).2
    have hcoll_good := collision_bound_of_le hk_pos hsk hδ0 hcoll_cond hS_indep hS_law
    have hpre_eq : μS Good = P (Svec ⁻¹' Good) :=
      Measure.map_apply_of_aemeasurable hSvec_meas hGood_meas
    have hgood_real : 1 - δ / 2 ≤ μS.real Good := by
      rw [Measure.real, hpre_eq]
      have hle_ae : P {ω | ∀ i j : Fin d, i ≠ j →
            ∑ r : Fin k, rowIndicator (fun l ↦ S l ω) r i * rowIndicator (fun l ↦ S l ω) r j ≤
              2 * (s : ℝ) ^ 2 / k} ≤ P (Svec ⁻¹' Good) := by
        refine measure_mono_ae ?_
        filter_upwards [hcard_ae] with ω hω hcoll_ω
        exact ⟨hω, hcoll_ω⟩
      exact hcoll_good.trans (ENNReal.toReal_mono (measure_ne_top P _) hle_ae)
    have hcompl_real : μS.real Goodᶜ ≤ δ / 2 := by
      rw [probReal_compl_eq_one_sub hGood_meas]; linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top μS Goodᶜ)]
    exact ENNReal.ofReal_le_ofReal hcompl_real
  -- Bound each good slice `μσ (Prod.mk T ⁻¹' E) ≤ ENNReal.ofReal (δ / 2)`.
  have hσ_eval_indep : iIndepFun (fun (p : Fin k × Fin d) (τ : Fin k × Fin d → ℝ) ↦ τ p) μσ := by
    have hpi : μσ = Measure.pi fun _ : Fin k × Fin d ↦ TauCeti.Probability.rademacherMeasure := by
      dsimp [μσ, σvec]
      rw [hσ_indep.map_fun_eq_pi_map fun p ↦ (hσ_law p).aemeasurable]
      congr 1; funext p; exact (hσ_law p).map_eq
    rw [hpi]
    exact iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hσ_eval_law (p : Fin k × Fin d) :
      HasLaw (fun τ : Fin k × Fin d → ℝ ↦ τ p) TauCeti.Probability.rademacherMeasure μσ := by
    refine ⟨(measurable_pi_apply p).aemeasurable, ?_⟩
    dsimp [μσ, σvec]
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply p).aemeasurable hσvec_meas]
    exact (hσ_law p).map_eq
  have hslice_good (T : Fin d → Finset (Fin k)) (hT : T ∈ Good) :
      μσ (Prod.mk T ⁻¹' E) ≤ ENNReal.ofReal (δ / 2) := by
    have htail := sparser_jl_conditional_tail hC_pos hHW hk_pos hs_pos hm2 hε0 hδ_m hk_m hs_m
      T hT.1 hT.2 hv hσ_eval_indep hσ_eval_law
    rw [← ENNReal.ofReal_toReal (measure_ne_top μσ _)]
    exact ENNReal.ofReal_le_ofReal htail
  -- Integrate over `μS` via Fubini (`Measure.prod_apply`).
  have hprob_prod :
      P {ω | ‖Matrix.toEuclideanLin
          (graphConstructionMatrix s (fun i ↦ S i ω) (fun p ↦ σ p ω)) v‖ ^ 2 ∉
        Set.Ioo (1 - ε) (1 + ε)} = (μS.prod μσ) E := by
    have hprod_eq : P.map (fun ω ↦ (Svec ω, σvec ω)) = μS.prod μσ :=
      hSσ_indep.map_prod_eq_prod_map_map hSvec_meas hσvec_meas
    rw [← hprod_eq, Measure.map_apply_of_aemeasurable (hSvec_meas.prodMk hσvec_meas) hE_meas]
    rfl
  have htotal : (μS.prod μσ) E ≤ ENNReal.ofReal δ := by
    rw [Measure.prod_apply hE_meas]
    have hpt (T : Fin d → Finset (Fin k)) :
        μσ (Prod.mk T ⁻¹' E) ≤
          Good.indicator (fun _ ↦ ENNReal.ofReal (δ / 2)) T +
          Goodᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) T := by
      by_cases hT : T ∈ Good
      · simp only [Set.indicator_of_mem hT, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hT),
          add_zero]
        exact hslice_good T hT
      · simp only [Set.indicator_of_notMem hT, Set.indicator_of_mem (Set.mem_compl hT), zero_add]
        exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    calc ∫⁻ T, μσ (Prod.mk T ⁻¹' E) ∂μS
        ≤ ∫⁻ T, (Good.indicator (fun _ ↦ ENNReal.ofReal (δ / 2)) T +
            Goodᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) T) ∂μS := lintegral_mono hpt
      _ = (∫⁻ T, Good.indicator (fun _ ↦ ENNReal.ofReal (δ / 2)) T ∂μS) +
            (∫⁻ T, Goodᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) T ∂μS) :=
          lintegral_add_left (measurable_const.indicator hGood_meas) _
      _ = ENNReal.ofReal (δ / 2) * μS Good + 1 * μS Goodᶜ := by
          rw [lintegral_indicator hGood_meas, lintegral_const, Measure.restrict_apply_univ,
            lintegral_indicator hGood_meas.compl, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (δ / 2) * 1 + 1 * ENNReal.ofReal (δ / 2) := by
          gcongr
          exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      _ = ENNReal.ofReal δ := by
          rw [mul_one, one_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  rw [Measure.real, hprob_prod]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal).trans_eq (ENNReal.toReal_ofReal hδ0.le)

end Papers.arxiv_2512_23756
