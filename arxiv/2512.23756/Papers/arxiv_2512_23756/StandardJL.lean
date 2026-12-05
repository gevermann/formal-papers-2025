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
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Basic
import Papers.arxiv_2512_23756.Preliminaries
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# The Standard Gaussian Johnson–Lindenstrauss Transform

This module formalizes Section 2.1 (`sec:standard_jl`) of Pierre Mackenzie,
*Sparse Random Matrices for Dimensionality Reduction* (`arXiv:2512.23756`).

## Main definitions

* `Papers.arxiv_2512_23756.SatisfiesJLGuarantee`: the norm and pairwise-distance preservation
  guarantee (`eq:jl_guarantees`, `main.tex:117-122`).
* `Papers.arxiv_2512_23756.iidMatrixMeasure`: product probability measure on `k × d` real
  matrices with i.i.d. entries from a given law.
* `Papers.arxiv_2512_23756.gaussianJLMeasure`: canonical product law of a `k × d` matrix with
  i.i.d. `N(0, 1/k)` entries.

## Main results

* `Papers.arxiv_2512_23756.chiSquaredMeasure_tail_le`: two-sided concentration inequality for
  the chi-squared distribution (`main.tex:177`).
* `Papers.arxiv_2512_23756.distributional_jl_tail` and
  `Papers.arxiv_2512_23756.distributional_jl`: Distributional Johnson–Lindenstrauss lemma
  (`lemma:distributional_jl`, `main.tex:137-142`).
* `Papers.arxiv_2512_23756.johnson_lindenstrauss_gaussian_of_le` and
  `Papers.arxiv_2512_23756.johnson_lindenstrauss_gaussian`: Standard Gaussian
  Johnson–Lindenstrauss theorem (`thm:jl`, `main.tex:115-123`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2512_23756

/-! ### JL guarantee predicate and scaling / union-bound machinery -/

/-- The **Johnson–Lindenstrauss guarantee** (`eq:jl_guarantees`, `main.tex:117-122`) for a family
of vectors `x : Fin n → ℝ^d`, linear map `R : Matrix (Fin k) (Fin d) ℝ`, and distortion `ε`:
both norms `‖x i‖²` and pairwise squared distances `‖x i - x j‖²` are preserved within `1 ± ε`. -/
def SatisfiesJLGuarantee {n d k : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (R : Matrix (Fin k) (Fin d) ℝ) (ε : ℝ) : Prop :=
  (∀ i : Fin n,
    (1 - ε) * ‖x i‖ ^ 2 ≤ ‖Matrix.toEuclideanLin R (x i)‖ ^ 2 ∧
    ‖Matrix.toEuclideanLin R (x i)‖ ^ 2 ≤ (1 + ε) * ‖x i‖ ^ 2) ∧
  (∀ i j : Fin n,
    (1 - ε) * ‖x i - x j‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin R (x i) - Matrix.toEuclideanLin R (x j)‖ ^ 2 ∧
    ‖Matrix.toEuclideanLin R (x i) - Matrix.toEuclideanLin R (x j)‖ ^ 2 ≤
      (1 + ε) * ‖x i - x j‖ ^ 2)

/-- The JL guarantee holds vacuously for the empty family (`n = 0`). -/
theorem satisfiesJLGuarantee_empty {d k : ℕ} (x : Fin 0 → EuclideanSpace ℝ (Fin d))
    (R : Matrix (Fin k) (Fin d) ℝ) (ε : ℝ) :
    SatisfiesJLGuarantee x R ε :=
  ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- Scaling invariance of single-vector norm preservation (`main.tex:147-152`). -/
theorem norm_sq_mem_Icc_of_unit {d k : ℕ} (R : Matrix (Fin k) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {ε : ℝ}
    (hunit : u ≠ 0 →
      ‖Matrix.toEuclideanLin R (‖u‖⁻¹ • u)‖ ^ 2 ∈ Set.Icc (1 - ε) (1 + ε)) :
    (1 - ε) * ‖u‖ ^ 2 ≤ ‖Matrix.toEuclideanLin R u‖ ^ 2 ∧
      ‖Matrix.toEuclideanLin R u‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2 := by
  by_cases hu : u = 0
  · subst hu; simp
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h1 := hunit hu
  have hscale : ‖Matrix.toEuclideanLin R (‖u‖⁻¹ • u)‖ ^ 2 =
      ‖Matrix.toEuclideanLin R u‖ ^ 2 / ‖u‖ ^ 2 := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), mul_pow, inv_pow,
      inv_mul_eq_div]
  rw [Set.mem_Icc, hscale, le_div_iff₀ (sq_pos_of_pos hnorm_pos),
    div_le_iff₀ (sq_pos_of_pos hnorm_pos)] at h1
  exact h1

/-- General union bound lifting a distributional single-unit-vector tail bound `δ` to the full
JL guarantee (`eq:jl_guarantees`) over `n` vectors (`main.tex:144-155`). -/
theorem probReal_satisfiesJLGuarantee_ge_of_unit_tail {n d k : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → Matrix (Fin k) (Fin d) ℝ} (hR_meas : AEMeasurable R P)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ} (hδ : 0 ≤ δ)
    (htail : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      P.real {ω | ‖Matrix.toEuclideanLin (R ω) v‖ ^ 2 ∉ Set.Icc (1 - ε) (1 + ε)} ≤ δ) :
    1 - ((n : ℝ) * (n + 1) / 2) * δ ≤ P.real {ω | SatisfiesJLGuarantee x (R ω) ε} := by
  have hvec_bad (u : EuclideanSpace ℝ (Fin d)) :
      P.real {ω | ¬((1 - ε) * ‖u‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (R ω) u‖ ^ 2 ∧
          ‖Matrix.toEuclideanLin (R ω) u‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2)} ≤ δ := by
    by_cases hu : u = 0
    · subst hu
      have hempty : {ω | ¬((1 - ε) * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤
          ‖Matrix.toEuclideanLin (R ω) 0‖ ^ 2 ∧
          ‖Matrix.toEuclideanLin (R ω) 0‖ ^ 2 ≤
          (1 + ε) * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2)} = ∅ := by
        ext ω; simp
      rw [hempty, measureReal_empty]; exact hδ
    · let v : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
      have hv : ‖v‖ = 1 := by
        dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
      refine (measureReal_mono ?_).trans (htail v hv)
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      intro hmem
      exact hω (norm_sq_mem_Icc_of_unit (R ω) u fun _ ↦ hmem)
  -- Measurability of the good event.
  have hcont_norm (u : EuclideanSpace ℝ (Fin d)) :
      Continuous (fun M : Matrix (Fin k) (Fin d) ℝ ↦ ‖Matrix.toEuclideanLin M u‖ ^ 2) := by
    have hlin : Continuous (fun M : Matrix (Fin k) (Fin d) ℝ ↦ Matrix.toEuclideanLin M u) := by
      have heq : (fun M : Matrix (Fin k) (Fin d) ℝ ↦ Matrix.toEuclideanLin M u) =
          fun M ↦ WithLp.toLp 2 (fun r : Fin k ↦ ∑ j : Fin d, M r j * u j) := by
        ext M r; simp [Matrix.mulVec, dotProduct]
      rw [heq]
      fun_prop
    exact (hlin.norm).pow 2
  have hset_meas (u : EuclideanSpace ℝ (Fin d)) :
      MeasurableSet {M : Matrix (Fin k) (Fin d) ℝ |
        (1 - ε) * ‖u‖ ^ 2 ≤ ‖Matrix.toEuclideanLin M u‖ ^ 2 ∧
        ‖Matrix.toEuclideanLin M u‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2} :=
    (isClosed_le continuous_const (hcont_norm u)).measurableSet.inter
      (isClosed_le (hcont_norm u) continuous_const).measurableSet
  have hgood_meas : MeasurableSet {M : Matrix (Fin k) (Fin d) ℝ |
      SatisfiesJLGuarantee x M ε} := by
    have heq : {M : Matrix (Fin k) (Fin d) ℝ | SatisfiesJLGuarantee x M ε} =
        (⋂ i : Fin n, {M | (1 - ε) * ‖x i‖ ^ 2 ≤ ‖Matrix.toEuclideanLin M (x i)‖ ^ 2 ∧
          ‖Matrix.toEuclideanLin M (x i)‖ ^ 2 ≤ (1 + ε) * ‖x i‖ ^ 2}) ∩
        (⋂ i : Fin n, ⋂ j : Fin n, {M |
          (1 - ε) * ‖x i - x j‖ ^ 2 ≤ ‖Matrix.toEuclideanLin M (x i - x j)‖ ^ 2 ∧
          ‖Matrix.toEuclideanLin M (x i - x j)‖ ^ 2 ≤ (1 + ε) * ‖x i - x j‖ ^ 2}) := by
      ext M
      simp only [SatisfiesJLGuarantee, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        map_sub]
    rw [heq]
    exact (MeasurableSet.iInter fun i ↦ hset_meas (x i)).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ hset_meas (x i - x j))
  have hnull : NullMeasurableSet {ω | SatisfiesJLGuarantee x (R ω) ε} P :=
    hgood_meas.nullMeasurableSet.preimage hR_meas.quasiMeasurePreserving
  let B1 : Fin n → Set Ω := fun i ↦
    {ω | ¬((1 - ε) * ‖x i‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (R ω) (x i)‖ ^ 2 ∧
      ‖Matrix.toEuclideanLin (R ω) (x i)‖ ^ 2 ≤ (1 + ε) * ‖x i‖ ^ 2)}
  let B2 : Fin n → Fin n → Set Ω := fun i j ↦
    {ω | ¬((1 - ε) * ‖x i - x j‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (R ω) (x i - x j)‖ ^ 2 ∧
      ‖Matrix.toEuclideanLin (R ω) (x i - x j)‖ ^ 2 ≤ (1 + ε) * ‖x i - x j‖ ^ 2)}
  have hcompl_sub : {ω | SatisfiesJLGuarantee x (R ω) ε}ᶜ ⊆
      (⋃ i : Fin n, B1 i) ∪ (⋃ i : Fin n, ⋃ j ∈ Finset.Ioi i, B2 i j) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, B1, B2,
      Set.mem_ofPred_eq, not_not] at hnot
    apply hω
    refine ⟨hnot.1, fun i j ↦ ?_⟩
    rw [← map_sub]
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hnot.2 i j (Finset.mem_Ioi.mpr hij)
    · simp
    · simpa only [norm_sub_rev (x j), ← neg_sub (x i) (x j), map_neg, norm_neg] using
        hnot.2 j i (Finset.mem_Ioi.mpr hij)
  have hsum_Ioi : ((∑ i : Fin n, (Finset.Ioi i).card : ℕ) : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
    simp only [Fin.card_Ioi]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ n - 1 - i) n,
      Finset.sum_range_reflect (fun i ↦ i) n]
    rcases n with _ | m
    · simp
    · have h : ((∑ j ∈ Finset.range (m + 1), j : ℕ) : ℝ) * 2 = ((m + 1) * m : ℕ) := by
        exact_mod_cast (Nat.add_sub_cancel m 1 ▸ Finset.sum_range_id_mul_two (m + 1))
      rw [h]; push_cast; ring
  have hB1 : P.real (⋃ i : Fin n, B1 i) ≤ (n : ℝ) * δ := by
    calc P.real (⋃ i : Fin n, B1 i)
        ≤ ∑ i : Fin n, P.real (B1 i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin n, δ := Finset.sum_le_sum fun i _ ↦ hvec_bad (x i)
      _ = (n : ℝ) * δ := by simp
  have hB2 : P.real (⋃ i : Fin n, ⋃ j ∈ Finset.Ioi i, B2 i j) ≤
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ := by
    calc P.real (⋃ i : Fin n, ⋃ j ∈ Finset.Ioi i, B2 i j)
        ≤ ∑ i : Fin n, P.real (⋃ j ∈ Finset.Ioi i, B2 i j) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, P.real (B2 i j) :=
          Finset.sum_le_sum fun i _ ↦ measureReal_biUnion_finset_le _ _
      _ ≤ ∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, δ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hvec_bad (x i - x j)
      _ = ((∑ i : Fin n, (Finset.Ioi i).card : ℕ) : ℝ) * δ := by
          simp [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
      _ = ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ := by
          congr 1; linarith [hsum_Ioi]
  have hbad_le : P.real ({ω | SatisfiesJLGuarantee x (R ω) ε}ᶜ) ≤
      ((n : ℝ) * (n + 1) / 2) * δ := by
    calc P.real ({ω | SatisfiesJLGuarantee x (R ω) ε}ᶜ)
        ≤ P.real ((⋃ i : Fin n, B1 i) ∪ (⋃ i : Fin n, ⋃ j ∈ Finset.Ioi i, B2 i j)) :=
          measureReal_mono hcompl_sub
      _ ≤ P.real (⋃ i : Fin n, B1 i) +
            P.real (⋃ i : Fin n, ⋃ j ∈ Finset.Ioi i, B2 i j) := measureReal_union_le _ _
      _ ≤ (n : ℝ) * δ + ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ := add_le_add hB1 hB2
      _ = ((n : ℝ) * (n + 1) / 2) * δ := by ring
  have hcompl := probReal_compl_eq_one_sub₀ hnull
  linarith

/-! ### Independent-matrix product measures and row-independence helpers -/

/-- Canonical product measure on `Matrix (Fin k) (Fin d) ℝ` whose entries are i.i.d. with law `μ`.
-/
def iidMatrixMeasure (k d : ℕ) (μ : Measure ℝ) : Measure (Matrix (Fin k) (Fin d) ℝ) :=
  (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin d ↦ μ).map
    (Matrix.ofMeasurableEquiv (Fin k) (Fin d) ℝ)

/-- `iidMatrixMeasure` is a probability measure whenever `μ` is. -/
theorem isProbabilityMeasure_iidMatrixMeasure (k d : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (iidMatrixMeasure k d μ) := by
  dsimp [iidMatrixMeasure]
  exact ⟨by
    rw [Measure.map_apply (Matrix.ofMeasurableEquiv _ _ _).measurable MeasurableSet.univ]
    simp⟩

/-- Currying equivalence `(Fin k × Fin d → ℝ) ≃ᵐ (Fin k → Fin d → ℝ)` preserves product measures. -/
private theorem pi_map_uncurry {k d : ℕ} (μ : Fin k → Fin d → Measure ℝ)
    [∀ i j, IsProbabilityMeasure (μ i j)] :
    (Measure.pi fun i : Fin k ↦ Measure.pi fun j : Fin d ↦ μ i j).map
        (fun f (p : Fin k × Fin d) ↦ f p.1 p.2) =
      Measure.pi fun p : Fin k × Fin d ↦ μ p.1 p.2 := by
  have hmeas : Measurable (fun (f : Fin k → Fin d → ℝ) (p : Fin k × Fin d) ↦ f p.1 p.2) :=
    Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (f : Fin k → Fin d → ℝ) (p : Fin k × Fin d) ↦ f p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i : Fin k ↦ Set.univ.pi fun j : Fin d ↦ s (i, j) := by
    ext f; simp
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type fun p : Fin k × Fin d ↦ μ p.1 p.2 (s p)).symm

/-- Each entry of a matrix drawn from `iidMatrixMeasure k d μ` has law `μ`. -/
theorem hasLaw_entry_iidMatrixMeasure (k d : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (i : Fin k) (j : Fin d) :
    HasLaw (fun M : Matrix (Fin k) (Fin d) ℝ ↦ M i j) μ (iidMatrixMeasure k d μ) := by
  refine ⟨Matrix.measurable_apply.aemeasurable, ?_⟩
  dsimp [iidMatrixMeasure]
  rw [Measure.map_map Matrix.measurable_apply (Matrix.ofMeasurableEquiv _ _ _).measurable]
  have hcomp : ((fun M : Matrix (Fin k) (Fin d) ℝ ↦ M i j) ∘
      (Matrix.ofMeasurableEquiv (Fin k) (Fin d) ℝ)) =
      (fun g : Fin d → ℝ ↦ g j) ∘ (fun f : Fin k → Fin d → ℝ ↦ f i) := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply i),
    (measurePreserving_eval _ i).map_eq, (measurePreserving_eval _ j).map_eq]

/-- Entries of a matrix drawn from `iidMatrixMeasure k d μ` are mutually independent. -/
theorem iIndepFun_entries_iidMatrixMeasure (k d : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    iIndepFun (fun (p : Fin k × Fin d) (M : Matrix (Fin k) (Fin d) ℝ) ↦ M p.1 p.2)
      (iidMatrixMeasure k d μ) := by
  have : IsProbabilityMeasure (iidMatrixMeasure k d μ) :=
    isProbabilityMeasure_iidMatrixMeasure k d μ
  rw [iIndepFun_iff_map_fun_eq_pi_map fun p ↦ Matrix.measurable_apply.aemeasurable]
  have hmap_entry (p : Fin k × Fin d) :
      (iidMatrixMeasure k d μ).map (fun M : Matrix (Fin k) (Fin d) ℝ ↦ M p.1 p.2) = μ :=
    (hasLaw_entry_iidMatrixMeasure k d μ p.1 p.2).map_eq
  simp_rw [hmap_entry]
  dsimp [iidMatrixMeasure]
  have hmeas_ev : Measurable (fun (M : Matrix (Fin k) (Fin d) ℝ) (p : Fin k × Fin d) ↦ M p.1 p.2) :=
    Measurable.of_eval fun _ ↦ Matrix.measurable_apply
  rw [Measure.map_map hmeas_ev (Matrix.ofMeasurableEquiv _ _ _).measurable]
  exact pi_map_uncurry (fun _ _ ↦ μ)

/-- If all entries of a random `k × d` matrix are mutually independent, then its rows are
mutually independent random vectors in `Fin d → ℝ`. -/
theorem iIndepFun_rows_of_iIndepFun_entries {k d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → Matrix (Fin k) (Fin d) ℝ}
    (hindep : iIndepFun (fun (p : Fin k × Fin d) (ω : Ω) ↦ R ω p.1 p.2) P)
    (hmeas : ∀ i j, AEMeasurable (fun ω ↦ R ω i j) P) :
    iIndepFun (fun (i : Fin k) (ω : Ω) (j : Fin d) ↦ R ω i j) P := by
  have hrow_meas (i : Fin k) : AEMeasurable (fun ω j ↦ R ω i j) P :=
    AEMeasurable.of_eval fun j ↦ hmeas i j
  rw [iIndepFun_iff_map_fun_eq_pi_map hrow_meas]
  have hrow_law (i : Fin k) :
      P.map (fun ω j ↦ R ω i j) = Measure.pi fun j : Fin d ↦ P.map (fun ω ↦ R ω i j) := by
    have hind_i : iIndepFun (fun j ω ↦ R ω i j) P :=
      hindep.precomp (g := fun j : Fin d ↦ (i, j)) fun _ _ h ↦ (Prod.mk.inj h).2
    exact hind_i.map_fun_eq_pi_map fun j ↦ hmeas i j
  simp_rw [hrow_law]
  have hjoint : P.map (fun ω (p : Fin k × Fin d) ↦ R ω p.1 p.2) =
      Measure.pi fun p : Fin k × Fin d ↦ P.map (fun ω ↦ R ω p.1 p.2) :=
    hindep.map_fun_eq_pi_map fun p ↦ hmeas p.1 p.2
  have hcur : Measurable (fun (f : Fin k × Fin d → ℝ) (i : Fin k) (j : Fin d) ↦ f (i, j)) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_pi_apply (i, j)
  have hunc : Measurable (fun (f : Fin k → Fin d → ℝ) (p : Fin k × Fin d) ↦ f p.1 p.2) :=
    Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hprob (i : Fin k) (j : Fin d) : IsProbabilityMeasure (P.map (fun ω ↦ R ω i j)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hmeas i j) MeasurableSet.univ]; simp⟩
  have hpi_eq := pi_map_uncurry (fun i j ↦ P.map (fun ω ↦ R ω i j))
  have hmap_back :
      (Measure.pi fun p : Fin k × Fin d ↦ P.map (fun ω ↦ R ω p.1 p.2)).map
        (fun (f : Fin k × Fin d → ℝ) (i : Fin k) (j : Fin d) ↦ f (i, j)) =
      Measure.pi fun i : Fin k ↦ Measure.pi fun j : Fin d ↦ P.map (fun ω ↦ R ω i j) := by
    rw [← hpi_eq, Measure.map_map hcur hunc]
    have hid : ((fun (f : Fin k × Fin d → ℝ) (i : Fin k) (j : Fin d) ↦ f (i, j)) ∘
        (fun (f : Fin k → Fin d → ℝ) (p : Fin k × Fin d) ↦ f p.1 p.2)) = id := rfl
    rw [hid, Measure.map_id]
  rw [← hmap_back, ← hjoint,
    AEMeasurable.map_map_of_aemeasurable hcur.aemeasurable
      (AEMeasurable.of_eval fun p ↦ hmeas p.1 p.2)]
  rfl

/-- Canonical Gaussian JL matrix measure (`main.tex:116`): i.i.d. `N(0, 1/k)` entries. -/
def gaussianJLMeasure (k d : ℕ) : Measure (Matrix (Fin k) (Fin d) ℝ) :=
  iidMatrixMeasure k d (gaussianReal 0 ((k : ℝ≥0)⁻¹))

/-- `gaussianJLMeasure k d` is a probability measure. -/
theorem isProbabilityMeasure_gaussianJLMeasure (k d : ℕ) :
    IsProbabilityMeasure (gaussianJLMeasure k d) :=
  isProbabilityMeasure_iidMatrixMeasure k d _

/-- Each entry of a matrix drawn from `gaussianJLMeasure k d` has law `N(0, 1/k)`. -/
theorem hasLaw_entry_gaussianJLMeasure (k d : ℕ) (i : Fin k) (j : Fin d) :
    HasLaw (fun M : Matrix (Fin k) (Fin d) ℝ ↦ M i j) (gaussianReal 0 ((k : ℝ≥0)⁻¹))
      (gaussianJLMeasure k d) :=
  hasLaw_entry_iidMatrixMeasure k d (gaussianReal 0 ((k : ℝ≥0)⁻¹)) i j

/-- Entries of a matrix drawn from `gaussianJLMeasure k d` are mutually independent. -/
theorem iIndepFun_entries_gaussianJLMeasure (k d : ℕ) :
    iIndepFun (fun (p : Fin k × Fin d) (M : Matrix (Fin k) (Fin d) ℝ) ↦ M p.1 p.2)
      (gaussianJLMeasure k d) :=
  iIndepFun_entries_iidMatrixMeasure k d (gaussianReal 0 ((k : ℝ≥0)⁻¹))

/-! ### Chi-squared concentration inequality -/

/-- Elementary bound: `1 / 2 < log 2`. -/
private theorem one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [one_div, Real.log_inv] at h
  linarith

/-- Elementary log bound: `log (1 + ε) - ε ≤ -ε^2 / 4` for `ε ∈ [0, 1]`. -/
private theorem log_one_add_sub_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Real.log (1 + ε) - ε ≤ -(ε ^ 2 / 4) := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + x) - x + x ^ 2 / 4
  have hderiv : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt f ((1 + x)⁻¹ - 1 + x / 2) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith [hx.1]
    have hlog : HasDerivAt (fun t ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id' x).const_add 1).log h1x
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (x / 2) x := by
      have h := ((hasDerivAt_pow 2 x).div_const (4 : ℝ))
      convert h using 1; ring
    have htot := (hlog.fun_sub (hasDerivAt_id' x)).fun_add hsq
    simpa [one_div] using htot
  have hanti : AntitoneOn f (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · refine ContinuousOn.add (ContinuousOn.sub ?_ continuousOn_id)
        (continuousOn_id.pow 2 |>.div_const 4)
      exact (continuousOn_const.add continuousOn_id).log fun x hx ↦ by
        dsimp; linarith [hx.1]
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨hx.1.le, hx.2⟩).deriv]
      have hpos : 0 < 1 + x := by linarith [hx.1]
      have hident : (1 + x)⁻¹ - 1 + x / 2 = x * (x - 1) / (2 * (1 + x)) := by
        field_simp [hpos.ne']; ring
      rw [hident]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hx.1.le (by linarith [hx.2])) (by positivity)
  have hle : f ε ≤ f 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨hε0, hε1⟩ hε0
  simp only [f, add_zero, Real.log_one, sub_zero, zero_pow two_ne_zero, zero_div] at hle
  linarith

/-- Elementary log bound: `log (1 - ε) + ε ≤ -ε^2 / 2` for `ε ∈ [0, 1)`. -/
private theorem log_one_sub_add_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    Real.log (1 - ε) + ε ≤ -(ε ^ 2 / 2) := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 - x) + x + x ^ 2 / 2
  have hderiv : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt g (-(1 - x)⁻¹ + 1 + x) x := by
    intro x hx
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hlog : HasDerivAt (fun t ↦ Real.log (1 - t)) (-1 / (1 - x)) x := by
      simpa using ((hasDerivAt_id' x).const_sub 1).log h1x
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      have h := ((hasDerivAt_pow 2 x).div_const (2 : ℝ))
      convert h using 1; ring
    have htot := (hlog.fun_add (hasDerivAt_id' x)).fun_add hsq
    simpa [neg_div, one_div] using htot
  have hanti : AntitoneOn g (Ico 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
    · refine ContinuousOn.add (ContinuousOn.add ?_ continuousOn_id)
        (continuousOn_id.pow 2 |>.div_const 2)
      exact (continuousOn_const.sub continuousOn_id).log fun x hx ↦ by
        dsimp; linarith [hx.2]
    · intro x hx
      rw [interior_Ico] at hx
      exact (hderiv x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hderiv x ⟨hx.1.le, hx.2⟩).deriv]
      have hpos : 0 < 1 - x := by linarith [hx.2]
      have hident : -(1 - x)⁻¹ + 1 + x = -(x ^ 2) / (1 - x) := by
        field_simp [hpos.ne']; ring
      rw [hident]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) hpos.le
  have hle : g ε ≤ g 0 := hanti ⟨le_rfl, zero_lt_one⟩ ⟨hε0, hε1⟩ hε0
  simp only [g, sub_zero, Real.log_one, add_zero, zero_pow two_ne_zero, zero_div] at hle
  linarith

/-- **Chi-squared two-sided concentration bound** (`main.tex:177`): for `X ~ χ²_k` with `k > 0`
and `ε ∈ (0, 1)`, `P(X ∉ ((1 - ε)k, (1 + ε)k)) ≤ 2 exp (-k ε² / 8)`. -/
theorem chiSquaredMeasure_tail_le {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (TauCeti.Probability.chiSquaredMeasure (k : ℝ)).real
        {x | x ∉ Set.Ioo ((1 - ε) * k) ((1 + ε) * k)} ≤
      2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8) := by
  set μ := TauCeti.Probability.chiSquaredMeasure (k : ℝ)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk_pos.le
  -- Upper tail: `P(X ≥ (1 + ε)k) ≤ exp (-k ε² / 8)`.
  have hupper : μ.real {x | (1 + ε) * k ≤ x} ≤ Real.exp (-(k : ℝ) * ε ^ 2 / 8) := by
    let t : ℝ := ε / (2 * (1 + ε))
    have ht0 : 0 ≤ t := by positivity
    have ht_lt : t < 1 / 2 := by
      dsimp [t]; rw [div_lt_iff₀ (by positivity)]; linarith
    have hint : Integrable (fun x ↦ Real.exp (t * x)) μ := by
      have hmem : t ∈ integrableExpSet id μ := by
        rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hk_pos]
        exact ht_lt
      simpa [integrableExpSet] using hmem
    have hmk := measure_ge_le_exp_mul_mgf (μ := μ) (X := id) (t := t) ((1 + ε) * k) ht0 hint
    have hmgf : mgf id μ t = (1 - 2 * t) ^ (-((k : ℝ) / 2)) :=
      TauCeti.Probability.mgf_id_chiSquaredMeasure hk_pos.le (by rwa [one_div] at ht_lt)
    have h12t : 1 - 2 * t = (1 + ε)⁻¹ := by
      dsimp [t]; field_simp [show (1 + ε) ≠ 0 by positivity]; ring
    have hte : -t * ((1 + ε) * k) = -((k : ℝ) / 2 * ε) := by
      dsimp [t]; field_simp [show (1 + ε) ≠ 0 by positivity]
    have hpow : (1 - 2 * t) ^ (-((k : ℝ) / 2)) = Real.exp ((k : ℝ) / 2 * Real.log (1 + ε)) := by
      rw [h12t, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_inv,
        Real.rpow_def_of_pos (by positivity), mul_comm]
    calc μ.real {x | (1 + ε) * k ≤ x}
        ≤ Real.exp (-t * ((1 + ε) * k)) * mgf id μ t := hmk
      _ = Real.exp ((k : ℝ) / 2 * (Real.log (1 + ε) - ε)) := by
          rw [hmgf, hte, hpow, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(k : ℝ) * ε ^ 2 / 8) := by
          apply Real.exp_le_exp.mpr
          have hlog := log_one_add_sub_le hε0.le hε1.le
          have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)
          linarith
  -- Lower tail: `P(X ≤ (1 - ε)k) ≤ exp (-k ε² / 8)`.
  have hlower : μ.real {x | x ≤ (1 - ε) * k} ≤ Real.exp (-(k : ℝ) * ε ^ 2 / 8) := by
    let s : ℝ := ε / (2 * (1 - ε))
    have hs_pos : 0 < s := by
      have : 0 < 1 - ε := by linarith
      positivity
    have hneg_lt : -s < 1 / 2 := by linarith
    have hint : Integrable (fun x ↦ Real.exp ((-s) * x)) μ := by
      have hmem : -s ∈ integrableExpSet id μ := by
        rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hk_pos]
        exact hneg_lt
      simpa [integrableExpSet] using hmem
    have hset_eq : {x : ℝ | x ≤ (1 - ε) * k} =
        {x : ℝ | Real.exp ((-s) * ((1 - ε) * k)) ≤ Real.exp ((-s) * x)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
      constructor <;> intro h <;> nlinarith
    have hmk : μ.real {x | x ≤ (1 - ε) * k} ≤
        Real.exp (s * ((1 - ε) * k)) * mgf id μ (-s) := by
      rw [hset_eq]
      have h := markov_inequality (P := μ) (X := fun x ↦ Real.exp ((-s) * x))
        (.of_forall fun _ ↦ (Real.exp_pos _).le) hint
        (a := Real.exp ((-s) * ((1 - ε) * k))) (Real.exp_pos _)
      rw [div_eq_inv_mul, ← Real.exp_neg] at h
      simpa [mgf] using h
    have hmgf : mgf id μ (-s) = (1 - 2 * (-s)) ^ (-((k : ℝ) / 2)) :=
      TauCeti.Probability.mgf_id_chiSquaredMeasure hk_pos.le (by rwa [one_div] at hneg_lt)
    have h12s : 1 - 2 * (-s) = (1 - ε)⁻¹ := by
      dsimp [s]; field_simp [show (1 - ε) ≠ 0 by linarith]; ring
    have hse : s * ((1 - ε) * k) = (k : ℝ) / 2 * ε := by
      dsimp [s]; field_simp [show (1 - ε) ≠ 0 by linarith]
    have hpow : (1 - 2 * (-s)) ^ (-((k : ℝ) / 2)) = Real.exp ((k : ℝ) / 2 * Real.log (1 - ε)) := by
      have h1e : 0 < 1 - ε := by linarith
      rw [h12s, Real.rpow_neg (inv_nonneg.mpr h1e.le), Real.inv_rpow h1e.le, inv_inv,
        Real.rpow_def_of_pos h1e, mul_comm]
    calc μ.real {x | x ≤ (1 - ε) * k}
        ≤ Real.exp (s * ((1 - ε) * k)) * mgf id μ (-s) := hmk
      _ = Real.exp ((k : ℝ) / 2 * (Real.log (1 - ε) + ε)) := by
          rw [hmgf, hse, hpow, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(k : ℝ) * ε ^ 2 / 8) := by
          apply Real.exp_le_exp.mpr
          have hlog := log_one_sub_add_le hε0.le hε1
          have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)
          have hkε : 0 ≤ (k : ℝ) * ε ^ 2 := by positivity
          linarith
  have hsub : {x : ℝ | x ∉ Set.Ioo ((1 - ε) * k) ((1 + ε) * k)} ⊆
      {x : ℝ | x ≤ (1 - ε) * k} ∪ {x : ℝ | (1 + ε) * k ≤ x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, not_and_or, not_lt, Set.mem_union] at hx ⊢
    exact hx
  calc μ.real {x | x ∉ Set.Ioo ((1 - ε) * k) ((1 + ε) * k)}
      ≤ μ.real ({x | x ≤ (1 - ε) * k} ∪ {x | (1 + ε) * k ≤ x}) := measureReal_mono hsub
    _ ≤ μ.real {x | x ≤ (1 - ε) * k} + μ.real {x | (1 + ε) * k ≤ x} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8) := by linarith

/-! ### Gaussian linear combinations and Distributional JL -/

/-- A linear combination of independent centered Gaussians is centered Gaussian with variance
weighted by the squared coefficients. -/
private theorem hasLaw_finset_sum_mul_gaussianReal {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {v : ℝ≥0}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (gaussianReal 0 v) P)
    (a : ι → ℝ) (s : Finset ι) :
    HasLaw (fun ω ↦ ∑ j ∈ s, a j * X j ω)
      (gaussianReal 0 ((∑ j ∈ s, NNReal.mk (a j ^ 2) (sq_nonneg (a j))) * v)) P := by
  classical
  have hmul_law (j : ι) :
      HasLaw (fun ω ↦ a j * X j ω)
        (gaussianReal 0 (NNReal.mk (a j ^ 2) (sq_nonneg (a j)) * v)) P := by
    refine ⟨(hlaw j).aemeasurable.const_mul (a j), ?_⟩
    have hcomp : (fun ω ↦ a j * X j ω) = (a j * ·) ∘ X j := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul (a j)).aemeasurable
      (hlaw j).aemeasurable, (hlaw j).map_eq, gaussianReal_map_const_mul, mul_zero]
  have hmul_indep : iIndepFun (fun j ω ↦ a j * X j ω) P :=
    hindep.comp (fun j x ↦ a j * x) fun j ↦ measurable_const_mul (a j)
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zero_mul, gaussianReal_zero_var]
    exact ⟨aemeasurable_const, Measure.map_const _ _ |>.trans (by simp)⟩
  | @insert j s hj ih =>
    have hsum_eq : (fun ω ↦ ∑ l ∈ insert j s, a l * X l ω) =
        (fun ω ↦ a j * X j ω) + (fun ω ↦ ∑ l ∈ s, a l * X l ω) := by
      funext ω; simp [Finset.sum_insert hj]
    have hind_step : IndepFun (fun ω ↦ a j * X j ω) (fun ω ↦ ∑ l ∈ s, a l * X l ω) P := by
      have h := hmul_indep.indepFun_finsetSum_of_notMem₀
        (fun l ↦ (hmul_law l).aemeasurable) hj
      have hfun : (∑ l ∈ s, fun ω ↦ a l * X l ω) = fun ω ↦ ∑ l ∈ s, a l * X l ω := by
        funext ω; simp
      rw [hfun] at h
      exact h.symm
    refine ⟨(hmul_law j).aemeasurable.add ih.aemeasurable |> fun h ↦ by rwa [← hsum_eq] at h, ?_⟩
    rw [hsum_eq, gaussianReal_add_gaussianReal_of_indepFun hind_step (hmul_law j) ih,
      zero_add, Finset.sum_insert hj, add_mul]

/-- For a `k × d` random matrix `R` with i.i.d. `N(0, 1/k)` entries (`k > 0`) and a unit vector
`v ∈ ℝ^d`, the scaled squared norm `k ‖R v‖²` follows the chi-squared law `χ²_k`
(`main.tex:169-174`). -/
theorem hasLaw_mul_norm_sq_gaussian {k d : ℕ} (hk : 0 < k)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → Matrix (Fin k) (Fin d) ℝ}
    (hindep : iIndepFun (fun (p : Fin k × Fin d) (ω : Ω) ↦ R ω p.1 p.2) P)
    (hlaw : ∀ i j, HasLaw (fun ω ↦ R ω i j) (gaussianReal 0 ((k : ℝ≥0)⁻¹)) P)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    HasLaw (fun ω ↦ (k : ℝ) * ‖Matrix.toEuclideanLin (R ω) v‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure (k : ℝ)) P := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hv_sq : ∑ j : Fin d, NNReal.mk (v j ^ 2) (sq_nonneg (v j)) = 1 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sum]
    simp only [NNReal.coe_mk, NNReal.coe_one]
    have := EuclideanSpace.real_norm_sq_eq v
    rw [hv, one_pow] at this
    exact this.symm
  -- Scaled row projections `Y i ω = √k * (R ω v)_i` are i.i.d. `N(0, 1)`.
  let Y : Fin k → Ω → ℝ := fun i ω ↦ Real.sqrt k * ∑ j : Fin d, v j * R ω i j
  have hY_law (i : Fin k) : HasLaw (Y i) (gaussianReal 0 1) P := by
    have hind_i : iIndepFun (fun j ω ↦ R ω i j) P :=
      hindep.precomp (g := fun j : Fin d ↦ (i, j)) fun _ _ h ↦ (Prod.mk.inj h).2
    have hdot := hasLaw_finset_sum_mul_gaussianReal hind_i (fun j ↦ hlaw i j)
      (fun j ↦ v j) Finset.univ
    rw [hv_sq, one_mul] at hdot
    refine ⟨hdot.aemeasurable.const_mul (Real.sqrt k), ?_⟩
    have hcomp : Y i = (Real.sqrt k * ·) ∘ (fun ω ↦ ∑ j : Fin d, v j * R ω i j) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul _).aemeasurable
      hdot.aemeasurable, hdot.map_eq, gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.coe_injective
    push_cast
    rw [Real.sq_sqrt hk_pos.le, mul_inv_cancel₀ hk_pos.ne']
  have hrows : iIndepFun (fun (i : Fin k) (ω : Ω) (j : Fin d) ↦ R ω i j) P :=
    iIndepFun_rows_of_iIndepFun_entries hindep fun i j ↦ (hlaw i j).aemeasurable
  have hY_indep : iIndepFun Y P := by
    have hg : Measurable (fun row : Fin d → ℝ ↦ Real.sqrt k * ∑ j : Fin d, v j * row j) := by
      refine measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_)
      exact measurable_const.mul (measurable_pi_apply j)
    exact hrows.comp (fun _ row ↦ Real.sqrt k * ∑ j : Fin d, v j * row j) fun _ ↦ hg
  have hsum_law := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hY_indep hY_law
  have heq : (fun ω ↦ (k : ℝ) * ‖Matrix.toEuclideanLin (R ω) v‖ ^ 2) =
      fun ω ↦ ∑ i : Fin k, Y i ω ^ 2 := by
    funext ω
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [Y]
    rw [mul_pow, Real.sq_sqrt hk_pos.le]
    congr 2
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [heq]
  simpa only [Fintype.card_fin] using hsum_law

/-- **Distributional JL tail bound** (`main.tex:186`): for a `k × d` matrix `R` with i.i.d.
`N(0, 1/k)` entries (`k > 0`), `ε ∈ (0, 1)`, and any unit vector `v ∈ ℝ^d`,
`P(‖R v‖² ∉ (1 - ε, 1 + ε)) ≤ 2 exp (-k ε² / 8)`. -/
theorem distributional_jl_tail {k d : ℕ} (hk : 0 < k)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → Matrix (Fin k) (Fin d) ℝ}
    (hindep : iIndepFun (fun (p : Fin k × Fin d) (ω : Ω) ↦ R ω p.1 p.2) P)
    (hlaw : ∀ i j, HasLaw (fun ω ↦ R ω i j) (gaussianReal 0 ((k : ℝ≥0)⁻¹)) P)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    P.real {ω | ‖Matrix.toEuclideanLin (R ω) v‖ ^ 2 ∉ Set.Ioo (1 - ε) (1 + ε)} ≤
      2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hchi := hasLaw_mul_norm_sq_gaussian hk hindep hlaw hv
  have hpre : {ω | ‖Matrix.toEuclideanLin (R ω) v‖ ^ 2 ∉ Set.Ioo (1 - ε) (1 + ε)} =
      (fun ω ↦ (k : ℝ) * ‖Matrix.toEuclideanLin (R ω) v‖ ^ 2) ⁻¹'
        {x : ℝ | x ∉ Set.Ioo ((1 - ε) * k) ((1 + ε) * k)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo]
    have h1 : 1 - ε < ‖Matrix.toEuclideanLin (R ω) v‖ ^ 2 ↔
        (1 - ε) * k < (k : ℝ) * ‖Matrix.toEuclideanLin (R ω) v‖ ^ 2 := by
      rw [mul_comm (1 - ε), mul_lt_mul_iff_right₀ hk_pos]
    have h2 : ‖Matrix.toEuclideanLin (R ω) v‖ ^ 2 < 1 + ε ↔
        (k : ℝ) * ‖Matrix.toEuclideanLin (R ω) v‖ ^ 2 < (1 + ε) * k := by
      rw [mul_comm (1 + ε), mul_lt_mul_iff_right₀ hk_pos]
    rw [h1, h2]
  have hmeas_set : MeasurableSet {x : ℝ | x ∉ Set.Ioo ((1 - ε) * k) ((1 + ε) * k)} :=
    measurableSet_Ioo.compl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hchi.aemeasurable hmeas_set,
    hchi.map_eq]
  exact chiSquaredMeasure_tail_le hk hε0 hε1

/-- **Distributional Johnson–Lindenstrauss Lemma** (`lemma:distributional_jl`,
`main.tex:137-142`): there is a universal constant `C > 0` such that for all `ε, δ ∈ (0, 1)`,
there exists `k ≤ C * log (2 / δ) / ε^2` (hence `k = O(ε⁻² log(1/δ))` for `δ ≤ 1/2`) such that
for any dimension `d`, any `k × d` matrix `R` with i.i.d. `N(0, 1/k)` entries, and any unit
vector `v ∈ ℝ^d`, `P(‖R v‖² ∈ (1 - ε, 1 + ε)) ≥ 1 - δ`. -/
theorem distributional_jl :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ε δ : ℝ}, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ C * Real.log (2 / δ) / ε ^ 2 ∧
          ∀ {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
            {R : Ω → Matrix (Fin k) (Fin d) ℝ},
            iIndepFun (fun (p : Fin k × Fin d) (ω : Ω) ↦ R ω p.1 p.2) P →
            (∀ i j, HasLaw (fun ω ↦ R ω i j) (gaussianReal 0 ((k : ℝ≥0)⁻¹)) P) →
            ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
              1 - δ ≤ P.real {ω | ‖Matrix.toEuclideanLin (R ω) v‖ ^ 2 ∈
                Set.Ioo (1 - ε) (1 + ε)} := by
  refine ⟨10, by norm_num, ?_⟩
  intro ε δ hε0 hε1 hδ0 hδ1
  let thresh : ℝ := 8 * Real.log (2 / δ) / ε ^ 2
  have hlog2_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hlog2_ge : Real.log 2 ≤ Real.log (2 / δ) :=
    Real.log_le_log zero_lt_two (by rw [le_div_iff₀ hδ0]; linarith)
  have hthresh_ge : 1 ≤ thresh := by
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := one_half_lt_log_two
    have hεsq : ε ^ 2 < 1 := by nlinarith
    dsimp [thresh]
    rw [one_le_div (by positivity)]
    nlinarith
  let k : ℕ := Nat.ceil thresh
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by
    have : thresh ≤ 0 := Nat.ceil_eq_zero.mp h0
    linarith
  have hk_ge : thresh ≤ (k : ℝ) := Nat.le_ceil thresh
  have hk_le : (k : ℝ) ≤ 10 * Real.log (2 / δ) / ε ^ 2 := by
    have hlt : (k : ℝ) < thresh + 1 := Nat.ceil_lt_add_one (by linarith)
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := one_half_lt_log_two
    have h1_le : 1 ≤ 2 * Real.log (2 / δ) / ε ^ 2 := by
      rw [one_le_div (by positivity)]
      have hεsq : ε ^ 2 < 1 := by nlinarith
      nlinarith
    have hadd : 8 * Real.log (2 / δ) / ε ^ 2 + 2 * Real.log (2 / δ) / ε ^ 2 =
        10 * Real.log (2 / δ) / ε ^ 2 := by ring
    dsimp [thresh] at hlt
    linarith
  refine ⟨k, hk_pos, hk_le, ?_⟩
  intro d Ω _ P _ R hindep hlaw v hv
  have htail := distributional_jl_tail hk_pos hindep hlaw hv hε0 hε1
  have hexp_le : 2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8) ≤ δ := by
    have harg : -(k : ℝ) * ε ^ 2 / 8 ≤ -Real.log (2 / δ) := by
      dsimp [thresh] at hk_ge
      rw [div_le_iff₀ (by positivity)] at hk_ge
      linarith
    calc 2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8)
        ≤ 2 * Real.exp (-Real.log (2 / δ)) := by gcongr
      _ = 2 * (2 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ := by field_simp [hδ0.ne']
  have hchi := hasLaw_mul_norm_sq_gaussian hk_pos hindep hlaw hv
  have hmeas_norm : AEMeasurable (fun ω ↦ ‖Matrix.toEuclideanLin (R ω) v‖ ^ 2) P := by
    have h : (fun ω ↦ ‖Matrix.toEuclideanLin (R ω) v‖ ^ 2) =
        fun ω ↦ ((k : ℝ)⁻¹) * ((k : ℝ) * ‖Matrix.toEuclideanLin (R ω) v‖ ^ 2) := by
      funext ω; field_simp [(Nat.cast_pos.mpr hk_pos).ne']
    rw [h]
    exact hchi.aemeasurable.const_mul _
  have hnull : NullMeasurableSet
      {ω | ‖Matrix.toEuclideanLin (R ω) v‖ ^ 2 ∈ Set.Ioo (1 - ε) (1 + ε)} P :=
    measurableSet_Ioo.nullMeasurableSet.preimage hmeas_norm.quasiMeasurePreserving
  have hcompl := probReal_compl_eq_one_sub₀ hnull
  have hbad_eq : {ω | ‖Matrix.toEuclideanLin (R ω) v‖ ^ 2 ∈ Set.Ioo (1 - ε) (1 + ε)}ᶜ =
      {ω | ‖Matrix.toEuclideanLin (R ω) v‖ ^ 2 ∉ Set.Ioo (1 - ε) (1 + ε)} := rfl
  rw [hbad_eq] at hcompl
  linarith

/-! ### Standard Gaussian Johnson–Lindenstrauss Theorem -/

/-- **Johnson–Lindenstrauss Transform (explicit threshold)** (`thm:jl`, `main.tex:115-123`):
for any `n` vectors `x_1, ..., x_n ∈ ℝ^d`, `ε ∈ (0, 1)`, and `k ≥ 32 * log n / ε^2`, a random
`k × d` matrix `R` with i.i.d. `N(0, 1/k)` entries satisfies the JL guarantee (`eq:jl_guarantees`)
with probability at least `1 - 1 / n`. -/
theorem johnson_lindenstrauss_gaussian_of_le {n d k : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hk : 32 * Real.log n / ε ^ 2 ≤ k)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → Matrix (Fin k) (Fin d) ℝ}
    (hindep : iIndepFun (fun (p : Fin k × Fin d) (ω : Ω) ↦ R ω p.1 p.2) P)
    (hlaw : ∀ i j, HasLaw (fun ω ↦ R ω i j) (gaussianReal 0 ((k : ℝ≥0)⁻¹)) P) :
    1 - 1 / (n : ℝ) ≤ P.real {ω | SatisfiesJLGuarantee x (R ω) ε} := by
  by_cases hn0 : n = 0
  · subst hn0
    have huniv : {ω | SatisfiesJLGuarantee x (R ω) ε} = Set.univ := by
      ext ω; simp [SatisfiesJLGuarantee]
    rw [huniv, probReal_univ]; norm_num
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.cast_one, div_one, sub_self, measureReal_nonneg]
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_ge : Real.log 2 ≤ Real.log n :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (Real.log_pos one_lt_two) hlog_ge
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst hk_eq
    have : 0 < 32 * Real.log n / ε ^ 2 := by positivity
    simp only [Nat.cast_zero] at hk
    linarith
  have hR_meas : AEMeasurable R P := by
    have h1 : AEMeasurable (fun ω (i : Fin k) (j : Fin d) ↦ R ω i j) P :=
      AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦ (hlaw i j).aemeasurable
    exact (Matrix.ofMeasurableEquiv (Fin k) (Fin d) ℝ).measurable.comp_aemeasurable h1
  have hδ : (2 : ℝ) * Real.exp (-(k : ℝ) * ε ^ 2 / 8) ≤ 1 / (n : ℝ) ^ 3 := by
    have harg : -(k : ℝ) * ε ^ 2 / 8 ≤ -4 * Real.log n := by
      rw [div_le_iff₀ (by positivity)] at hk
      linarith
    have hexp : Real.exp (-4 * Real.log n) = ((n : ℝ) ^ 4)⁻¹ := by
      rw [show -4 * Real.log n = -(4 * Real.log n) by ring, Real.exp_neg,
        show (4 : ℝ) * Real.log n = ((4 : ℕ) : ℝ) * Real.log n by norm_num,
        Real.exp_nat_mul, Real.exp_log hn_pos]
    calc 2 * Real.exp (-(k : ℝ) * ε ^ 2 / 8)
        ≤ 2 * Real.exp (-4 * Real.log n) := by gcongr
      _ = 2 / (n : ℝ) ^ 4 := by rw [hexp, div_eq_mul_inv]
      _ ≤ (n : ℝ) / (n : ℝ) ^ 4 := by
          gcongr; exact_mod_cast hn2
      _ = 1 / (n : ℝ) ^ 3 := by field_simp [hn_pos.ne']
  have htail (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) :
      P.real {ω | ‖Matrix.toEuclideanLin (R ω) v‖ ^ 2 ∉ Set.Icc (1 - ε) (1 + ε)} ≤
        1 / (n : ℝ) ^ 3 := by
    refine (measureReal_mono ?_).trans
      ((distributional_jl_tail hk_pos hindep hlaw hv hε0 hε1).trans hδ)
    intro ω hω
    exact fun hIoo ↦ hω (Set.Ioo_subset_Icc_self hIoo)
  have hunion := probReal_satisfiesJLGuarantee_ge_of_unit_tail hR_meas x (by positivity) htail
  have hcoeff : ((n : ℝ) * (n + 1) / 2) * (1 / (n : ℝ) ^ 3) ≤ 1 / (n : ℝ) := by
    have h1 : (n : ℝ) + 1 ≤ 2 * n := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have h2 : (n : ℝ) * (n + 1) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith [sq_nonneg (n : ℝ)]
  linarith

/-- **Johnson–Lindenstrauss Transform** (`thm:jl`, `main.tex:115-123`): there is a universal
constant `C > 0` such that for any `n ≥ 2` vectors `x_1, ..., x_n ∈ ℝ^d` and `ε ∈ (0, 1)`, there
exists `k ≤ C * log n / ε^2` such that any `k × d` matrix `R` with i.i.d. `N(0, 1/k)` entries
satisfies the JL guarantee (`eq:jl_guarantees`) with probability at least `1 - 1 / n`. -/
theorem johnson_lindenstrauss_gaussian :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n d : ℕ}, 2 ≤ n → ∀ (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε : ℝ},
        0 < ε → ε < 1 →
        ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ C * Real.log n / ε ^ 2 ∧
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
            {R : Ω → Matrix (Fin k) (Fin d) ℝ},
            iIndepFun (fun (p : Fin k × Fin d) (ω : Ω) ↦ R ω p.1 p.2) P →
            (∀ i j, HasLaw (fun ω ↦ R ω i j) (gaussianReal 0 ((k : ℝ≥0)⁻¹)) P) →
            1 - 1 / (n : ℝ) ≤ P.real {ω | SatisfiesJLGuarantee x (R ω) ε} := by
  refine ⟨34, by norm_num, ?_⟩
  intro n d hn2 x ε hε0 hε1
  let thresh : ℝ := 32 * Real.log n / ε ^ 2
  have hlog_ge : Real.log 2 ≤ Real.log n :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := one_half_lt_log_two
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (Real.log_pos one_lt_two) hlog_ge
  have hεsq : ε ^ 2 < 1 := by nlinarith
  have hthresh_pos : 0 < thresh := by dsimp [thresh]; positivity
  let k : ℕ := Nat.ceil thresh
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by
    have : thresh ≤ 0 := Nat.ceil_eq_zero.mp h0
    linarith
  have hk_ge : thresh ≤ (k : ℝ) := Nat.le_ceil thresh
  have hk_le : (k : ℝ) ≤ 34 * Real.log n / ε ^ 2 := by
    have hlt : (k : ℝ) < thresh + 1 := Nat.ceil_lt_add_one hthresh_pos.le
    have h1_le : 1 ≤ 2 * Real.log n / ε ^ 2 := by
      rw [one_le_div (by positivity)]
      nlinarith
    have hadd : 32 * Real.log n / ε ^ 2 + 2 * Real.log n / ε ^ 2 =
        34 * Real.log n / ε ^ 2 := by ring
    dsimp [thresh] at hlt
    linarith
  exact ⟨k, hk_pos, hk_le, fun hindep hlaw ↦
    johnson_lindenstrauss_gaussian_of_le x hε0 hε1 hk_ge hindep hlaw⟩

end Papers.arxiv_2512_23756
