module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Robertson, Sanmi Koyejo, "Let's
   Measure Information Step-by-Step: AI-Based Evaluation Beyond Vibes", arXiv:2508.05469 (v4),
   https://arxiv.org/abs/2508.05469. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.FDivergence.MutualInformation

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Maximum $f$-Mutual Information on Diagonal Couplings

This module formalizes Appendix F.2 (`\label{sec:maxInfo}`, Lemma F.1 `\label{uniform_MI}`) of
`Lets_Measure.tex` (`arXiv:2508.05469v4`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), together with its $\varphi$-concavity and
full-support repairs and counterexamples.

## Main declarations

* `Papers.arxiv_2508_05469.uniformMI_repaired`,
  `Papers.arxiv_2508_05469.uniformMI_uniformOn_diag`,
  `Papers.arxiv_2508_05469.uniformMI_repaired_le_uniformOn`:
  repaired maximum-$f$-mutual-information bound on `Fin M × β` under concavity of
  `p ↦ p ^ 2 * (f (1 / p) - f 0)` on `(0, 1]`, attained at the uniform diagonal coupling.
* `Papers.arxiv_2508_05469.uniformMI_diag_emb_repaired`,
  `Papers.arxiv_2508_05469.uniformMI_diag_measure_repaired`:
  diagonal upper bound for arbitrary embeddings `g : Fin M ↪ α` and `h : Fin M ↪ β` into
  countable discrete spaces, both for pushforwards along `i ↦ (g i, h i)` and for any joint
  probability measure `P` on `α × β` supported on `Set.range (fun i ↦ (g i, h i))`.
* `Papers.arxiv_2508_05469.uniformMI_chiSq_fullSupport`,
  `Papers.arxiv_2508_05469.uniformMI_chiSq_fMutualInfo_fullSupport`,
  `Papers.arxiv_2508_05469.uniformMI_chiSq_nonunique`:
  full-support Pearson $\chi^2$ diagonal invariance (`M - 1` for every full-support diagonal law,
  both via `chiSqDiv` and via `fMutualInfo (fun t ↦ (t - 1) ^ 2)`) and non-uniqueness of the
  maximizer for `2 ≤ M`.
* `Papers.arxiv_2508_05469.erratum_uniformMI_convex_not_concave`,
  `Papers.arxiv_2508_05469.uniformMI_refuted`:
  strictly convex cubic witness on `Fin 2` with full diagonal support and nowhere-constant
  generator on `[0, ∞)` exceeding the uniform diagonal coupling (`13 / 3 > 3`), and universal
  refutation of unconditioned Lemma F.1.
* `Papers.arxiv_2508_05469.erratum_uniformMI_chiSq_partial_support`,
  `Papers.arxiv_2508_05469.uniformMI_chiSq_unrestricted_refuted`:
  Dirac diagonal witness on `Fin 2` with Pearson $\chi^2$ mutual information `0 < 1`, and
  universal refutation of unrestricted Pearson $\chi^2$ diagonal invariance.
* `Papers.arxiv_2508_05469.uniformMI_repaired_nonvacuity_witness`:
  joint non-vacuity witness for all hypotheses of `uniformMI_repaired` on `Fin 2 × Fin 2` with
  Pearson $\chi^2$ generator `f(t) = (t - 1) ^ 2` and uniform diagonal coupling `ρ`.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2508_05469

/-! ### Repaired maximum-information lemma and counterexamples -/

section UniformMI

/-- **Repaired maximum-$f$-mutual-information bound**: if `f` is convex on `[0, ∞)` with
`f 1 = 0`, `Tendsto f (𝓝[>] 0) (𝓝 (f 0))`, and `p ↦ p ^ 2 * (f (1 / p) - f 0)` is concave on
`(0, 1]`, then every probability measure `ρ` on `Fin M × β` (`0 < M`) satisfies
`fMutualInfo f ρ ≤ ENNReal.ofReal ((1 / M) * f M + (1 - 1 / M) * f 0)`. -/
theorem uniformMI_repaired {M : ℕ} {β : Type*}
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (hM : 0 < M) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hφ : ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1) (fun p ↦ p ^ 2 * (f (1 / p) - f 0)))
    (ρ : Measure (Fin M × β)) [IsProbabilityMeasure ρ] :
    fMutualInfo f ρ ≤ ENNReal.ofReal ((1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0) :=
  fMutualInfo_le_of_concaveOn_fin hM hf hf1 hcont0 hφ ρ

/-- Attainment of the maximum-$f$-mutual-information value at the uniform diagonal coupling on
`Fin M` (`0 < M`). -/
theorem uniformMI_uniformOn_diag {M : ℕ} (hM : 0 < M) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) :
    fMutualInfo f ((uniformOn (Set.univ : Set (Fin M))).map fun i ↦ (i, i)) =
      ENNReal.ofReal ((1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0) :=
  fMutualInfo_uniformOn_diag hM hf hf1 hcont0

/-- Direct comparison of `fMutualInfo f ρ` against the uniform diagonal coupling on `Fin M` under
the hypotheses of `uniformMI_repaired`. -/
theorem uniformMI_repaired_le_uniformOn {M : ℕ} {β : Type*}
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (hM : 0 < M) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hφ : ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1) (fun p ↦ p ^ 2 * (f (1 / p) - f 0)))
    (ρ : Measure (Fin M × β)) [IsProbabilityMeasure ρ] :
    fMutualInfo f ρ ≤
      fMutualInfo f ((uniformOn (Set.univ : Set (Fin M))).map fun i ↦ (i, i)) :=
  (uniformMI_repaired hM hf hf1 hcont0 hφ ρ).trans_eq
    (uniformMI_uniformOn_diag hM hf hf1 hcont0).symm

/-- **Full-support Pearson $\chi^2$ diagonal invariance**: every diagonal law
`μ.map fun i ↦ (i, i)` of a full-support probability measure `μ` on `Fin M` attains
`chiSqDiv δ (δ.fst.prod δ.snd) = ENNReal.ofReal (M - 1)`. -/
theorem uniformMI_chiSq_fullSupport {M : ℕ} (μ : Measure (Fin M))
    [IsProbabilityMeasure μ] (hμ : ∀ i : Fin M, 0 < μ {i}) :
    let δ := μ.map fun i ↦ (i, i)
    chiSqDiv δ (δ.fst.prod δ.snd) = ENNReal.ofReal ((M : ℝ) - 1) :=
  chiSqDiv_diag_eq_of_forall_singleton_pos μ hμ

/-- Full-support Pearson $\chi^2$ diagonal invariance expressed directly in terms of
`fMutualInfo (fun t ↦ (t - 1) ^ 2)`. -/
theorem uniformMI_chiSq_fMutualInfo_fullSupport {M : ℕ} (μ : Measure (Fin M))
    [IsProbabilityMeasure μ] (hμ : ∀ i : Fin M, 0 < μ {i}) :
    let δ := μ.map fun i ↦ (i, i)
    fMutualInfo (fun t : ℝ ↦ (t - 1) ^ 2) δ = ENNReal.ofReal ((M : ℝ) - 1) := by
  dsimp only
  have hprob : IsProbabilityMeasure (μ.map fun i : Fin M ↦ (i, i)) := inferInstance
  rw [fMutualInfo_sub_one_sq]
  exact uniformMI_chiSq_fullSupport μ hμ

/-- **Non-uniqueness of the Pearson $\chi^2$ diagonal maximizer**: for every `2 ≤ M`, there exist
two distinct full-support probability measures `μ₁, μ₂` on `Fin M` whose diagonal pushforwards
`δ₁ ≠ δ₂` both attain `chiSqDiv δ (δ.fst.prod δ.snd) = ENNReal.ofReal (M - 1)`. -/
theorem uniformMI_chiSq_nonunique {M : ℕ} (hM : 2 ≤ M) :
    ∃ (μ₁ μ₂ : Measure (Fin M)),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      (∀ i : Fin M, 0 < μ₁ {i}) ∧ (∀ i : Fin M, 0 < μ₂ {i}) ∧
      let δ₁ := μ₁.map fun i ↦ (i, i)
      let δ₂ := μ₂.map fun i ↦ (i, i)
      δ₁ ≠ δ₂ ∧
      chiSqDiv δ₁ (δ₁.fst.prod δ₁.snd) = ENNReal.ofReal ((M : ℝ) - 1) ∧
      chiSqDiv δ₂ (δ₂.fst.prod δ₂.snd) = ENNReal.ofReal ((M : ℝ) - 1) := by
  have hM0 : 0 < M := lt_of_lt_of_le (by decide) hM
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM0
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have : Nonempty (Fin M) := ⟨⟨0, hM0⟩⟩
  let i₀ : Fin M := ⟨0, hM0⟩
  let i₁ : Fin M := ⟨1, hM⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  let μ₁ : Measure (Fin M) := uniformOn Set.univ
  have hμ₁_sing (i : Fin M) : μ₁ {i} = 1 / (M : ℝ≥0∞) := by
    simp [μ₁, uniformOn_univ]
  have hμ₁_pos (i : Fin M) : 0 < μ₁ {i} := by
    rw [hμ₁_sing]
    exact ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top M)
  let w : Fin M → ℝ := fun i ↦
    if i = i₀ then 3 / (2 * (M : ℝ))
    else if i = i₁ then 1 / (2 * (M : ℝ))
    else 1 / (M : ℝ)
  have hw_pos (i : Fin M) : 0 < w i := by
    dsimp only [w]
    split_ifs <;> positivity
  let μ₂ : Measure (Fin M) := Measure.sum fun i : Fin M ↦ ENNReal.ofReal (w i) • Measure.dirac i
  have hμ₂_sing (i : Fin M) : μ₂ {i} = ENNReal.ofReal (w i) := by
    rw [Measure.sum_apply _ (measurableSet_singleton i), tsum_fintype]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Measure.dirac_apply' _ (measurableSet_singleton i), Ne.symm hj]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hμ₂_pos (i : Fin M) : 0 < μ₂ {i} := by
    rw [hμ₂_sing]
    exact ENNReal.ofReal_pos.mpr (hw_pos i)
  have hw_sum : ∑ i : Fin M, w i = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩
    rw [← Finset.add_sum_erase _ _ hi₁_mem]
    have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, w i = ((M : ℝ) - 2) * (1 / (M : ℝ)) := by
      have hconst : ∀ i ∈ (Finset.univ.erase i₀).erase i₁, w i = 1 / (M : ℝ) := by
        intro i hi
        have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
        have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [w, hi0, hi1]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem hi₁_mem, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.sub_sub, Nat.cast_sub hM]
      norm_num
    have hw₀ : w i₀ = 3 / (2 * (M : ℝ)) := by simp [w]
    have hw₁ : w i₁ = 1 / (2 * (M : ℝ)) := by simp [w, hi₀₁.symm]
    rw [hw₀, hw₁, hrest]
    field_simp [hM_ne]
    ring
  have hμ₂_prob : IsProbabilityMeasure μ₂ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (hw_pos i).le), hw_sum, ENNReal.ofReal_one]
  have hdiag : Measurable (fun i : Fin M ↦ (i, i)) :=
    fun s _ ↦ (Set.toFinite _).measurableSet
  have hne : (μ₁.map fun i ↦ (i, i)) ≠ (μ₂.map fun i ↦ (i, i)) := by
    intro heq
    have hpt := congrArg (fun m : Measure (Fin M × Fin M) ↦ m {(i₀, i₀)}) heq
    have hpre : (fun i : Fin M ↦ (i, i)) ⁻¹' {(i₀, i₀)} = {i₀} := by
      ext i
      simp
    rw [Measure.map_apply hdiag (measurableSet_singleton (i₀, i₀)),
      Measure.map_apply hdiag (measurableSet_singleton (i₀, i₀)),
      hpre, hμ₁_sing, hμ₂_sing] at hpt
    have hw₀ : w i₀ = 3 / (2 * (M : ℝ)) := by simp [w]
    have h1 : (1 : ℝ≥0∞) / (M : ℝ≥0∞) = ENNReal.ofReal (1 / (M : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos hM_pos, ENNReal.ofReal_one, ENNReal.ofReal_natCast]
    rw [h1, hw₀, ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at hpt
    have : 1 / (M : ℝ) < 3 / (2 * (M : ℝ)) := by
      have : (2 : ℝ) < 3 := by norm_num
      calc
        1 / (M : ℝ) = 2 / (2 * (M : ℝ)) := by field_simp [hM_ne]
        _ < 3 / (2 * (M : ℝ)) := div_lt_div_of_pos_right this (by positivity)
    linarith
  exact ⟨μ₁, μ₂, inferInstance, hμ₂_prob, hμ₁_pos, hμ₂_pos, hne,
    uniformMI_chiSq_fullSupport μ₁ hμ₁_pos, uniformMI_chiSq_fullSupport μ₂ hμ₂_pos⟩

/-- **Repaired maximum-$f$-mutual-information bound for embedded diagonals**: for arbitrary
embeddings `g : Fin M ↪ α` and `h : Fin M ↪ β` into measurable spaces (`0 < M`) and any
probability measure `μ` on `Fin M`, pushing `μ` forward along `i ↦ (g i, h i)` satisfies
`fMutualInfo f (μ.map fun i ↦ (g i, h i)) ≤ ENNReal.ofReal ((1 / M) * f M + (1 - 1 / M) * f 0)`
under the $\varphi$-concavity hypothesis of `uniformMI_repaired`. -/
theorem uniformMI_diag_emb_repaired {M : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (hM : 0 < M) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hφ : ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1) (fun p ↦ p ^ 2 * (f (1 / p) - f 0)))
    (g : Fin M ↪ α) (h : Fin M ↪ β)
    (μ : Measure (Fin M)) [IsProbabilityMeasure μ] :
    fMutualInfo f (μ.map fun i ↦ (g i, h i)) ≤
      ENNReal.ofReal ((1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0) := by
  have hd : Measurable (fun i : Fin M ↦ (i, i)) := measurable_id.prodMk measurable_id
  have hg : Measurable (g : Fin M → α) := fun s _ ↦ (Set.toFinite (g ⁻¹' s)).measurableSet
  have hh : Measurable (h : Fin M → β) := fun s _ ↦ (Set.toFinite (h ⁻¹' s)).measurableSet
  have hmap : (μ.map fun i ↦ (g i, h i)) = (μ.map fun i ↦ (i, i)).map (Prod.map g h) :=
    (Measure.map_map (hg.prodMap hh) hd).symm
  rw [hmap]
  exact (fMutualInfo_map_prodMap_le (hf.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)) hf1
    (μ.map fun i ↦ (i, i)) hg hh).trans (uniformMI_repaired hM hf hf1 hcont0 hφ _)

/-- **Repaired maximum-$f$-mutual-information bound for any diagonal-supported law**: for
countable discrete spaces `α, β`, `0 < M`, embeddings `g : Fin M ↪ α` and `h : Fin M ↪ β`, and
any joint probability measure `P` on `α × β` supported on
`Set.range (fun i : Fin M ↦ (g i, h i))`,
`fMutualInfo f P ≤ ENNReal.ofReal ((1 / M) * f M + (1 - 1 / M) * f 0)` under the
$\varphi$-concavity hypothesis of `uniformMI_repaired`. -/
theorem uniformMI_diag_measure_repaired {M : ℕ} {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (hM : 0 < M) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hφ : ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1) (fun p ↦ p ^ 2 * (f (1 / p) - f 0)))
    (g : Fin M ↪ α) (h : Fin M ↪ β)
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    (hsupp : P (Set.range fun i : Fin M ↦ (g i, h i))ᶜ = 0) :
    fMutualInfo f P ≤
      ENNReal.ofReal ((1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0) := by
  let φ : Fin M ↪ α × β :=
    ⟨fun i ↦ (g i, h i), fun i j hij ↦ g.injective (Prod.mk.inj hij).1⟩
  have hφ_meas : Measurable (φ : Fin M → α × β) :=
    fun s _ ↦ (Set.toFinite (φ ⁻¹' s)).measurableSet
  let μ : Measure (Fin M) := Measure.sum fun i : Fin M ↦ P {φ i} • Measure.dirac i
  have hμ_sing (i : Fin M) : μ {i} = P {φ i} := by
    rw [Measure.sum_apply _ (measurableSet_singleton i), tsum_fintype]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Measure.dirac_apply' _ (measurableSet_singleton i), Ne.symm hj]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hrange_eq :
      Set.range (φ : Fin M → α × β) = ⋃ i ∈ (Finset.univ : Finset (Fin M)), {φ i} := by
    ext p
    simp [eq_comm]
  have hrange_meas : MeasurableSet (Set.range (φ : Fin M → α × β)) := by
    rw [hrange_eq]
    exact Finset.measurableSet_biUnion _ fun i _ ↦ measurableSet_singleton (φ i)
  have hrange_prob : P (Set.range (φ : Fin M → α × β)) = 1 := by
    have hadd := measure_add_measure_compl hrange_meas (μ := P)
    rw [measure_univ, show (Set.range (φ : Fin M → α × β))ᶜ =
      (Set.range fun i : Fin M ↦ (g i, h i))ᶜ from rfl, hsupp, add_zero] at hadd
    exact hadd
  have hsum_P : ∑ i : Fin M, P {φ i} = 1 := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin M)))
        (fun i : Fin M ↦ ({φ i} : Set (α × β))) := by
      intro i _ j _ hij
      exact Set.disjoint_singleton.mpr (φ.injective.ne hij)
    have hbi := measure_biUnion_finset hdisj (fun i _ ↦ measurableSet_singleton (φ i)) (μ := P)
    rw [← hrange_eq, hrange_prob] at hbi
    exact hbi.symm
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact hsum_P
  have hmap : μ.map (fun i : Fin M ↦ (g i, h i)) = P := by
    change μ.map (φ : Fin M → α × β) = P
    refine Measure.ext_of_singleton fun p ↦ ?_
    rw [Measure.map_apply hφ_meas (measurableSet_singleton p)]
    by_cases hp : p ∈ Set.range (φ : Fin M → α × β)
    · rcases hp with ⟨i, rfl⟩
      have hpre : (φ : Fin M → α × β) ⁻¹' {φ i} = {i} := by
        ext j
        simp [φ.injective.eq_iff]
      rw [hpre, hμ_sing]
    · have hpre : (φ : Fin M → α × β) ⁻¹' {p} = ∅ := by
        ext j
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro hjp
        exact hp ⟨j, hjp⟩
      rw [hpre, measure_empty]
      have hp_sub : ({p} : Set (α × β)) ⊆ (Set.range fun i : Fin M ↦ (g i, h i))ᶜ := by
        rw [Set.singleton_subset_iff]
        exact hp
      exact (measure_mono_null hp_sub hsupp).symm
  rw [← hmap]
  exact uniformMI_diag_emb_repaired hM hf hf1 hcont0 hφ g h μ

/-- **Counterexample to unconditioned diagonal uniformity**: the strictly convex generator
`f(t) = t ^ 3 - 3 * t + 2` satisfies `f 1 = 0`, continuity at `0`, and nowhere constancy on
`[0, ∞)`, fails concavity of `p ↦ p ^ 2 * (f (1 / p) - f 0)` on `(0, 1]`, and on `Fin 2` assigns
strictly larger $f$-mutual information (`13 / 3`) to the full-support `(3 / 4, 1 / 4)` diagonal
law than to the uniform diagonal coupling (`3`). -/
theorem erratum_uniformMI_convex_not_concave :
    let f : ℝ → ℝ := fun t ↦ t ^ 3 - 3 * t + 2
    let μ : Measure (Fin 2) := (3 / 4 : ℝ≥0) • Measure.dirac 0 + (1 / 4 : ℝ≥0) • Measure.dirac 1
    StrictConvexOn ℝ (Set.Ici 0) f ∧ f 1 = 0 ∧ Tendsto f (𝓝[>] 0) (𝓝 (f 0)) ∧
      ¬ ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1) (fun p ↦ p ^ 2 * (f (1 / p) - f 0)) ∧
      IsProbabilityMeasure μ ∧
      fMutualInfo f (μ.map fun i ↦ (i, i)) = 13 / 3 ∧
      fMutualInfo f ((uniformOn (Set.univ : Set (Fin 2))).map fun i ↦ (i, i)) = 3 ∧
      ENNReal.ofReal ((1 / (2 : ℝ)) * f 2 + (1 - 1 / (2 : ℝ)) * f 0) = 3 ∧
      fMutualInfo f ((uniformOn (Set.univ : Set (Fin 2))).map fun i ↦ (i, i)) <
        fMutualInfo f (μ.map fun i ↦ (i, i)) ∧
      (∀ i : Fin 2, 0 < μ {i}) ∧
      (∀ a b : ℝ, 0 ≤ a → a < b → ¬ ∀ x ∈ Set.Icc a b, f x = f a) := by
  let f : ℝ → ℝ := fun t ↦ t ^ 3 - 3 * t + 2
  have hscvx : StrictConvexOn ℝ (Set.Ici 0) f := by
    refine ⟨convex_Ici 0, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
    have hpow := (strictConvexOn_pow (n := 3) (by decide)).2 hx hy hxy hu hv huv
    simp only [smul_eq_mul] at hpow ⊢
    change (u * x + v * y) ^ 3 - 3 * (u * x + v * y) + 2 <
      u * (x ^ 3 - 3 * x + 2) + v * (y ^ 3 - 3 * y + 2)
    linear_combination hpow - 2 * huv
  obtain ⟨_, hf1, hcont0, hnot, hprob, hf_μ, hf_unif, hlt⟩ :=
    fMutualInfo_cubic_finTwo_counterexample
  have hval : ENNReal.ofReal ((1 / (2 : ℝ)) * f 2 + (1 - 1 / (2 : ℝ)) * f 0) = 3 := by
    norm_num [f]
  let μ : Measure (Fin 2) := (3 / 4 : ℝ≥0) • Measure.dirac 0 + (1 / 4 : ℝ≥0) • Measure.dirac 1
  have hsupp : ∀ i : Fin 2, 0 < μ {i} := by
    intro i
    fin_cases i <;> simp [μ]
  have hnowhere : ∀ a b : ℝ, 0 ≤ a → a < b → ¬ ∀ x ∈ Set.Icc a b, f x = f a := by
    intro a b ha hab hconst
    have hlt' := hscvx.2 ha (ha.trans hab.le) hab.ne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hlt'
    have hm : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
    have hb : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
    rw [hconst _ hm, hconst b hb] at hlt'
    linarith
  exact ⟨hscvx, hf1, hcont0, hnot, hprob, hf_μ, hf_unif, hval, hlt, hsupp, hnowhere⟩

/-- **Universal refutation of unconditioned Lemma F.1**: even for a
strictly convex, nowhere-constant generator `f` on `[0, ∞)` with `f 1 = 0` and
`Tendsto f (𝓝[>] 0) (𝓝 (f 0))`, and even for a full-support diagonal law `μ.map fun i ↦ (i, i)`
on `Fin M` (`0 < M`), `fMutualInfo f` need not be bounded above by the uniform diagonal coupling
without an additional condition such as $\varphi$-concavity. -/
theorem uniformMI_refuted :
    ¬ (∀ {M : ℕ} (_hM : 0 < M) (f : ℝ → ℝ),
        StrictConvexOn ℝ (Set.Ici 0) f → f 1 = 0 →
        Tendsto f (𝓝[>] 0) (𝓝 (f 0)) →
        (∀ a b : ℝ, 0 ≤ a → a < b → ¬ ∀ x ∈ Set.Icc a b, f x = f a) →
        ∀ (μ : Measure (Fin M)) [IsProbabilityMeasure μ],
          (∀ i : Fin M, 0 < μ {i}) →
          fMutualInfo f (μ.map fun i ↦ (i, i)) ≤
            fMutualInfo f ((uniformOn (Set.univ : Set (Fin M))).map fun i ↦ (i, i))) := by
  intro h
  obtain ⟨hf_scvx, hf1, hcont0, _, hprob, _, _, _, hlt, hsupp, hnowhere⟩ :=
    erratum_uniformMI_convex_not_concave
  let μ : Measure (Fin 2) := (3 / 4 : ℝ≥0) • Measure.dirac 0 + (1 / 4 : ℝ≥0) • Measure.dirac 1
  exact absurd (@h 2 (by decide) (fun t ↦ t ^ 3 - 3 * t + 2)
    hf_scvx hf1 hcont0 hnowhere μ hprob hsupp) (not_le_of_gt hlt)

/-- **Counterexample to unrestricted Pearson $\chi^2$ diagonal invariance**: on `Fin 2`, the
diagonal pushforward of `Measure.dirac 0` is a diagonal probability measure with Pearson $\chi^2$
mutual information `0 < 1 = 2 - 1`. -/
theorem erratum_uniformMI_chiSq_partial_support :
    let δ : Measure (Fin 2 × Fin 2) := (Measure.dirac (0 : Fin 2)).map fun i ↦ (i, i)
    IsProbabilityMeasure (Measure.dirac (0 : Fin 2)) ∧
      IsProbabilityMeasure δ ∧
      chiSqDiv δ (δ.fst.prod δ.snd) = 0 ∧
      ENNReal.ofReal ((2 : ℝ) - 1) = 1 ∧
      chiSqDiv δ (δ.fst.prod δ.snd) < ENNReal.ofReal ((2 : ℝ) - 1) := by
  let δ : Measure (Fin 2 × Fin 2) := (Measure.dirac (0 : Fin 2)).map fun i ↦ (i, i)
  have hprob : IsProbabilityMeasure δ := inferInstance
  have hzero : chiSqDiv δ (δ.fst.prod δ.snd) = 0 := chiSqDiv_diag_dirac_finTwo
  have hone : ENNReal.ofReal ((2 : ℝ) - 1) = 1 := by norm_num
  refine ⟨inferInstance, hprob, hzero, hone, ?_⟩
  rw [hzero, hone]
  exact zero_lt_one

/-- **Universal refutation of unrestricted Pearson $\chi^2$ diagonal invariance**: without a
full-support assumption on `μ`, the diagonal pushforward
`δ := μ.map fun i ↦ (i, i)` need not satisfy
`chiSqDiv δ (δ.fst.prod δ.snd) = ENNReal.ofReal ((M : ℝ) - 1)`. -/
theorem uniformMI_chiSq_unrestricted_refuted :
    ¬ (∀ {M : ℕ} (_hM : 0 < M) (μ : Measure (Fin M)) [IsProbabilityMeasure μ],
        chiSqDiv (μ.map fun i ↦ (i, i))
          ((μ.map fun i ↦ (i, i)).fst.prod (μ.map fun i ↦ (i, i)).snd) =
          ENNReal.ofReal ((M : ℝ) - 1)) := by
  intro h
  obtain ⟨hprob, _, _, _, hlt⟩ := erratum_uniformMI_chiSq_partial_support
  exact hlt.ne (@h 2 (by decide) (Measure.dirac (0 : Fin 2)) hprob)

/-- **Joint non-vacuity witness for `uniformMI_repaired`**: on `Fin 2 × Fin 2` with the Pearson
$\chi^2$ generator `f(t) = (t - 1) ^ 2` and the uniform diagonal coupling `ρ`, all hypotheses of
`uniformMI_repaired` hold jointly with `fMutualInfo f ρ = 1`, `0 < fMutualInfo f ρ < ⊤`, and
attainment of the upper bound. -/
theorem uniformMI_repaired_nonvacuity_witness :
    let M : ℕ := 2
    let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    let μ : Measure (Fin 2) := uniformOn (Set.univ : Set (Fin 2))
    let ρ : Measure (Fin 2 × Fin 2) := μ.map fun i ↦ (i, i)
    0 < M ∧ ConvexOn ℝ (Set.Ici 0) f ∧ f 1 = 0 ∧ Tendsto f (𝓝[>] 0) (𝓝 (f 0)) ∧
      ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1) (fun p ↦ p ^ 2 * (f (1 / p) - f 0)) ∧
      IsProbabilityMeasure ρ ∧ 0 < fMutualInfo f ρ ∧ fMutualInfo f ρ = 1 ∧
      fMutualInfo f ρ < ⊤ ∧
      fMutualInfo f ρ ≤ ENNReal.ofReal ((1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0) := by
  let M : ℕ := 2
  let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
  let μ : Measure (Fin 2) := uniformOn (Set.univ : Set (Fin 2))
  let ρ : Measure (Fin 2 × Fin 2) := μ.map fun i ↦ (i, i)
  have hM : 0 < M := by decide
  have hf_cvx : ConvexOn ℝ (Set.Ici 0) f := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hb1 : b = 1 - a := by linarith
    have h1a : 0 ≤ 1 - a := by linarith
    have hdiff :
        a * f x + b * f y - f (a * x + b * y) = a * (1 - a) * (x - y) ^ 2 := by
      dsimp only [f]
      rw [hb1]
      ring
    simp only [smul_eq_mul]
    have hnonneg : 0 ≤ a * (1 - a) * (x - y) ^ 2 := by positivity
    linarith
  have hf1 : f 1 = 0 := by norm_num [f]
  have hcont : Continuous f := by fun_prop
  have hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hφ : ConcaveOn ℝ (Set.Ioc (0 : ℝ) 1) (fun p ↦ p ^ 2 * (f (1 / p) - f 0)) := by
    refine ⟨convex_Ioc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx0 : x ≠ 0 := hx.1.ne'
    have hy0 : y ≠ 0 := hy.1.ne'
    have hxy0 : a * x + b * y ≠ 0 := (convex_Ioc (0 : ℝ) 1 hx hy ha hb hab).1.ne'
    have hid (p : ℝ) (hp : p ≠ 0) : p ^ 2 * (f (1 / p) - f 0) = 1 - 2 * p := by
      dsimp only [f]
      field_simp [hp]
      ring
    simp only [smul_eq_mul]
    rw [hid (a * x + b * y) hxy0, hid x hx0, hid y hy0]
    nlinarith
  have hprob : IsProbabilityMeasure ρ := inferInstance
  have hfmi_eq : fMutualInfo f ρ = 1 := by
    have hfull : ∀ i : Fin 2, 0 < μ {i} := fun i ↦ by
      simp [μ, uniformOn_univ]
    have h := uniformMI_chiSq_fMutualInfo_fullSupport μ hfull
    dsimp only at h
    exact h.trans (by norm_num)
  have hfmi_pos : 0 < fMutualInfo f ρ := by
    rw [hfmi_eq]
    exact zero_lt_one
  have hfmi_lt_top : fMutualInfo f ρ < ⊤ := by
    rw [hfmi_eq]
    exact ENNReal.one_lt_top
  have hbound :
      fMutualInfo f ρ ≤ ENNReal.ofReal ((1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0) :=
    uniformMI_repaired hM hf_cvx hf1 hcont0 hφ ρ
  exact ⟨hM, hf_cvx, hf1, hcont0, hφ, hprob, hfmi_pos, hfmi_eq, hfmi_lt_top, hbound⟩

end UniformMI

end Papers.arxiv_2508_05469
