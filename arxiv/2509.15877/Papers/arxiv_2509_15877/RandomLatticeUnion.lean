module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer, "The
   star discrepancy of a union of randomly digitally shifted Korobov polynomial lattice point
   sets depends polynomially on the dimension", arXiv:2509.15877 (v2),
   https://arxiv.org/abs/2509.15877, DOI: https://doi.org/10.1016/j.jco.2026.102032. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15877.ConcentrationBounds
public import Papers.arxiv_2509_15877.RandomLatticeVariance

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Star Discrepancy of Unions of Randomly Shifted Korobov Lattice Point Sets (`arXiv:2509.15877v2`)

High-probability star-discrepancy bounds (Theorem 1.2), finite-family existence, and
polynomial-in-dimension inverse star discrepancy bounds for multiset unions of independently
generated digitally shifted Korobov polynomial lattice point sets, following Josef Dick and
Friedrich Pillichshammer, *The star discrepancy of a union of randomly digitally shifted Korobov
polynomial lattice point sets depends polynomially on the dimension*
(`arXiv:2509.15877v2`, `Lat_Star_Dis_acc.tex`, Sections 1.2 and 2.3).

The multiset union construction, centered discrepancy terms $Y_r(J)$, and local discrepancy
variance bounds (Lemma 2.4) are proved in `Papers.«arxiv-2509.15877».RandomLatticeVariance`.

## Main declarations

* `Papers.«arxiv-2509.15877».randomKorobovSampleMeasure`,
  `Papers.«arxiv-2509.15877».instIsProbabilityMeasureRandomKorobovSampleMeasure`,
  `Papers.«arxiv-2509.15877».iIndepFun_sum_inl_inr_iff`,
  `Papers.«arxiv-2509.15877».starDiscrepancy_randomKorobovUnion_prob_ge`,
  `Papers.«arxiv-2509.15877».starDiscrepancy_randomKorobovUnion_prob_ge_of_sum`,
  `Papers.«arxiv-2509.15877».starDiscrepancy_randomKorobovUnion_le_prob_ge`,
  `Papers.«arxiv-2509.15877».thm1_randomKorobovUnion`,
  `Papers.«arxiv-2509.15877».thm1_randomKorobovUnion_starDiscrepancy_le`,
  `Papers.«arxiv-2509.15877».thm1_randomKorobovUnion_decimal`,
  `Papers.«arxiv-2509.15877».thm1_intended_domain_witness`: canonical product sample space,
  general and canonical high-probability star-discrepancy bounds, certified `1.724` decimal
  corollary, and concrete intended-domain witness.
* `Papers.«arxiv-2509.15877».exists_randomKorobovUnion_starDiscrepancy_le`,
  `Papers.«arxiv-2509.15877».exists_randomKorobovUnion_starDiscrepancy_le_eps`,
  `Papers.«arxiv-2509.15877».invStarDiscrepancy_le_of_korobov_union`,
  `Papers.«arxiv-2509.15877».invStarDiscrepancy_toNat_le_of_korobov_union`: existence within the
  finite candidate family and unconditional $O((s / \varepsilon)^3)$ polynomial bound on the
  inverse star discrepancy.

## Source correspondence

* `Lat_Star_Dis_acc.tex` (`arXiv:2509.15877v2`):
  * Section 1 (`\label{eq:HNWW}`):
    `exists_randomKorobovUnion_starDiscrepancy_le_eps`,
    `invStarDiscrepancy_le_of_korobov_union`, `invStarDiscrepancy_toNat_le_of_korobov_union`.
  * Section 1.2, Theorem 1.2 (`\label{thm1}`, `\label{defP}`) & Section 2.3
    (`\label{sec:main}`, `\label{cond_Yr}`, `\label{Yr_var_bound2}`, `\label{bound_ave_Yr}`):
    `randomKorobovSampleMeasure`, `starDiscrepancy_randomKorobovUnion_prob_ge`,
    `starDiscrepancy_randomKorobovUnion_prob_ge_of_sum`, `thm1_randomKorobovUnion`,
    `thm1_randomKorobovUnion_decimal`, `thm1_intended_domain_witness`,
    `exists_randomKorobovUnion_starDiscrepancy_le`.

## Formalization notes

* See `Papers.«arxiv-2509.15877».RandomLatticeVariance` and `README.md#formalization-notes` for
  the statement discrepancy (`=` instead of `\le`) in Lemma 2.4 (`\label{lem_EDelta}`);
  Theorem 1.2 (`\label{thm1}`) depends only on the valid upper bound `\le s / 2^m`.
-/

public section

namespace Papers.arxiv_2509_15877

open MeasureTheory ProbabilityTheory Set Polynomial
open scoped BigOperators ENNReal Polynomial Papers.arxiv_2509_15877

/-! ### 4. Canonical Sample Space and High-Probability Star-Discrepancy Bounds -/

/-- Canonical finite-support product uniform probability measure on
`(Polynomial (ZMod 2) × (Fin s → ℝ)) ^ (Fin (2 ^ m))` drawing $2^m$ independent pairs
$(q_r, \bm{\sigma}_r)$ uniformly from $G_m \times \mathbb{Q}_{2^m}^s$. -/
noncomputable def randomKorobovSampleMeasure (m s : ℕ) :
    MeasureTheory.Measure (Fin (2 ^ m) → Polynomial (ZMod 2) × (Fin s → ℝ)) :=
  MeasureTheory.Measure.pi fun _ : Fin (2 ^ m) ↦
    (ProbabilityTheory.uniformOn (polyModSet m : Set (Polynomial (ZMod 2)))).prod
      (ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))

/-- Definitional formula for `randomKorobovSampleMeasure`. -/
theorem randomKorobovSampleMeasure_def (m s : ℕ) :
    randomKorobovSampleMeasure m s = MeasureTheory.Measure.pi fun _ : Fin (2 ^ m) ↦
      (ProbabilityTheory.uniformOn (polyModSet m : Set (Polynomial (ZMod 2)))).prod
        (ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ))) := by rfl

/-- `randomKorobovSampleMeasure m s` is a probability measure for all $m, s \in \mathbb{N}$. -/
instance instIsProbabilityMeasureRandomKorobovSampleMeasure (m s : ℕ) :
    MeasureTheory.IsProbabilityMeasure (randomKorobovSampleMeasure m s) := by
  have : IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (polyModSet m : Set (Polynomial (ZMod 2)))) :=
    isProbabilityMeasure_uniformOn_polyModSet m
  have : IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ))) :=
    isProbabilityMeasure_uniformOn_dyadicGridCube m s
  rw [randomKorobovSampleMeasure_def]; infer_instance

private lemma iIndepFun_prod_of_sum_inl_inr {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {s : ℕ}
    {q : ι → Ω → Polynomial (ZMod 2)} {σ : ι → Ω → Fin s → ℝ}
    (hq_meas : ∀ r, Measurable (q r)) (hσ_meas : ∀ r, Measurable (σ r))
    (hZ : ProbabilityTheory.iIndepFun
      (Sum.elim (fun r ω ↦ (Sum.inl (q r ω) : Polynomial (ZMod 2) ⊕ (Fin s → ℝ)))
        (fun r ω ↦ Sum.inr (σ r ω))) μ) :
    (∀ r, ProbabilityTheory.IndepFun (q r) (σ r) μ) ∧
      ProbabilityTheory.iIndepFun (fun r ω ↦ (q r ω, σ r ω)) μ := by
  let Z : ι ⊕ ι → Ω → Polynomial (ZMod 2) ⊕ (Fin s → ℝ) :=
    Sum.elim (fun r ω ↦ Sum.inl (q r ω)) (fun r ω ↦ Sum.inr (σ r ω))
  refine ⟨fun r ↦ ?_, ?_⟩
  · rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro U V hU hV
    have hinl : q r ⁻¹' U = Z (Sum.inl r) ⁻¹' (Sum.inl '' U) := by ext ω; simp [Z]
    have hinr : σ r ⁻¹' V = Z (Sum.inr r) ⁻¹' (Sum.inr '' V) := by ext ω; simp [Z]
    rw [hinl, hinr]
    exact (hZ.indepFun (show (Sum.inl r : ι ⊕ ι) ≠ Sum.inr r from
      Sum.inl_ne_inr)).measure_inter_preimage_eq_mul _ _ hU.inl_image hV.inr_image
  · let π : ι → Set (Set Ω) := fun r ↦
      (Set.preimage fun ω ↦ (q r ω, σ r ω)) '' Set.image2 (· ×ˢ ·)
        {U : Set (Polynomial (ZMod 2)) | MeasurableSet U}
        {V : Set (Fin s → ℝ) | MeasurableSet V}
    have h_le : ∀ r, MeasurableSpace.comap (fun ω ↦ (q r ω, σ r ω)) inferInstance ≤ ‹_› :=
      fun r ↦ ((hq_meas r).prodMk (hσ_meas r)).comap_le
    have h_gen : ∀ r, MeasurableSpace.comap (fun ω ↦ (q r ω, σ r ω)) inferInstance =
        MeasurableSpace.generateFrom (π r) := fun r ↦ by
      rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]
    have h_pi : ∀ r, IsPiSystem (π r) := by
      rintro r _ ⟨_, ⟨U₁, hU₁, V₁, hV₁, rfl⟩, rfl⟩ _ ⟨_, ⟨U₂, hU₂, V₂, hV₂, rfl⟩, rfl⟩ _
      refine ⟨(U₁ ∩ U₂) ×ˢ (V₁ ∩ V₂), Set.mem_image2.mpr
        ⟨U₁ ∩ U₂, Set.mem_ofPred.mpr ((Set.mem_ofPred.mp hU₁).inter (Set.mem_ofPred.mp hU₂)),
          V₁ ∩ V₂, Set.mem_ofPred.mpr ((Set.mem_ofPred.mp hV₁).inter (Set.mem_ofPred.mp hV₂)), rfl⟩,
        ?_⟩
      ext ω; simp [and_assoc, and_left_comm]
    refine iIndepSets.iIndep h_le π h_pi h_gen ((iIndepSets_iff π μ).mpr fun S E hE ↦ ?_)
    classical
    have hex : ∀ r : ι, ∃ (U : Set (Polynomial (ZMod 2))) (V : Set (Fin s → ℝ)),
        MeasurableSet U ∧ MeasurableSet V ∧ (r ∈ S → E r = q r ⁻¹' U ∩ σ r ⁻¹' V) := fun r ↦ by
      by_cases hr : r ∈ S
      · obtain ⟨_, ⟨U, hU, V, hV, rfl⟩, hrfl⟩ := hE r hr
        exact ⟨U, V, hU, hV, fun _ ↦ by rw [← hrfl]; ext ω; simp⟩
      · exact ⟨Set.univ, Set.univ, MeasurableSet.univ, MeasurableSet.univ, fun h ↦ absurd h hr⟩
    choose U V hU hV hEV using hex
    let S₁ : Finset (ι ⊕ ι) := S.map ⟨Sum.inl, Sum.inl_injective⟩
    let S₂ : Finset (ι ⊕ ι) := S.map ⟨Sum.inr, Sum.inr_injective⟩
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      rcases Finset.mem_map.mp hz1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hz2 with ⟨_, _, h2⟩
      exact Sum.inl_ne_inr h2.symm
    let W : ι ⊕ ι → Set (Polynomial (ZMod 2) ⊕ (Fin s → ℝ)) :=
      Sum.elim (fun r ↦ Sum.inl '' U r) (fun r ↦ Sum.inr '' V r)
    have hW_meas : ∀ z ∈ S₁ ∪ S₂, MeasurableSet (W z) := by
      rintro (r | r) _; exacts [(hU r).inl_image, (hV r).inr_image]
    have hinter_eq : (⋂ r ∈ S, E r) = ⋂ z ∈ S₁ ∪ S₂, Z z ⁻¹' W z := by
      ext ω; dsimp only [S₁, S₂]
      simp only [Set.mem_iInter, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
      refine ⟨fun hω z hz ↦ ?_, fun hω r hr ↦ ?_⟩
      · rcases hz with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
        · have h := hω r hr; rw [hEV r hr] at h; simpa [Z, W] using h.1
        · have h := hω r hr; rw [hEV r hr] at h; simpa [Z, W] using h.2
      · rw [hEV r hr]
        exact ⟨by simpa [Z, W] using hω (Sum.inl r) (Or.inl ⟨r, hr, rfl⟩),
          by simpa [Z, W] using hω (Sum.inr r) (Or.inr ⟨r, hr, rfl⟩)⟩
    rw [hinter_eq, hZ.measure_inter_preimage_eq_mul (S₁ ∪ S₂) hW_meas,
      Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hmul := (hZ.indepFun (show (Sum.inl r : ι ⊕ ι) ≠ Sum.inr r from
      Sum.inl_ne_inr)).measure_inter_preimage_eq_mul _ _ (hU r).inl_image (hV r).inr_image
    simp only [Function.Embedding.coeFn_mk, W, Sum.elim_inl, Sum.elim_inr] at hmul ⊢
    have hinl : (fun ω ↦ (Sum.inl (q r ω) : Polynomial (ZMod 2) ⊕ (Fin s → ℝ))) ⁻¹'
        (Sum.inl '' U r) = q r ⁻¹' U r := by ext ω; simp
    have hinr : (fun ω ↦ (Sum.inr (σ r ω) : Polynomial (ZMod 2) ⊕ (Fin s → ℝ))) ⁻¹'
        (Sum.inr '' V r) = σ r ⁻¹' V r := by ext ω; simp
    rw [hinl, hinr] at hmul ⊢; rw [hEV r hr, hmul]

private lemma iIndepFun_sum_inl_inr_of_prod {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {s : ℕ}
    {q : ι → Ω → Polynomial (ZMod 2)} {σ : ι → Ω → Fin s → ℝ}
    (hpair : ∀ r, ProbabilityTheory.IndepFun (q r) (σ r) μ)
    (hsteps : ProbabilityTheory.iIndepFun (fun r ω ↦ (q r ω, σ r ω)) μ) :
    ProbabilityTheory.iIndepFun
      (Sum.elim (fun r ω ↦ (Sum.inl (q r ω) : Polynomial (ZMod 2) ⊕ (Fin s → ℝ)))
        (fun r ω ↦ Sum.inr (σ r ω))) μ := by
  let Z : ι ⊕ ι → Ω → Polynomial (ZMod 2) ⊕ (Fin s → ℝ) :=
    Sum.elim (fun r ω ↦ Sum.inl (q r ω)) (fun r ω ↦ Sum.inr (σ r ω))
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S W hW
  classical
  let R : Finset ι := S.biUnion fun z ↦ match z with | Sum.inl r => {r} | Sum.inr r => {r}
  let U : ι → Set (Polynomial (ZMod 2)) := fun r ↦
    if Sum.inl r ∈ S then Sum.inl ⁻¹' W (Sum.inl r) else Set.univ
  let V : ι → Set (Fin s → ℝ) := fun r ↦
    if Sum.inr r ∈ S then Sum.inr ⁻¹' W (Sum.inr r) else Set.univ
  have hU_meas : ∀ r ∈ R, MeasurableSet (U r) := fun r _ ↦ by
    dsimp only [U]; split_ifs with h; exacts [measurable_inl (hW _ h), MeasurableSet.univ]
  have hV_meas : ∀ r ∈ R, MeasurableSet (V r) := fun r _ ↦ by
    dsimp only [V]; split_ifs with h; exacts [measurable_inr (hW _ h), MeasurableSet.univ]
  have hinter : (⋂ z ∈ S, Z z ⁻¹' W z) =
      ⋂ r ∈ R, (fun ω ↦ (q r ω, σ r ω)) ⁻¹' (U r ×ˢ V r) := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod]
    refine ⟨fun hω r _ ↦ ⟨?_, ?_⟩, fun hω z hz ↦ ?_⟩
    · dsimp only [U]; split_ifs with h1; exacts [hω _ h1, trivial]
    · dsimp only [V]; split_ifs with h2; exacts [hω _ h2, trivial]
    · cases z with
      | inl r =>
        simpa [U, hz, Z] using (hω r (Finset.mem_biUnion.mpr ⟨Sum.inl r, hz, by simp⟩)).1
      | inr r =>
        simpa [V, hz, Z] using (hω r (Finset.mem_biUnion.mpr ⟨Sum.inr r, hz, by simp⟩)).2
  rw [hinter,
    hsteps.measure_inter_preimage_eq_mul R fun r hr ↦ (hU_meas r hr).prod (hV_meas r hr)]
  have hprod_R : (∏ r ∈ R, μ ((fun ω ↦ (q r ω, σ r ω)) ⁻¹' (U r ×ˢ V r))) =
      (∏ r ∈ R, μ (q r ⁻¹' U r)) * (∏ r ∈ R, μ (σ r ⁻¹' V r)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r hr ↦
      (hpair r).measure_inter_preimage_eq_mul _ _ (hU_meas r hr) (hV_meas r hr)
  rw [hprod_R]
  let S₁ : Finset ι := R.filter fun r ↦ Sum.inl r ∈ S
  let S₂ : Finset ι := R.filter fun r ↦ Sum.inr r ∈ S
  have hp1 : (∏ r ∈ R, μ (q r ⁻¹' U r)) = ∏ r ∈ S₁, μ (Z (Sum.inl r) ⁻¹' W (Sum.inl r)) := by
    rw [← Finset.prod_subset (Finset.filter_subset (fun r ↦ Sum.inl r ∈ S) R)]
    · refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hz := (Finset.mem_filter.mp hr).2
      dsimp only [U, Z]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hz hn]; rfl
    · intro r hrR hrnot
      have hnotS : Sum.inl r ∉ S := fun h ↦ hrnot (Finset.mem_filter.mpr ⟨hrR, h⟩)
      simp [U, hnotS]
  have hp2 : (∏ r ∈ R, μ (σ r ⁻¹' V r)) = ∏ r ∈ S₂, μ (Z (Sum.inr r) ⁻¹' W (Sum.inr r)) := by
    rw [← Finset.prod_subset (Finset.filter_subset (fun r ↦ Sum.inr r ∈ S) R)]
    · refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hz := (Finset.mem_filter.mp hr).2
      dsimp only [V, Z]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hz hn]; rfl
    · intro r hrR hrnot
      have hnotS : Sum.inr r ∉ S := fun h ↦ hrnot (Finset.mem_filter.mpr ⟨hrR, h⟩)
      simp [V, hnotS]
  have hS_split : S = S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      S₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext z; dsimp only [S₁, S₂]; cases z with
    | inl r =>
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter,
        Function.Embedding.coeFn_mk, Sum.inl.injEq, reduceCtorEq, and_false, exists_false,
        or_false, exists_eq_right]
      exact ⟨fun h ↦ ⟨Finset.mem_biUnion.mpr ⟨Sum.inl r, h, by simp⟩, h⟩, And.right⟩
    | inr r =>
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter,
        Function.Embedding.coeFn_mk, Sum.inr.injEq, reduceCtorEq, and_false, exists_false,
        false_or, exists_eq_right]
      exact ⟨fun h ↦ ⟨Finset.mem_biUnion.mpr ⟨Sum.inr r, h, by simp⟩, h⟩, And.right⟩
  have hdisjS : Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩)
      (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    rcases Finset.mem_map.mp hz1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hz2 with ⟨_, _, h2⟩
    exact Sum.inl_ne_inr h2.symm
  rw [hp1, hp2]; conv_rhs => rw [hS_split, Finset.prod_union hdisjS, Finset.prod_map,
    Finset.prod_map]
  rfl

/-- Equivalence between joint mutual independence of the $2 \cdot 2^m$ random variables
$\{q_r, \bm{\sigma}_r\}_{r=1}^{2^m}$ (embedded into the disjoint sum $G_m \oplus \mathbb{R}^s$)
and within-pair independence `∀ r, IndepFun (q r) (σ r) μ` together with cross-index mutual
independence `iIndepFun (fun r ω ↦ (q r ω, σ r ω)) μ`. -/
theorem iIndepFun_sum_inl_inr_iff {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {s : ℕ}
    {q : ι → Ω → Polynomial (ZMod 2)} {σ : ι → Ω → Fin s → ℝ}
    (hq_meas : ∀ r, Measurable (q r)) (hσ_meas : ∀ r, Measurable (σ r)) :
    ProbabilityTheory.iIndepFun
        (Sum.elim (fun r ω ↦ (Sum.inl (q r ω) : Polynomial (ZMod 2) ⊕ (Fin s → ℝ)))
          (fun r ω ↦ Sum.inr (σ r ω))) μ ↔
      (∀ r, ProbabilityTheory.IndepFun (q r) (σ r) μ) ∧
        ProbabilityTheory.iIndepFun (fun r ω ↦ (q r ω, σ r ω)) μ :=
  ⟨iIndepFun_prod_of_sum_inl_inr hq_meas hσ_meas,
    fun ⟨hpair, hsteps⟩ ↦ iIndepFun_sum_inl_inr_of_prod hpair hsteps⟩

/-- General probability-space star-discrepancy bound for a multiset union of $2^m$ independently
generated, uniformly digitally shifted Korobov polynomial lattice point sets: for every irreducible
modulus $p \in \mathbb{Z}_2[x]$ of degree $m$ and $\delta \in (0, 1)$, with probability at least
$\delta$ the union lies in $\mathbb{Q}_{2^m}^s$ and satisfies
$D^*_{2^{2m}}(P) \le C_{\mathrm{DP}} \frac{s(\log(2 N) + 1) + \log 2 - \log(1 - \delta)}{N^{1/2}}$
at $N = 2^{2m}$. -/
theorem starDiscrepancy_randomKorobovUnion_prob_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m s : ℕ}
    {p : Polynomial (ZMod 2)} (hp_irr : Irreducible p) (hp_deg : p.natDegree = m)
    {q : Fin (2 ^ m) → Ω → Polynomial (ZMod 2)} {σ : Fin (2 ^ m) → Ω → Fin s → ℝ} {δ : ℝ}
    (hq_meas : ∀ r, Measurable (q r)) (hσ_meas : ∀ r, Measurable (σ r))
    (hq_unif : ∀ r,
      MeasureTheory.Measure.map (q r) μ =
        ProbabilityTheory.uniformOn (polyModSet m : Set (Polynomial (ZMod 2))))
    (hσ_unif : ∀ r,
      MeasureTheory.Measure.map (σ r) μ =
        ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    (h_indep_pair : ∀ r, ProbabilityTheory.IndepFun (q r) (σ r) μ)
    (h_indep : ProbabilityTheory.iIndepFun (fun r ω ↦ (q r ω, σ r ω)) μ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ≤ μ.real {ω |
      (∀ idx, randomKorobovUnion m p (fun r ↦ q r ω) (fun r ↦ σ r ω) idx ∈ dyadicGridCube m s) ∧
      NumberTheory.BracketingCover.starDiscrepancy
        (randomKorobovUnion m p (fun r ↦ q r ω) (fun r ↦ σ r ω)) ≤
        dickPillichshammerConst *
          ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2 -
            Real.log (1 - δ)) / ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ)} := by
  have hm : 1 ≤ m := hp_deg ▸ natDegree_pos_of_irreducible hp_irr
  let ℐ := dyadicClosedGridCube m s
  let Φ : (Fin s → ℝ) → Polynomial (ZMod 2) × (Fin s → ℝ) → ℝ := fun b z ↦
    korobovDiscrepancyTerm m p z.1 z.2 (NumberTheory.BracketingCover.anchoredBox b)
  let X : (Fin s → ℝ) → Fin (2 ^ m) → Ω → ℝ := fun b r ↦ Φ b ∘ fun ω ↦ (q r ω, σ r ω)
  have hM_pos : 1 ≤ (2 ^ m + 1) ^ s := Nat.one_le_pow s (2 ^ m + 1) (by positivity)
  have hcard : ℐ.card ≤ (2 ^ m + 1) ^ s := (card_dyadicClosedGridCube m s).le
  have hΦ_meas : ∀ b, Measurable (Φ b) := fun b ↦ measurable_korobovDiscrepancyTerm_prod m p
    (NumberTheory.BracketingCover.measurableSet_anchoredBox b)
  have hX_indep : ∀ b ∈ ℐ, ProbabilityTheory.iIndepFun (X b) μ :=
    fun b _ ↦ h_indep.comp (fun _ ↦ Φ b) (fun _ ↦ hΦ_meas b)
  have hX_meas : ∀ b ∈ ℐ, ∀ r ∈ (Finset.univ : Finset (Fin (2 ^ m))), Measurable (X b r) :=
    fun b _ r _ ↦ (hΦ_meas b).comp ((hq_meas r).prodMk (hσ_meas r))
  have hX_mean : ∀ b ∈ ℐ, ∀ r ∈ (Finset.univ : Finset (Fin (2 ^ m))), μ[X b r] = 0 :=
    fun b hb r _ ↦ integral_korobovDiscrepancyTerm_anchoredBox_eq_zero p (h_indep_pair r)
      (hq_meas r).aemeasurable (hσ_meas r).aemeasurable (hq_unif r) (hσ_unif r) hb
  have hX_bdd : ∀ b ∈ ℐ, ∀ r ∈ (Finset.univ : Finset (Fin (2 ^ m))), ∀ᵐ ω ∂μ, |X b r ω| ≤ 1 :=
    fun b hb r _ ↦ ae_of_all μ fun ω ↦
      abs_korobovDiscrepancyTerm_anchoredBox_le_one p (q r ω) (σ r ω) hb
  have hX_var : ∀ b ∈ ℐ,
      ∑ r ∈ (Finset.univ : Finset (Fin (2 ^ m))), ∫ ω, (X b r ω) ^ 2 ∂μ ≤ (s : ℝ) :=
    fun b hb ↦ sum_integral_sq_korobovDiscrepancyTerm_le hp_irr hp_deg h_indep_pair
      (fun r ↦ (hq_meas r).aemeasurable) (fun r ↦ (hσ_meas r).aemeasurable) hq_unif hσ_unif hb
  have hconc := measureReal_forall_abs_sum_le_bernsteinThreshold ℐ hM_pos hcard Finset.univ
    (Nat.cast_nonneg s) hδ0 hδ1 hX_indep hX_meas hX_mean hX_bdd hX_var
  have hsub : {ω | ∀ b ∈ ℐ, |∑ r ∈ (Finset.univ : Finset (Fin (2 ^ m))), X b r ω| ≤
      bernsteinThreshold ((2 ^ m + 1) ^ s) (s : ℝ) δ} ⊆
      {ω | (∀ idx, randomKorobovUnion m p (fun r ↦ q r ω) (fun r ↦ σ r ω) idx ∈
          dyadicGridCube m s) ∧
        NumberTheory.BracketingCover.starDiscrepancy
          (randomKorobovUnion m p (fun r ↦ q r ω) (fun r ↦ σ r ω)) ≤
          dickPillichshammerConst *
            ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2 -
              Real.log (1 - δ)) / ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ)} := by
    intro ω hω
    refine ⟨randomKorobovUnion_mem_dyadicGridCube m p (fun r ↦ q r ω) (fun r ↦ σ r ω), ?_⟩
    have hsup : ℐ.sup' (dyadicClosedGridCube_nonempty m s)
        (fun b ↦ |(1 / (2 : ℝ) ^ m) * ∑ r : Fin (2 ^ m), X b r ω|) ≤
        bernsteinThreshold ((2 ^ m + 1) ^ s) (s : ℝ) δ / (2 : ℝ) ^ m := by
      refine Finset.sup'_le (dyadicClosedGridCube_nonempty m s) _ fun b hb ↦ ?_
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [one_div_mul_eq_div, abs_div, abs_of_pos h2m_pos]
      exact div_le_div_of_nonneg_right (hω b hb) h2m_pos.le
    exact ((starDiscrepancy_randomKorobovUnion_le m p (fun r ↦ q r ω)
      (fun r ↦ σ r ω)).trans (add_le_add hsup le_rfl)).trans
      (bernsteinThreshold_div_add_le hm hδ0 hδ1)
  exact hconc.trans (measureReal_mono hsub (measure_ne_top μ _))

/-- Single-family mutual-independence formulation of `starDiscrepancy_randomKorobovUnion_prob_ge`
indexed over `Fin (2 ^ m) ⊕ Fin (2 ^ m)`. -/
theorem starDiscrepancy_randomKorobovUnion_prob_ge_of_sum {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m s : ℕ}
    {p : Polynomial (ZMod 2)} (hp_irr : Irreducible p) (hp_deg : p.natDegree = m)
    {q : Fin (2 ^ m) → Ω → Polynomial (ZMod 2)} {σ : Fin (2 ^ m) → Ω → Fin s → ℝ} {δ : ℝ}
    (hq_meas : ∀ r, Measurable (q r)) (hσ_meas : ∀ r, Measurable (σ r))
    (hq_unif : ∀ r,
      MeasureTheory.Measure.map (q r) μ =
        ProbabilityTheory.uniformOn (polyModSet m : Set (Polynomial (ZMod 2))))
    (hσ_unif : ∀ r,
      MeasureTheory.Measure.map (σ r) μ =
        ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    (h_indep : ProbabilityTheory.iIndepFun
      (Sum.elim (fun r ω ↦ (Sum.inl (q r ω) : Polynomial (ZMod 2) ⊕ (Fin s → ℝ)))
        (fun r ω ↦ Sum.inr (σ r ω))) μ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ≤ μ.real {ω |
      (∀ idx, randomKorobovUnion m p (fun r ↦ q r ω) (fun r ↦ σ r ω) idx ∈ dyadicGridCube m s) ∧
      NumberTheory.BracketingCover.starDiscrepancy
        (randomKorobovUnion m p (fun r ↦ q r ω) (fun r ↦ σ r ω)) ≤
        dickPillichshammerConst *
          ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2 -
            Real.log (1 - δ)) / ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ)} := by
  obtain ⟨h_pair, h_steps⟩ := (iIndepFun_sum_inl_inr_iff hq_meas hσ_meas).mp h_indep
  exact starDiscrepancy_randomKorobovUnion_prob_ge hp_irr hp_deg hq_meas hσ_meas
    hq_unif hσ_unif h_pair h_steps hδ0 hδ1

/-- Companion high-probability star-discrepancy event without the grid-containment conjunct. -/
theorem starDiscrepancy_randomKorobovUnion_le_prob_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m s : ℕ}
    {p : Polynomial (ZMod 2)} (hp_irr : Irreducible p) (hp_deg : p.natDegree = m)
    {q : Fin (2 ^ m) → Ω → Polynomial (ZMod 2)} {σ : Fin (2 ^ m) → Ω → Fin s → ℝ} {δ : ℝ}
    (hq_meas : ∀ r, Measurable (q r)) (hσ_meas : ∀ r, Measurable (σ r))
    (hq_unif : ∀ r,
      MeasureTheory.Measure.map (q r) μ =
        ProbabilityTheory.uniformOn (polyModSet m : Set (Polynomial (ZMod 2))))
    (hσ_unif : ∀ r,
      MeasureTheory.Measure.map (σ r) μ =
        ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    (h_indep_pair : ∀ r, ProbabilityTheory.IndepFun (q r) (σ r) μ)
    (h_indep : ProbabilityTheory.iIndepFun (fun r ω ↦ (q r ω, σ r ω)) μ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ≤ μ.real {ω |
      NumberTheory.BracketingCover.starDiscrepancy
        (randomKorobovUnion m p (fun r ↦ q r ω) (fun r ↦ σ r ω)) ≤
        dickPillichshammerConst *
          ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2 -
            Real.log (1 - δ)) / ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ)} :=
  (starDiscrepancy_randomKorobovUnion_prob_ge hp_irr hp_deg hq_meas hσ_meas hq_unif hσ_unif
    h_indep_pair h_indep hδ0 hδ1).trans (measureReal_mono (fun _ hω ↦ hω.2) (measure_ne_top μ _))

/-- High-probability star-discrepancy bound on the canonical uniform sample space
`randomKorobovSampleMeasure m s`: for any irreducible polynomial $p \in \mathbb{Z}_2[x]$ of degree
$m$ and any $\delta \in (0, 1)$, with probability at least $\delta$ the $2^{2m}$-point multiset
union $P \subseteq \mathbb{Q}_{2^m}^s$ satisfies
$D^*_{2^{2m}}(P) \le C_{\mathrm{DP}} \frac{s(\log(2 N) + 1) + \log 2 - \log(1 - \delta)}{N^{1/2}}$
at $N = 2^{2m}$. -/
theorem thm1_randomKorobovUnion {m s : ℕ} {p : Polynomial (ZMod 2)}
    (hp_irr : Irreducible p) (hp_deg : p.natDegree = m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ≤ (randomKorobovSampleMeasure m s).real {ω |
      (∀ idx,
        randomKorobovUnion m p (fun r ↦ (ω r).1) (fun r ↦ (ω r).2) idx ∈ dyadicGridCube m s) ∧
      NumberTheory.BracketingCover.starDiscrepancy
        (randomKorobovUnion m p (fun r ↦ (ω r).1) (fun r ↦ (ω r).2)) ≤
        dickPillichshammerConst *
          ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2 -
            Real.log (1 - δ)) / ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ)} := by
  let μ₁ := ProbabilityTheory.uniformOn (polyModSet m : Set (Polynomial (ZMod 2)))
  let μ₂ := ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ))
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_uniformOn_polyModSet m
  have : IsProbabilityMeasure μ₂ := isProbabilityMeasure_uniformOn_dyadicGridCube m s
  have hq_meas : ∀ r : Fin (2 ^ m),
      Measurable (fun ω : Fin (2 ^ m) → Polynomial (ZMod 2) × (Fin s → ℝ) ↦ (ω r).1) :=
    fun r ↦ measurable_fst.comp (measurable_pi_apply r)
  have hσ_meas : ∀ r : Fin (2 ^ m),
      Measurable (fun ω : Fin (2 ^ m) → Polynomial (ZMod 2) × (Fin s → ℝ) ↦ (ω r).2) :=
    fun r ↦ measurable_snd.comp (measurable_pi_apply r)
  have heval : ∀ r : Fin (2 ^ m),
      MeasurePreserving (Function.eval r) (randomKorobovSampleMeasure m s) (μ₁.prod μ₂) :=
    fun r ↦ by
      rw [randomKorobovSampleMeasure_def]
      exact measurePreserving_eval (fun _ : Fin (2 ^ m) ↦ μ₁.prod μ₂) r
  have hq_unif : ∀ r : Fin (2 ^ m),
      Measure.map (fun ω ↦ (ω r).1) (randomKorobovSampleMeasure m s) = μ₁ := fun r ↦ by
    have hcomp : (fun ω : Fin (2 ^ m) → Polynomial (ZMod 2) × (Fin s → ℝ) ↦ (ω r).1) =
        Prod.fst ∘ Function.eval r := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply r), (heval r).map_eq,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hσ_unif : ∀ r : Fin (2 ^ m),
      Measure.map (fun ω ↦ (ω r).2) (randomKorobovSampleMeasure m s) = μ₂ := fun r ↦ by
    have hcomp : (fun ω : Fin (2 ^ m) → Polynomial (ZMod 2) × (Fin s → ℝ) ↦ (ω r).2) =
        Prod.snd ∘ Function.eval r := rfl
    rw [hcomp, ← Measure.map_map measurable_snd (measurable_pi_apply r), (heval r).map_eq,
      Measure.map_snd_prod, measure_univ, one_smul]
  have h_pair : ∀ r : Fin (2 ^ m), ProbabilityTheory.IndepFun
      (fun ω ↦ (ω r).1) (fun ω ↦ (ω r).2) (randomKorobovSampleMeasure m s) := fun r ↦ by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hq_meas r).aemeasurable (hσ_meas r).aemeasurable,
      hq_unif r, hσ_unif r]
    exact (heval r).map_eq
  have h_steps : ProbabilityTheory.iIndepFun
      (fun (r : Fin (2 ^ m)) (ω : Fin (2 ^ m) → Polynomial (ZMod 2) × (Fin s → ℝ)) ↦
        ((ω r).1, (ω r).2)) (randomKorobovSampleMeasure m s) := by
    rw [randomKorobovSampleMeasure_def]
    exact iIndepFun_pi (X := fun _ z ↦ z) fun _ ↦ measurable_id.aemeasurable
  exact starDiscrepancy_randomKorobovUnion_prob_ge hp_irr hp_deg hq_meas hσ_meas
    hq_unif hσ_unif h_pair h_steps hδ0 hδ1

/-- Companion canonical-sample-space bound for the star-discrepancy event alone. -/
theorem thm1_randomKorobovUnion_starDiscrepancy_le {m s : ℕ} {p : Polynomial (ZMod 2)}
    (hp_irr : Irreducible p) (hp_deg : p.natDegree = m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ≤ (randomKorobovSampleMeasure m s).real {ω |
      NumberTheory.BracketingCover.starDiscrepancy
        (randomKorobovUnion m p (fun r ↦ (ω r).1) (fun r ↦ (ω r).2)) ≤
        dickPillichshammerConst *
          ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2 -
            Real.log (1 - δ)) / ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ)} :=
  (thm1_randomKorobovUnion hp_irr hp_deg hδ0 hδ1).trans
    (measureReal_mono (fun _ hω ↦ hω.2) (measure_ne_top _ _))

/-- Certified numerical corollary of `thm1_randomKorobovUnion` with explicit leading constant
`1.724` (`dickPillichshammerConst < 1.724`). -/
theorem thm1_randomKorobovUnion_decimal {m s : ℕ} {p : Polynomial (ZMod 2)}
    (hp_irr : Irreducible p) (hp_deg : p.natDegree = m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ≤ (randomKorobovSampleMeasure m s).real {ω |
      (∀ idx,
        randomKorobovUnion m p (fun r ↦ (ω r).1) (fun r ↦ (ω r).2) idx ∈ dyadicGridCube m s) ∧
      NumberTheory.BracketingCover.starDiscrepancy
        (randomKorobovUnion m p (fun r ↦ (ω r).1) (fun r ↦ (ω r).2)) ≤
        (1.724 : ℝ) *
          ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2 -
            Real.log (1 - δ)) / ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ)} := by
  refine (thm1_randomKorobovUnion hp_irr hp_deg hδ0 hδ1).trans
    (measureReal_mono (fun ω hω ↦ ⟨hω.1, hω.2.trans ?_⟩) (measure_ne_top _ _))
  have h1_le_2N : (1 : ℝ) ≤ 2 * ((2 ^ (2 * m) : ℕ) : ℝ) := by
    have hr : (1 : ℝ) ≤ ((2 ^ (2 * m) : ℕ) : ℝ) :=
      Nat.one_le_cast.mpr (Nat.one_le_pow _ _ (by norm_num))
    linarith
  have hlog2N : 0 ≤ Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) := Real.log_nonneg h1_le_2N
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1δ : Real.log (1 - δ) < 0 := Real.log_neg (by linarith) (by linarith)
  have hterm_nn : 0 ≤ (s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) :=
    mul_nonneg (Nat.cast_nonneg s) (by linarith)
  have hc_le : dickPillichshammerConst ≤ (1.724 : ℝ) := by
    linarith [dickPillichshammerConst_bounds.2]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (by linarith)) (by positivity)

/-- Concrete non-degenerate intended-domain witness for `thm1_randomKorobovUnion` at $m = 2$,
$s = 2$, $p(x) = x^2 + x + 1 \in \mathbb{Z}_2[x]$, and $\delta = 1/2$. -/
theorem thm1_intended_domain_witness :
    let p : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
    Irreducible p ∧ p.natDegree = 2 ∧ ((0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1) ∧
      (1 / 2 : ℝ) ≤ (randomKorobovSampleMeasure 2 2).real {ω |
        (∀ idx,
          randomKorobovUnion 2 p (fun r ↦ (ω r).1) (fun r ↦ (ω r).2) idx ∈ dyadicGridCube 2 2) ∧
        NumberTheory.BracketingCover.starDiscrepancy
          (randomKorobovUnion 2 p (fun r ↦ (ω r).1) (fun r ↦ (ω r).2)) ≤
          dickPillichshammerConst *
            ((2 : ℝ) * (Real.log (2 * ((2 ^ (2 * 2) : ℕ) : ℝ)) + 1) + Real.log 2 -
              Real.log (1 - 1 / 2)) / ((2 ^ (2 * 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ)} :=
  ⟨irreducible_X_sq_add_X_add_one, natDegree_X_sq_add_X_add_one, ⟨by norm_num, by norm_num⟩,
    thm1_randomKorobovUnion irreducible_X_sq_add_X_add_one natDegree_X_sq_add_X_add_one
      (by norm_num) (by norm_num)⟩

/-! ### 5. Finite Candidate Existence and Polynomial-in-Dimension Inverse Star Discrepancy -/

private lemma randomKorobovSampleMeasure_candidates_eq_one (m s : ℕ) :
    randomKorobovSampleMeasure m s
      {ω | ∀ r, (ω r).1 ∈ polyModSet m ∧ (ω r).2 ∈ dyadicGridCube m s} = 1 := by
  let S : Set (Polynomial (ZMod 2) × (Fin s → ℝ)) :=
    (polyModSet m : Set (Polynomial (ZMod 2))) ×ˢ (dyadicGridCube m s : Set (Fin s → ℝ))
  have hset : {ω : Fin (2 ^ m) → Polynomial (ZMod 2) × (Fin s → ℝ) |
      ∀ r, (ω r).1 ∈ polyModSet m ∧ (ω r).2 ∈ dyadicGridCube m s} =
      Set.pi Set.univ fun _ : Fin (2 ^ m) ↦ S := by ext ω; simp [S]
  have h1 : ProbabilityTheory.uniformOn (polyModSet m : Set (Polynomial (ZMod 2)))
      (polyModSet m : Set (Polynomial (ZMod 2))) = 1 :=
    ProbabilityTheory.uniformOn_self (polyModSet m).finite_toSet
      (Finset.coe_nonempty.mpr (polyModSet_nonempty m))
  have h2 : ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ))
      (dyadicGridCube m s : Set (Fin s → ℝ)) = 1 :=
    ProbabilityTheory.uniformOn_self (dyadicGridCube m s).finite_toSet
      (Finset.coe_nonempty.mpr (dyadicGridCube_nonempty m s))
  rw [hset, randomKorobovSampleMeasure_def, Measure.pi_pi]
  exact Finset.prod_eq_one fun _ _ ↦ by dsimp only [S]; rw [Measure.prod_prod, h1, h2, mul_one]

/-- Deterministic existence within the finite candidate family $G_m^{2^m} \times
(\mathbb{Q}_{2^m}^s)^{2^m}$: for every irreducible polynomial $p \in \mathbb{Z}_2[x]$ of degree $m$
and every $\delta \in (0, 1)$, there exist generators $q_r \in G_m$ and digital shifts
$\bm{\sigma}_r \in \mathbb{Q}_{2^m}^s$ whose $2^{2m}$-point multiset union satisfies the
star-discrepancy bound. -/
theorem exists_randomKorobovUnion_starDiscrepancy_le {m s : ℕ} {p : Polynomial (ZMod 2)}
    (hp_irr : Irreducible p) (hp_deg : p.natDegree = m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (q : Fin (2 ^ m) → Polynomial (ZMod 2)) (σ : Fin (2 ^ m) → Fin s → ℝ),
      (∀ r, q r ∈ polyModSet m) ∧ (∀ r, σ r ∈ dyadicGridCube m s) ∧
      (∀ idx, randomKorobovUnion m p q σ idx ∈ dyadicGridCube m s) ∧
      NumberTheory.BracketingCover.starDiscrepancy (randomKorobovUnion m p q σ) ≤
        dickPillichshammerConst *
          ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2 -
            Real.log (1 - δ)) / ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
  let C := {ω : Fin (2 ^ m) → Polynomial (ZMod 2) × (Fin s → ℝ) |
    ∀ r, (ω r).1 ∈ polyModSet m ∧ (ω r).2 ∈ dyadicGridCube m s}
  let G := {ω : Fin (2 ^ m) → Polynomial (ZMod 2) × (Fin s → ℝ) |
    (∀ idx,
      randomKorobovUnion m p (fun r ↦ (ω r).1) (fun r ↦ (ω r).2) idx ∈ dyadicGridCube m s) ∧
    NumberTheory.BracketingCover.starDiscrepancy
      (randomKorobovUnion m p (fun r ↦ (ω r).1) (fun r ↦ (ω r).2)) ≤
      dickPillichshammerConst *
        ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2 -
          Real.log (1 - δ)) / ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ)}
  have hC_meas : MeasurableSet C := by
    have hC_eq : C = ⋂ r : Fin (2 ^ m),
        ((fun ω : Fin (2 ^ m) → Polynomial (ZMod 2) × (Fin s → ℝ) ↦ (ω r).1) ⁻¹'
          (polyModSet m : Set _)) ∩
        ((fun ω : Fin (2 ^ m) → Polynomial (ZMod 2) × (Fin s → ℝ) ↦ (ω r).2) ⁻¹'
          (dyadicGridCube m s : Set _)) := by ext ω; simp [C]
    rw [hC_eq]
    exact MeasurableSet.iInter fun r ↦
      ((measurable_fst.comp (measurable_pi_apply r)) (polyModSet m).measurableSet).inter
        ((measurable_snd.comp (measurable_pi_apply r)) (dyadicGridCube m s).measurableSet)
  have hCc_zero : randomKorobovSampleMeasure m s Cᶜ = 0 :=
    (prob_compl_eq_zero_iff hC_meas).mpr (randomKorobovSampleMeasure_candidates_eq_one m s)
  have hG_pos : 0 < (randomKorobovSampleMeasure m s).real G :=
    hδ0.trans_le (thm1_randomKorobovUnion hp_irr hp_deg hδ0 hδ1)
  have hG_ne : randomKorobovSampleMeasure m s G ≠ 0 := fun h0 ↦ by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hG_pos; exact lt_irrefl 0 hG_pos
  have hne : (G ∩ C).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : G ⊆ Cᶜ := fun ω hω hωC ↦ Set.eq_empty_iff_forall_notMem.mp hemp ω ⟨hω, hωC⟩
    exact hG_ne (measure_mono_null hsub hCc_zero)
  rcases hne with ⟨ω, hωG, hωC⟩
  exact ⟨fun r ↦ (ω r).1, fun r ↦ (ω r).2, fun r ↦ (hωC r).1, fun r ↦ (hωC r).2, hωG.1, hωG.2⟩

private lemma exists_korobovUnion_starDiscrepancy_le_eight_mul {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    {p : Polynomial (ZMod 2)} (hp_irr : Irreducible p) (hp_deg : p.natDegree = m) :
    ∃ (q : Fin (2 ^ m) → Polynomial (ZMod 2)) (σ : Fin (2 ^ m) → Fin s → ℝ),
      (∀ r, q r ∈ polyModSet m) ∧ (∀ r, σ r ∈ dyadicGridCube m s) ∧
      (∀ idx, randomKorobovUnion m p q σ idx ∈ dyadicGridCube m s) ∧
      NumberTheory.BracketingCover.starDiscrepancy (randomKorobovUnion m p q σ) ≤
        8 * (s : ℝ) * (m : ℝ) / (2 : ℝ) ^ m := by
  obtain ⟨q, σ, hq, hσ, hgrid, hdisc⟩ :=
    exists_randomKorobovUnion_starDiscrepancy_le (s := s) hp_irr hp_deg
      (δ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨q, σ, hq, hσ, hgrid, hdisc.trans ?_⟩
  have hden : ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ m := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : ((2 ^ (2 * m) : ℕ) : ℝ) = ((2 : ℝ) ^ m) ^ 2 := by push_cast; rw [mul_comm, pow_mul]
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [hden]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hlog2_lt : Real.log 2 < (7 : ℝ) / 10 := by linarith [Real.log_two_lt_d9]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_half : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
  have hlog_2N : Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) = (2 * (m : ℝ) + 1) * Real.log 2 := by
    have hpow : 2 * ((2 ^ (2 * m) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * m + 1) := by
      push_cast; rw [pow_succ']
    rw [hpow, Real.log_pow]; push_cast; ring
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hs_real : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
  have hnum_lt : (s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) +
      Real.log 2 - Real.log (1 - (1 / 2 : ℝ)) ≤ (45 : ℝ) / 10 * (s : ℝ) * (m : ℝ) := by
    rw [hlog_2N, hlog_half]
    have h1 : (2 * (m : ℝ) + 1) * Real.log 2 + 1 ≤ (14 : ℝ) / 10 * (m : ℝ) + (17 : ℝ) / 10 := by
      nlinarith
    have h2 : 2 * Real.log 2 ≤ (14 : ℝ) / 10 * (s : ℝ) := by nlinarith
    nlinarith
  have hnum_nn : 0 ≤ (s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) +
      Real.log 2 - Real.log (1 - (1 / 2 : ℝ)) := by
    rw [hlog_2N, hlog_half]
    have hpos1 : 0 ≤ (s : ℝ) * ((2 * (m : ℝ) + 1) * Real.log 2 + 1) := by positivity
    linarith
  calc dickPillichshammerConst *
        ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) +
          Real.log 2 - Real.log (1 - (1 / 2 : ℝ)))
      ≤ ((1724 : ℝ) / 1000) * ((45 : ℝ) / 10 * (s : ℝ) * (m : ℝ)) :=
        mul_le_mul dickPillichshammerConst_bounds.2.le hnum_lt hnum_nn (by norm_num)
    _ ≤ 8 * (s : ℝ) * (m : ℝ) := by nlinarith

private lemma nat_cube_le_four_mul_two_pow (m : ℕ) : m ^ 3 ≤ 4 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rcases lt_or_ge m 4 with hm4 | hm4
    · interval_cases m <;> norm_num
    · have hstep : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by
        have hm2 : 4 * m ≤ m ^ 2 := by nlinarith
        have hm3 : 4 * m ^ 2 ≤ m ^ 3 := by nlinarith
        nlinarith
      calc (m + 1) ^ 3 ≤ 2 * m ^ 3 := hstep
        _ ≤ 2 * (4 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (m + 1) := by rw [pow_succ]; ring

/-- Explicit polynomial-size existence within the Korobov union family: for every dimension
$s \ge 1$ and tolerance $\varepsilon \in (0, 1)$, there exist a depth $m \ge 1$ with
$2^{2m} \le \lceil 16384 s^3 \varepsilon^{-3} \rceil$, an irreducible polynomial
$p \in \mathbb{Z}_2[x]$ of degree $m$, generators $q_r \in G_m$, and shifts
$\bm{\sigma}_r \in \mathbb{Q}_{2^m}^s$ whose union has star discrepancy at most $\varepsilon$. -/
theorem exists_randomKorobovUnion_starDiscrepancy_le_eps {s : ℕ} (hs : 1 ≤ s)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (m : ℕ) (p : Polynomial (ZMod 2))
      (q : Fin (2 ^ m) → Polynomial (ZMod 2)) (σ : Fin (2 ^ m) → Fin s → ℝ),
      1 ≤ m ∧ 2 ^ (2 * m) ≤ ⌈16384 * (s : ℝ) ^ 3 * ε⁻¹ ^ 3⌉₊ ∧
      Irreducible p ∧ p.natDegree = m ∧
      (∀ r, q r ∈ polyModSet m) ∧ (∀ r, σ r ∈ dyadicGridCube m s) ∧
      (∀ idx, randomKorobovUnion m p q σ idx ∈ dyadicGridCube m s) ∧
      NumberTheory.BracketingCover.starDiscrepancy (randomKorobovUnion m p q σ) ≤ ε := by
  have hs_real : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
  have hsε_gt_one : 1 < (s : ℝ) / ε := (one_lt_div hε0).mpr (hε1.trans_le hs_real)
  set R : ℝ := Real.sqrt (2048 * ((s : ℝ) / ε) ^ 3)
  have hR_sq : R ^ 2 = 2048 * ((s : ℝ) / ε) ^ 3 := Real.sq_sqrt (by positivity)
  have hR_ge_three : 3 ≤ R := by
    have hpow : (1 : ℝ) ≤ ((s : ℝ) / ε) ^ 3 := one_le_pow₀ hsε_gt_one.le
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  set K : ℕ := ⌈R⌉₊
  have hK_pos : 0 < K := Nat.ceil_pos.mpr (by linarith)
  set m : ℕ := Nat.log 2 K + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 _
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨p, _, hp_irr, hp_deg⟩ := QMC.exists_irreducible_zmod_natDegree 2 m hm
  obtain ⟨q, σ, hq, hσ, hgrid, hdisc⟩ :=
    exists_korobovUnion_starDiscrepancy_le_eight_mul hm hs hp_irr hp_deg
  have hR_lt_2m : R < (2 : ℝ) ^ m :=
    (Nat.le_ceil R).trans_lt (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) K)
  have h2m_le_2K : 2 ^ m ≤ 2 * K := by
    dsimp only [m]; rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hK_pos.ne')
  have hN_le : 2 ^ (2 * m) ≤ ⌈16384 * (s : ℝ) ^ 3 * ε⁻¹ ^ 3⌉₊ := by
    have hK_lt_R1 : (K : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
    have hK_sq : (K : ℝ) ^ 2 < 2 * R ^ 2 := by nlinarith [hR_ge_three]
    have h2m_real : ((2 ^ m : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast h2m_le_2K
    have hN_real : ((2 ^ (2 * m) : ℕ) : ℝ) < 16384 * (s : ℝ) ^ 3 * ε⁻¹ ^ 3 := by
      have hsq_eq : ((2 ^ (2 * m) : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) ^ 2 := by
        push_cast; rw [mul_comm, pow_mul]
      have halg : 8 * R ^ 2 = 16384 * (s : ℝ) ^ 3 * ε⁻¹ ^ 3 := by
        rw [hR_sq, div_eq_mul_inv, mul_pow]; ring
      rw [hsq_eq]; nlinarith
    calc 2 ^ (2 * m) = ⌈((2 ^ (2 * m) : ℕ) : ℝ)⌉₊ := (Nat.ceil_natCast _).symm
      _ ≤ ⌈16384 * (s : ℝ) ^ 3 * ε⁻¹ ^ 3⌉₊ := Nat.ceil_mono hN_real.le
  have hdisc_eps : 8 * (s : ℝ) * (m : ℝ) / (2 : ℝ) ^ m ≤ ε := by
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [div_le_iff₀ h2m_pos]
    have hm3_real : (m : ℝ) ^ 3 ≤ 4 * (2 : ℝ) ^ m := by
      exact_mod_cast nat_cube_le_four_mul_two_pow m
    have hR2_lt : R ^ 2 < ((2 : ℝ) ^ m) ^ 2 := sq_lt_sq' (by linarith) hR_lt_2m
    have hcube_le : (8 * (s : ℝ) * (m : ℝ)) ^ 3 ≤ (ε * (2 : ℝ) ^ m) ^ 3 := by
      have h1 : (8 * (s : ℝ) * (m : ℝ)) ^ 3 ≤ 2048 * (s : ℝ) ^ 3 * (2 : ℝ) ^ m := by
        have hs3 : 0 ≤ (s : ℝ) ^ 3 := by positivity
        nlinarith
      have h2 : 2048 * (s : ℝ) ^ 3 ≤ ε ^ 3 * ((2 : ℝ) ^ m) ^ 2 := by
        have h3 : 2048 * ((s : ℝ) / ε) ^ 3 < ((2 : ℝ) ^ m) ^ 2 := by linarith [hR_sq, hR2_lt]
        have hmul := mul_lt_mul_of_pos_left h3 (by positivity : 0 < ε ^ 3)
        have hcancel : ε ^ 3 * (2048 * ((s : ℝ) / ε) ^ 3) = 2048 * (s : ℝ) ^ 3 := by
          field_simp [hε0.ne']
        linarith
      nlinarith [h2m_pos]
    by_contra hgt
    push Not at hgt
    linarith [pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)]
  exact ⟨m, p, q, σ, hm, hN_le, hp_irr, hp_deg, hq, hσ, hgrid, hdisc.trans hdisc_eps⟩

/-- Unconditional polynomial-in-dimension upper bound on the inverse star discrepancy
$N(\varepsilon, s)$ deduced via multiset unions of digitally shifted Korobov polynomial lattice
point sets: for every $s \ge 1$ and $\varepsilon > 0$,
$n^*_\infty(\varepsilon, s) \le \lceil 16384 s^3 \varepsilon^{-3} \rceil$. -/
theorem invStarDiscrepancy_le_of_korobov_union {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    NumberTheory.BracketingCover.invStarDiscrepancy ε s ≤
      (⌈16384 * (s : ℝ) ^ 3 * ε⁻¹ ^ 3⌉₊ : ℕ∞) := by
  rcases lt_or_ge ε 1 with hε1 | hε1
  · obtain ⟨m, p, q, σ, _, hN_le, _, _, _, _, hgrid, hdisc⟩ :=
      exists_randomKorobovUnion_starDiscrepancy_le_eps hs hε hε1
    have hclosed : ∀ idx, randomKorobovUnion m p q σ idx ∈
        NumberTheory.BracketingCover.closedUnitCube s := fun idx ↦ by
      refine NumberTheory.BracketingCover.mem_closedUnitCube_iff.mpr fun j ↦ ?_
      have hj := mem_Ico_of_mem_dyadicGrid (mem_dyadicGridCube_iff_forall.mp (hgrid idx) j)
      exact ⟨hj.1, hj.2.le⟩
    have hmin : NumberTheory.BracketingCover.minStarDiscrepancy (2 ^ (2 * m)) s ≤ ε :=
      (NumberTheory.BracketingCover.minStarDiscrepancy_le_of_mem_closedUnitCube hclosed).trans hdisc
    exact (NumberTheory.BracketingCover.invStarDiscrepancy_le
      (Nat.one_le_pow _ _ (by norm_num)) hmin).trans (Nat.cast_le.mpr hN_le)
  · rw [NumberTheory.BracketingCover.invStarDiscrepancy_eq_one_of_one_le hε1 s]
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    exact Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (by positivity))

/-- Natural-number `.toNat` companion to `invStarDiscrepancy_le_of_korobov_union`. -/
theorem invStarDiscrepancy_toNat_le_of_korobov_union {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    (NumberTheory.BracketingCover.invStarDiscrepancy ε s).toNat ≤
      ⌈16384 * (s : ℝ) ^ 3 * ε⁻¹ ^ 3⌉₊ :=
  ENat.toNat_le_of_le_natCast (invStarDiscrepancy_le_of_korobov_union hs hε)

end Papers.arxiv_2509_15877
