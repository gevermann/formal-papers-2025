module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Waldemar Hołubowski, Sławomir Kusiński, "On the methods of reduction of some types of
Marczewski-Burstin measurable functions to continuous functions on products of perfect sets",
arXiv:2506.06458 (arXiv:2506.06458v2), https://arxiv.org/abs/2506.06458. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2506_06458.AdditiveFamilies

import Papers.arxiv_2506_06458.EllentuckBase

/-!
# Continuous Reductions for $(s^d)$ and $(v^d)$ Measurable Functions

This module formalizes the continuous-reduction theorems for Marczewski–Burstin measurable
functions on perfect $d$-cubes and Silver $d$-cubes from Sections 1 and 3 of Hołubowski and
Kusiński (`arXiv:2506.06458v2`):

1. **General $\sigma$-discrete open-cover and stagewise continuity engine**:
   `continuousOn_of_stagewise_closed_cover_ediam_le` and
   `exists_subcube_subset_preimage_open_ediam_le` abstract the shared metric $\sigma$-discrete
   refinement and stagewise closed-cover continuity argument across cube families.
2. **Product-wise $(s^d)$ and $(v^d)$ continuous reduction**:
   `exists_perfectCube_subset_continuousOn` (together with its compact subcube refinement
   `exists_perfectCube_subset_continuousOn_of_compact` and full-space specialization
   `exists_perfectCube_continuousOn_of_perfectSpace`) and `exists_silverCube_subset_continuousOn`
   (together with `exists_silverCube_continuousOn`) reduce any $(s^d)$- or $(v^d)$-measurable
   pseudometric-valued map to a continuous map on a refined subcube, uniformly for all
   dimensions $d \le \omega$ (`d : ℕ∞`).
3. **One-dimensional characterization and $\mathbb{R}$ specialization**:
   `isMarczewskiS_one_iff`, `isMarczewskiSMeasurable_one_iff`,
   `isMarczewskiBurstinMeasurable_perfect_iff_forall_perfect_continuousOn`,
   `isMarczewskiSMeasurable_one_iff_forall_perfect_continuousOn`, and
   `isMarczewskiBurstinMeasurable_perfect_real_iff_forall_perfect_continuousOn` identify $(s)$-
   measurability on Polish spaces and $\mathbb{R}$ with restriction-continuity on nonempty
   perfect subsets (noting that Mathlib's `Perfect ∅` is inhabited, so the quantifier restricts
   explicitly to nonempty perfect sets as in the source), accompanied by a discontinuous
   $(s)$-measurable indicator witness.

## Main declarations

- `Papers.arxiv_2506_06458.continuousOn_of_stagewise_closed_cover_ediam_le`,
  `Papers.arxiv_2506_06458.exists_subcube_subset_preimage_open_ediam_le`
- `Papers.arxiv_2506_06458.exists_perfectCube_subset_continuousOn`,
  `Papers.arxiv_2506_06458.exists_perfectCube_continuousOn_of_perfectSpace`,
  `Papers.arxiv_2506_06458.exists_perfectCube_subset_continuousOn_of_compact`,
  `Papers.arxiv_2506_06458.exists_silverCube_subset_continuousOn`,
  `Papers.arxiv_2506_06458.exists_silverCube_continuousOn`
- `Papers.arxiv_2506_06458.isMarczewskiBurstinNull_perfect_iff_isMarczewskiNull`,
  `Papers.arxiv_2506_06458.isMarczewskiS_one_iff`,
  `Papers.arxiv_2506_06458.isMarczewskiSMeasurable_one_iff`,
  `Papers.arxiv_2506_06458.isMarczewskiBurstinMeasurable_perfect_of_forall_perfect_continuousOn`,
  `Papers.arxiv_2506_06458.isMarczewskiBurstinMeasurable_perfect_iff_forall_perfect_continuousOn`,
  `Papers.arxiv_2506_06458.isMarczewskiSMeasurable_one_iff_forall_perfect_continuousOn`,
  `Papers.arxiv_2506_06458.exists_isMarczewskiBurstinMeasurable_perfect_real_not_continuous`,
  and the $\mathbb{R}$ specialization
  `isMarczewskiBurstinMeasurable_perfect_real_iff_forall_perfect_continuousOn`

## Source correspondence

In `continuous_reductions_v2.tex` (`arXiv:2506.06458v2`):
- Section 1 (Theorem 1 at L115–117, citing Aniszczyk–Frankiewicz–Plewik):
  `isMarczewskiBurstinMeasurable_perfect_iff_forall_perfect_continuousOn`,
  `isMarczewskiSMeasurable_one_iff_forall_perfect_continuousOn`,
  `isMarczewskiBurstinMeasurable_perfect_real_iff_forall_perfect_continuousOn`.
- Section 1 & Section 3 (`\label{thm:s-property}`, L123–127, proof L477–527):
  `exists_perfectCube_subset_continuousOn`,
  `exists_perfectCube_continuousOn_of_perfectSpace`,
  `exists_perfectCube_subset_continuousOn_of_compact`.
- Section 1 & Section 3 (`\label{thm:v-property}`, L128–132, proof L529–605):
  `exists_silverCube_subset_continuousOn`, `exists_silverCube_continuousOn`.

## Formalization Notes

None for the declarations in this module.
-/

public section

namespace Papers.arxiv_2506_06458

open Set Filter Function Topology Descriptive
open scoped ENNReal Papers.arxiv_2506_06458

section GeneralMetricReduction

universe u v w

/-- If a subset $Q \subseteq \Omega$ admits, for every stage $n \in \mathbb{N}$, a finite
pairwise disjoint closed cover $\{U_i\}_{i \in \iota}$ such that each $Q \cap U_i$ maps into an
open set of extended diameter at most $1 / (n + 1)$, then $f$ is continuous on $Q$. -/
theorem continuousOn_of_stagewise_closed_cover_ediam_le {Ω : Type u} {Y : Type v}
    [TopologicalSpace Ω] [PseudoMetricSpace Y] {f : Ω → Y} {Q : Set Ω}
    (hcover : ∀ n : ℕ, ∃ (ι : Type w) (_ : Finite ι) (U : ι → Set Ω),
      (∀ i, IsClosed (U i) ∧ ∃ O : Set Y, IsOpen O ∧
        Metric.ediam O ≤ 1 / ((n : ℝ≥0∞) + 1) ∧ Q ∩ U i ⊆ f ⁻¹' O) ∧
      Pairwise (Disjoint on U) ∧ Q ⊆ ⋃ i, U i) :
    ContinuousOn f Q := by
  rw [continuousOn_iff]
  intro x hxQ W hW_open hxW
  obtain ⟨r, hr_pos, hball⟩ := EMetric.mem_nhds_iff.mp (hW_open.mem_nhds hxW)
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hr_pos.ne'
  have hn_lt : 1 / ((n : ℝ≥0∞) + 1) < r := by
    have hle : (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) ≤ (n : ℝ≥0∞)⁻¹ := by
      rw [one_div]
      exact ENNReal.inv_le_inv.mpr (by simp)
    exact lt_of_le_of_lt hle hn
  obtain ⟨ι, _, U, hU_prop, hU_disj, hQ_cov⟩ := hcover n
  obtain ⟨i, V, hV_open, hxV, hQV⟩ :=
    exists_isOpen_inter_subset_of_finite_disjoint_isClosed_cover
      (fun j ↦ (hU_prop j).1) hU_disj hQ_cov hxQ
  obtain ⟨O, -, hO_diam, hQO⟩ := (hU_prop i).2
  refine ⟨V, hV_open, hxV, fun y ⟨hyV, hyQ⟩ ↦ ?_⟩
  have hfxO : f x ∈ O := hQO ⟨hxQ, hQV ⟨hxQ, hxV⟩⟩
  have hfyO : f y ∈ O := hQO ⟨hyQ, hQV ⟨hyQ, hyV⟩⟩
  have hdist : edist (f y) (f x) < r :=
    (Metric.edist_le_ediam_of_mem hfyO hfxO).trans_lt (hO_diam.trans_lt hn_lt)
  exact hball hdist

/-- Given a Marczewski–Burstin family $\mathcal{F}$ whose subcube-relative null sets are closed
under countable unions and pairwise disjoint $\mathcal{F}$-additive unions, every
$\mathcal{F}$-measurable map $f : \Omega \to Y$ into a pseudometric space maps some refined member
$R \in \mathcal{F}$ inside $S$ into an open set of extended diameter at most $\varepsilon$. -/
theorem exists_subcube_subset_preimage_open_ediam_le {Ω : Type u} {Y : Type v}
    [PseudoMetricSpace Y] {ℱ : Set (Set Ω)} {f : Ω → Y}
    (hf : IsMarczewskiBurstinMeasurable ℱ f)
    {S : Set Ω} (hS : S ∈ ℱ) (hne : ∀ R ∈ ℱ, R ⊆ S → R.Nonempty)
    (hUnion : ∀ B : ℕ → Set Ω,
      (∀ n, IsMarczewskiBurstinNull {R ∈ ℱ | R ⊆ S} (B n)) →
      IsMarczewskiBurstinNull {R ∈ ℱ | R ⊆ S} (⋃ n, B n))
    (hAdd : ∀ {I : Type v} (A : I → Set Ω),
      Pairwise (Disjoint on A) →
      (∀ i, IsMarczewskiBurstinNull {R ∈ ℱ | R ⊆ S} (A i)) →
      IsBurstinAdditive ℱ A →
      IsMarczewskiBurstinNull {R ∈ ℱ | R ⊆ S} (⋃ i, A i))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R ∈ ℱ, R ⊆ S ∧ ∃ O : Set Y, IsOpen O ∧ Metric.ediam O ≤ ε ∧ R ⊆ f ⁻¹' O := by
  obtain ⟨𝒰, h𝒰_disc, h𝒰_prop, h𝒰_cov⟩ := exists_sigmaDiscrete_open_cover_ediam_le (Y := Y) hε
  by_contra hno
  push Not at hno
  have hNull_O : ∀ n : ℕ, ∀ O ∈ 𝒰 n, IsMarczewskiBurstinNull {R ∈ ℱ | R ⊆ S} (f ⁻¹' O) := by
    intro n O hO
    rw [isMarczewskiBurstinNull_subcubes_iff]
    intro Q hQ hQS
    have hfO : IsMarczewskiBurstin ℱ (f ⁻¹' O) :=
      (isMarczewskiBurstinMeasurable_iff.mp hf) O (h𝒰_prop n O hO).1
    obtain ⟨R, hR, hRQ, hsub | hdisj⟩ :=
      (isMarczewskiBurstin_iff_subset_or_disjoint.mp hfO) Q hQ
    · exact False.elim
        (hno R hR (hRQ.trans hQS) O (h𝒰_prop n O hO).1 (h𝒰_prop n O hO).2 hsub)
    · exact ⟨R, hR, hRQ, hdisj⟩
  have hNull_stage : ∀ n : ℕ, IsMarczewskiBurstinNull {R ∈ ℱ | R ⊆ S} (f ⁻¹' (⋃₀ 𝒰 n)) := by
    intro n
    let A : ↥(𝒰 n) → Set Ω := fun O ↦ f ⁻¹' O.1
    have hA_disj : Pairwise (Disjoint on A) := fun O₁ O₂ hne_O ↦
      ((h𝒰_disc n).pairwiseDisjoint O₁.2 O₂.2 fun h ↦ hne_O (Subtype.ext h)).preimage f
    have hA_null : ∀ O : ↥(𝒰 n), IsMarczewskiBurstinNull {R ∈ ℱ | R ⊆ S} (A O) :=
      fun O ↦ hNull_O n O.1 O.2
    have hA_add : IsBurstinAdditive ℱ A := by
      rw [isBurstinAdditive_iff]
      intro J
      have hEq : (⋃ O ∈ J, A O) = f ⁻¹' (⋃ O ∈ J, O.1) := by ext x; simp [A]
      rw [hEq]
      exact (isMarczewskiBurstinMeasurable_iff.mp hf) _
        (isOpen_biUnion fun O _ ↦ (h𝒰_prop n O.1 O.2).1)
    have hEq_n : (⋃ O : ↥(𝒰 n), A O) = f ⁻¹' (⋃₀ 𝒰 n) := by ext x; simp [A]
    simpa only [hEq_n] using hAdd A hA_disj hA_null hA_add
  have hNull_univ : IsMarczewskiBurstinNull {R ∈ ℱ | R ⊆ S} Set.univ := by
    have hEq_univ : (⋃ n : ℕ, f ⁻¹' (⋃₀ 𝒰 n)) = Set.univ := by
      rw [← preimage_iUnion, h𝒰_cov, preimage_univ]
    simpa only [hEq_univ] using hUnion (fun n ↦ f ⁻¹' (⋃₀ 𝒰 n)) hNull_stage
  obtain ⟨R, hR, hRS, hR_disj⟩ :=
    (isMarczewskiBurstinNull_subcubes_iff.mp hNull_univ) S hS Subset.rfl
  obtain ⟨x, hxR⟩ := hne R hR hRS
  exact Set.disjoint_left.mp hR_disj hxR (mem_univ x)

end GeneralMetricReduction

section ProductContinuousReductions

universe u v

/-- Every $(s^d)$-measurable function from a countable product of Polish spaces into a
pseudometric space becomes continuous when restricted to a suitable perfect $d$-cube
$Q \subseteq P$ inside any prescribed perfect $d$-cube $P$. -/
theorem exists_perfectCube_subset_continuousOn {d : ℕ∞} {X : CubeIdx d → Type u}
    [∀ m, TopologicalSpace (X m)] [∀ m, PolishSpace (X m)]
    {Y : Type v} [PseudoMetricSpace Y] {f : (∀ m, X m) → Y}
    (hf : IsMarczewskiSMeasurable f) {P : Set (∀ m, X m)} (hP : P ∈ perfectCubes d X) :
    ∃ Q ∈ perfectCubes d X, Q ⊆ P ∧ ContinuousOn f Q := by
  let Φ : ℕ → Set (∀ m, X m) → Prop := fun n U ↦
    ∃ O : Set Y, IsOpen O ∧ Metric.ediam O ≤ 1 / ((n : ℝ≥0∞) + 1) ∧ U ⊆ f ⁻¹' O
  have hΦ_mono : ∀ n {U V}, V ⊆ U → Φ n U → Φ n V :=
    fun _ _ _ hVU ⟨O, hO_open, hO_diam, hUO⟩ ↦ ⟨O, hO_open, hO_diam, hVU.trans hUO⟩
  have hΦ_dense : ∀ n S, S ∈ perfectCubes d X → S ⊆ P →
      ∃ R ∈ perfectCubes d X, R ⊆ S ∧ Φ n R := by
    intro n S hS _
    have hε : (0 : ℝ≥0∞) < 1 / ((n : ℝ≥0∞) + 1) :=
      ENNReal.div_pos one_ne_zero
        (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
    exact exists_subcube_subset_preimage_open_ediam_le hf hS
      (fun R hR _ ↦ (mem_perfectCubes_iff.mp hR).nonempty)
      (fun _ hB ↦ IsMarczewskiSNull.subcubes_iUnion hB)
      (fun _ hdisj hNull hadd ↦
        isMarczewskiSNull_subcubes_iUnion_of_disjoint_s_additive hdisj hNull hadd)
      hε
  obtain ⟨Q, hQ, hQP, hcov⟩ := perfectCube_fusion hP hΦ_mono hΦ_dense
  refine ⟨Q, hQ, hQP, continuousOn_of_stagewise_closed_cover_ediam_le fun n ↦ ?_⟩
  obtain ⟨ι, _, U, hU, hU_disj, hQ_cov⟩ := hcov n
  refine ⟨ι, inferInstance, U, fun i ↦ ⟨(hU i).2.2.1, ?_⟩, hU_disj, hQ_cov⟩
  obtain ⟨O, hO_open, hO_diam, hUO⟩ := (hU i).2.2.2
  exact ⟨O, hO_open, hO_diam, inter_subset_right.trans hUO⟩

/-- Full-space specialization of `exists_perfectCube_subset_continuousOn` when every factor space
is nonempty and dense in itself (`PerfectSpace`). -/
theorem exists_perfectCube_continuousOn_of_perfectSpace {d : ℕ∞} {X : CubeIdx d → Type u}
    [∀ m, TopologicalSpace (X m)] [∀ m, PolishSpace (X m)]
    [∀ m, PerfectSpace (X m)] [∀ m, Nonempty (X m)]
    {Y : Type v} [PseudoMetricSpace Y] {f : (∀ m, X m) → Y}
    (hf : IsMarczewskiSMeasurable f) :
    ∃ Q ∈ perfectCubes d X, ContinuousOn f Q := by
  obtain ⟨Q, hQ, -, hcont⟩ := exists_perfectCube_subset_continuousOn hf
    (mem_perfectCubes_iff.mpr (isPerfectCube_univ (d := d) (X := X)))
  exact ⟨Q, hQ, hcont⟩

/-- Compact subcube refinement of `exists_perfectCube_subset_continuousOn`: inside any perfect
$d$-cube $P$, an $(s^d)$-measurable function into a pseudometric space restricts continuously to a
compact perfect $d$-cube $Q \subseteq P$. -/
theorem exists_perfectCube_subset_continuousOn_of_compact {d : ℕ∞} {X : CubeIdx d → Type u}
    [∀ m, TopologicalSpace (X m)] [∀ m, PolishSpace (X m)]
    {Y : Type v} [PseudoMetricSpace Y] {f : (∀ m, X m) → Y}
    (hf : IsMarczewskiSMeasurable f) {P : Set (∀ m, X m)} (hP : P ∈ perfectCubes d X) :
    ∃ Q ∈ perfectCubes d X, Q ⊆ P ∧ IsCompact Q ∧ ContinuousOn f Q := by
  let _ := fun m ↦ TopologicalSpace.upgradeIsCompletelyMetrizable (X m)
  obtain ⟨Q, hQ, hQP, hcont⟩ := exists_perfectCube_subset_continuousOn hf hP
  rcases isPerfectCube_iff.mp (mem_perfectCubes_iff.mp hQ) with ⟨F, hF, rfl⟩
  choose K hK using fun m ↦
    exists_isCompact_perfect_nonempty_ediam_le (hF m).1 (hF m).2 (one_pos : (0 : ℝ≥0∞) < 1)
  let K₀ : Set (∀ m, X m) := Set.univ.pi K
  have hK₀_sub : K₀ ⊆ Set.univ.pi F := Set.pi_mono fun m _ ↦ (hK m).1
  refine ⟨K₀, mem_perfectCubes_iff.mpr
    (isPerfectCube_iff.mpr ⟨K, fun m ↦ ⟨(hK m).2.2.1, (hK m).2.2.2.1⟩, rfl⟩),
    hK₀_sub.trans hQP, isCompact_univ_pi fun m ↦ (hK m).2.1, hcont.mono hK₀_sub⟩

/-- Every $(v^d)$-measurable function from $(2^\omega)^d$ into a pseudometric space becomes
continuous when restricted to a suitable Silver $d$-cube $Q \subseteq P$ inside any prescribed
Silver $d$-cube $P$. -/
theorem exists_silverCube_subset_continuousOn {d : ℕ∞}
    {Y : Type v} [PseudoMetricSpace Y] {f : (CubeIdx d → (ℕ → Bool)) → Y}
    (hf : IsMarczewskiVMeasurable f) {P : Set (CubeIdx d → (ℕ → Bool))}
    (hP : P ∈ silverCubes d) :
    ∃ Q ∈ silverCubes d, Q ⊆ P ∧ ContinuousOn f Q := by
  let Φ : ℕ → Set (CubeIdx d → (ℕ → Bool)) → Prop := fun n U ↦
    ∃ O : Set Y, IsOpen O ∧ Metric.ediam O ≤ 1 / ((n : ℝ≥0∞) + 1) ∧ U ⊆ f ⁻¹' O
  have hΦ_mono : ∀ n {U V}, V ⊆ U → Φ n U → Φ n V :=
    fun _ _ _ hVU ⟨O, hO_open, hO_diam, hUO⟩ ↦ ⟨O, hO_open, hO_diam, hVU.trans hUO⟩
  have hΦ_dense : ∀ n S, S ∈ silverCubes d → S ⊆ P →
      ∃ R ∈ silverCubes d, R ⊆ S ∧ Φ n R := by
    intro n S hS _
    have hε : (0 : ℝ≥0∞) < 1 / ((n : ℝ≥0∞) + 1) :=
      ENNReal.div_pos one_ne_zero
        (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
    exact exists_subcube_subset_preimage_open_ediam_le hf hS
      (fun R hR _ ↦ (mem_silverCubes_iff.mp hR).nonempty)
      (fun _ hB ↦ IsMarczewskiVNull.subcubes_iUnion hB)
      (fun _ hdisj hNull hadd ↦
        isMarczewskiVNull_subcubes_iUnion_of_disjoint_v_additive hdisj hNull hadd)
      hε
  obtain ⟨Q, hQ, hQP, hcov⟩ := silverCube_fusion hP hΦ_mono hΦ_dense
  refine ⟨Q, hQ, hQP, continuousOn_of_stagewise_closed_cover_ediam_le fun n ↦ ?_⟩
  obtain ⟨ι, _, U, hU, hU_disj, hQ_cov⟩ := hcov n
  refine ⟨ι, inferInstance, U, fun i ↦ ⟨(hU i).2.2.1, ?_⟩, hU_disj, hQ_cov⟩
  obtain ⟨O, hO_open, hO_diam, hUO⟩ := (hU i).2.2.2
  exact ⟨O, hO_open, hO_diam, inter_subset_right.trans hUO⟩

/-- Full-space specialization of `exists_silverCube_subset_continuousOn` yielding a Silver
$d$-cube on which a $(v^d)$-measurable function is continuous. -/
theorem exists_silverCube_continuousOn {d : ℕ∞}
    {Y : Type v} [PseudoMetricSpace Y] {f : (CubeIdx d → (ℕ → Bool)) → Y}
    (hf : IsMarczewskiVMeasurable f) :
    ∃ Q ∈ silverCubes d, ContinuousOn f Q := by
  obtain ⟨Q, hQ, -, hcont⟩ :=
    exists_silverCube_subset_continuousOn hf (mem_silverCubes_iff.mpr (isSilverCube_univ d))
  exact ⟨Q, hQ, hcont⟩

end ProductContinuousReductions

section OneDimensionalCharacterization

universe u v

/-- Equivalence between Marczewski–Burstin nullity for the family of nonempty perfect subsets
and `Descriptive.IsMarczewskiNull`. -/
theorem isMarczewskiBurstinNull_perfect_iff_isMarczewskiNull
    {X : Type u} [TopologicalSpace X] {A : Set X} :
    IsMarczewskiBurstinNull {P : Set X | Perfect P ∧ P.Nonempty} A ↔
      Descriptive.IsMarczewskiNull A := by
  rw [isMarczewskiBurstinNull_iff_disjoint, Descriptive.isMarczewskiNull_iff]
  exact ⟨fun h P hP hne ↦ by
      obtain ⟨Q, ⟨hQ_perf, hQ_ne⟩, hQP, hD⟩ := h P ⟨hP, hne⟩
      exact ⟨Q, hQP, hQ_perf, hQ_ne, hD⟩,
    fun h P ⟨hP, hne⟩ ↦ by
      obtain ⟨Q, hQP, hQ_perf, hQ_ne, hD⟩ := h hP hne
      exact ⟨Q, ⟨hQ_perf, hQ_ne⟩, hQP, hD⟩⟩

/-- Equivalence between `IsMarczewskiS` at dimension $d = 1$ (transferred along
`Homeomorph.funUnique`) and the Marczewski–Burstin $(s)$-algebra generated by nonempty perfect
subsets of $X$. -/
theorem isMarczewskiS_one_iff {X : Type u} [TopologicalSpace X] {A : Set X} :
    IsMarczewskiS (d := 1) (X := fun _ ↦ X)
      (Homeomorph.funUnique (CubeIdx 1) X ⁻¹' A) ↔
    IsMarczewskiBurstin {P : Set X | Perfect P ∧ P.Nonempty} A := by
  let e : (CubeIdx 1 → X) ≃ₜ X := Homeomorph.funUnique (CubeIdx 1) X
  rw [isMarczewskiS_iff_subset_or_disjoint, isMarczewskiBurstin_iff_subset_or_disjoint]
  let i0 : CubeIdx 1 := default
  have huniq : ∀ m : CubeIdx 1, m = i0 := fun m ↦ Subsingleton.elim m i0
  constructor
  · rintro h P ⟨hP, hne⟩
    let P' : Set (CubeIdx 1 → X) := Set.univ.pi fun _ ↦ P
    have hP' : P' ∈ perfectCubes 1 (fun _ ↦ X) :=
      mem_perfectCubes_iff.mpr (isPerfectCube_iff.mpr ⟨fun _ ↦ P, fun _ ↦ ⟨hP, hne⟩, rfl⟩)
    obtain ⟨Q', hQ', hQ'P, hSD⟩ := h P' hP'
    obtain ⟨G, hG, rfl⟩ := isPerfectCube_iff.mp (mem_perfectCubes_iff.mp hQ')
    refine ⟨G i0, hG i0, fun x hx ↦ ?_, ?_⟩
    · have hx' : (fun _ : CubeIdx 1 ↦ x) ∈ Set.univ.pi G := fun m _ ↦ (huniq m) ▸ hx
      exact (hQ'P hx') i0 (mem_univ i0)
    · rcases hSD with hsub | hdisj
      · refine Or.inl fun x hx ↦ ?_
        have hx' : (fun _ : CubeIdx 1 ↦ x) ∈ Set.univ.pi G := fun m _ ↦ (huniq m) ▸ hx
        simpa [e] using hsub hx'
      · refine Or.inr (disjoint_left.mpr fun x hx hxA ↦ ?_)
        have hx' : (fun _ : CubeIdx 1 ↦ x) ∈ Set.univ.pi G := fun m _ ↦ (huniq m) ▸ hx
        exact disjoint_left.mp hdisj hx' (by simpa [e] using hxA)
  · intro h P' hP'
    obtain ⟨F, hF, rfl⟩ := isPerfectCube_iff.mp (mem_perfectCubes_iff.mp hP')
    obtain ⟨Q, ⟨hQ_perf, hQ_ne⟩, hQP, hSD⟩ := h (F i0) (hF i0)
    refine ⟨Set.univ.pi fun _ ↦ Q,
      mem_perfectCubes_iff.mpr (isPerfectCube_iff.mpr ⟨fun _ ↦ Q, fun _ ↦ ⟨hQ_perf, hQ_ne⟩, rfl⟩),
      fun f hf m _ ↦ ?_, ?_⟩
    · rw [huniq m]
      exact hQP (hf i0 (mem_univ i0))
    · rcases hSD with hsub | hdisj
      · exact Or.inl fun f hf ↦ by simpa [e] using hsub (hf i0 (mem_univ i0))
      · refine Or.inr (disjoint_left.mpr fun f hf hfA ↦ ?_)
        exact disjoint_left.mp hdisj (hf i0 (mem_univ i0)) (by simpa [e] using hfA)

/-- Equivalence between $(s^1)$-measurability of `f ∘ Homeomorph.funUnique (CubeIdx 1) X` and
$(s)$-measurability of `f` on $X$. -/
theorem isMarczewskiSMeasurable_one_iff {X : Type u} [TopologicalSpace X]
    {Y : Type v} [TopologicalSpace Y] {f : X → Y} :
    IsMarczewskiSMeasurable (d := 1) (X := fun _ ↦ X)
      (f ∘ Homeomorph.funUnique (CubeIdx 1) X) ↔
    IsMarczewskiBurstinMeasurable {P : Set X | Perfect P ∧ P.Nonempty} f := by
  rw [isMarczewskiSMeasurable_iff, isMarczewskiBurstinMeasurable_iff]
  refine forall₂_congr fun U _ ↦ ?_
  rw [Set.preimage_comp]
  exact isMarczewskiS_one_iff

/-- In any regular topological space $X$, if every nonempty perfect subset $P \subseteq X$
contains a nonempty perfect subset $Q \subseteq P$ on which $f$ is continuous, then $f$ is
$(s)$-measurable. -/
theorem isMarczewskiBurstinMeasurable_perfect_of_forall_perfect_continuousOn
    {X : Type u} [TopologicalSpace X] [RegularSpace X]
    {Y : Type v} [TopologicalSpace Y] {f : X → Y}
    (hf : ∀ P : Set X, Perfect P → P.Nonempty →
      ∃ Q ⊆ P, Perfect Q ∧ Q.Nonempty ∧ ContinuousOn f Q) :
    IsMarczewskiBurstinMeasurable {P : Set X | Perfect P ∧ P.Nonempty} f := by
  rw [isMarczewskiBurstinMeasurable_iff]
  intro U hU_open
  rw [isMarczewskiBurstin_iff_subset_or_disjoint]
  rintro P ⟨hP_perf, hP_ne⟩
  obtain ⟨Q, hQP, hQ_perf, hQ_ne, hfQ⟩ := hf P hP_perf hP_ne
  by_cases hInt : (Q ∩ f ⁻¹' U).Nonempty
  · obtain ⟨x, hxQ, hxU⟩ := hInt
    have hnhds : f ⁻¹' U ∈ 𝓝[Q] x :=
      (hfQ x hxQ).preimage_mem_nhdsWithin (hU_open.mem_nhds hxU)
    obtain ⟨W, hW_nhds, hWQ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnhds
    obtain ⟨W₀, hW₀W, hW₀_open, hxW₀⟩ := mem_nhds_iff.mp hW_nhds
    obtain ⟨V, hV_open, hxV, hclV⟩ := (isCompact_singleton (x := x)).exists_isOpen_closure_subset
      (by simpa using hW₀_open.mem_nhds hxW₀)
    let Q' : Set X := closure (V ∩ Q)
    obtain ⟨hQ'_perf, hQ'_ne⟩ :=
      hQ_perf.closure_nhds_inter x hxQ (hxV (mem_singleton x)) hV_open
    have hQ'Q : Q' ⊆ Q :=
      (closure_mono inter_subset_right).trans hQ_perf.closed.closure_eq.subset
    have hQ'W₀ : Q' ⊆ W₀ := (closure_mono inter_subset_left).trans hclV
    exact ⟨Q', ⟨hQ'_perf, hQ'_ne⟩, hQ'Q.trans hQP,
      Or.inl fun y hyQ' ↦ hWQ ⟨hW₀W (hQ'W₀ hyQ'), hQ'Q hyQ'⟩⟩
  · exact ⟨Q, ⟨hQ_perf, hQ_ne⟩, hQP,
      Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hInt))⟩

/-- A function $f : X \to Y$ from a Polish space into a pseudometric space is $(s)$-measurable if
and only if every nonempty perfect subset $P \subseteq X$ contains a nonempty perfect subset
$Q \subseteq P$ on which $f$ is continuous. -/
theorem isMarczewskiBurstinMeasurable_perfect_iff_forall_perfect_continuousOn
    {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [PseudoMetricSpace Y] {f : X → Y} :
    IsMarczewskiBurstinMeasurable {P : Set X | Perfect P ∧ P.Nonempty} f ↔
      ∀ P : Set X, Perfect P → P.Nonempty →
        ∃ Q ⊆ P, Perfect Q ∧ Q.Nonempty ∧ ContinuousOn f Q := by
  refine ⟨fun hf P hP hne ↦ ?_,
    isMarczewskiBurstinMeasurable_perfect_of_forall_perfect_continuousOn⟩
  let e : (CubeIdx 1 → X) ≃ₜ X := Homeomorph.funUnique (CubeIdx 1) X
  let P' : Set (CubeIdx 1 → X) := Set.univ.pi fun _ ↦ P
  have hP' : P' ∈ perfectCubes 1 (fun _ ↦ X) :=
    mem_perfectCubes_iff.mpr (isPerfectCube_iff.mpr ⟨fun _ ↦ P, fun _ ↦ ⟨hP, hne⟩, rfl⟩)
  obtain ⟨Q', hQ', hQ'P, hcont⟩ :=
    exists_perfectCube_subset_continuousOn (isMarczewskiSMeasurable_one_iff.mpr hf) hP'
  obtain ⟨G, hG, rfl⟩ := isPerfectCube_iff.mp (mem_perfectCubes_iff.mp hQ')
  let i0 : CubeIdx 1 := default
  have huniq : ∀ m : CubeIdx 1, m = i0 := fun m ↦ Subsingleton.elim m i0
  have hsub : G i0 ⊆ P := by
    intro y hy
    have hy' : (fun _ : CubeIdx 1 ↦ y) ∈ Set.univ.pi G := fun m _ ↦ (huniq m) ▸ hy
    exact (hQ'P hy') i0 (mem_univ i0)
  have hmaps : MapsTo e.symm (G i0) (Set.univ.pi G) := fun y hy m _ ↦ by
    rw [huniq m]
    simpa [e] using hy
  have hcont_Gi0 : ContinuousOn f (G i0) := by
    have hcomp := hcont.comp e.symm.continuous.continuousOn hmaps
    simpa [Function.comp_def, e] using hcomp
  exact ⟨G i0, hsub, (hG i0).1, (hG i0).2, hcont_Gi0⟩

/-- Dimension-one $(s^1)$-measurability characterization for functions out of a Polish space. -/
theorem isMarczewskiSMeasurable_one_iff_forall_perfect_continuousOn
    {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [PseudoMetricSpace Y] {f : X → Y} :
    IsMarczewskiSMeasurable (d := 1) (X := fun _ ↦ X)
        (f ∘ Homeomorph.funUnique (CubeIdx 1) X) ↔
      ∀ P : Set X, Perfect P → P.Nonempty →
        ∃ Q ⊆ P, Perfect Q ∧ Q.Nonempty ∧ ContinuousOn f Q :=
  isMarczewskiSMeasurable_one_iff.trans
    isMarczewskiBurstinMeasurable_perfect_iff_forall_perfect_continuousOn

/-- Specialization to $\mathbb{R}$: a function $f : \mathbb{R} \to Y$ into a pseudometric space is
$(s)$-measurable if and only if every nonempty perfect subset $P \subseteq \mathbb{R}$ contains a
nonempty perfect subset $Q \subseteq P$ on which $f$ is continuous. -/
theorem isMarczewskiBurstinMeasurable_perfect_real_iff_forall_perfect_continuousOn
    {Y : Type v} [PseudoMetricSpace Y] {f : ℝ → Y} :
    IsMarczewskiBurstinMeasurable {P : Set ℝ | Perfect P ∧ P.Nonempty} f ↔
      ∀ P : Set ℝ, Perfect P → P.Nonempty →
        ∃ Q ⊆ P, Perfect Q ∧ Q.Nonempty ∧ ContinuousOn f Q :=
  isMarczewskiBurstinMeasurable_perfect_iff_forall_perfect_continuousOn

/-- Non-tautology witness on $\mathbb{R}$: the indicator of $\{0\}$ is $(s)$-measurable yet
not continuous. -/
theorem exists_isMarczewskiBurstinMeasurable_perfect_real_not_continuous :
    ∃ f : ℝ → ℝ, IsMarczewskiBurstinMeasurable {P : Set ℝ | Perfect P ∧ P.Nonempty} f ∧
      ¬ Continuous f := by
  let f : ℝ → ℝ := Set.indicator {0} (fun _ ↦ 1)
  have hNull0 : IsMarczewskiBurstin {P : Set ℝ | Perfect P ∧ P.Nonempty} ({0} : Set ℝ) :=
    (isMarczewskiBurstinNull_perfect_iff_isMarczewskiNull.mpr
      (Descriptive.isMarczewskiNull_singleton 0)).isMarczewskiBurstin
  have hMeas : IsMarczewskiBurstinMeasurable {P : Set ℝ | Perfect P ∧ P.Nonempty} f := by
    rw [isMarczewskiBurstinMeasurable_iff]
    intro U _
    by_cases h1 : (1 : ℝ) ∈ U <;> by_cases h0 : (0 : ℝ) ∈ U
    · have hEq : f ⁻¹' U = Set.univ := by
        ext x; by_cases hx : x = 0 <;> simp [f, hx, h1, h0]
      rw [hEq]; exact isMarczewskiBurstin_univ _
    · have hEq : f ⁻¹' U = {0} := by
        ext x; by_cases hx : x = 0 <;> simp [f, hx, h1, h0]
      rw [hEq]; exact hNull0
    · have hEq : f ⁻¹' U = ({0} : Set ℝ)ᶜ := by
        ext x; by_cases hx : x = 0 <;> simp [f, hx, h1, h0]
      rw [hEq]; exact hNull0.compl
    · have hEq : f ⁻¹' U = ∅ := by
        ext x; by_cases hx : x = 0 <;> simp [f, hx, h1, h0]
      rw [hEq]; exact isMarczewskiBurstin_empty _
  have hNotCont : ¬ Continuous f := by
    intro hc
    have hpre : IsOpen (f ⁻¹' Metric.ball (1 : ℝ) (1 / 2)) :=
      Metric.isOpen_ball.preimage hc
    have h0mem : (0 : ℝ) ∈ f ⁻¹' Metric.ball (1 : ℝ) (1 / 2) := by
      simp [f, Metric.mem_ball]
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hpre 0 h0mem
    have hmem := hball (a := δ / 2)
      (by simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
            abs_of_pos (half_pos hδ)]; linarith)
    have hne0 : δ / 2 ≠ 0 := by linarith
    have hf_val : f (δ / 2) = 0 := Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne0) _
    rw [Set.mem_preimage, hf_val, Metric.mem_ball, Real.dist_eq, zero_sub, abs_neg,
      abs_one] at hmem
    norm_num at hmem
  exact ⟨f, hMeas, hNotCont⟩

end OneDimensionalCharacterization

end Papers.arxiv_2506_06458
