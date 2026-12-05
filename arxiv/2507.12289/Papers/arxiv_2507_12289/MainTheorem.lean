module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ol'ga V. Sipacheva, Mikhail G. Tkachenko,
   "The completeness of free Boolean topological groups", arXiv:2507.12289,
   https://arxiv.org/abs/2507.12289v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.Group.FreeBoolean
public import PaperLib.Topology.Algebra.Group.WeilCompleteness
public import PaperLib.Topology.UniformSpace.DieudonneComplete
public import Papers.arxiv_2507_12289.GraevExtension
public import Papers.arxiv_2507_12289.SubgroupsAndFilteredSubsets
public import Papers.arxiv_2507_12289.FilteredCompleteness

/-!
# Main Completeness Theorem for Free Boolean Topological Groups

This module formalizes the main result of Sipacheva and Tkachenko (arXiv:2507.12289v1,
`Boolean-free3.tex`), **Theorem 2.1**, together with the reduction to free
Boolean topological groups in the sense of Markov (`§1.1`) and concrete positive and negative
witnesses on $\mathbb{R}$, $[0, 1] \subset \mathbb{R}$, and $(0, 1) \subset \mathbb{R}$.

## Main Results

- `isDieudonneComplete_of_isWeilComplete_freeBooleanTopologicalGroup`: If $X$ is a Tychonoff space
  and $B(X, e)$ is Weil complete, then $X$ is Dieudonné complete (using Lemma 2.4 and
  Corollary 2.8).
- `isWeilComplete_freeBooleanTopologicalGroup_of_isDieudonneComplete`: **Theorem 2.1**
  (`\label{Th:Main}`, sufficiency): If $X$ is Dieudonné complete, then $B(X, e)$ is Weil complete,
  via the diagonal construction of nested sequences of continuous pseudometrics $D_n = (d_n(k))_k$
  and $D = (d_n(n))_n$ combining Lemmas 2.9, 2.10, and 2.11.
- `isWeilComplete_freeBooleanTopologicalGroup_iff`: **Theorem 2.1**: For every
  Tychonoff space $X$ with distinguished point $e \in X$, the Graev free Boolean topological group
  $B(X, e)$ is Weil complete if and only if $X$ is Dieudonné complete.
- `t2Space_markovFreeBooleanTopologicalGroup`, `isEmbedding_markovFreeBooleanTopologicalGroup_of`,
  `isWeilComplete_markovFreeBooleanTopologicalGroup_iff`: **Section 1.1 reduction**: Hausdorffness,
  canonical embedding of $X$, and Weil completeness of the Markov free Boolean topological group
  $B_M(X)$.
- `isWeilComplete_freeBooleanTopologicalGroup_real`,
  `isWeilComplete_freeBooleanTopologicalGroup_nat_arrow_real`,
  `isWeilComplete_markovFreeBooleanTopologicalGroup_real`,
  `isInducing_subgroupInclusion_Icc_zero_one`,
  `not_isInducing_subgroupInclusion_Ioo_zero_one`: Concrete non-vacuity and sharpness
  witnesses (including positive and negative witnesses for Corollary 2.7).
-/

namespace Papers.arxiv_2507_12289

public section

open Filter Set
open scoped Topology Uniformity Pointwise

universe u

section MainTheorem

/-- Helper bound: for any pseudometric $\varrho$ on $X$ and points $x, y \in X$,
$\widehat{\varrho}(x + y, 0) \le \varrho(x, y)$ in `FreeBooleanTopologicalGroup X e`. -/
private lemma topGraevExtension_pair_le_dist {X : Type u} [TopologicalSpace X] {e : X}
    {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ) (x y : X) :
    topGraevExtension ϱ
      (FreeBooleanTopologicalGroup.of X e x + FreeBooleanTopologicalGroup.of X e y) 0 ≤
      ϱ x y := by
  have hrepr :
      pairReprSum X e [(x, y)] =
        FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup
          (FreeBooleanTopologicalGroup.of X e x + FreeBooleanTopologicalGroup.of X e y) := by
    simp [pairReprSum_cons]
  have hsum : pairSum ϱ [(x, y)] = ϱ x y := by simp [pairSum_cons]
  rw [topGraevExtension_zero_right, topGraevPrenorm_def, ← hsum]
  exact graevPrenorm_le_pairSum hϱ hrepr

/-- Subadditivity of `topGraevExtension ϱ · 0` over finite sums in
`FreeBooleanTopologicalGroup X e`. -/
private lemma topGraevExtension_finset_sum_le {X : Type u} [TopologicalSpace X] {e : X}
    {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ)
    {ι : Type*} (s : Finset ι) (f : ι → FreeBooleanTopologicalGroup X e) :
    topGraevExtension ϱ (∑ i ∈ s, f i) 0 ≤ ∑ i ∈ s, topGraevExtension ϱ (f i) 0 := by
  classical
  have hps := isPseudometric_topGraevExtension (e := e) hϱ
  have hinv := isLeftInvariantDist_topGraevExtension (e := e) ϱ
  induction s using Finset.induction_on with
  | empty =>
    simp [hps.isQuasiPseudometric.isPremetric.self]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have htri := hps.isQuasiPseudometric.triangle (f a + ∑ i ∈ s, f i) (f a) 0
    have hleft : topGraevExtension ϱ (f a + ∑ i ∈ s, f i) (f a) =
        topGraevExtension ϱ (∑ i ∈ s, f i) 0 := by
      simpa using hinv (∑ i ∈ s, f i) 0 (f a)
    linarith

/-- If a sequence $D = (d_n)_{n \in \mathbb{N}}$ of pseudometrics on $X$ satisfies
$2^{n+1} \varrho(x, y) \le d_n(x, y)$ for all $n \in \mathbb{N}$ and $x, y \in X$, then the
sequential sum neighborhood $W_D$ is contained in
$\{g \in B(X, e) : \widehat{\varrho}(g, 0) < 1\}$. -/
private lemma seqSumNeighborhood_subset_graevBall {X : Type u} [TopologicalSpace X] {e : X}
    {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ)
    {d : ℕ → X → X → ℝ} (hdom : ∀ n x y, (2 : ℝ) ^ (n + 1) * ϱ x y ≤ d n x y) :
    seqSumNeighborhood X e d ⊆
      {g : FreeBooleanTopologicalGroup X e | topGraevExtension ϱ g 0 < 1} := by
  rintro g ⟨n, w, hw_step, rfl⟩
  simp only [Set.mem_ofPred_eq]
  have hterm : ∀ i : Fin (n + 1),
      topGraevExtension ϱ (w i) 0 < (1 / 2 : ℝ) ^ (i.1 + 1) := by
    intro i
    obtain ⟨x, y, hd_lt, hwi⟩ := hw_step i
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (i.1 + 1) := by positivity
    have hϱ_lt : ϱ x y < (1 / 2 : ℝ) ^ (i.1 + 1) := by
      have h1 : ϱ x y * (2 : ℝ) ^ (i.1 + 1) < 1 := by
        linarith [(hdom i.1 x y).trans_lt hd_lt]
      rw [one_div_pow]
      exact (lt_div_iff₀ hpow_pos).mpr h1
    rw [hwi]
    exact (topGraevExtension_pair_le_dist hϱ x y).trans_lt hϱ_lt
  have hsum_le :
      topGraevExtension ϱ (∑ i : Fin (n + 1), w i) 0 ≤
        ∑ i : Fin (n + 1), topGraevExtension ϱ (w i) 0 :=
    topGraevExtension_finset_sum_le hϱ Finset.univ w
  have hsum_lt :
      ∑ i : Fin (n + 1), topGraevExtension ϱ (w i) 0 <
        ∑ i : Fin (n + 1), (1 / 2 : ℝ) ^ (i.1 + 1) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i
  have hgeom : ∑ i : Fin (n + 1), (1 / 2 : ℝ) ^ (i.1 + 1) < 1 := by
    have hrange :
        ∑ i : Fin (n + 1), (1 / 2 : ℝ) ^ (i.1 + 1) =
          ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (k + 1) :=
      Fin.sum_univ_eq_sum_range (fun k ↦ (1 / 2 : ℝ) ^ (k + 1)) (n + 1)
    rw [hrange]
    have hclosed : ∀ m : ℕ,
        ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ (m + 1) := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [hclosed n]
    have hpos_pow : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    linarith
  linarith

/-- One diagonal inductive step building a sequence $D' = (d'(k))_{k \in \mathbb{N}}$ of continuous
pseudometrics on $X$ that is monotone in $k$, dominates a given sequence $D = (d(k))_k$ pointwise,
and forces $W_{D'} \subseteq \{g \in B(X, e) : \widehat{\varrho}(g, 0) < 1\}$. -/
private def buildMonotonePseudometricSeq {X : Type*}
    (d : ℕ → X → X → ℝ) (ϱ : X → X → ℝ) : ℕ → X → X → ℝ
  | 0, x, y => d 0 x y + (2 : ℝ) ^ 1 * ϱ x y
  | k + 1, x, y => buildMonotonePseudometricSeq d ϱ k x y +
      d (k + 1) x y + (2 : ℝ) ^ (k + 2) * ϱ x y

private lemma buildMonotonePseudometricSeq_isPseudometric {X : Type*}
    {d : ℕ → X → X → ℝ} (hd : ∀ k, QuasiUniformity.IsPseudometric (d k))
    {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ) (k : ℕ) :
    QuasiUniformity.IsPseudometric (buildMonotonePseudometricSeq d ϱ k) := by
  induction k with
  | zero =>
    rw [QuasiUniformity.isPseudometric_iff]
    exact ⟨⟨⟨fun x y ↦ add_nonneg ((hd 0).isQuasiPseudometric.isPremetric.nonneg x y)
          (mul_nonneg (by positivity) (hϱ.isQuasiPseudometric.isPremetric.nonneg x y)),
        fun x ↦ by simp [buildMonotonePseudometricSeq,
          (hd 0).isQuasiPseudometric.isPremetric.self x,
          hϱ.isQuasiPseudometric.isPremetric.self x]⟩,
      fun x y z ↦ by
        simp only [buildMonotonePseudometricSeq]
        have h1 := (hd 0).isQuasiPseudometric.triangle x y z
        have h2 := hϱ.isQuasiPseudometric.triangle x y z
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 1 by positivity]⟩,
      fun x y ↦ by simp [buildMonotonePseudometricSeq, (hd 0).symm, hϱ.symm]⟩
  | succ k ih =>
    rw [QuasiUniformity.isPseudometric_iff]
    exact ⟨⟨⟨fun x y ↦ add_nonneg
          (add_nonneg (ih.isQuasiPseudometric.isPremetric.nonneg x y)
            ((hd (k + 1)).isQuasiPseudometric.isPremetric.nonneg x y))
          (mul_nonneg (by positivity) (hϱ.isQuasiPseudometric.isPremetric.nonneg x y)),
        fun x ↦ by simp [buildMonotonePseudometricSeq,
          ih.isQuasiPseudometric.isPremetric.self x,
          (hd (k + 1)).isQuasiPseudometric.isPremetric.self x,
          hϱ.isQuasiPseudometric.isPremetric.self x]⟩,
      fun x y z ↦ by
        simp only [buildMonotonePseudometricSeq]
        have h1 := ih.isQuasiPseudometric.triangle x y z
        have h2 := (hd (k + 1)).isQuasiPseudometric.triangle x y z
        have h3 := hϱ.isQuasiPseudometric.triangle x y z
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (k + 2) by positivity]⟩,
      fun x y ↦ by simp [buildMonotonePseudometricSeq, ih.symm, (hd (k + 1)).symm, hϱ.symm]⟩

private lemma buildMonotonePseudometricSeq_isContinuousPremetric {X : Type*} [TopologicalSpace X]
    {d : ℕ → X → X → ℝ} (hd : ∀ k, QuasiUniformity.IsContinuousPremetric (d k))
    {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsContinuousPremetric ϱ) (k : ℕ) :
    QuasiUniformity.IsContinuousPremetric (buildMonotonePseudometricSeq d ϱ k) := by
  induction k with
  | zero =>
    rw [QuasiUniformity.isContinuousPremetric_iff]
    exact (QuasiUniformity.isContinuousPremetric_iff.mp (hd 0)).add
      (continuous_const.mul (QuasiUniformity.isContinuousPremetric_iff.mp hϱ))
  | succ k ih =>
    rw [QuasiUniformity.isContinuousPremetric_iff]
    exact ((QuasiUniformity.isContinuousPremetric_iff.mp ih).add
      (QuasiUniformity.isContinuousPremetric_iff.mp (hd (k + 1)))).add
      (continuous_const.mul (QuasiUniformity.isContinuousPremetric_iff.mp hϱ))

private lemma le_buildMonotonePseudometricSeq {X : Type*}
    {d : ℕ → X → X → ℝ} (hd : ∀ k, QuasiUniformity.IsPseudometric (d k))
    {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ) (k : ℕ) (x y : X) :
    d k x y ≤ buildMonotonePseudometricSeq d ϱ k x y := by
  cases k with
  | zero =>
    simp only [buildMonotonePseudometricSeq]
    have hnn : 0 ≤ (2 : ℝ) ^ 1 * ϱ x y :=
      mul_nonneg (by positivity) (hϱ.isQuasiPseudometric.isPremetric.nonneg x y)
    linarith
  | succ k =>
    simp only [buildMonotonePseudometricSeq]
    have hnn1 : 0 ≤ buildMonotonePseudometricSeq d ϱ k x y :=
      (buildMonotonePseudometricSeq_isPseudometric hd hϱ k).isQuasiPseudometric.isPremetric.nonneg
        x y
    have hnn2 : 0 ≤ (2 : ℝ) ^ (k + 2) * ϱ x y :=
      mul_nonneg (by positivity) (hϱ.isQuasiPseudometric.isPremetric.nonneg x y)
    linarith

private lemma pow_mul_le_buildMonotonePseudometricSeq {X : Type*}
    {d : ℕ → X → X → ℝ} (hd : ∀ k, QuasiUniformity.IsPseudometric (d k))
    {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ) (k : ℕ) (x y : X) :
    (2 : ℝ) ^ (k + 1) * ϱ x y ≤ buildMonotonePseudometricSeq d ϱ k x y := by
  cases k with
  | zero =>
    simp only [buildMonotonePseudometricSeq, zero_add]
    have hnn : 0 ≤ d 0 x y := (hd 0).isQuasiPseudometric.isPremetric.nonneg x y
    linarith
  | succ k =>
    simp only [buildMonotonePseudometricSeq]
    have hnn1 : 0 ≤ buildMonotonePseudometricSeq d ϱ k x y :=
      (buildMonotonePseudometricSeq_isPseudometric hd hϱ k).isQuasiPseudometric.isPremetric.nonneg
        x y
    have hnn2 : 0 ≤ d (k + 1) x y := (hd (k + 1)).isQuasiPseudometric.isPremetric.nonneg x y
    linarith

private lemma buildMonotonePseudometricSeq_mono {X : Type*}
    {d : ℕ → X → X → ℝ} (hd : ∀ k, QuasiUniformity.IsPseudometric (d k))
    {ϱ : X → X → ℝ} (hϱ : QuasiUniformity.IsPseudometric ϱ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x y : X) :
    buildMonotonePseudometricSeq d ϱ k₁ x y ≤ buildMonotonePseudometricSeq d ϱ k₂ x y := by
  induction hk with
  | refl => exact le_rfl
  | @step m hm ih =>
    simp only [buildMonotonePseudometricSeq]
    have hnn1 : 0 ≤ d (m + 1) x y := (hd (m + 1)).isQuasiPseudometric.isPremetric.nonneg x y
    have hnn2 : 0 ≤ (2 : ℝ) ^ (m + 2) * ϱ x y :=
      mul_nonneg (by positivity) (hϱ.isQuasiPseudometric.isPremetric.nonneg x y)
    linarith

private lemma card_support_finset_sum_elem_le {X : Type u} {e : X} {ι : Type*}
    (s : Finset ι) (f : ι → GraevFreeBooleanGroup X e) :
    (GraevFreeBooleanGroup.support (∑ i ∈ s, f i)).card ≤
      ∑ i ∈ s, (GraevFreeBooleanGroup.support (f i)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, GraevFreeBooleanGroup.support_add]
    exact (Finset.card_le_card Finset.symmDiff_subset_union).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _))

/-- **Theorem 2.1 (necessity)**: If $X$ is a Tychonoff space and the free
Boolean topological group $B(X, e)$ is Weil complete, then $X$ is Dieudonné complete. -/
theorem isDieudonneComplete_of_isWeilComplete_freeBooleanTopologicalGroup
    (X : Type u) [TopologicalSpace X] [T35Space X] (e : X)
    (hB : TopologicalAddGroup.IsWeilComplete (FreeBooleanTopologicalGroup X e)) :
    TopologicalSpace.IsDieudonneComplete X := by
  have hcomp_B :
      @CompleteSpace (FreeBooleanTopologicalGroup X e)
        (IsTopologicalAddGroup.leftUniformSpace (FreeBooleanTopologicalGroup X e)) :=
    (TopologicalAddGroup.isWeilComplete_iff _).mp hB
  have htop_eq :
      (IsTopologicalAddGroup.leftUniformSpace
        (FreeBooleanTopologicalGroup X e)).toTopologicalSpace =
        FreeBooleanTopologicalGroup.instTopologicalSpace := by
    refine TopologicalSpace.ext_nhds fun g ↦ ?_
    rw [@UniformSpace.nhds_eq_comap_uniformity _
      (IsTopologicalAddGroup.leftUniformSpace (FreeBooleanTopologicalGroup X e))]
  have hdieud_B :
      @TopologicalSpace.IsDieudonneComplete (FreeBooleanTopologicalGroup X e)
        FreeBooleanTopologicalGroup.instTopologicalSpace := by
    rw [← htop_eq]
    exact @TopologicalSpace.IsDieudonneComplete.of_completeSpace
      (FreeBooleanTopologicalGroup X e)
      (IsTopologicalAddGroup.leftUniformSpace (FreeBooleanTopologicalGroup X e)) hcomp_B
  have hclosed_emb : Topology.IsClosedEmbedding (FreeBooleanTopologicalGroup.of X e) :=
    Topology.IsClosedEmbedding.mk
      (isEmbedding_of_of_completelyRegularSpace X e)
      (isClosed_range_of X e)
  exact @TopologicalSpace.IsDieudonneComplete.of_isClosedEmbedding X
    (FreeBooleanTopologicalGroup X e) ‹TopologicalSpace X›
    FreeBooleanTopologicalGroup.instTopologicalSpace hdieud_B
    (FreeBooleanTopologicalGroup.of X e) hclosed_emb

/-- **Theorem 2.1 (sufficiency)**: If $X$ is Dieudonné complete, then for
every distinguished point $e \in X$, the free Boolean topological group $B(X, e)$ is Weil
complete. -/
theorem isWeilComplete_freeBooleanTopologicalGroup_of_isDieudonneComplete
    (X : Type u) [TopologicalSpace X]
    (hX : TopologicalSpace.IsDieudonneComplete X) (e : X) :
    TopologicalAddGroup.IsWeilComplete (FreeBooleanTopologicalGroup X e) := by
  classical
  let G := FreeBooleanTopologicalGroup X e
  let U_G : UniformSpace G := IsTopologicalAddGroup.leftUniformSpace G
  rw [TopologicalAddGroup.isWeilComplete_iff]
  refine @CompleteSpace.mk G U_G fun {𝓕} h𝓕 ↦ ?_
  by_contra hno_lim
  push Not at hno_lim
  have hno_nhds : ∀ g₀ : G, ¬ 𝓕 ≤ 𝓝 g₀ := hno_lim
  have hstep : ∀ (n : ℕ) (d_prev : ℕ → X → X → ℝ),
      (∀ k, QuasiUniformity.IsPseudometric (d_prev k)) →
      (∀ k, QuasiUniformity.IsContinuousPremetric (d_prev k)) →
      ∃ (F_n : Set G) (d_n : ℕ → X → X → ℝ),
        F_n ∈ 𝓕 ∧
        (∀ k, QuasiUniformity.IsPseudometric (d_n k)) ∧
        (∀ k, QuasiUniformity.IsContinuousPremetric (d_n k)) ∧
        (∀ k x y, d_prev k x y ≤ d_n k x y) ∧
        (∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ x y, d_n k₁ x y ≤ d_n k₂ x y) ∧
        Disjoint (boundedLengthSubset X e (3 * n))
          {g : G | ∃ y ∈ F_n, ∃ v ∈ seqSumNeighborhood X e d_n, g = y + v} := by
    intro n d_prev hd_prev_ps hd_prev_cont
    have hcomp_3n := completeSpace_boundedLengthSubset X hX e (3 * n)
    obtain ⟨F', hF'_mem, U', hU'_nhds, _, hdisj_U'⟩ :=
      TopologicalAddGroup.cauchy_tendsto_or_exists_disjoint_add_nhds hcomp_3n h𝓕 |>.resolve_left
        fun ⟨g₀, _, hg₀⟩ ↦ hno_nhds g₀ hg₀
    obtain ⟨ϱ, ⟨hϱ_ps, hϱ_cont⟩, hball_sub⟩ :=
      (hasBasis_nhds_zero_graevBall X e).mem_iff.mp hU'_nhds
    let d_n := buildMonotonePseudometricSeq d_prev ϱ
    have hd_n_ps := buildMonotonePseudometricSeq_isPseudometric hd_prev_ps hϱ_ps
    have hd_n_cont := buildMonotonePseudometricSeq_isContinuousPremetric hd_prev_cont hϱ_cont
    have hW_sub : seqSumNeighborhood X e d_n ⊆ U' :=
      (seqSumNeighborhood_subset_graevBall hϱ_ps
        (pow_mul_le_buildMonotonePseudometricSeq hd_prev_ps hϱ_ps)).trans hball_sub
    refine ⟨F', d_n, hF'_mem, hd_n_ps, hd_n_cont,
      le_buildMonotonePseudometricSeq hd_prev_ps hϱ_ps,
      fun hk x y ↦ buildMonotonePseudometricSeq_mono hd_prev_ps hϱ_ps hk x y,
      Set.disjoint_left.mpr fun g hg3n ⟨y, hy, v, hv, hgyv⟩ ↦ ?_⟩
    have hmem : g ∈ boundedLengthSubset X e (3 * n) ∩ (F' + U') :=
      ⟨hg3n, y, hy, v, hW_sub hv, hgyv.symm⟩
    rw [hdisj_U'] at hmem
    exact hmem
  let State := {p : Set G × (ℕ → X → X → ℝ) //
    p.1 ∈ 𝓕 ∧
    (∀ k, QuasiUniformity.IsPseudometric (p.2 k)) ∧
    (∀ k, QuasiUniformity.IsContinuousPremetric (p.2 k)) ∧
    (∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ x y, p.2 k₁ x y ≤ p.2 k₂ x y)}
  have hzero_ps : ∀ _ : ℕ, QuasiUniformity.IsPseudometric (fun _ _ : X ↦ (0 : ℝ)) := by
    intro _
    rw [QuasiUniformity.isPseudometric_iff]
    exact ⟨⟨⟨fun _ _ ↦ le_rfl, fun _ ↦ rfl⟩, fun _ _ _ ↦ by norm_num⟩, fun _ _ ↦ rfl⟩
  have hzero_cont : ∀ _ : ℕ, QuasiUniformity.IsContinuousPremetric (fun _ _ : X ↦ (0 : ℝ)) := by
    intro _
    rw [QuasiUniformity.isContinuousPremetric_iff]
    exact continuous_const
  have hex0 := hstep 0 (fun _ _ _ ↦ 0) hzero_ps hzero_cont
  let s0 : State := ⟨(Classical.choose hex0, Classical.choose (Classical.choose_spec hex0)),
    ⟨(Classical.choose_spec (Classical.choose_spec hex0)).1,
     (Classical.choose_spec (Classical.choose_spec hex0)).2.1,
     (Classical.choose_spec (Classical.choose_spec hex0)).2.2.1,
     (Classical.choose_spec (Classical.choose_spec hex0)).2.2.2.2.1⟩⟩
  have hs0_disj :
      Disjoint (boundedLengthSubset X e (3 * 0))
        {g : G | ∃ y ∈ s0.1.1, ∃ v ∈ seqSumNeighborhood X e s0.1.2, g = y + v} :=
    (Classical.choose_spec (Classical.choose_spec hex0)).2.2.2.2.2
  have hex_succ : ∀ (n : ℕ) (s : State),
      ∃ s' : State,
        s'.1.1 ⊆ s.1.1 ∧
        (∀ k x y, s.1.2 k x y ≤ s'.1.2 k x y) ∧
        Disjoint (boundedLengthSubset X e (3 * (n + 1)))
          {g : G | ∃ y ∈ s'.1.1, ∃ v ∈ seqSumNeighborhood X e s'.1.2, g = y + v} := by
    intro n s
    obtain ⟨F', d', hF', hd'_ps, hd'_cont, hle_d, hmono_d, hdisj'⟩ :=
      hstep (n + 1) s.1.2 s.2.2.1 s.2.2.2.1
    let s' : State := ⟨(s.1.1 ∩ F', d'),
      ⟨Filter.inter_mem s.2.1 hF', hd'_ps, hd'_cont, hmono_d⟩⟩
    refine ⟨s', Set.inter_subset_left, hle_d, hdisj'.mono_right ?_⟩
    rintro g ⟨y, hy, v, hv, rfl⟩
    exact ⟨y, hy.2, v, hv, rfl⟩
  let seq : ℕ → State := Nat.rec s0 fun n s ↦ Classical.choose (hex_succ n s)
  have hseq_sub : ∀ n : ℕ, (seq (n + 1)).1.1 ⊆ (seq n).1.1 := fun n ↦
    (Classical.choose_spec (hex_succ n (seq n))).1
  have hseq_mono_first : ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ → ∀ k x y,
      (seq n₁).1.2 k x y ≤ (seq n₂).1.2 k x y := by
    intro n₁ n₂ hn k x y
    induction hn with
    | refl => exact le_rfl
    | @step m hm ih =>
      exact ih.trans ((Classical.choose_spec (hex_succ m (seq m))).2.1 k x y)
  have hseq_disj : ∀ n : ℕ,
      Disjoint (boundedLengthSubset X e (3 * n))
        {g : G | ∃ y ∈ (seq n).1.1, ∃ v ∈ seqSumNeighborhood X e (seq n).1.2, g = y + v} := by
    intro n
    cases n with
    | zero => exact hs0_disj
    | succ n => exact (Classical.choose_spec (hex_succ n (seq n))).2.2
  let D : ℕ → X → X → ℝ := fun n ↦ (seq n).1.2 n
  have hD_ps : ∀ n, QuasiUniformity.IsPseudometric (D n) := fun n ↦ (seq n).2.2.1 n
  have hD_cont : ∀ n, QuasiUniformity.IsContinuousPremetric (D n) := fun n ↦ (seq n).2.2.2.1 n
  have hdiag_disj : ∀ n : ℕ,
      Disjoint (boundedLengthSubset X e n)
        {g : G | ∃ y ∈ (seq n).1.1, ∃ v ∈ seqSumNeighborhood X e D, g = y + v} := by
    intro n
    rw [Set.disjoint_left]
    rintro g hg_Bn ⟨y, hy_Fn, v, ⟨k, w, hw_step, rfl⟩, hgy⟩
    have hsplit_v :
        ∃ (b : G) (v_tail : G),
          b ∈ boundedLengthSubset X e (2 * n) ∧
          v_tail ∈ seqSumNeighborhood X e (seq n).1.2 ∧
          (∑ i : Fin (k + 1), w i) = b + v_tail := by
      by_cases hkn : k + 1 ≤ n
      · refine ⟨∑ i : Fin (k + 1), w i, 0, ?_, ?_, by simp⟩
        · rw [mem_boundedLengthSubset_iff_card_support_le]
          have hcard_le :
              (FreeBooleanTopologicalGroup.support (∑ i : Fin (k + 1), w i)).card ≤
                ∑ i : Fin (k + 1), (FreeBooleanTopologicalGroup.support (w i)).card := by
            change (GraevFreeBooleanGroup.support
              (FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup
                (∑ i : Fin (k + 1), w i))).card ≤ _
            rw [map_sum]
            exact card_support_finset_sum_elem_le Finset.univ
              (fun i ↦ FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup (w i))
          have hterm_le : ∀ i : Fin (k + 1),
              (FreeBooleanTopologicalGroup.support (w i)).card ≤ 2 := by
            intro i
            obtain ⟨x, y, _, hwi⟩ := hw_step i
            rw [← mem_boundedLengthSubset_iff_card_support_le,
              mem_boundedLengthSubset_iff_exists_sum]
            refine ⟨2, le_rfl, ![x, y], ?_⟩
            simp [Fin.sum_univ_two, hwi]
          calc (FreeBooleanTopologicalGroup.support (∑ i : Fin (k + 1), w i)).card
              ≤ ∑ _i : Fin (k + 1), 2 :=
                hcard_le.trans (Finset.sum_le_sum fun i _ ↦ hterm_le i)
            _ = (k + 1) * 2 := by simp
            _ ≤ 2 * n := by omega
        · refine ⟨0, (fun _ : Fin 1 ↦ (0 : G)), fun _ ↦ ?_, by simp⟩
          refine ⟨e, e, ?_, by simp⟩
          rw [((seq n).2.2.1 _).isQuasiPseudometric.isPremetric.self e]
          exact zero_lt_one
      · have hnk : n ≤ k := by omega
        let b : G := ∑ i : Fin n, w ⟨i.1, by omega⟩
        let w_tail : Fin ((k - n) + 1) → G := fun j ↦ w ⟨n + j.1, by have := j.2; omega⟩
        refine ⟨b, ∑ j : Fin ((k - n) + 1), w_tail j, ?_, ?_, ?_⟩
        · rw [mem_boundedLengthSubset_iff_card_support_le]
          have hcard_le :
              (FreeBooleanTopologicalGroup.support b).card ≤
                ∑ i : Fin n, (FreeBooleanTopologicalGroup.support (w ⟨i.1, by omega⟩)).card := by
            change (GraevFreeBooleanGroup.support
              (FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup b)).card ≤ _
            simp only [b, map_sum]
            exact card_support_finset_sum_elem_le Finset.univ
              (fun i : Fin n ↦
                FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup (w ⟨i.1, by omega⟩))
          have hterm_le : ∀ i : Fin n,
              (FreeBooleanTopologicalGroup.support (w ⟨i.1, by omega⟩)).card ≤ 2 := by
            intro i
            obtain ⟨x, y, _, hwi⟩ := hw_step ⟨i.1, by omega⟩
            rw [← mem_boundedLengthSubset_iff_card_support_le,
              mem_boundedLengthSubset_iff_exists_sum]
            refine ⟨2, le_rfl, ![x, y], ?_⟩
            simp [Fin.sum_univ_two, hwi]
          calc (FreeBooleanTopologicalGroup.support b).card
              ≤ ∑ _i : Fin n, 2 :=
                hcard_le.trans (Finset.sum_le_sum fun i _ ↦ hterm_le i)
            _ = 2 * n := by simp [Nat.mul_comm]
        · refine ⟨k - n, w_tail, fun j ↦ ?_, rfl⟩
          obtain ⟨x, y, hD_lt, hwi⟩ := hw_step ⟨n + j.1, by have := j.2; omega⟩
          refine ⟨x, y, ?_, hwi⟩
          have hle1 : (seq n).1.2 j.1 x y ≤ (seq n).1.2 (n + j.1) x y :=
            (seq n).2.2.2.2 (by omega) x y
          have hle2 : (seq n).1.2 (n + j.1) x y ≤ (seq (n + j.1)).1.2 (n + j.1) x y :=
            hseq_mono_first (by omega) (n + j.1) x y
          exact (hle1.trans hle2).trans_lt hD_lt
        · have hsplit :
              (∑ i : Fin (k + 1), w i) =
                (∑ i ∈ (Finset.univ : Finset (Fin (k + 1))).filter (fun i ↦ i.1 < n), w i) +
                  (∑ i ∈ (Finset.univ : Finset (Fin (k + 1))).filter (fun i ↦ ¬ i.1 < n), w i) :=
            (Finset.sum_filter_add_sum_filter_not _ _ _).symm
          rw [hsplit]
          congr 1
          · refine Finset.sum_bij
              (fun (i : Fin (k + 1))
                  (hi : i ∈ (Finset.univ : Finset (Fin (k + 1))).filter (fun i ↦ i.1 < n)) ↦
                (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin n))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq))
              (fun i _ ↦ ⟨⟨i.1, by have := i.2; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
              (fun _ _ ↦ rfl)
          · refine Finset.sum_bij
              (fun (i : Fin (k + 1))
                  (hi : i ∈ (Finset.univ : Finset (Fin (k + 1))).filter (fun i ↦ ¬ i.1 < n)) ↦
                (⟨i.1 - n, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin ((k - n) + 1)))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun i₁ hi₁ i₂ hi₂ heq ↦ by
                have h1 := (Finset.mem_filter.mp hi₁).2
                have h2 := (Finset.mem_filter.mp hi₂).2
                have hv : i₁.1 - n = i₂.1 - n :=
                  congrArg (Fin.val : Fin ((k - n) + 1) → ℕ) heq
                exact Fin.ext (by omega))
              (fun j _ ↦ ⟨⟨n + j.1, by have := j.2; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                Fin.ext (by simp)⟩)
              (fun i hi ↦ by
                have hni : ¬ i.1 < n := (Finset.mem_filter.mp hi).2
                have hidx : n + (i.1 - n) = i.1 := by omega
                simp [w_tail, hidx])
    obtain ⟨b, v_tail, hb_2n, hv_tail, hv_eq⟩ := hsplit_v
    have hgb_3n : g + b ∈ boundedLengthSubset X e (3 * n) := by
      rw [mem_boundedLengthSubset_iff_card_support_le] at hg_Bn hb_2n ⊢
      have hcard_gb :
          (FreeBooleanTopologicalGroup.support (g + b)).card ≤
            (FreeBooleanTopologicalGroup.support g).card +
              (FreeBooleanTopologicalGroup.support b).card := by
        change (GraevFreeBooleanGroup.support
          (FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup g +
            FreeBooleanTopologicalGroup.toGraevFreeBooleanGroup b)).card ≤ _
        rw [GraevFreeBooleanGroup.support_add]
        exact (Finset.card_le_card Finset.symmDiff_subset_union).trans
          (Finset.card_union_le _ _)
      omega
    have hgb_eq : g + b = y + v_tail := by
      calc g + b = (y + ∑ i : Fin (k + 1), w i) + b := by rw [hgy]
        _ = y + (b + v_tail) + b := by rw [hv_eq]
        _ = y + v_tail + (b + b) := by abel
        _ = y + v_tail := by rw [IsBooleanAddGroup.add_self, add_zero]
    exact Set.disjoint_left.mp (hseq_disj n) hgb_3n ⟨y, hy_Fn, v_tail, hv_tail, hgb_eq⟩
  have hWD_nhds : seqSumNeighborhood X e D ∈ 𝓝 (0 : G) :=
    seqSumNeighborhood_mem_nhds_zero X e hD_ps hD_cont
  have hWD_unif : {p : G × G | -p.1 + p.2 ∈ seqSumNeighborhood X e D} ∈ U_G.uniformity :=
    Filter.mem_comap.mpr ⟨seqSumNeighborhood X e D, hWD_nhds, fun _ hp ↦ hp⟩
  obtain ⟨F, hF_mem, hF_small⟩ := (cauchy_iff.mp h𝓕).2 _ hWD_unif
  obtain ⟨x_star, hx_star_F⟩ := h𝓕.1.nonempty_of_mem hF_mem
  let k : ℕ := (FreeBooleanTopologicalGroup.support x_star).card
  have hx_star_Bk : x_star ∈ boundedLengthSubset X e k :=
    mem_boundedLengthSubset_iff_card_support_le.mpr le_rfl
  obtain ⟨y, hy_F, hy_Fk⟩ := h𝓕.1.nonempty_of_mem (Filter.inter_mem hF_mem (seq k).2.1)
  have hv_WD : x_star + y ∈ seqSumNeighborhood X e D := by
    have hmem := hF_small (Set.mk_mem_prod hx_star_F hy_F)
    simpa [IsBooleanAddGroup.neg_eq_self] using hmem
  have hy_eq : x_star = y + (x_star + y) := by
    calc x_star = x_star + 0 := (add_zero x_star).symm
      _ = x_star + (y + y) := by rw [IsBooleanAddGroup.add_self]
      _ = y + (x_star + y) := by abel
  exact Set.disjoint_left.mp (hdiag_disj k) hx_star_Bk ⟨y, hy_Fk, x_star + y, hv_WD, hy_eq⟩

/-- **Theorem 2.1**: For every Tychonoff space $X$ with a distinguished point
$e \in X$, the free Boolean topological group $B(X, e)$ (in the sense of Graev) is Weil complete
if and only if $X$ is Dieudonné complete. -/
theorem isWeilComplete_freeBooleanTopologicalGroup_iff
    (X : Type u) [TopologicalSpace X] [T35Space X] (e : X) :
    TopologicalAddGroup.IsWeilComplete (FreeBooleanTopologicalGroup X e) ↔
      TopologicalSpace.IsDieudonneComplete X :=
  ⟨isDieudonneComplete_of_isWeilComplete_freeBooleanTopologicalGroup X e,
    fun hX ↦ isWeilComplete_freeBooleanTopologicalGroup_of_isDieudonneComplete X hX e⟩

private lemma completelyRegularSpace_sum_unit (X : Type u) [TopologicalSpace X]
    [CompletelyRegularSpace X] : CompletelyRegularSpace (X ⊕ Unit) := by
  refine ⟨fun p F hF hpF ↦ ?_⟩
  cases p with
  | inl x =>
    have hFx : IsClosed (Sum.inl ⁻¹' F) := hF.preimage continuous_inl
    obtain ⟨f, hf_cont, hfx, hfF⟩ :=
      CompletelyRegularSpace.completely_regular x (Sum.inl ⁻¹' F) hFx hpF
    refine ⟨Sum.elim f (fun _ ↦ 1), hf_cont.sumElim continuous_const, hfx, ?_⟩
    rintro (y | ⟨⟩) hy
    · exact hfF hy
    · rfl
  | inr u =>
    refine ⟨Sum.elim (fun _ ↦ 1) (fun _ ↦ 0),
      continuous_const.sumElim continuous_const, rfl, ?_⟩
    rintro (y | ⟨⟩) hy
    · rfl
    · cases u; exact absurd hy hpF

private lemma t35Space_sum_unit (X : Type u) [TopologicalSpace X] [T35Space X] :
    T35Space (X ⊕ Unit) := by
  have : CompletelyRegularSpace (X ⊕ Unit) := completelyRegularSpace_sum_unit X
  exact T35Space.mk

/-- Every Markov free Boolean topological group $B_M(X)$ on a Tychonoff space $X$ is Hausdorff. -/
theorem t2Space_markovFreeBooleanTopologicalGroup (X : Type u) [TopologicalSpace X]
    [T35Space X] : T2Space (MarkovFreeBooleanTopologicalGroup X) := by
  have : T35Space (X ⊕ Unit) := t35Space_sum_unit X
  have : T2Space (FreeBooleanTopologicalGroup (X ⊕ Unit) (Sum.inr ())) :=
    t2Space_freeBooleanTopologicalGroup (X ⊕ Unit) (Sum.inr ())
  exact (MarkovFreeBooleanTopologicalGroup.markovEquivGraevSum X).toHomeomorph.isEmbedding.t2Space

/-- For every completely regular (in particular, Tychonoff) space $X$, the canonical map
`MarkovFreeBooleanTopologicalGroup.of : X → MarkovFreeBooleanTopologicalGroup X` is a topological
embedding. -/
theorem isEmbedding_markovFreeBooleanTopologicalGroup_of (X : Type u) [TopologicalSpace X]
    [CompletelyRegularSpace X] :
    Topology.IsEmbedding
      (MarkovFreeBooleanTopologicalGroup.of : X → MarkovFreeBooleanTopologicalGroup X) := by
  have : CompletelyRegularSpace (X ⊕ Unit) := completelyRegularSpace_sum_unit X
  have hcomp :
      Topology.IsEmbedding
        ((MarkovFreeBooleanTopologicalGroup.markovEquivGraevSum X).symm ∘
          FreeBooleanTopologicalGroup.of (X ⊕ Unit) (Sum.inr ()) ∘ Sum.inl) :=
    (MarkovFreeBooleanTopologicalGroup.markovEquivGraevSum
      X).symm.toHomeomorph.isEmbedding.comp
      ((isEmbedding_of_of_completelyRegularSpace (X ⊕ Unit) (Sum.inr ())).comp
        Topology.IsEmbedding.inl)
  have hfun :
      (MarkovFreeBooleanTopologicalGroup.of : X → MarkovFreeBooleanTopologicalGroup X) =
        (MarkovFreeBooleanTopologicalGroup.markovEquivGraevSum X).symm ∘
          FreeBooleanTopologicalGroup.of (X ⊕ Unit) (Sum.inr ()) ∘ Sum.inl := by
    funext x
    simp [← MarkovFreeBooleanTopologicalGroup.markovEquivGraevSum_of]
  simpa [hfun] using hcomp

/-- **Section 1.1 reduction (`B_M(X) ≃ₜ+ B(X ⊕ {*})`)**: For every Tychonoff space $X$, the
free Boolean topological group $B_M(X)$ in the sense of Markov is Weil complete if and only if $X$
is Dieudonné complete. -/
theorem isWeilComplete_markovFreeBooleanTopologicalGroup_iff
    (X : Type u) [TopologicalSpace X] [T35Space X] :
    TopologicalAddGroup.IsWeilComplete (MarkovFreeBooleanTopologicalGroup X) ↔
      TopologicalSpace.IsDieudonneComplete X := by
  have hunit : TopologicalSpace.IsDieudonneComplete Unit :=
    TopologicalSpace.IsDieudonneComplete.of_compactSpace
  have : T35Space (X ⊕ Unit) := t35Space_sum_unit X
  calc TopologicalAddGroup.IsWeilComplete (MarkovFreeBooleanTopologicalGroup X)
      ↔ TopologicalAddGroup.IsWeilComplete
          (FreeBooleanTopologicalGroup (X ⊕ Unit) (Sum.inr ())) :=
        (MarkovFreeBooleanTopologicalGroup.markovEquivGraevSum X).isWeilComplete_iff
    _ ↔ TopologicalSpace.IsDieudonneComplete (X ⊕ Unit) :=
        isWeilComplete_freeBooleanTopologicalGroup_iff (X ⊕ Unit) (Sum.inr ())
    _ ↔ TopologicalSpace.IsDieudonneComplete X ∧ TopologicalSpace.IsDieudonneComplete Unit :=
        TopologicalSpace.isDieudonneComplete_sum_iff
    _ ↔ TopologicalSpace.IsDieudonneComplete X :=
        and_iff_left hunit

/-- Concrete positive witness for Theorem 2.1: the free Boolean topological group $B(\mathbb{R}, 0)$
on the real line $\mathbb{R}$ is Weil complete. -/
theorem isWeilComplete_freeBooleanTopologicalGroup_real :
    TopologicalAddGroup.IsWeilComplete (FreeBooleanTopologicalGroup ℝ (0 : ℝ)) :=
  isWeilComplete_freeBooleanTopologicalGroup_of_isDieudonneComplete ℝ
    TopologicalSpace.isDieudonneComplete_real (0 : ℝ)

/-- Concrete positive witness for Theorem 2.1 on a non-locally-compact Polish space: the free
Boolean topological group $B(\mathbb{R}^{\mathbb{N}}, 0)$ is Weil complete. -/
theorem isWeilComplete_freeBooleanTopologicalGroup_nat_arrow_real :
    TopologicalAddGroup.IsWeilComplete (FreeBooleanTopologicalGroup (ℕ → ℝ) (fun _ ↦ (0 : ℝ))) :=
  isWeilComplete_freeBooleanTopologicalGroup_of_isDieudonneComplete (ℕ → ℝ)
    TopologicalSpace.isDieudonneComplete_nat_arrow_real (fun _ ↦ (0 : ℝ))

/-- Concrete positive witness for the Markov free Boolean topological group $B_M(\mathbb{R})$:
$B_M(\mathbb{R})$ is Weil complete. -/
theorem isWeilComplete_markovFreeBooleanTopologicalGroup_real :
    TopologicalAddGroup.IsWeilComplete (MarkovFreeBooleanTopologicalGroup ℝ) :=
  (isWeilComplete_markovFreeBooleanTopologicalGroup_iff ℝ).mpr
    TopologicalSpace.isDieudonneComplete_real

/-- Concrete positive witness for Corollary 2.7: since $[0, 1] \subset \mathbb{R}$ is a retract of
$\mathbb{R}$ (hence $P$-embedded in $\mathbb{R}$), the canonical continuous bijection
$B([0, 1], 0) \to B([0, 1] \mid \mathbb{R})$ is a topological embedding. -/
theorem isInducing_subgroupInclusion_Icc_zero_one :
    Topology.IsInducing
      (subgroupInclusion (Set.Icc (0 : ℝ) 1) (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)) := by
  rw [isInducing_subgroupInclusion_iff_isPEmbedded, TopologicalSpace.isPEmbedded_iff]
  intro ϱ hϱ_ps hϱ_cont
  let r : ℝ → Set.Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨max 0 (min 1 x), le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩
  have hr_cont : Continuous r :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have hr_id : ∀ y : Set.Icc (0 : ℝ) 1, r y = y := fun y ↦
    Subtype.ext (by simp [r, min_eq_right y.2.2, max_eq_right y.2.1])
  let ϱX : ℝ → ℝ → ℝ := fun x y ↦ ϱ (r x) (r y)
  have hϱX_ps : QuasiUniformity.IsPseudometric ϱX := by
    rw [QuasiUniformity.isPseudometric_iff] at hϱ_ps ⊢
    exact ⟨⟨⟨fun _ _ ↦ hϱ_ps.1.1.1 _ _, fun _ ↦ hϱ_ps.1.1.2 _⟩,
      fun _ _ _ ↦ hϱ_ps.1.2 _ _ _⟩, fun _ _ ↦ hϱ_ps.2 _ _⟩
  have hϱX_cont : QuasiUniformity.IsContinuousPremetric ϱX :=
    QuasiUniformity.isContinuousPremetric_iff.mpr <|
      (QuasiUniformity.isContinuousPremetric_iff.mp hϱ_cont).comp (hr_cont.prodMap hr_cont)
  exact ⟨ϱX, hϱX_ps, hϱX_cont, fun a b ↦ by simp [ϱX, hr_id a, hr_id b]⟩

/-- Concrete negative witness for Corollary 2.7: since $(0, 1) \subset \mathbb{R}$ is not
$P$-embedded in $\mathbb{R}$, the canonical continuous bijection
$B((0, 1), 1/2) \to B((0, 1) \mid \mathbb{R})$ is not a topological embedding. -/
theorem not_isInducing_subgroupInclusion_Ioo_zero_one :
    ¬ Topology.IsInducing
      (subgroupInclusion (Set.Ioo (0 : ℝ) 1) (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)) := by
  rw [isInducing_subgroupInclusion_iff_isPEmbedded]
  exact TopologicalSpace.not_isPEmbedded_Ioo_zero_one

end MainTheorem

end

end Papers.arxiv_2507_12289
