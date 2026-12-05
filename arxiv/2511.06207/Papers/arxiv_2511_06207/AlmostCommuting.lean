module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Li, Xinsheng Wang, Jianjie Zhao, "Mean
   Li-Yorke chaos for a sequence of operators on Banach spaces", arXiv:2511.06207,
   https://arxiv.org/abs/2511.06207v1, DOI: https://doi.org/10.1007/s10473-026-0308-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2511_06207.Defs
public import Papers.arxiv_2511_06207.IrregularManifold
public import Papers.arxiv_2511_06207.Submultiplicative

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Papers.arxiv_2511_06207.MeanEquicontinuity
import Papers.arxiv_2511_06207.MeanLiYorke

/-!
# Almost-Commuting Operator Sequences and the Mean Li-Yorke Chaos Criterion

This file formalizes the second half of Section 4 of *Mean Li-Yorke chaos for a sequence of
operators on Banach spaces* (`main.tex`, `arXiv:2511.06207v1`)
under standard Lean axioms:

- Submodules of subsequential Cesàro null vectors (`cesaroZeroSubmodule`) and their operator
  invariance under almost-commuting sequences along index sequences tending to infinity.
- Equivalent characterizations of mean Li-Yorke chaos for almost-commuting, submultiplicative
  operator sequences on Banach spaces via mean Li-Yorke pairs, absolutely mean semi-irregular
  vectors, absolutely mean irregular vectors, and closed invariant subspaces carrying a residual
  set of absolutely mean irregular vectors.
- Density of absolutely mean irregular vectors inside the set of absolutely mean semi-irregular
  vectors for almost-commuting, submultiplicative operator sequences on Banach spaces.
- Sufficiency of the mean Li-Yorke chaos criterion on general Banach spaces and equivalence with
  mean Li-Yorke chaos for almost-commuting, submultiplicative operator sequences.
- Counterexamples on $\ell^1(\mathbb{N}, \mathbb{R})$ illustrating the necessity of the two
  repaired hypotheses in Section 4, together with the joint non-vacuity witness given by powers
  of Rolewicz's operator $2 B$ on $\ell^1(\mathbb{N}, \mathbb{R})$.

## Main declarations

- `cesaroZeroSubmodule`, `mem_cesaroZeroSubmodule_def`, `mem_cesaroZeroSubmodule_iff`,
  `cesaroZeroSubmodule_invariant`, `cesaroZeroSubmodule_invariant_of_strictMono`
- `setOf_isAbsMeanIrregular_restrictOpSeq_eq`,
  `meanLiYorkeChaotic_almostCommuting_submultiplicative_tfae`,
  `isMeanLiYorkeChaotic_iff_exists_isAbsMeanIrregular`,
  `isMeanLiYorkeChaotic_iff_exists_invariant_closed_residual_isAbsMeanIrregular`
- `absMeanSemiIrregular_subset_closure_absMeanIrregular`,
  `dense_absMeanIrregular_in_absMeanSemiIrregular`
- `isMeanLiYorkeChaotic_of_hasMeanLiYorkeChaosCriterion`,
  `isMeanLiYorkeChaotic_iff_hasMeanLiYorkeChaosCriterion`
- `exists_almostCommuting_l1_not_invariant_cesaroZeroSubmodule`,
  `exists_almostCommuting_submultiplicative_l1_not_chaotic_unguarded_criterion`,
  `rolewiczOpSeq`, `rolewiczOpSeq_def`, `rolewiczOpSeq_joint_witness`

## Source correspondence

Corresponds to Section 4 (`\label{sec:LYsub}`, lines 1065–1186) of
`main.tex` (`arXiv:2511.06207v1`):
- Proposition (`\label{prop:inv}`, lines 1074–1101): `cesaroZeroSubmodule`,
  `cesaroZeroSubmodule_invariant`, `cesaroZeroSubmodule_invariant_of_strictMono`.
- Theorem (`\label{thm:euqi-lmyc}`, lines 1105–1145):
  `setOf_isAbsMeanIrregular_restrictOpSeq_eq`,
  `meanLiYorkeChaotic_almostCommuting_submultiplicative_tfae`,
  `isMeanLiYorkeChaotic_iff_exists_isAbsMeanIrregular`,
  `isMeanLiYorkeChaotic_iff_exists_invariant_closed_residual_isAbsMeanIrregular`.
- Corollary (lines 1148–1151): `absMeanSemiIrregular_subset_closure_absMeanIrregular`,
  `dense_absMeanIrregular_in_absMeanSemiIrregular`.
- Theorem (lines 1167–1180): `isMeanLiYorkeChaotic_of_hasMeanLiYorkeChaosCriterion`,
  `isMeanLiYorkeChaotic_iff_hasMeanLiYorkeChaosCriterion`.

## Formalization Notes

Two minor statement discrepancies in Section 4 of `arXiv:2511.06207v1` are repaired and
accompanied by counterexamples on $\ell^1(\mathbb{N}, \mathbb{R})$ (see
`README.md#formalization-notes`):
- In `\label{prop:inv}` (lines 1074–1101), invariance of `cesaroZeroSubmodule T N` under `T k`
  uses the Stolz–Cesàro limit $\frac{1}{N_n} \sum_{i=1}^{N_n} \|(T_i T_k - T_k T_i) x\| \to 0$,
  which requires $N_n \to \infty$ (`Filter.Tendsto N Filter.atTop Filter.atTop`, satisfied in all
  downstream applications where `N` is strictly increasing); without $N_n \to \infty$, invariance
  fails (`exists_almostCommuting_l1_not_invariant_cesaroZeroSubmodule`).
- In the mean Li-Yorke chaos criterion and its equivalence theorem (lines 1155–1180), condition
  (2) normalizes $y_k / \|y_k\|$ on line 1172 and therefore requires $y_k \neq 0$ (included in
  `HasMeanLiYorkeChaosCriterion`); without $y_k \neq 0$, $X_0 = \{0\}$ and $y_k = 0$ satisfy the
  unguarded inequality for non-chaotic sequences
  (`exists_almostCommuting_submultiplicative_l1_not_chaotic_unguarded_criterion`).
-/

public section

open scoped ENNReal Topology

namespace Papers.arxiv_2511_06207

/-! ### Invariant Cesàro-null submodules for almost-commuting sequences -/

section CesaroZeroSubmodule

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma tendsto_pnatCast_real_atTop :
    Filter.Tendsto (fun n : ℕ+ ↦ ((n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_gt b
  refine ⟨⟨m + 1, Nat.succ_pos m⟩, fun n hn ↦ hm.le.trans ?_⟩
  exact_mod_cast (Nat.le_succ m).trans hn

private lemma tendsto_cesaro_pnat_zero {u : ℕ+ → ℝ} (hu_nonneg : ∀ i : ℕ+, 0 ≤ u i)
    (hu : Filter.Tendsto u Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ+ ↦ (∑ i ∈ Finset.Icc (1 : ℕ+) n, u i) / (n : ℕ))
      Filter.atTop (nhds 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ Filter.Eventually.of_forall fun n ↦
    ha.trans_le (div_nonneg (Finset.sum_nonneg fun i _ ↦ hu_nonneg i) (Nat.cast_nonneg _)),
    fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hu).2 (ε / 2) (half_pos hε))
  let S : ℝ := ∑ i ∈ Finset.Icc (1 : ℕ+) M, u i
  have hS_ev : ∀ᶠ n : ℕ+ in Filter.atTop, S / ((n : ℕ) : ℝ) < ε / 2 :=
    (tendsto_order.mp ((tendsto_const_nhds (x := S)).div_atTop tendsto_pnatCast_real_atTop)).2
      (ε / 2) (half_pos hε)
  filter_upwards [hS_ev] with n hnS
  have hsum_le : ∑ i ∈ Finset.Icc (1 : ℕ+) n, u i ≤ S + ((n : ℕ) : ℝ) * (ε / 2) := by
    have hpt : ∀ i ∈ Finset.Icc (1 : ℕ+) n, u i ≤ (if i ≤ M then u i else 0) + ε / 2 := by
      intro i _
      split_ifs with hi
      · linarith
      · push Not at hi; exact le_trans (hM i hi.le).le (by linarith)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, PNat.card_Icc]
    have hcard : (n : ℕ) + 1 - (1 : ℕ+) = (n : ℕ) := by change (n : ℕ) + 1 - 1 = (n : ℕ); omega
    rw [hcard, ← Finset.sum_filter]; gcongr
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦ hu_nonneg i
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢; exact ⟨hi.1.1, hi.2⟩
  have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
  have hdiv : (∑ i ∈ Finset.Icc (1 : ℕ+) n, u i) / (n : ℕ) ≤ S / (n : ℕ) + ε / 2 :=
    (div_le_div_of_nonneg_right hsum_le hn_pos.le).trans_eq
      (by rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne'])
  linarith

private lemma strictMono_pnat_tendsto_atTop {N : ℕ → ℕ+} (hN : StrictMono N) :
    Filter.Tendsto N Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_
  have hnat : StrictMono (fun n : ℕ ↦ (N n : ℕ)) := fun _ _ hab ↦ hN hab
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (hnat.tendsto_atTop.eventually (Filter.eventually_ge_atTop (M : ℕ)))
  exact ⟨K, fun n hn ↦ hK n hn⟩

/-- The linear subspace `{x : X | cesaroNormAvg T (N n) x → 0}` of vectors whose Cesàro norm
averages along an index sequence `N : ℕ → ℕ+` converge to `0`. -/
def cesaroZeroSubmodule (T : ℕ+ → X →L[𝕜] X) (N : ℕ → ℕ+) : Submodule 𝕜 X where
  carrier := {x : X | Filter.Tendsto (fun n ↦ cesaroNormAvg T (N n) x) Filter.atTop (nhds 0)}
  zero_mem' := by simp
  add_mem' {x y} hx hy :=
    squeeze_zero (fun n ↦ cesaroNormAvg_nonneg T (N n) (x + y))
      (fun n ↦ cesaroNormAvg_add_le T (N n) x y) (by simpa using hx.add hy)
  smul_mem' c {_} hx := by simpa [cesaroNormAvg_smul] using hx.const_mul ‖c‖

/-- Definitional unfolding of membership in `cesaroZeroSubmodule`. -/
theorem mem_cesaroZeroSubmodule_def (T : ℕ+ → X →L[𝕜] X) (N : ℕ → ℕ+) (x : X) :
    x ∈ cesaroZeroSubmodule T N ↔
      Filter.Tendsto (fun n ↦ cesaroNormAvg T (N n) x) Filter.atTop (nhds 0) := by
  unfold cesaroZeroSubmodule; rfl

@[simp, grind =]
theorem mem_cesaroZeroSubmodule_iff (T : ℕ+ → X →L[𝕜] X) (N : ℕ → ℕ+) (x : X) :
    x ∈ cesaroZeroSubmodule T N ↔
      Filter.Tendsto (fun n ↦ cesaroNormAvg T (N n) x) Filter.atTop (nhds 0) :=
  mem_cesaroZeroSubmodule_def T N x

/-- If `T` is an almost-commuting sequence of bounded linear operators on `X` and `N : ℕ → ℕ+`
tends to infinity, then `cesaroZeroSubmodule T N` is invariant under `T k` for every `k : ℕ+`. -/
theorem cesaroZeroSubmodule_invariant {T : ℕ+ → X →L[𝕜] X}
    (hcomm : IsAlmostCommutingOpSeq T) {N : ℕ → ℕ+}
    (hN : Filter.Tendsto N Filter.atTop Filter.atTop) (k : ℕ+) {x : X}
    (hx : x ∈ cesaroZeroSubmodule T N) :
    T k x ∈ cesaroZeroSubmodule T N := by
  rw [mem_cesaroZeroSubmodule_iff] at hx ⊢
  rw [isAlmostCommutingOpSeq_iff] at hcomm
  let u : ℕ+ → ℝ := fun i ↦ ‖T i (T k x) - T k (T i x)‖
  have hcomm_avg : Filter.Tendsto
      (fun n : ℕ ↦ (∑ i ∈ Finset.Icc (1 : ℕ+) (N n), u i) / (N n : ℕ)) Filter.atTop (nhds 0) :=
    (tendsto_cesaro_pnat_zero (fun i ↦ norm_nonneg _)
      (tendsto_zero_iff_norm_tendsto_zero.mp (hcomm x k))).comp hN
  have hx_mul : Filter.Tendsto (fun n : ℕ ↦ ‖T k‖ * cesaroNormAvg T (N n) x)
      Filter.atTop (nhds 0) := by simpa using hx.const_mul ‖T k‖
  refine squeeze_zero (fun n ↦ cesaroNormAvg_nonneg T (N n) (T k x)) (fun n ↦ ?_)
    (by simpa using hcomm_avg.add hx_mul)
  rw [cesaroNormAvg_def, cesaroNormAvg_def, ← mul_div_assoc, ← add_div, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  gcongr with i _
  have hsplit : T i (T k x) = (T i (T k x) - T k (T i x)) + T k (T i x) := by abel
  calc
    ‖T i (T k x)‖ = ‖(T i (T k x) - T k (T i x)) + T k (T i x)‖ := by rw [← hsplit]
    _ ≤ u i + ‖T k (T i x)‖ := norm_add_le _ _
    _ ≤ u i + ‖T k‖ * ‖T i x‖ := add_le_add_right ((T k).le_opNorm (T i x)) _

/-- If `T` is an almost-commuting sequence of bounded linear operators on `X` and `N : ℕ → ℕ+`
is strictly increasing, then `cesaroZeroSubmodule T N` is invariant under `T k` for every
`k : ℕ+`. -/
theorem cesaroZeroSubmodule_invariant_of_strictMono {T : ℕ+ → X →L[𝕜] X}
    (hcomm : IsAlmostCommutingOpSeq T) {N : ℕ → ℕ+} (hN : StrictMono N) (k : ℕ+) {x : X}
    (hx : x ∈ cesaroZeroSubmodule T N) :
    T k x ∈ cesaroZeroSubmodule T N :=
  cesaroZeroSubmodule_invariant hcomm (strictMono_pnat_tendsto_atTop hN) k hx

end CesaroZeroSubmodule

/-! ### Mean Li-Yorke chaos for almost-commuting submultiplicative sequences -/

section CharacterizationsAndDensity

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- For any `T`-invariant submodule `X₀`, the set of absolutely mean irregular vectors of the
restricted sequence `restrictOpSeq T X₀ hinv` in `X₀` coincides with the set of vectors in `X₀`
whose coercion to `X` is absolutely mean irregular for `T`. -/
theorem setOf_isAbsMeanIrregular_restrictOpSeq_eq {T : ℕ+ → X →L[𝕜] X}
    (X₀ : Submodule 𝕜 X) (hinv : ∀ (i : ℕ+), ∀ x ∈ X₀, T i x ∈ X₀) :
    {x : X₀ | IsAbsMeanIrregular (restrictOpSeq T X₀ hinv) x} =
      {x : X₀ | IsAbsMeanIrregular T (x : X)} := by
  ext x; exact isAbsMeanIrregular_restrictOpSeq_iff T X₀ hinv x

private lemma exists_invariant_closed_residual_of_isAbsMeanSemiIrregular [CompleteSpace X]
    {T : ℕ+ → X →L[𝕜] X} (hcomm : IsAlmostCommutingOpSeq T)
    (hsub : IsSubmultiplicativeOpSeq T) {x₀ : X} (hx₀ : IsAbsMeanSemiIrregular T x₀) :
    ∃ X₀ : Submodule 𝕜 X, x₀ ∈ X₀ ∧ IsClosed (X₀ : Set X) ∧
      (∀ (i : ℕ+), ∀ x ∈ X₀, T i x ∈ X₀) ∧
      {x : X₀ | IsAbsMeanIrregular T (x : X)} ∈ residual X₀ := by
  rw [isAbsMeanSemiIrregular_iff] at hx₀
  obtain ⟨n, hn_mono, hn_zero⟩ := (meanLiminf_eq_zero_iff_exists_strictMono T x₀).mp hx₀.1
  let W₀ : Submodule 𝕜 X := cesaroZeroSubmodule T n
  have hx₀_W₀ : x₀ ∈ W₀ := (mem_cesaroZeroSubmodule_iff T n x₀).mpr hn_zero
  let X₀ : Submodule 𝕜 X := W₀.topologicalClosure
  have hX₀_closed : IsClosed (X₀ : Set X) := W₀.isClosed_topologicalClosure
  have : CompleteSpace X₀ := hX₀_closed.completeSpace_coe
  have hX₀_inv : ∀ (i : ℕ+), ∀ x ∈ X₀, T i x ∈ X₀ := fun i x hx ↦ by
    have hsub_pre : (W₀ : Set X) ⊆ (T i) ⁻¹' (X₀ : Set X) := fun y hy ↦
      W₀.le_topologicalClosure (cesaroZeroSubmodule_invariant_of_strictMono hcomm hn_mono i hy)
    have hx_cl : x ∈ closure (W₀ : Set X) := W₀.topologicalClosure_coe ▸ hx
    exact closure_minimal hsub_pre (hX₀_closed.preimage (T i).continuous) hx_cl
  let S := restrictOpSeq T X₀ hX₀_inv
  have hsub_S : IsSubmultiplicativeOpSeq S := hsub.restrictOpSeq X₀ hX₀_inv
  have hd_cell : Dense (MProxCell S 0) := by
    refine Metric.dense_iff.mpr fun z ε hε ↦ ?_
    have hz_cl : (z : X) ∈ closure (W₀ : Set X) := W₀.topologicalClosure_coe ▸ z.2
    obtain ⟨y, hyW₀, hy_dist⟩ := Metric.mem_closure_iff.mp hz_cl ε hε
    refine ⟨⟨y, W₀.le_topologicalClosure hyW₀⟩, ?_, ?_⟩
    · rwa [Metric.mem_ball, Subtype.dist_eq, dist_comm]
    · rw [mem_MProxCell_iff, isMeanProximalPair_iff, zero_sub, meanLiminf_neg,
        meanLiminf_restrictOpSeq]
      exact (meanLiminf_eq_zero_iff_exists_strictMono T y).mpr
        ⟨n, hn_mono, (mem_cesaroZeroSubmodule_iff T n y).mp hyW₀⟩
  have hpos_S : ∃ z : X₀, 0 < meanLimsup S z :=
    ⟨⟨x₀, W₀.le_topologicalClosure hx₀_W₀⟩, by simpa [S] using hx₀.2⟩
  have hiff : (Dense (MProxCell S 0) ∧ ∃ z : X₀, 0 < meanLimsup S z) ↔
      {z : X₀ | IsAbsMeanIrregular S z} ∈ residual X₀ :=
    (denselyMeanLiYorkeSubmultiplicative_banach_tfae hsub_S).out 5 3
  have hres_S : {z : X₀ | IsAbsMeanIrregular S z} ∈ residual X₀ := hiff.mp ⟨hd_cell, hpos_S⟩
  rw [setOf_isAbsMeanIrregular_restrictOpSeq_eq X₀ hX₀_inv] at hres_S
  exact ⟨X₀, W₀.le_topologicalClosure hx₀_W₀, hX₀_closed, hX₀_inv, hres_S⟩

/-- For an almost-commuting, submultiplicative sequence `T` of bounded linear operators on a
Banach space `X`, existence of a mean Li-Yorke pair, existence of an absolutely mean
semi-irregular vector, mean Li-Yorke chaos, existence of an absolutely mean irregular vector, and
existence of a `T`-invariant closed subspace of `X` with a residual set of absolutely mean
irregular vectors are all equivalent. -/
theorem meanLiYorkeChaotic_almostCommuting_submultiplicative_tfae [CompleteSpace X]
    {T : ℕ+ → X →L[𝕜] X} (hcomm : IsAlmostCommutingOpSeq T)
    (hsub : IsSubmultiplicativeOpSeq T) :
    List.TFAE
      [∃ x y : X, IsMeanLiYorkePair T x y,
        ∃ x : X, IsAbsMeanSemiIrregular T x,
        IsMeanLiYorkeChaotic T,
        ∃ x : X, IsAbsMeanIrregular T x,
        ∃ X₀ : Submodule 𝕜 X, IsClosed (X₀ : Set X) ∧
          (∀ (i : ℕ+), ∀ x ∈ X₀, T i x ∈ X₀) ∧
          {x : X₀ | IsAbsMeanIrregular T (x : X)} ∈ residual X₀] := by
  have hbase := meanLiYorkeChaotic_tfae T
  tfae_have 3 → 1 := (hbase.out 1 2).mp
  tfae_have 1 → 2 := (hbase.out 2 3).mp
  tfae_have 2 → 3 := (hbase.out 3 1).mp
  tfae_have 2 → 5 := by
    rintro ⟨x₀, hx₀⟩
    obtain ⟨X₀, _, hclosed, hinv, hres⟩ :=
      exists_invariant_closed_residual_of_isAbsMeanSemiIrregular hcomm hsub hx₀
    exact ⟨X₀, hclosed, hinv, hres⟩
  tfae_have 5 → 4 := by
    rintro ⟨X₀, hclosed, _, hres⟩
    have : CompleteSpace X₀ := hclosed.completeSpace_coe
    obtain ⟨z, hz⟩ := (dense_of_mem_residual hres).nonempty
    exact ⟨(z : X), hz⟩
  tfae_have 4 → 2 := by
    rintro ⟨x, hx⟩
    rw [isAbsMeanIrregular_iff] at hx
    exact ⟨x, (isAbsMeanSemiIrregular_iff T x).mpr ⟨hx.1, hx.2 ▸ ENNReal.zero_lt_top⟩⟩
  tfae_finish

/-- On a Banach space `X`, an almost-commuting, submultiplicative operator sequence `T` is mean
Li-Yorke chaotic if and only if it admits an absolutely mean irregular vector. -/
theorem isMeanLiYorkeChaotic_iff_exists_isAbsMeanIrregular [CompleteSpace X]
    {T : ℕ+ → X →L[𝕜] X} (hcomm : IsAlmostCommutingOpSeq T)
    (hsub : IsSubmultiplicativeOpSeq T) :
    IsMeanLiYorkeChaotic T ↔ ∃ x : X, IsAbsMeanIrregular T x :=
  (meanLiYorkeChaotic_almostCommuting_submultiplicative_tfae hcomm hsub).out 3 4

/-- On a Banach space `X`, an almost-commuting, submultiplicative operator sequence `T` is mean
Li-Yorke chaotic if and only if `X` admits a `T`-invariant closed linear subspace carrying a
residual subset of absolutely mean irregular vectors. -/
theorem isMeanLiYorkeChaotic_iff_exists_invariant_closed_residual_isAbsMeanIrregular
    [CompleteSpace X] {T : ℕ+ → X →L[𝕜] X} (hcomm : IsAlmostCommutingOpSeq T)
    (hsub : IsSubmultiplicativeOpSeq T) :
    IsMeanLiYorkeChaotic T ↔
      ∃ X₀ : Submodule 𝕜 X, IsClosed (X₀ : Set X) ∧
        (∀ (i : ℕ+), ∀ x ∈ X₀, T i x ∈ X₀) ∧
        {x : X₀ | IsAbsMeanIrregular T (x : X)} ∈ residual X₀ :=
  (meanLiYorkeChaotic_almostCommuting_submultiplicative_tfae hcomm hsub).out 3 5

/-- For an almost-commuting, submultiplicative sequence `T` of bounded linear operators on a
Banach space `X`, every absolutely mean semi-irregular vector lies in the closure of the set of
absolutely mean irregular vectors. -/
theorem absMeanSemiIrregular_subset_closure_absMeanIrregular [CompleteSpace X]
    {T : ℕ+ → X →L[𝕜] X} (hcomm : IsAlmostCommutingOpSeq T)
    (hsub : IsSubmultiplicativeOpSeq T) :
    {x : X | IsAbsMeanSemiIrregular T x} ⊆ closure {x : X | IsAbsMeanIrregular T x} := by
  intro x₀ hx₀
  obtain ⟨X₀, hx₀_mem, hclosed, _, hres⟩ :=
    exists_invariant_closed_residual_of_isAbsMeanSemiIrregular hcomm hsub hx₀
  have : CompleteSpace X₀ := hclosed.completeSpace_coe
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨z, hz_ball, hz_irreg⟩ :=
    Metric.dense_iff.mp (dense_of_mem_residual hres) ⟨x₀, hx₀_mem⟩ ε hε
  rw [Metric.mem_ball, Subtype.dist_eq, dist_comm] at hz_ball
  exact ⟨(z : X), hz_irreg, hz_ball⟩

/-- For an almost-commuting, submultiplicative sequence `T` of bounded linear operators on a
Banach space `X`, the set of absolutely mean irregular vectors is dense in the subspace of
absolutely mean semi-irregular vectors. -/
theorem dense_absMeanIrregular_in_absMeanSemiIrregular [CompleteSpace X]
    {T : ℕ+ → X →L[𝕜] X} (hcomm : IsAlmostCommutingOpSeq T)
    (hsub : IsSubmultiplicativeOpSeq T) :
    Dense ((Subtype.val : {x : X // IsAbsMeanSemiIrregular T x} → X) ⁻¹'
      {x : X | IsAbsMeanIrregular T x}) := by
  refine Metric.dense_iff.mpr fun u ε hε ↦ ?_
  obtain ⟨y, hy_irreg, hy_dist⟩ := Metric.mem_closure_iff.mp
    (absMeanSemiIrregular_subset_closure_absMeanIrregular hcomm hsub u.2) ε hε
  have hy_semi : IsAbsMeanSemiIrregular T y := by
    rw [Set.mem_ofPred_eq, isAbsMeanIrregular_iff] at hy_irreg
    exact (isAbsMeanSemiIrregular_iff T y).mpr ⟨hy_irreg.1, hy_irreg.2 ▸ ENNReal.zero_lt_top⟩
  refine ⟨⟨y, hy_semi⟩, ?_, hy_irreg⟩
  rwa [Metric.mem_ball, Subtype.dist_eq, dist_comm]

end CharacterizationsAndDensity

/-! ### Equivalence with the mean Li-Yorke chaos criterion -/

section ChaosCriterion

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Every sequence of bounded linear operators on a Banach space `X` satisfying the mean Li-Yorke
chaos criterion is mean Li-Yorke chaotic. -/
theorem isMeanLiYorkeChaotic_of_hasMeanLiYorkeChaosCriterion [CompleteSpace X]
    {T : ℕ+ → X →L[𝕜] X} (hcrit : HasMeanLiYorkeChaosCriterion T) :
    IsMeanLiYorkeChaotic T := by
  rw [hasMeanLiYorkeChaosCriterion_iff] at hcrit
  obtain ⟨X₀, hX₀_liminf, y, N, hy_mem_ne, hy_avg⟩ := hcrit
  by_cases hpos : ∃ x ∈ X₀, 0 < meanLimsup T x
  · obtain ⟨x, hxX₀, hx_pos⟩ := hpos
    exact (isMeanLiYorkeChaotic_iff_exists_isAbsMeanSemiIrregular T).mpr
      ⟨x, (isAbsMeanSemiIrregular_iff T x).mpr ⟨hX₀_liminf x hxX₀, hx_pos⟩⟩
  · have hX₀_limsup : ∀ x ∈ X₀, meanLimsup T x = 0 := fun x hx ↦ by
      by_contra hne; exact hpos ⟨x, hx, pos_iff_ne_zero.mpr hne⟩
    have hspan_limsup : ∀ z ∈ Submodule.span 𝕜 X₀, meanLimsup T z = 0 := fun z hz ↦ by
      induction hz using Submodule.span_induction with
      | mem x hx => exact hX₀_limsup x hx
      | zero => exact meanLimsup_zero T
      | add u v _ _ ihu ihv =>
        exact nonpos_iff_eq_zero.mp ((meanLimsup_add_le T u v).trans (by simp [ihu, ihv]))
      | smul c u _ ihu => simp [ihu]
    let W := Submodule.span 𝕜 X₀
    let Z : Submodule 𝕜 X := W.topologicalClosure
    have : CompleteSpace Z := W.isClosed_topologicalClosure.completeSpace_coe
    let S : ℕ+ → Z →L[𝕜] X := fun i ↦ (T i).comp Z.subtypeL
    have havg_S : ∀ (n : ℕ+) (z : Z), cesaroNormAvg S n z = cesaroNormAvg T n (z : X) :=
      fun _ _ ↦ by simp [S, cesaroNormAvg_def]
    have havgENN_S : ∀ (n : ℕ+) (z : Z), cesaroNormAvgENN S n z = cesaroNormAvgENN T n (z : X) :=
      fun n z ↦ by simp [cesaroNormAvgENN_def, havg_S n z]
    have hlimsup_S : ∀ z : Z, meanLimsup S z = meanLimsup T (z : X) :=
      fun z ↦ by simp [meanLimsup_def, havgENN_S]
    have hliminf_S : ∀ z : Z, meanLiminf S z = meanLiminf T (z : X) :=
      fun z ↦ by simp [meanLiminf_def, havgENN_S]
    let idx : ℕ → ℕ+ := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
    let yNorm : ℕ → Z := fun k ↦
      ⟨((‖y (idx k)‖⁻¹ : ℝ) : 𝕜) • y (idx k), Z.smul_mem _ (hy_mem_ne (idx k)).1⟩
    let N' : ℕ → ℕ+ := fun k ↦ N (idx k)
    have hyNorm_bdd : Bornology.IsBounded (Set.range yNorm) := by
      refine (Metric.isBounded_closedBall (x := (0 : Z)) (r := 1)).subset ?_
      rintro _ ⟨k, rfl⟩
      have hy_pos : 0 < ‖y (idx k)‖ := norm_pos_iff.mpr (hy_mem_ne (idx k)).2
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖((‖y (idx k)‖⁻¹ : ℝ) : 𝕜) • y (idx k)‖ ≤ 1
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hy_pos),
        inv_mul_cancel₀ hy_pos.ne']
    have hsup_top : (⨆ k : ℕ, cesaroNormAvgENN S (N' k) (yNorm k)) = ⊤ := by
      rw [eq_top_iff]; refine le_of_forall_lt fun b hb ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_gt b.toReal
      have hy_pos : 0 < ‖y (idx k)‖ := norm_pos_iff.mpr (hy_mem_ne (idx k)).2
      have hge : ((k + 1 : ℕ) : ℝ) ≤ cesaroNormAvg S (N' k) (yNorm k) := by
        rw [havg_S]
        change ((k + 1 : ℕ) : ℝ) ≤
          cesaroNormAvg T (N (idx k)) (((‖y (idx k)‖⁻¹ : ℝ) : 𝕜) • y (idx k))
        rw [cesaroNormAvg_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hy_pos)]
        have hmul := mul_le_mul_of_nonneg_left (hy_avg (idx k)) (inv_pos.mpr hy_pos).le
        have hcancel : ‖y (idx k)‖⁻¹ * (((idx k : ℕ) : ℝ) * ‖y (idx k)‖) = ((k + 1 : ℕ) : ℝ) := by
          change ‖y (idx k)‖⁻¹ * (((k + 1 : ℕ) : ℝ) * ‖y (idx k)‖) = _
          field_simp [hy_pos.ne']
        rwa [hcancel] at hmul
      have hlt_avg : b < cesaroNormAvgENN S (N' k) (yNorm k) := by
        rw [← ENNReal.ofReal_toReal hb.ne,
          ofReal_lt_cesaroNormAvgENN_iff S (N' k) (yNorm k) ENNReal.toReal_nonneg]
        have hk1 : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
        exact (hk.trans hk1).trans_le hge
      exact hlt_avg.trans_le (le_iSup (fun j : ℕ ↦ cesaroNormAvgENN S (N' j) (yNorm j)) k)
    have hsens_S : IsMeanSensitive S :=
      isMeanSensitive_of_exists_bounded_iSup_eq_top ⟨yNorm, N', hyNorm_bdd, hsup_top⟩
    have hd_prox : Dense (MProxCell S 0) := by
      refine Metric.dense_iff.mpr fun z ε hε ↦ ?_
      have hz_cl : (z : X) ∈ closure (W : Set X) := W.topologicalClosure_coe ▸ z.2
      obtain ⟨w, hwW, hw_dist⟩ := Metric.mem_closure_iff.mp hz_cl ε hε
      refine ⟨⟨w, W.le_topologicalClosure hwW⟩, ?_, ?_⟩
      · rwa [Metric.mem_ball, Subtype.dist_eq, dist_comm]
      · rw [mem_MProxCell_iff, isMeanProximalPair_iff, zero_sub, meanLiminf_neg, hliminf_S]
        exact nonpos_iff_eq_zero.mp ((meanLiminf_le_meanLimsup T w).trans (hspan_limsup w hwW).le)
    have hres_prox : MProxCell S 0 ∈ residual Z :=
      residual_of_dense_Gδ (isGδ_MProxCell S 0) hd_prox
    obtain ⟨z₀, hz₀_prox, hz₀_top⟩ := (dense_of_mem_residual
      (Filter.inter_mem hres_prox hsens_S.mem_residual_meanLimsup_eq_top)).nonempty
    rw [mem_MProxCell_iff, isMeanProximalPair_iff, zero_sub, meanLiminf_neg, hliminf_S]
      at hz₀_prox
    rw [Set.mem_ofPred_eq, hlimsup_S] at hz₀_top
    exact (isMeanLiYorkeChaotic_iff_exists_isAbsMeanSemiIrregular T).mpr
      ⟨(z₀ : X), (isAbsMeanSemiIrregular_iff T (z₀ : X)).mpr
        ⟨hz₀_prox, hz₀_top ▸ ENNReal.zero_lt_top⟩⟩

/-- An almost-commuting, submultiplicative sequence `T` of bounded linear operators on a Banach
space `X` is mean Li-Yorke chaotic if and only if it satisfies the mean Li-Yorke chaos
criterion. -/
theorem isMeanLiYorkeChaotic_iff_hasMeanLiYorkeChaosCriterion [CompleteSpace X]
    {T : ℕ+ → X →L[𝕜] X} (hcomm : IsAlmostCommutingOpSeq T)
    (hsub : IsSubmultiplicativeOpSeq T) :
    IsMeanLiYorkeChaotic T ↔ HasMeanLiYorkeChaosCriterion T := by
  refine ⟨fun hchaotic ↦ ?_, isMeanLiYorkeChaotic_of_hasMeanLiYorkeChaosCriterion⟩
  obtain ⟨X₁, hX₁_closed, _, hR_res⟩ :=
    (isMeanLiYorkeChaotic_iff_exists_invariant_closed_residual_isAbsMeanIrregular hcomm hsub).mp
      hchaotic
  have : CompleteSpace X₁ := hX₁_closed.completeSpace_coe
  obtain ⟨z₀, hz₀⟩ := (dense_of_mem_residual hR_res).nonempty
  rw [Set.mem_ofPred_eq, isAbsMeanIrregular_iff] at hz₀
  have hz₀_ne : (z₀ : X) ≠ 0 := fun h0 ↦ by
    have htop := hz₀.2; rw [h0, meanLimsup_zero] at htop; exact ENNReal.zero_ne_top htop
  let X₀ : Set X := {x : X | x ∈ X₁ ∧ meanLiminf T x = 0}
  have hz₀_cl : (z₀ : X) ∈ (Submodule.span 𝕜 X₀).topologicalClosure :=
    (Submodule.span 𝕜 X₀).le_topologicalClosure (Submodule.subset_span ⟨z₀.2, hz₀.1⟩)
  choose N _ hN using fun k : ℕ+ ↦
    (meanLimsup_eq_top_iff T (z₀ : X)).mp hz₀.2 (((k : ℕ) : ℝ) * ‖(z₀ : X)‖) 1
  rw [hasMeanLiYorkeChaosCriterion_iff]
  exact ⟨X₀, fun x hx ↦ hx.2, fun _ ↦ (z₀ : X), N, fun _ ↦ ⟨hz₀_cl, hz₀_ne⟩, fun k ↦ (hN k).le⟩

end ChaosCriterion

/-! ### Errata counterexamples and Rolewicz joint witness on $\ell^1(\mathbb{N}, \mathbb{R})$ -/

section CounterexamplesAndRolewicz

private abbrev L1NatReal := lp (fun _ : ℕ ↦ ℝ) 1

private noncomputable def l1CoordSingle (i j : ℕ) : L1NatReal →L[ℝ] L1NatReal :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ lp.single 1 j (x i)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun c x ↦ by
        simpa [smul_eq_mul] using lp.single_smul (E := fun _ : ℕ ↦ ℝ) (𝕜 := ℝ) 1 j c (x i) }
    1 fun x ↦ by
      change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 j (x i)‖ ≤ 1 * ‖x‖
      rw [one_mul, lp.norm_single zero_lt_one]
      exact lp.norm_apply_le_norm one_ne_zero x i

@[simp]
private lemma l1CoordSingle_apply (i j : ℕ) (x : L1NatReal) :
    l1CoordSingle i j x = lp.single 1 j (x i) :=
  rfl

/-- On $\ell^1(\mathbb{N}, \mathbb{R})$, there exist an almost-commuting sequence `T` of bounded
linear operators, a constant index sequence `N : ℕ → ℕ+` (not tending to infinity), and a vector
`x ∈ cesaroZeroSubmodule T N` such that `T 2 x ∉ cesaroZeroSubmodule T N`. -/
theorem exists_almostCommuting_l1_not_invariant_cesaroZeroSubmodule :
    ∃ (T : ℕ+ → lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1)
      (N : ℕ → ℕ+) (x : lp (fun _ : ℕ ↦ ℝ) 1),
      IsAlmostCommutingOpSeq T ∧
        x ∈ cesaroZeroSubmodule T N ∧
        T 2 x ∉ cesaroZeroSubmodule T N := by
  let T₁ : L1NatReal →L[ℝ] L1NatReal := l1CoordSingle 1 1
  let T₂ : L1NatReal →L[ℝ] L1NatReal := l1CoordSingle 1 0 + l1CoordSingle 0 1
  let T : ℕ+ → L1NatReal →L[ℝ] L1NatReal :=
    fun i ↦ if i = 1 then T₁ else if i = 2 then T₂ else 0
  let N : ℕ → ℕ+ := fun _ ↦ 1
  let e₀ : L1NatReal := lp.single 1 0 1
  refine ⟨T, N, e₀, ?_, ?_, ?_⟩
  · rw [isAlmostCommutingOpSeq_iff]
    intro z k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (3 : ℕ+)] with i hi
    have hi1 : i ≠ 1 := fun h ↦ absurd (h ▸ hi) (by decide)
    have hi2 : i ≠ 2 := fun h ↦ absurd (h ▸ hi) (by decide)
    simp [T, hi1, hi2]
  · rw [mem_cesaroZeroSubmodule_iff]
    have hT1_e0 : T 1 e₀ = 0 := by simp [T, T₁, e₀]
    have havg : (fun n : ℕ ↦ cesaroNormAvg T (N n) e₀) = fun _ ↦ 0 :=
      funext fun _ ↦ by simp [N, cesaroNormAvg_def, hT1_e0]
    rw [havg]; exact tendsto_const_nhds
  · rw [mem_cesaroZeroSubmodule_iff]
    have hT2_e0 : T 2 e₀ = lp.single 1 1 1 := by simp [T, T₂, e₀]
    have hT1_e1 : T 1 (lp.single 1 1 1) = lp.single 1 1 1 := by simp [T, T₁]
    have havg : (fun n : ℕ ↦ cesaroNormAvg T (N n) (T 2 e₀)) = fun _ ↦ 1 := funext fun _ ↦ by
      rw [hT2_e0]; simp [N, cesaroNormAvg_def, hT1_e1, lp.norm_single zero_lt_one]
    rw [havg]; exact fun htend ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)

/-- On $\ell^1(\mathbb{N}, \mathbb{R})$, the sequence $T_i = 2^{-i} I$ is almost-commuting and
submultiplicative and is not mean Li-Yorke chaotic, yet $X_0 = \{0\}$, $y_k = 0$, and $N_k = 1$
satisfy the unguarded inequality $(k : \mathbb{R}) \|y_k\| \le \mathrm{cesaroNormAvg}_T(N_k, y_k)$
when $y_k \neq 0$ is omitted. -/
theorem exists_almostCommuting_submultiplicative_l1_not_chaotic_unguarded_criterion :
    ∃ T : ℕ+ → lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1,
      IsAlmostCommutingOpSeq T ∧
        IsSubmultiplicativeOpSeq T ∧
        ¬ IsMeanLiYorkeChaotic T ∧
        ∃ X₀ : Set (lp (fun _ : ℕ ↦ ℝ) 1),
          (∀ x ∈ X₀, meanLiminf T x = 0) ∧
          ∃ (y : ℕ+ → lp (fun _ : ℕ ↦ ℝ) 1) (N : ℕ+ → ℕ+),
            (∀ k : ℕ+, y k ∈ (Submodule.span ℝ X₀).topologicalClosure) ∧
            ∀ k : ℕ+, ((k : ℕ) : ℝ) * ‖y k‖ ≤ cesaroNormAvg T (N k) (y k) := by
  let T : ℕ+ → L1NatReal →L[ℝ] L1NatReal :=
    fun i ↦ ((2 : ℝ) ^ (i : ℕ))⁻¹ • ContinuousLinearMap.id ℝ L1NatReal
  refine ⟨T, ?_, ?_, ?_, {0}, ?_, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ zero_mem _, fun _ ↦ by simp⟩
  · rw [isAlmostCommutingOpSeq_iff]
    intro x k
    have hzero : (fun i : ℕ+ ↦ T i (T k x) - T k (T i x)) = fun _ ↦ 0 :=
      funext fun _ ↦ by simp [T, smul_smul, mul_comm]
    rw [hzero]; exact tendsto_const_nhds
  · rw [isSubmultiplicativeOpSeq_iff]
    refine ⟨1, one_pos, fun z i m ↦ ?_⟩
    have hi_pos : (0 : ℝ) < (2 : ℝ) ^ (i : ℕ) := by positivity
    have hm_pos : (0 : ℝ) < (2 : ℝ) ^ (m : ℕ) := by positivity
    simp only [T, PNat.add_coe, pow_add, mul_inv, smul_apply, ContinuousLinearMap.id_apply,
      norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hi_pos, abs_of_pos hm_pos,
      one_mul, mul_assoc, le_rfl]
  · intro hchaotic
    obtain ⟨x, hx⟩ := (isMeanLiYorkeChaotic_iff_exists_isAbsMeanSemiIrregular T).mp hchaotic
    rw [isAbsMeanSemiIrregular_iff] at hx
    have hterm_zero : Filter.Tendsto (fun i : ℕ+ ↦ ‖T i x‖) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun i ↦ norm_nonneg (T i x))
        (g := fun i : ℕ+ ↦ ((i : ℕ) : ℝ)⁻¹ * ‖x‖) (fun i ↦ ?_) ?_
      · have hi_le : ((i : ℕ) : ℝ) ≤ (2 : ℝ) ^ (i : ℕ) := by
          exact_mod_cast (Nat.lt_two_pow_self (n := (i : ℕ))).le
        have hi_pos : (0 : ℝ) < (i : ℕ) := Nat.cast_pos.mpr i.pos
        simp only [T, smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (i : ℕ))]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hi_pos hi_le) (norm_nonneg x)
      · simpa using (tendsto_inv_atTop_zero.comp tendsto_pnatCast_real_atTop).mul_const ‖x‖
    have havg_zero : Filter.Tendsto (fun n : ℕ+ ↦ cesaroNormAvg T n x) Filter.atTop (nhds 0) := by
      simpa [cesaroNormAvg_def] using
        tendsto_cesaro_pnat_zero (fun i ↦ norm_nonneg (T i x)) hterm_zero
    exact hx.2.ne' ((meanLimsup_eq_zero_iff_tendsto T x).mpr havg_zero)
  · rintro x rfl; exact meanLiminf_zero T

/-- The sequence of powers $T_i = 2^i B^i$ of Rolewicz's operator $2 B$ on
$\ell^1(\mathbb{N}, \mathbb{R})$. -/
noncomputable def rolewiczOpSeq : ℕ+ → lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  l1WeightedBackwardShift (fun i : ℕ+ ↦ (2 : ℝ) ^ (i : ℕ))

/-- Definitional unfolding of `rolewiczOpSeq`. -/
theorem rolewiczOpSeq_def :
    rolewiczOpSeq = l1WeightedBackwardShift (fun i : ℕ+ ↦ (2 : ℝ) ^ (i : ℕ)) := by
  unfold rolewiczOpSeq; rfl

private lemma mul_le_two_pow_add_three (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 3) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      have hquad : 0 ≤ ((k : ℝ) - 1) * (k : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg k)
      have hstep : ((k + 2 : ℕ) : ℝ) * ((k + 4 : ℕ) : ℝ) ≤
          2 * (((k + 1 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) := by push_cast; linarith
      have hpow : (2 : ℝ) ^ (k + 1 + 3) = 2 * (2 : ℝ) ^ (k + 3) := by ring
      rw [hpow]; exact hstep.trans (mul_le_mul_of_nonneg_left ih (by positivity))

/-- Powers of Rolewicz's operator $2 B$ on $\ell^1(\mathbb{N}, \mathbb{R})$ jointly satisfy the
almost-commuting property, submultiplicativity, density of `MAsym`, mean sensitivity, dense mean
Li-Yorke extreme chaos, dense mean Li-Yorke chaos, the mean Li-Yorke chaos criterion, and
existence of a dense absolutely mean irregular manifold. -/
theorem rolewiczOpSeq_joint_witness :
    IsAlmostCommutingOpSeq rolewiczOpSeq ∧
      IsSubmultiplicativeOpSeq rolewiczOpSeq ∧
      Dense (MAsym rolewiczOpSeq) ∧
      IsMeanSensitive rolewiczOpSeq ∧
      IsDenselyMeanLiYorkeExtremeChaotic rolewiczOpSeq ∧
      IsDenselyMeanLiYorkeChaotic rolewiczOpSeq ∧
      HasMeanLiYorkeChaosCriterion rolewiczOpSeq ∧
      ∃ Z : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1),
        Dense (Z : Set (lp (fun _ : ℕ ↦ ℝ) 1)) ∧
          IsAbsMeanIrregularManifold rolewiczOpSeq Z := by
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) := separableSpace_l1NatReal
  let μ : ℕ+ → ℝ := fun i ↦ (2 : ℝ) ^ (i : ℕ)
  have hcomm : IsAlmostCommutingOpSeq rolewiczOpSeq := by
    rw [isAlmostCommutingOpSeq_iff]; intro x k
    have hzero : (fun i : ℕ+ ↦ rolewiczOpSeq i (rolewiczOpSeq k x) -
        rolewiczOpSeq k (rolewiczOpSeq i x)) = fun _ ↦ 0 := by
      funext i; ext m
      rw [rolewiczOpSeq_def, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_zero, Pi.zero_apply,
        l1WeightedBackwardShift_apply, l1WeightedBackwardShift_apply,
        l1WeightedBackwardShift_apply, l1WeightedBackwardShift_apply,
        Nat.add_right_comm m (i : ℕ) (k : ℕ)]
      ring
    rw [hzero]; exact tendsto_const_nhds
  have hsub : IsSubmultiplicativeOpSeq rolewiczOpSeq := by
    have hμ_sub : IsSubmultiplicativeScalarSeq μ := by
      rw [isSubmultiplicativeScalarSeq_iff]
      exact ⟨fun n ↦ by positivity, fun n m ↦ by dsimp [μ]; rw [pow_add]⟩
    have heq : rolewiczOpSeq = fun i : ℕ+ ↦ (algebraMap ℝ ℝ (μ i)) • l1BackwardShift ^ (i : ℕ) :=
      funext fun i ↦ by simp [rolewiczOpSeq_def, l1WeightedBackwardShift_def, μ]
    rw [heq]; exact isSubmultiplicativeOpSeq_smul_pow hμ_sub l1BackwardShift
  have hdense_asym : Dense (MAsym rolewiczOpSeq) := by
    rw [rolewiczOpSeq_def]; exact dense_MAsym_l1WeightedBackwardShift μ
  have htop : Filter.limsup
      (fun n : ℕ+ ↦ ENNReal.ofReal ((∑ i ∈ Finset.Icc (1 : ℕ+) n, |μ i|) / (n : ℕ)))
      Filter.atTop = ⊤ := by
    rw [eq_top_iff, Filter.le_limsup_iff]
    intro b hb; rw [Filter.frequently_atTop]; intro N
    obtain ⟨m, hm⟩ := exists_nat_gt b.toReal
    let k : ℕ := max m (N : ℕ)
    let n : ℕ+ := ⟨k + 3, by positivity⟩
    have hNn : N ≤ n := by
      rw [← PNat.coe_le_coe]
      have h1 : (N : ℕ) ≤ k := le_max_right m (N : ℕ)
      change (N : ℕ) ≤ k + 3; omega
    have hsingle_le : |μ n| ≤ ∑ i ∈ Finset.Icc (1 : ℕ+) n, |μ i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (μ i)) (Finset.mem_Icc.mpr ⟨one_le, le_rfl⟩)
    have hμn : ((k + 1 : ℕ) : ℝ) * ((n : ℕ) : ℝ) ≤ |μ n| := by
      dsimp [μ, n]; rw [abs_of_pos (by positivity)]; exact mul_le_two_pow_add_three k
    have havg_ge : ((k + 1 : ℕ) : ℝ) ≤ (∑ i ∈ Finset.Icc (1 : ℕ+) n, |μ i|) / (n : ℕ) :=
      (le_div_iff₀ (Nat.cast_pos.mpr n.pos)).mpr (hμn.trans hsingle_le)
    refine ⟨n, hNn, ?_⟩
    rw [← ENNReal.ofReal_toReal hb.ne]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr ?_
    have hmk : (m : ℝ) < ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_of_le (le_max_left m (N : ℕ))
    exact (hm.trans hmk).trans_le havg_ge
  have hchaotic : IsMeanLiYorkeChaotic rolewiczOpSeq := by
    rw [rolewiczOpSeq_def]; exact (isMeanLiYorkeChaotic_l1WeightedBackwardShift_iff μ).mpr htop
  have hman : ∃ Z : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1),
      Dense (Z : Set (lp (fun _ : ℕ ↦ ℝ) 1)) ∧ IsAbsMeanIrregularManifold rolewiczOpSeq Z := by
    rw [rolewiczOpSeq_def]
    exact (exists_dense_isAbsMeanIrregularManifold_l1WeightedBackwardShift_iff μ).mpr htop
  have hsens : IsMeanSensitive rolewiczOpSeq := hchaotic.isMeanSensitive hsub
  have hdense_mprox : Dense (MProx rolewiczOpSeq) := by
    refine hdense_asym.mono fun p hp ↦ ?_
    rw [mem_MAsym_iff, isMeanAsymptoticPair_iff, ← meanLimsup_eq_zero_iff_tendsto] at hp
    rw [mem_MProx_iff, isMeanProximalPair_iff]
    exact nonpos_iff_eq_zero.mp ((meanLiminf_le_meanLimsup rolewiczOpSeq (p.1 - p.2)).trans hp.le)
  have hdense_ext : IsDenselyMeanLiYorkeExtremeChaotic rolewiczOpSeq :=
    (isDenselyMeanLiYorkeExtremeChaotic_iff_dense_mprox_and_isMeanSensitive rolewiczOpSeq).mpr
      ⟨hdense_mprox, hsens⟩
  have hdense_ly : IsDenselyMeanLiYorkeChaotic rolewiczOpSeq :=
    (isDenselyMeanLiYorkeChaotic_iff_isDenselyMeanLiYorkeExtremeChaotic hsub).mpr hdense_ext
  have hcrit : HasMeanLiYorkeChaosCriterion rolewiczOpSeq :=
    (isMeanLiYorkeChaotic_iff_hasMeanLiYorkeChaosCriterion hcomm hsub).mp hchaotic
  exact ⟨hcomm, hsub, hdense_asym, hsens, hdense_ext, hdense_ly, hcrit, hman⟩

end CounterexamplesAndRolewicz

end Papers.arxiv_2511_06207
