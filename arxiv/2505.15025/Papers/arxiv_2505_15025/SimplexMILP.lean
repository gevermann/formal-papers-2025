module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Ren, Peyman Mohajerin Esfahani, Angelos
   Georghiou, "Inverse Optimization via Learning Feasible Regions", arXiv:2505.15025 (v1,
   arXiv:2505.15025v1), https://arxiv.org/abs/2505.15025. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.PerspectiveCut.Basic
public import Papers.arxiv_2505_15025.ExactReformulation

/-!
# Discrete vs. Continuous Simplex, MILP Reformulation, and McCormick Envelopes

Formalizes the binary/continuous simplex comparison, mixed-integer linear programming (MILP)
reformulation, and McCormick envelope linearizations of Section 3.3 (`\label{sec:convexandmilp}`)
and Appendix C (`\label{app:prop:milp}`, `\label{prop:milp}`, `\eqref{reform:bilinear1}`) of
*Inverse Optimization via Learning Feasible Regions* (`arXiv:2505.15025v1`) under standard Lean
axioms:

1. **Discrete vs. continuous simplex primitive sets (Observation, Section 3.3)**: equality of
   forward suboptimality functions `linearSubopt` on `binSimplexSet p` and
   `Optimization.stdSimplex (Fin p)`, unconditional inequality `V_cont ≤ V_bin`, exact equality
   under unique vertex minimality across all samples, and a `p = 4` counterexample showing that
   non-parallelism to every facet of `Δ₃` (both non-constancy on every 2-dimensional facet and
   nonzero inner product with every facet's relative normal) does not prevent an optimal
   1-dimensional edge from creating a strict gap `V_cont = 0 < 1 / 20 ≤ V_bin`.
2. **Simplex MILP reformulation (`\label{prop:milp}`, `\eqref{reform:bilinear1}`)**: disproof of
   the original equality constraint `c(s)ᵀ A_θ(s) + λ eᵀ = 0` (infeasible even for `p = 2` when
   true loss is `0`), alongside exact pointwise and empirical-ERM equivalence of the repaired MILP
   using `0 ≤ c(s)ᵀ A_θ(s) + λ eᵀ` unconditionally for `p > 0`.
3. **McCormick envelope linearizations (Section 3.3)**: exact linear inequality characterizations
   via `IsBilinearMcCormick` of bilinear matrix-vector products `A z` both when `A`
   is box-bounded and `z ∈ binSimplexSet p` and when `A ∈ {0, 1}^{n × p}` or
   `A ∈ {-1, 0, 1}^{n × p}` multiplies a box-bounded continuous vector `z ∈ [L, U]^p`.

## Main declarations

- `Papers.«arxiv-2505.15025».binSimplexSet`,
  `Papers.«arxiv-2505.15025».binSimplexSet_subset_stdSimplex`,
  `Papers.«arxiv-2505.15025».linearSubopt_binSimplexSet_eq_contSimplexSet`,
  `Papers.«arxiv-2505.15025».conicPredLoss_contSimplex_le_binSimplex`,
  `Papers.«arxiv-2505.15025».ermPredOptVal_contSimplex_le_binSimplex`,
  `Papers.«arxiv-2505.15025».ermPredOptVal_binSimplex_eq_contSimplex_of_uniqueVertex`,
  `Papers.«arxiv-2505.15025».obs_facet_parallel_counterexample`.
- `Papers.«arxiv-2505.15025».origSimplexMILPSampleFeasible`,
  `Papers.«arxiv-2505.15025».origSimplexMILPOptVal`,
  `Papers.«arxiv-2505.15025».erratum_prop_milp_eq_disproof`,
  `Papers.«arxiv-2505.15025».repairedSimplexMILPSampleFeasible`,
  `Papers.«arxiv-2505.15025».repairedSimplexMILPOptVal`,
  `Papers.«arxiv-2505.15025».repairedSimplexMILPErmOptVal`,
  `Papers.«arxiv-2505.15025».repairedSimplexMILPOptVal_eq_conicPredLoss_binSimplex`,
  `Papers.«arxiv-2505.15025».repairedSimplexMILPErmOptVal_eq_ermPredOptVal_binSimplex`.
- `Papers.«arxiv-2505.15025».matrix_mul_binSimplex_mccormick_iff`,
  `Papers.«arxiv-2505.15025».binaryMatrix_mul_box_mccormick_iff`,
  `Papers.«arxiv-2505.15025».sub_binaryMatrix_mul_box_mccormick_iff`,
  `Papers.«arxiv-2505.15025».ternaryMatrix_mul_box_mccormick_iff`.

## Source correspondence

- `ICML_2025_CameraReady.tex`, Section 3.3 (`\label{sec:convexandmilp}`, lines 565--570):
  Observation on discrete vs. continuous simplex primitive sets (`binSimplexSet`,
  `Optimization.stdSimplex`, `ermPredOptVal_binSimplex_eq_contSimplex_of_uniqueVertex`,
  `obs_facet_parallel_counterexample`) and McCormick linearizations for binary `z`
  (`matrix_mul_binSimplex_mccormick_iff`) and binary/ternary `A ∈ {-1, 0, 1}^{n × p}`
  (`binaryMatrix_mul_box_mccormick_iff`, `ternaryMatrix_mul_box_mccormick_iff`).
- `ICML_2025_CameraReady.tex`, Appendix D (`\label{app:prop:milp}`, `\label{prop:milp}`,
  `\eqref{reform:bilinear1}`, lines 822--869): `origSimplexMILPSampleFeasible`,
  `repairedSimplexMILPSampleFeasible`, `repairedSimplexMILPOptVal_eq_conicPredLoss_binSimplex`,
  `repairedSimplexMILPErmOptVal_eq_ermPredOptVal_binSimplex`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2505_15025

section SimplexMILP

private lemma affineMatrixParam_zero {n p K : ℕ} (A0 : Matrix (Fin n) (Fin p) ℝ)
    (s : EuclideanSpace ℝ (Fin K)) :
    affineMatrixParam A0 0 s = A0 := by
  ext i j; simp [affineMatrixParam_apply]

private lemma coe_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private lemma avg_sInf_norm_eq_of_pointwise {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    (hN : 0 < N) (P : Fin N → E → Prop) :
    ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N,
        sInf ((fun g : E ↦ (‖g‖ : EReal)) '' {g | P i g}) =
      sInf {v : EReal | ∃ g : Fin N → E, (∀ i, P i (g i)) ∧
        v = ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (‖g i‖ : EReal)} := by
  let W : Set EReal := {v : EReal | ∃ g : Fin N → E, (∀ i, P i (g i)) ∧
    v = ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (‖g i‖ : EReal)}
  have hinv_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have h_le : ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N,
      sInf ((fun g : E ↦ (‖g‖ : EReal)) '' {g | P i g}) ≤ sInf W := by
    by_cases hW : W.Nonempty
    · refine le_sInf fun _ ⟨g, hg, hv⟩ ↦ ?_
      have hsum_le : ∑ i : Fin N, sInf ((fun g' : E ↦ (‖g'‖ : EReal)) '' {g' | P i g'}) ≤
          ∑ i : Fin N, (‖g i‖ : EReal) :=
        Finset.sum_le_sum fun i _ ↦ sInf_le ⟨g i, hg i, rfl⟩
      exact (mul_le_mul_of_nonneg_left hsum_le (EReal.coe_nonneg.mpr hinv_pos.le)).trans_eq hv.symm
    · rw [Set.not_nonempty_iff_eq_empty] at hW; rw [hW, sInf_empty]; exact le_top
  refine le_antisymm h_le ?_
  by_cases hW : W.Nonempty
  · obtain ⟨_, g, hg, _⟩ := hW
    have hS_nn : ∀ i, 0 ≤ sInf ((fun g' : E ↦ (‖g'‖ : EReal)) '' {g' | P i g'}) := fun i ↦
      le_sInf fun _ ⟨g', _, hv'⟩ ↦ hv' ▸ EReal.coe_nonneg.mpr (norm_nonneg g')
    have hS_lt : ∀ i, sInf ((fun g' : E ↦ (‖g'‖ : EReal)) '' {g' | P i g'}) < ⊤ := fun i ↦ by
      have hmem : (‖g i‖ : EReal) ∈ (fun g' : E ↦ (‖g'‖ : EReal)) '' {g' | P i g'} :=
        ⟨g i, hg i, rfl⟩
      exact (sInf_le hmem).trans_lt (EReal.coe_lt_top _)
    have hS_ne_bot : ∀ i, sInf ((fun g' : E ↦ (‖g'‖ : EReal)) '' {g' | P i g'}) ≠ ⊥ := fun i hb ↦
      by have := hS_nn i; rw [hb] at this; exact absurd this (by decide)
    let r : Fin N → ℝ := fun i ↦
      (sInf ((fun g' : E ↦ (‖g'‖ : EReal)) '' {g' | P i g'})).toReal
    have hr_eq : ∀ i, sInf ((fun g' : E ↦ (‖g'‖ : EReal)) '' {g' | P i g'}) = (r i : EReal) :=
      fun i ↦ (EReal.coe_toReal (hS_lt i).ne (hS_ne_bot i)).symm
    have hsum_real : ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N,
        sInf ((fun g' : E ↦ (‖g'‖ : EReal)) '' {g' | P i g'}) =
        (((N : ℝ)⁻¹ * ∑ i : Fin N, r i : ℝ) : EReal) := by
      simp_rw [hr_eq]; rw [coe_sum_ereal]; rfl
    have hW_nn : 0 ≤ sInf W := le_sInf fun _ ⟨g', _, hw⟩ ↦ hw ▸
      EReal.mul_nonneg (EReal.coe_nonneg.mpr hinv_pos.le)
        (Finset.sum_nonneg fun i _ ↦ EReal.coe_nonneg.mpr (norm_nonneg _))
    have hW_ne_bot : sInf W ≠ ⊥ := fun hb ↦ by rw [hb] at hW_nn; exact absurd hW_nn (by decide)
    have hW_lt : sInf W < ⊤ := (sInf_le (⟨g, hg, rfl⟩ : _ ∈ W)).trans_lt
      (by rw [coe_sum_ereal]; exact EReal.coe_lt_top _)
    let w₀ : ℝ := (sInf W).toReal
    have hw₀ : sInf W = (w₀ : EReal) := (EReal.coe_toReal hW_lt.ne hW_ne_bot).symm
    rw [hsum_real, hw₀, EReal.coe_le_coe_iff]
    by_contra hlt; push Not at hlt
    let ε : ℝ := (w₀ - (N : ℝ)⁻¹ * ∑ i : Fin N, r i) / 2
    have hε : 0 < ε := div_pos (by linarith) two_pos
    have hchoice : ∀ i : Fin N, ∃ g' : E, P i g' ∧ ‖g'‖ < r i + ε := fun i ↦ by
      have hlt_s := sInf_lt_iff.mp
        (by rw [hr_eq, EReal.coe_lt_coe_iff]; linarith :
          sInf ((fun g' : E ↦ (‖g'‖ : EReal)) '' {g' | P i g'}) < ((r i + ε : ℝ) : EReal))
      rcases hlt_s with ⟨_, ⟨g', hg', rfl⟩, hg_lt⟩
      exact ⟨g', hg', EReal.coe_lt_coe_iff.mp hg_lt⟩
    choose g' hg'P hg'_lt using hchoice
    have hmem : (((N : ℝ)⁻¹ * ∑ i : Fin N, ‖g' i‖ : ℝ) : EReal) ∈ W :=
      ⟨g', hg'P, by rw [coe_sum_ereal]; rfl⟩
    have hle_w := EReal.coe_le_coe_iff.mp (hw₀ ▸ sInf_le hmem)
    have hsum_bd : ∑ i : Fin N, ‖g' i‖ < (∑ i : Fin N, r i) + (N : ℝ) * ε := by
      have h := Finset.sum_lt_sum (fun i _ ↦ (hg'_lt i).le) ⟨⟨0, hN⟩, Finset.mem_univ _, hg'_lt _⟩
      simpa [Finset.sum_add_distrib, Finset.sum_const] using h
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hmul_bd : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖g' i‖ < (N : ℝ)⁻¹ * ∑ i : Fin N, r i + ε := by
      calc (N : ℝ)⁻¹ * ∑ i : Fin N, ‖g' i‖
          < (N : ℝ)⁻¹ * ((∑ i : Fin N, r i) + (N : ℝ) * ε) :=
            mul_lt_mul_of_pos_left hsum_bd hinv_pos
        _ = (N : ℝ)⁻¹ * ∑ i : Fin N, r i + ε := by field_simp
    dsimp [ε] at hmul_bd
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hW
    have hzero : ∃ i : Fin N, {g : E | P i g} = ∅ := by
      by_contra hne; push Not at hne
      choose g hg using hne
      have hne_W : W.Nonempty := ⟨_, g, hg, rfl⟩
      rw [hW] at hne_W; exact hne_W.ne_empty rfl
    obtain ⟨i₀, hi₀⟩ := hzero
    have hsum_top : ∑ i : Fin N, sInf ((fun g : E ↦ (‖g‖ : EReal)) '' {g | P i g}) = ⊤ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hi₀_top : sInf ((fun g : E ↦ (‖g‖ : EReal)) '' {g | P i₀ g}) = ⊤ := by
        rw [hi₀, Set.image_empty, sInf_empty]
      have hrest_nn : 0 ≤ ∑ i ∈ Finset.univ.erase i₀,
          sInf ((fun g : E ↦ (‖g‖ : EReal)) '' {g | P i g}) :=
        Finset.sum_nonneg fun i _ ↦ le_sInf fun _ ⟨g', _, hv'⟩ ↦
          hv' ▸ EReal.coe_nonneg.mpr (norm_nonneg g')
      have hrest_ne_bot : ∑ i ∈ Finset.univ.erase i₀,
          sInf ((fun g : E ↦ (‖g‖ : EReal)) '' {g | P i g}) ≠ ⊥ := fun hb ↦ by
        rw [hb] at hrest_nn; exact absurd hrest_nn (by decide)
      rw [hi₀_top, EReal.top_add_of_ne_bot hrest_ne_bot]
    have hmul_top : ((N : ℝ)⁻¹ : EReal) * ⊤ = ⊤ := EReal.coe_mul_top_of_pos hinv_pos
    change sInf W ≤ ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N,
      sInf ((fun g : E ↦ (‖g‖ : EReal)) '' {g | P i g})
    rw [hsum_top, hmul_top]; exact le_top

/-- Discrete binary simplex `{z ∈ {0, 1}^p | ∑ z_j = 1}`. -/
def binSimplexSet (p : ℕ) : Set (EuclideanSpace ℝ (Fin p)) :=
  {z | (∀ j : Fin p, z.ofLp j = 0 ∨ z.ofLp j = 1) ∧ ∑ j : Fin p, z.ofLp j = 1}

lemma binSimplexSet_def (p : ℕ) :
    binSimplexSet p =
      {z | (∀ j : Fin p, z.ofLp j = 0 ∨ z.ofLp j = 1) ∧ ∑ j : Fin p, z.ofLp j = 1} := rfl

@[simp, grind =] lemma mem_binSimplexSet_iff {p : ℕ} {z : EuclideanSpace ℝ (Fin p)} :
    z ∈ binSimplexSet p ↔
      (∀ j : Fin p, z.ofLp j = 0 ∨ z.ofLp j = 1) ∧ ∑ j : Fin p, z.ofLp j = 1 := .rfl

/-- Inclusion of the discrete binary simplex `binSimplexSet p` in
`Optimization.stdSimplex (Fin p)`. -/
lemma binSimplexSet_subset_stdSimplex {p : ℕ} :
    binSimplexSet p ⊆ Optimization.stdSimplex (Fin p) := fun _ ⟨h01, hsum⟩ ↦
  ⟨fun j ↦ (h01 j).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ zero_le_one), hsum⟩

private lemma stdSimplex_fin_nonempty {p : ℕ} (hp : 0 < p) :
    (Optimization.stdSimplex (Fin p)).Nonempty :=
  @Optimization.stdSimplex_nonempty (Fin p) _ ⟨⟨0, hp⟩⟩

lemma binSimplexSet_nonempty {p : ℕ} (hp : 0 < p) : (binSimplexSet p).Nonempty :=
  ⟨EuclideanSpace.single ⟨0, hp⟩ 1,
    fun j ↦ by by_cases hj : j = ⟨0, hp⟩ <;> simp [hj], by simp⟩

lemma isCompact_binSimplexSet {p : ℕ} : IsCompact (binSimplexSet p) := by
  have hcl : IsClosed (binSimplexSet p) := by
    have heq : binSimplexSet p =
        (⋂ j : Fin p, (fun z : EuclideanSpace ℝ (Fin p) ↦ z.ofLp j) ⁻¹' ({0} ∪ {1})) ∩
          ((fun z : EuclideanSpace ℝ (Fin p) ↦ ∑ j : Fin p, z.ofLp j) ⁻¹' {1}) := by
      ext z; simp [Set.mem_iInter, Set.mem_preimage, or_comm]
    rw [heq]
    exact (isClosed_iInter fun j ↦
      (isClosed_singleton.union isClosed_singleton).preimage (PiLp.continuous_apply 2 _ j)).inter
      (isClosed_singleton.preimage (by fun_prop))
  exact Optimization.isCompact_stdSimplex.of_isClosed_subset hcl binSimplexSet_subset_stdSimplex

private lemma mem_binSimplexSet_iff_exists_single {p : ℕ} {z : EuclideanSpace ℝ (Fin p)} :
    z ∈ binSimplexSet p ↔ ∃ j : Fin p, z = EuclideanSpace.single j (1 : ℝ) := by
  constructor
  · rintro ⟨h01, hsum⟩
    have hne : ∃ j : Fin p, z.ofLp j = 1 := by
      by_contra hno; push Not at hno
      have hall0 : ∀ j, z.ofLp j = 0 := fun j ↦ (h01 j).resolve_right (hno j)
      simp [hall0] at hsum
    obtain ⟨j₀, hj₀⟩ := hne
    have hother : ∀ j ≠ j₀, z.ofLp j = 0 := fun j hj ↦ by
      rcases h01 j with h0 | h1
      · exact h0
      · have hle : z.ofLp j + z.ofLp j₀ ≤ ∑ k : Fin p, z.ofLp k := by
          have := Finset.add_sum_erase Finset.univ z.ofLp (Finset.mem_univ j₀)
          have := Finset.single_le_sum (f := z.ofLp)
            (fun k _ ↦ (h01 k).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ zero_le_one))
            (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
          linarith
        linarith
    refine ⟨j₀, ?_⟩
    ext k; by_cases hk : k = j₀
    · subst hk; simp [hj₀]
    · simp [hother k hk, hk]
  · rintro ⟨j, rfl⟩
    exact ⟨fun k ↦ by by_cases hk : k = j <;> simp [hk], by simp⟩

/-- Linear objectives attain the same minimum over `binSimplexSet p` and
`Optimization.stdSimplex (Fin p)`, so `linearSubopt` coincides on the two primitive sets whenever
`0 < p`. -/
lemma linearSubopt_binSimplexSet_eq_contSimplexSet {n p : ℕ} (hp : 0 < p)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    linearSubopt c A b (binSimplexSet p) x =
      linearSubopt c A b (Optimization.stdSimplex (Fin p)) x := by
  let S_bin := (fun y : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c y) ''
    {y | conicConstraint A b (binSimplexSet p) y ≤ 0}
  let S_cont := (fun y : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c y) ''
    {y | conicConstraint A b (Optimization.stdSimplex (Fin p)) y ≤ 0}
  have heq_real : sInf S_bin = sInf S_cont := by
    have hsub : S_bin ⊆ S_cont := by
      rintro r ⟨y, hy, rfl⟩
      change conicConstraint A b (binSimplexSet p) y ≤ 0 at hy
      rw [conicConstraint_le_zero_iff (binSimplexSet_nonempty hp) isCompact_binSimplexSet] at hy
      rcases hy with ⟨z, hz, rfl⟩
      refine ⟨matMulCLM A z + b, ?_, rfl⟩
      change conicConstraint A b (Optimization.stdSimplex (Fin p)) (matMulCLM A z + b) ≤ 0
      rw [conicConstraint_le_zero_iff (stdSimplex_fin_nonempty hp)
        Optimization.isCompact_stdSimplex]
      exact ⟨z, binSimplexSet_subset_stdSimplex hz, rfl⟩
    have hne_bin : S_bin.Nonempty := by
      obtain ⟨z₀, hz₀⟩ := binSimplexSet_nonempty hp
      refine ⟨inner ℝ c (matMulCLM A z₀ + b), matMulCLM A z₀ + b, ?_, rfl⟩
      change conicConstraint A b (binSimplexSet p) (matMulCLM A z₀ + b) ≤ 0
      rw [conicConstraint_le_zero_iff (binSimplexSet_nonempty hp) isCompact_binSimplexSet]
      exact ⟨z₀, hz₀, rfl⟩
    have hset_cont : {y | conicConstraint A b (Optimization.stdSimplex (Fin p)) y ≤ 0} =
        (fun z ↦ matMulCLM A z + b) '' Optimization.stdSimplex (Fin p) := by
      ext y
      change conicConstraint A b (Optimization.stdSimplex (Fin p)) y ≤ 0 ↔ _
      rw [conicConstraint_le_zero_iff (stdSimplex_fin_nonempty hp)
        Optimization.isCompact_stdSimplex]
      simp [eq_comm]
    have hbdd_cont : BddBelow S_cont := by
      have hsc_eq : S_cont = (fun y ↦ inner ℝ c y) ''
          ((fun z ↦ matMulCLM A z + b) '' Optimization.stdSimplex (Fin p)) := by
        dsimp [S_cont]
        exact congrArg ((fun y ↦ inner ℝ c y) '' ·) hset_cont
      rw [hsc_eq]
      have hcont : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c y :=
        continuous_const.inner continuous_id
      exact ((Optimization.isCompact_stdSimplex.image
        ((matMulCLM A).continuous.add continuous_const)).image hcont).bddBelow
    refine le_antisymm ?_ (csInf_le_csInf hbdd_cont hne_bin hsub)
    refine le_csInf ⟨_, ⟨_, (conicConstraint_le_zero_iff (stdSimplex_fin_nonempty hp)
        Optimization.isCompact_stdSimplex).mpr ⟨(stdSimplex_fin_nonempty hp).some,
          (stdSimplex_fin_nonempty hp).some_mem, rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    change conicConstraint A b (Optimization.stdSimplex (Fin p)) y ≤ 0 at hy
    rw [conicConstraint_le_zero_iff (stdSimplex_fin_nonempty hp)
      Optimization.isCompact_stdSimplex] at hy
    rcases hy with ⟨z, hz, rfl⟩
    have hz_bin : ∀ j : Fin p,
        sInf S_bin ≤ inner ℝ c (matMulCLM A (EuclideanSpace.single j 1) + b) :=
      fun j ↦ csInf_le (hbdd_cont.mono hsub) ⟨matMulCLM A (EuclideanSpace.single j 1) + b,
        (conicConstraint_le_zero_iff (binSimplexSet_nonempty hp) isCompact_binSimplexSet).mpr
          ⟨EuclideanSpace.single j 1, mem_binSimplexSet_iff_exists_single.mpr ⟨j, rfl⟩, rfl⟩, rfl⟩
    have hz_decomp : z = ∑ j : Fin p, z.ofLp j • (EuclideanSpace.single j (1 : ℝ) :
        EuclideanSpace ℝ (Fin p)) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hz2 : ∑ j : Fin p, z.ofLp j = 1 := hz.2
    have hval : inner ℝ c (matMulCLM A z + b) =
        ∑ j : Fin p, z.ofLp j * inner ℝ c (matMulCLM A (EuclideanSpace.single j 1) + b) := by
      conv_lhs => rw [hz_decomp, map_sum]
      simp_rw [map_smul, inner_add_right, inner_sum, inner_smul_right]
      have hsum_cb : ∑ j : Fin p, z.ofLp j * inner ℝ c b = inner ℝ c b := by
        rw [← Finset.sum_mul, hz2, one_mul]
      calc (∑ j : Fin p, z.ofLp j * inner ℝ c (matMulCLM A (EuclideanSpace.single j 1))) +
            inner ℝ c b
          = (∑ j : Fin p, z.ofLp j * inner ℝ c (matMulCLM A (EuclideanSpace.single j 1))) +
            ∑ j : Fin p, z.ofLp j * inner ℝ c b := by rw [hsum_cb]
        _ = _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    change sInf S_bin ≤ inner ℝ c (matMulCLM A z + b)
    rw [hval]
    have hle_sum : ∑ j : Fin p, z.ofLp j * sInf S_bin ≤
        ∑ j : Fin p, z.ofLp j * inner ℝ c (matMulCLM A (EuclideanSpace.single j 1) + b) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hz_bin j) (hz.1 j : 0 ≤ z.ofLp j)
    rwa [← Finset.sum_mul, hz2, one_mul] at hle_sum
  rw [linearSubopt_eq_coe_real_of_isCompact x (binSimplexSet_nonempty hp) isCompact_binSimplexSet,
    linearSubopt_eq_coe_real_of_isCompact x (stdSimplex_fin_nonempty hp)
      Optimization.isCompact_stdSimplex, heq_real]

/-- Unconditional samplewise predictability loss inequality between
`Optimization.stdSimplex (Fin p)` and `binSimplexSet p`. -/
theorem conicPredLoss_contSimplex_le_binSimplex {n p : ℕ} (hp : 0 < p)
    (A : Matrix (Fin n) (Fin p) ℝ) (b c x : EuclideanSpace ℝ (Fin n)) :
    conicPredLoss A b c (Optimization.stdSimplex (Fin p)) x ≤
      conicPredLoss A b c (binSimplexSet p) x := by
  refine le_sInf fun _ ⟨γ, ⟨hc, hs⟩, hv⟩ ↦ ?_
  rw [← hv]; refine sInf_le ⟨γ, ⟨?_, ?_⟩, rfl⟩
  · rw [conicConstraint_le_zero_iff (binSimplexSet_nonempty hp) isCompact_binSimplexSet] at hc
    rw [conicConstraint_le_zero_iff (stdSimplex_fin_nonempty hp) Optimization.isCompact_stdSimplex]
    exact let ⟨z, hz, hxy⟩ := hc; ⟨z, binSimplexSet_subset_stdSimplex hz, hxy⟩
  · rwa [← linearSubopt_binSimplexSet_eq_contSimplexSet hp]

/-- Unconditional empirical predictability ERM inequality between `Optimization.stdSimplex (Fin p)`
and `binSimplexSet p`. -/
theorem ermPredOptVal_contSimplex_le_binSimplex {n p K N : ℕ} (hp : 0 < p)
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K)) :
    ermPredOptVal c (Optimization.stdSimplex (Fin p)) xData sData ≤
      ermPredOptVal c (binSimplexSet p) xData sData := by
  refine le_sInf fun _ ⟨A0, A1, b0, b1, hv⟩ ↦ ?_
  rw [hv]
  have hmem : ermPredLoss A0 A1 b0 b1 c (Optimization.stdSimplex (Fin p)) xData sData ∈
      {v : EReal | ∃ A0 A1 b0 b1,
        v = ermPredLoss A0 A1 b0 b1 c (Optimization.stdSimplex (Fin p)) xData sData} :=
    ⟨A0, A1, b0, b1, rfl⟩
  exact (sInf_le hmem).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ conicPredLoss_contSimplex_le_binSimplex hp _ _ _ _)
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg N))))

/-- If an optimal parameter `(A0, A1, b0, b1)` for the standard simplex
`Optimization.stdSimplex (Fin p)` induces a unique vertex minimizer of `c(s_i)ᵀ A(s_i)` at every
sample `i`, then `ermPredOptVal` on `binSimplexSet p` equals `ermPredOptVal` on
`Optimization.stdSimplex (Fin p)`. -/
theorem ermPredOptVal_binSimplex_eq_contSimplex_of_uniqueVertex {n p K N : ℕ} (hp : 0 < p)
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K))
    (A0 : Matrix (Fin n) (Fin p) ℝ) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ)
    (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n))
    (hopt : ermPredLoss A0 A1 b0 b1 c (Optimization.stdSimplex (Fin p)) xData sData =
      ermPredOptVal c (Optimization.stdSimplex (Fin p)) xData sData)
    (huniq : ∀ i : Fin N, ∃ j₀ : Fin p, ∀ j : Fin p, j ≠ j₀ →
      (matMulCLM (affineMatrixParam A0 A1 (sData i))ᵀ (c (sData i))).ofLp j₀ <
        (matMulCLM (affineMatrixParam A0 A1 (sData i))ᵀ (c (sData i))).ofLp j) :
    ermPredOptVal c (binSimplexSet p) xData sData =
      ermPredOptVal c (Optimization.stdSimplex (Fin p)) xData sData := by
  refine le_antisymm ?_ (ermPredOptVal_contSimplex_le_binSimplex hp c xData sData)
  rw [← hopt]
  have hmem : ermPredLoss A0 A1 b0 b1 c (binSimplexSet p) xData sData ∈
      {v : EReal | ∃ A0 A1 b0 b1, v = ermPredLoss A0 A1 b0 b1 c (binSimplexSet p) xData sData} :=
    ⟨A0, A1, b0, b1, rfl⟩
  refine (sInf_le hmem).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg N))))
  refine le_sInf fun _ ⟨γ, ⟨hc, hs⟩, hv⟩ ↦ ?_
  rw [← hv]; refine sInf_le ⟨γ, ⟨?_, ?_⟩, rfl⟩
  · rw [conicConstraint_le_zero_iff (stdSimplex_fin_nonempty hp)
      Optimization.isCompact_stdSimplex] at hc
    rw [conicConstraint_le_zero_iff (binSimplexSet_nonempty hp) isCompact_binSimplexSet]
    rcases hc with ⟨z, hz, hxy⟩
    obtain ⟨j₀, hj₀⟩ := huniq i
    let A := affineMatrixParam A0 A1 (sData i)
    let b := affineVecParam b0 b1 (sData i)
    let cc := c (sData i)
    change linearSubopt cc A b (Optimization.stdSimplex (Fin p)) (xData i + γ) ≤
      ((0 : ℝ) : EReal) at hs
    rw [linearSubopt_le_iff_of_isClosed (stdSimplex_fin_nonempty hp)
      (Optimization.isCompact_stdSimplex.image
        ((matMulCLM A).continuous.add continuous_const)).isClosed] at hs
    have hle_j₀ := hs (EuclideanSpace.single j₀ 1)
      (binSimplexSet_subset_stdSimplex (mem_binSimplexSet_iff_exists_single.mpr ⟨j₀, rfl⟩))
    rw [hxy, sub_zero, inner_add_right, inner_add_right, add_le_add_iff_right,
      inner_matMulCLM_right, inner_matMulCLM_right] at hle_j₀
    have hz2 : ∑ k : Fin p, z.ofLp k = 1 := hz.2
    have hz_single : z = EuclideanSpace.single j₀ (1 : ℝ) := by
      have hterm_zero : ∀ j : Fin p, z.ofLp j *
          ((matMulCLM Aᵀ cc).ofLp j - (matMulCLM Aᵀ cc).ofLp j₀) = 0 := fun j ↦ by
        by_contra hne
        have hterm_nn : ∀ k ∈ Finset.univ, 0 ≤ z.ofLp k *
            ((matMulCLM Aᵀ cc).ofLp k - (matMulCLM Aᵀ cc).ofLp j₀) := fun k _ ↦ by
          by_cases hk : k = j₀
          · subst hk; simp
          · exact mul_nonneg (hz.1 k : 0 ≤ z.ofLp k) (sub_nonneg.mpr (hj₀ k hk).le)
        have hpos : 0 < z.ofLp j * ((matMulCLM Aᵀ cc).ofLp j - (matMulCLM Aᵀ cc).ofLp j₀) :=
          lt_of_le_of_ne (hterm_nn j (Finset.mem_univ j)) (Ne.symm hne)
        have hsum_pos : 0 < ∑ k : Fin p, z.ofLp k *
            ((matMulCLM Aᵀ cc).ofLp k - (matMulCLM Aᵀ cc).ofLp j₀) :=
          Finset.sum_pos' hterm_nn ⟨j, Finset.mem_univ j, hpos⟩
        have hdiff_nonpos : ∑ k : Fin p, z.ofLp k *
            ((matMulCLM Aᵀ cc).ofLp k - (matMulCLM Aᵀ cc).ofLp j₀) ≤ 0 := by
          have h1 : inner ℝ (matMulCLM Aᵀ cc) z =
              ∑ k : Fin p, z.ofLp k * (matMulCLM Aᵀ cc).ofLp k := by
            rw [inner_eq_dotProduct, dotProduct]
            exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
          have h2 : inner ℝ (matMulCLM Aᵀ cc) (EuclideanSpace.single j₀ 1) =
              (matMulCLM Aᵀ cc).ofLp j₀ := by
            rw [inner_eq_dotProduct, dotProduct]; simp
          rw [h1, h2] at hle_j₀
          have h3 : (matMulCLM Aᵀ cc).ofLp j₀ =
              ∑ k : Fin p, z.ofLp k * (matMulCLM Aᵀ cc).ofLp j₀ := by
            rw [← Finset.sum_mul, hz2, one_mul]
          have hs : (∑ k : Fin p, z.ofLp k *
              ((matMulCLM Aᵀ cc).ofLp k - (matMulCLM Aᵀ cc).ofLp j₀)) =
              (∑ k : Fin p, z.ofLp k * (matMulCLM Aᵀ cc).ofLp k) -
                ∑ k : Fin p, z.ofLp k * (matMulCLM Aᵀ cc).ofLp j₀ := by
            have hmul : ∀ k : Fin p, z.ofLp k *
                ((matMulCLM Aᵀ cc).ofLp k - (matMulCLM Aᵀ cc).ofLp j₀) =
                z.ofLp k * (matMulCLM Aᵀ cc).ofLp k - z.ofLp k * (matMulCLM Aᵀ cc).ofLp j₀ :=
              fun k ↦ mul_sub _ _ _
            simp_rw [hmul]
            exact Finset.sum_sub_distrib (f := fun k ↦ z.ofLp k * (matMulCLM Aᵀ cc).ofLp k)
              (g := fun k ↦ z.ofLp k * (matMulCLM Aᵀ cc).ofLp j₀)
          rw [hs, ← h3]; exact sub_nonpos.mpr hle_j₀
        linarith
      have hother : ∀ j : Fin p, j ≠ j₀ → z.ofLp j = 0 := fun j hj ↦ by
        have htz := mul_eq_zero.mp (hterm_zero j)
        exact htz.resolve_right (sub_ne_zero.mpr (hj₀ j hj).ne')
      have hj₀_one : z.ofLp j₀ = 1 := by
        have hs := hz2
        rw [← Finset.add_sum_erase Finset.univ z.ofLp (Finset.mem_univ j₀),
          Finset.sum_eq_zero (fun j hj ↦ hother j (Finset.mem_erase.mp hj).1), add_zero] at hs
        exact hs
      ext k; by_cases hk : k = j₀
      · subst hk; simp [hj₀_one]
      · simp [hother k hk, hk]
    exact ⟨z, mem_binSimplexSet_iff_exists_single.mpr ⟨j₀, hz_single⟩, hxy⟩
  · rwa [linearSubopt_binSimplexSet_eq_contSimplexSet hp]

/-- Counterexample showing that facet non-parallelism on `Δ₃` (`p = 4`) does not force equality
between `Optimization.stdSimplex (Fin 4)` and `binSimplexSet 4`: `w = cᵀ A = (1, 1, 2, 3)` is
non-constant on every 2-dimensional facet of `Δ₃` and has nonzero inner product with every facet's
relative normal (`4 * w_j ≠ ∑ k, w_k`), yet its optimal face is the 1-dimensional edge
`conv{e₀, e₁}`, producing `ermPredOptVal c (Optimization.stdSimplex (Fin 4)) xData 0 = 0` while
`1 / 20 ≤ ermPredOptVal c (binSimplexSet 4) xData 0`. -/
theorem obs_facet_parallel_counterexample :
    let c : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 0]
    let A : Matrix (Fin 2) (Fin 4) ℝ := !![1, 1, 2, 3; 0, 1, 0, 0]
    let xData : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[1, 0], !₂[1, 1 / 4], !₂[1, 1 / 2], !₂[1, 3 / 4], !₂[1, 1]]
    let w : EuclideanSpace ℝ (Fin 4) := matMulCLM Aᵀ (c 0)
    (∀ j : Fin 4, ∃ k l : Fin 4, k ≠ j ∧ l ≠ j ∧ w.ofLp k ≠ w.ofLp l) ∧
    (∀ j : Fin 4, 4 * w.ofLp j ≠ ∑ k : Fin 4, w.ofLp k) ∧
    ermPredOptVal c (Optimization.stdSimplex (Fin 4)) xData 0 = 0 ∧
    ((1 / 20 : ℝ) : EReal) ≤ ermPredOptVal c (binSimplexSet 4) xData 0 := by
  intro c A xData w
  have hw : ∀ j : Fin 4, ∃ k l : Fin 4, k ≠ j ∧ l ≠ j ∧ w.ofLp k ≠ w.ofLp l := by
    intro j; fin_cases j
    · exact ⟨1, 2, by decide, by decide,
        by norm_num [w, A, c, matMulCLM_ofLp_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
    · exact ⟨0, 2, by decide, by decide,
        by norm_num [w, A, c, matMulCLM_ofLp_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
    · exact ⟨0, 3, by decide, by decide,
        by norm_num [w, A, c, matMulCLM_ofLp_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
    · exact ⟨0, 2, by decide, by decide,
        by norm_num [w, A, c, matMulCLM_ofLp_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hw_proj : ∀ j : Fin 4, 4 * w.ofLp j ≠ ∑ k : Fin 4, w.ofLp k := by
    intro j; fin_cases j <;>
      norm_num [w, A, c, matMulCLM_ofLp_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_four]
  have hcont0 : ermPredOptVal c (Optimization.stdSimplex (Fin 4)) xData 0 = 0 := by
    have hnn : ∀ v ∈ {v : EReal | ∃ A0 A1 b0 b1,
        v = ermPredLoss A0 A1 b0 b1 c (Optimization.stdSimplex (Fin 4)) xData 0},
        (0 : EReal) ≤ v := by
      rintro _ ⟨A0, A1, b0, b1, rfl⟩
      exact EReal.mul_nonneg (EReal.coe_nonneg.mpr (by norm_num))
        (Finset.sum_nonneg fun i _ ↦ le_sInf fun _ ⟨γ, _, hv⟩ ↦
          hv ▸ EReal.coe_nonneg.mpr (norm_nonneg γ))
    refine le_antisymm ?_ (le_sInf hnn)
    have hzero : ermPredLoss A 0 0 0 c (Optimization.stdSimplex (Fin 4)) xData 0 = 0 := by
      let bZero : Fin 0 → EuclideanSpace ℝ (Fin 2) := 0
      let aZero : Fin 0 → Matrix (Fin 2) (Fin 4) ℝ := 0
      have hpt (i : Fin 5) : conicPredLoss (affineMatrixParam A aZero 0)
          (affineVecParam 0 bZero 0) (c 0) (Optimization.stdSimplex (Fin 4)) (xData i) = 0 := by
        refine le_antisymm ?_
          (le_sInf fun _ ⟨γ, _, hv⟩ ↦ hv ▸ EReal.coe_nonneg.mpr (norm_nonneg γ))
        let z : EuclideanSpace ℝ (Fin 4) := match i with
          | 0 => !₂[1, 0, 0, 0]
          | 1 => !₂[3 / 4, 1 / 4, 0, 0]
          | 2 => !₂[1 / 2, 1 / 2, 0, 0]
          | 3 => !₂[1 / 4, 3 / 4, 0, 0]
          | 4 => !₂[0, 1, 0, 0]
        have hz : z ∈ Optimization.stdSimplex (Fin 4) := by
          rw [Optimization.mem_stdSimplex_iff]
          fin_cases i <;> refine ⟨fun j ↦ by fin_cases j <;> norm_num [z], ?_⟩ <;>
            norm_num [z, Fin.sum_univ_four]
        have hx_eq : xData i + 0 =
            matMulCLM (affineMatrixParam A aZero 0) z + affineVecParam 0 bZero 0 := by
          rw [affineMatrixParam_zero]
          have hb0 : affineVecParam (0 : EuclideanSpace ℝ (Fin 2)) bZero 0 = 0 := by
            ext j; simp [affineVecParam_ofLp_apply]
          rw [hb0, add_zero, add_zero]
          fin_cases i <;> ext j <;> fin_cases j <;>
            norm_num [xData, A, z, matMulCLM_ofLp_apply, Matrix.mulVec, dotProduct,
              Fin.sum_univ_four]
        have hc : conicConstraint (affineMatrixParam A aZero 0) (affineVecParam 0 bZero 0)
            (Optimization.stdSimplex (Fin 4)) (xData i + 0) ≤ 0 := by
          rw [conicConstraint_le_zero_iff Optimization.stdSimplex_nonempty
            Optimization.isCompact_stdSimplex]
          exact ⟨z, hz, hx_eq⟩
        have hs : linearSubopt (c 0) (affineMatrixParam A aZero 0) (affineVecParam 0 bZero 0)
            (Optimization.stdSimplex (Fin 4)) (xData i + 0) ≤ 0 := by
          change linearSubopt (c 0) (affineMatrixParam A aZero 0) (affineVecParam 0 bZero 0)
            (Optimization.stdSimplex (Fin 4)) (xData i + 0) ≤ ((0 : ℝ) : EReal)
          rw [linearSubopt_le_iff_of_isClosed Optimization.stdSimplex_nonempty
            (Optimization.isCompact_stdSimplex.image ((matMulCLM _).continuous.add
              continuous_const)).isClosed]
          intro z' hz'
          rw [hx_eq, sub_zero, inner_add_right, inner_add_right, add_le_add_iff_right]
          have hcA (u : EuclideanSpace ℝ (Fin 4)) :
              inner ℝ (c 0) (matMulCLM (affineMatrixParam A aZero 0) u) =
                u.ofLp 0 + u.ofLp 1 + 2 * u.ofLp 2 + 3 * u.ofLp 3 := by
            rw [affineMatrixParam_zero, inner_eq_dotProduct]
            simp only [c, matMulCLM_ofLp_apply, A, Fin.sum_univ_two, Fin.sum_univ_four,
              dotProduct, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_one]
            simp [Matrix.cons_val]
          have hd : ∀ u ∈ Optimization.stdSimplex (Fin 4),
              1 ≤ inner ℝ (c 0) (matMulCLM (affineMatrixParam A aZero 0) u) := fun u hu ↦ by
            rw [hcA]
            have h0 : 0 ≤ u.ofLp 0 := hu.1 0
            have h1 : 0 ≤ u.ofLp 1 := hu.1 1
            have h2 : 0 ≤ u.ofLp 2 := hu.1 2
            have h3 : 0 ≤ u.ofLp 3 := hu.1 3
            have hsum : ∑ k : Fin 4, u.ofLp k = 1 := hu.2
            simp only [Fin.sum_univ_four] at hsum; linarith
          have hd_z : inner ℝ (c 0) (matMulCLM (affineMatrixParam A aZero 0) z) = 1 := by
            rw [hcA]; fin_cases i <;> norm_num [z]
          linarith [hd z' hz']
        exact sInf_le ⟨0, ⟨hc, hs⟩, by simp⟩
      rw [ermPredLoss_def]
      change ((5 : ℝ)⁻¹ : EReal) * ∑ i : Fin 5, conicPredLoss (affineMatrixParam A aZero 0)
        (affineVecParam 0 bZero 0) (c 0) (Optimization.stdSimplex (Fin 4)) (xData i) = 0
      simp_rw [hpt]; simp
    exact hzero ▸ sInf_le ⟨A, 0, 0, 0, rfl⟩
  have hbin_lb : ((1 / 20 : ℝ) : EReal) ≤ ermPredOptVal c (binSimplexSet 4) xData 0 := by
    refine le_sInf ?_; rintro _ ⟨A0, A1, b0, b1, rfl⟩
    let A' := affineMatrixParam A0 A1 0
    let b' := affineVecParam b0 b1 0
    have hpt_ne (i : Fin 5) :
        ((fun γ : EuclideanSpace ℝ (Fin 2) ↦ (‖γ‖ : EReal)) ''
          {γ | conicConstraint A' b' (binSimplexSet 4) (xData i + γ) ≤ 0 ∧
            linearSubopt (c 0) A' b' (binSimplexSet 4) (xData i + γ) ≤ 0}).Nonempty := by
      obtain ⟨j₀, _, hj₀⟩ := (Finset.univ : Finset (Fin 4)).exists_min_image
        (fun j ↦ inner ℝ (c 0) (matMulCLM A' (EuclideanSpace.single j 1) + b'))
        ⟨0, Finset.mem_univ _⟩
      let z₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single j₀ 1
      have hz₀ : z₀ ∈ binSimplexSet 4 := mem_binSimplexSet_iff_exists_single.mpr ⟨j₀, rfl⟩
      let γ₀ : EuclideanSpace ℝ (Fin 2) := matMulCLM A' z₀ + b' - xData i
      have hxy : xData i + γ₀ = matMulCLM A' z₀ + b' := by simp [γ₀]
      refine ⟨‖γ₀‖, γ₀, ⟨?_, ?_⟩, rfl⟩
      · rw [conicConstraint_le_zero_iff (binSimplexSet_nonempty (by decide))
          isCompact_binSimplexSet]
        exact ⟨z₀, hz₀, hxy⟩
      · change linearSubopt (c 0) A' b' (binSimplexSet 4) (xData i + γ₀) ≤ ((0 : ℝ) : EReal)
        rw [linearSubopt_le_iff_of_isClosed (binSimplexSet_nonempty (by decide))
          (isCompact_binSimplexSet.image ((matMulCLM A').continuous.add
            continuous_const)).isClosed]
        intro z hz
        obtain ⟨j, rfl⟩ := mem_binSimplexSet_iff_exists_single.mp hz
        rw [hxy, sub_zero]; exact hj₀ j (Finset.mem_univ _)
    have herm_nn : ∀ i : Fin 5, 0 ≤ conicPredLoss A' b' (c 0) (binSimplexSet 4) (xData i) :=
      fun i ↦ le_sInf fun _ ⟨γ, _, hv⟩ ↦ hv ▸ EReal.coe_nonneg.mpr (norm_nonneg γ)
    have hlt_top : ∀ i : Fin 5, conicPredLoss A' b' (c 0) (binSimplexSet 4) (xData i) < ⊤ :=
      fun i ↦ by
        obtain ⟨_, γ, hγ, _⟩ := hpt_ne i
        have hlt_e : conicPredLoss A' b' (c 0) (binSimplexSet 4) (xData i) ≤ (‖γ‖ : EReal) :=
          sInf_le ⟨γ, hγ, rfl⟩
        exact lt_of_le_of_lt hlt_e (EReal.coe_lt_top ‖γ‖)
    have hne_bot : ∀ i : Fin 5, conicPredLoss A' b' (c 0) (binSimplexSet 4) (xData i) ≠ ⊥ :=
      fun i hb ↦ by have := herm_nn i; rw [hb] at this; exact absurd this (by decide)
    let r : Fin 5 → ℝ := fun i ↦
      (conicPredLoss A' b' (c 0) (binSimplexSet 4) (xData i)).toReal
    have hr_eq : ∀ i : Fin 5,
        conicPredLoss A' b' (c 0) (binSimplexSet 4) (xData i) = (r i : EReal) := fun i ↦
      (EReal.coe_toReal (hlt_top i).ne (hne_bot i)).symm
    have hlhs : ermPredLoss A0 A1 b0 b1 c (binSimplexSet 4) xData 0 =
        (((5 : ℝ)⁻¹ * ∑ i : Fin 5, r i : ℝ) : EReal) := by
      rw [ermPredLoss_def]
      change (((5 : ℕ) : ℝ) : EReal)⁻¹ * ∑ i : Fin 5,
        conicPredLoss A' b' (c 0) (binSimplexSet 4) (xData i) = _
      simp_rw [hr_eq]; rw [coe_sum_ereal, ← EReal.coe_inv, ← EReal.coe_mul]; norm_num
    rw [hlhs, EReal.coe_le_coe_iff]
    by_contra hlt; push Not at hlt
    let ε : ℝ := (1 / 20 - (5 : ℝ)⁻¹ * ∑ i : Fin 5, r i) / 2
    have hε : 0 < ε := div_pos (by linarith) two_pos
    have hchoice : ∀ i : Fin 5, ∃ γ : EuclideanSpace ℝ (Fin 2),
        (conicConstraint A' b' (binSimplexSet 4) (xData i + γ) ≤ 0 ∧
          linearSubopt (c 0) A' b' (binSimplexSet 4) (xData i + γ) ≤ 0) ∧
        ‖γ‖ < r i + ε := fun i ↦ by
      have hlt_s := sInf_lt_iff.mp
        (by rw [hr_eq, EReal.coe_lt_coe_iff]; linarith :
          conicPredLoss A' b' (c 0) (binSimplexSet 4) (xData i) < ((r i + ε : ℝ) : EReal))
      rcases hlt_s with ⟨_, ⟨γ, hγ, rfl⟩, hγ_lt⟩
      exact ⟨γ, hγ, EReal.coe_lt_coe_iff.mp hγ_lt⟩
    choose γ hγ_feas hγ_lt using hchoice
    have hk : ∀ i : Fin 5, ∃ k : Fin 4,
        xData i + γ i = matMulCLM A' (EuclideanSpace.single k 1) + b' := fun i ↦ by
      have hc := (hγ_feas i).1
      rw [conicConstraint_le_zero_iff (binSimplexSet_nonempty (by decide))
        isCompact_binSimplexSet] at hc
      rcases hc with ⟨z, hz, hxy⟩
      obtain ⟨k, rfl⟩ := mem_binSimplexSet_iff_exists_single.mp hz
      exact ⟨k, hxy⟩
    choose k hk_eq using hk
    obtain ⟨i₁, i₂, hne_i, heq_k⟩ := Fintype.exists_ne_map_eq_of_card_lt k
      (by decide : Fintype.card (Fin 4) < Fintype.card (Fin 5))
    have hdist_ge : (1 / 4 : ℝ) ≤ ‖xData i₁ - xData i₂‖ := by
      have hc : (1 / 4 : ℝ) ≤ |(xData i₁).ofLp 1 - (xData i₂).ofLp 1| := by
        fin_cases i₁ <;> fin_cases i₂ <;> simp_all [xData] <;> norm_num
      have hcoord : |(xData i₁ - xData i₂).ofLp 1| ≤ ‖xData i₁ - xData i₂‖ := by
        have h1 : |(xData i₁ - xData i₂).ofLp 1| = ‖(xData i₁ - xData i₂).ofLp 1‖ :=
          (Real.norm_eq_abs _).symm
        rw [h1]; exact PiLp.norm_apply_le (xData i₁ - xData i₂) 1
      exact hc.trans (by simpa using hcoord)
    have hdiff_eq : xData i₁ - xData i₂ = γ i₂ - γ i₁ := by
      have h1 := hk_eq i₁; have h2 := hk_eq i₂; rw [heq_k] at h1
      calc xData i₁ - xData i₂ = (xData i₁ + γ i₁) - (xData i₂ + γ i₂) + (γ i₂ - γ i₁) := by abel
        _ = γ i₂ - γ i₁ := by rw [h1, h2, sub_self, zero_add]
    have hsum_norm : (1 / 4 : ℝ) ≤ ∑ i : Fin 5, ‖γ i‖ := by
      have htri : ‖γ i₂ - γ i₁‖ ≤ ‖γ i₁‖ + ‖γ i₂‖ :=
        (norm_sub_le (γ i₂) (γ i₁)).trans_eq (add_comm _ _)
      have h2sum : ‖γ i₁‖ + ‖γ i₂‖ ≤ ∑ i : Fin 5, ‖γ i‖ := by
        have hsub := Finset.add_sum_erase Finset.univ (fun i ↦ ‖γ i‖) (Finset.mem_univ i₁)
        have hle2 := Finset.single_le_sum (f := fun i ↦ ‖γ i‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_erase.mpr ⟨hne_i.symm, Finset.mem_univ i₂⟩)
        linarith
      linarith [hdiff_eq ▸ hdist_ge]
    have hsum_lt : ∑ i : Fin 5, ‖γ i‖ < (∑ i : Fin 5, r i) + 5 * ε := by
      have h := Finset.sum_lt_sum (fun i _ ↦ (hγ_lt i).le) ⟨0, Finset.mem_univ _, hγ_lt 0⟩
      simpa [Finset.sum_add_distrib, Finset.sum_const] using h
    linarith [show 5 * ε = (1 / 4 - ∑ i : Fin 5, r i) / 2 by dsimp [ε]; ring]
  exact ⟨hw, hw_proj, hcont0, hbin_lb⟩

/-- Original per-sample MILP feasibility predicate with the equality dual constraint
`c(s)ᵀ A_θ(s) + λ eᵀ = 0`. -/
def origSimplexMILPSampleFeasible {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (b c x γ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin p)) (lam : ℝ) : Prop :=
  x + γ = matMulCLM A z + b ∧ (∀ j : Fin p, z.ofLp j = 0 ∨ z.ofLp j = 1) ∧
    (∑ j : Fin p, z.ofLp j) = 1 ∧ inner ℝ c (x + γ) - inner ℝ c b + lam ≤ 0 ∧
    (∀ j : Fin p, (matMulCLM Aᵀ c).ofLp j + lam = 0)

@[simp, grind =] lemma origSimplexMILPSampleFeasible_iff {n p : ℕ}
    {A : Matrix (Fin n) (Fin p) ℝ} {b c x γ : EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin p)} {lam : ℝ} :
    origSimplexMILPSampleFeasible A b c x γ z lam ↔
      x + γ = matMulCLM A z + b ∧ (∀ j : Fin p, z.ofLp j = 0 ∨ z.ofLp j = 1) ∧
        (∑ j : Fin p, z.ofLp j) = 1 ∧ inner ℝ c (x + γ) - inner ℝ c b + lam ≤ 0 ∧
        (∀ j : Fin p, (matMulCLM Aᵀ c).ofLp j + lam = 0) := .rfl

/-- Extended-real optimal value of `origSimplexMILPSampleFeasible`. -/
noncomputable def origSimplexMILPOptVal {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (b c x : EuclideanSpace ℝ (Fin n)) : EReal :=
  sInf {v : EReal | ∃ (γ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin p)) (lam : ℝ),
    origSimplexMILPSampleFeasible A b c x γ z lam ∧ v = (‖γ‖ : EReal)}

/-- Disproof of the equality dual constraint in `origSimplexMILPSampleFeasible`: for `n = 1, p = 2`,
`A = [0, 1]`, `b = 0`, `c = 1`, `x = 0`, the true predictability loss over `binSimplexSet 2` is
`0`, whereas `origSimplexMILPOptVal` equals `⊤` (infeasible). -/
theorem erratum_prop_milp_eq_disproof :
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let c : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let x : EuclideanSpace ℝ (Fin 1) := 0
    conicPredLoss A b c (binSimplexSet 2) x = 0 ∧ origSimplexMILPOptVal A b c x = ⊤ := by
  intro A b c x
  have hpred : conicPredLoss A b c (binSimplexSet 2) x = 0 := by
    refine le_antisymm ?_ (le_sInf fun _ ⟨γ, _, hv⟩ ↦ hv ▸ EReal.coe_nonneg.mpr (norm_nonneg γ))
    have hc : conicConstraint A b (binSimplexSet 2) (x + 0) ≤ 0 := by
      rw [conicConstraint_le_zero_iff (binSimplexSet_nonempty (by decide)) isCompact_binSimplexSet]
      refine ⟨!₂[1, 0], mem_binSimplexSet_iff_exists_single.mpr ⟨0, by ext j; fin_cases j <;> simp⟩,
        ?_⟩
      ext i; fin_cases i; simp [x, A, b]
    have hs : linearSubopt c A b (binSimplexSet 2) (x + 0) ≤ 0 := by
      change linearSubopt c A b (binSimplexSet 2) (x + 0) ≤ ((0 : ℝ) : EReal)
      rw [linearSubopt_le_iff_of_isClosed (binSimplexSet_nonempty (by decide))
        (isCompact_binSimplexSet.image ((matMulCLM A).continuous.add continuous_const)).isClosed]
      intro z hz
      obtain ⟨j, rfl⟩ := mem_binSimplexSet_iff_exists_single.mp hz
      fin_cases j <;> simp [c, x, A, b, inner_eq_dotProduct, dotProduct]
    exact sInf_le ⟨0, ⟨hc, hs⟩, by simp⟩
  have horig : origSimplexMILPOptVal A b c x = ⊤ := by
    rw [origSimplexMILPOptVal]
    have hemp : {v : EReal | ∃ (γ : EuclideanSpace ℝ (Fin 1)) (z : EuclideanSpace ℝ (Fin 2))
        (lam : ℝ), origSimplexMILPSampleFeasible A b c x γ z lam ∧ v = (‖γ‖ : EReal)} = ∅ := by
      ext v; simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, not_exists, not_and]
      intro γ z lam hfeas _
      have h0 := hfeas.2.2.2.2 0; have h1 := hfeas.2.2.2.2 1
      simp only [matMulCLM_ofLp_apply, Matrix.transpose_apply, Fin.sum_univ_one, Fin.isValue, A, c,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
        zero_mul] at h0 h1
      linarith
    rw [hemp, sInf_empty]
  exact ⟨hpred, horig⟩

/-- Repaired per-sample MILP feasibility predicate for `binSimplexSet p`, replacing the dual
equality constraint with the componentwise inequality `0 ≤ c(s)ᵀ A_θ(s) + λ eᵀ`. -/
def repairedSimplexMILPSampleFeasible {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (b c x γ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin p)) (lam : ℝ) : Prop :=
  x + γ = matMulCLM A z + b ∧ (∀ j : Fin p, z.ofLp j = 0 ∨ z.ofLp j = 1) ∧
    (∑ j : Fin p, z.ofLp j) = 1 ∧ inner ℝ c (x + γ) - inner ℝ c b + lam ≤ 0 ∧
    (∀ j : Fin p, 0 ≤ (matMulCLM Aᵀ c).ofLp j + lam)

@[simp, grind =] lemma repairedSimplexMILPSampleFeasible_iff {n p : ℕ}
    {A : Matrix (Fin n) (Fin p) ℝ} {b c x γ : EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin p)} {lam : ℝ} :
    repairedSimplexMILPSampleFeasible A b c x γ z lam ↔
      x + γ = matMulCLM A z + b ∧ (∀ j : Fin p, z.ofLp j = 0 ∨ z.ofLp j = 1) ∧
        (∑ j : Fin p, z.ofLp j) = 1 ∧ inner ℝ c (x + γ) - inner ℝ c b + lam ≤ 0 ∧
        (∀ j : Fin p, 0 ≤ (matMulCLM Aᵀ c).ofLp j + lam) := .rfl

/-- Pointwise extended-real optimal value of the repaired binary-simplex MILP. -/
noncomputable def repairedSimplexMILPOptVal {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (b c x : EuclideanSpace ℝ (Fin n)) : EReal :=
  sInf {v : EReal | ∃ (γ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin p)) (lam : ℝ),
    repairedSimplexMILPSampleFeasible A b c x γ z lam ∧ v = (‖γ‖ : EReal)}

/-- Empirical risk optimal value of the repaired binary-simplex MILP over `N` samples. -/
noncomputable def repairedSimplexMILPErmOptVal {n p K N : ℕ}
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K)) : EReal :=
  sInf {v : EReal | ∃ (A0 : Matrix (Fin n) (Fin p) ℝ) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ)
    (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n))
    (γ : Fin N → EuclideanSpace ℝ (Fin n)) (z : Fin N → EuclideanSpace ℝ (Fin p))
    (lam : Fin N → ℝ),
      (∀ i, repairedSimplexMILPSampleFeasible (affineMatrixParam A0 A1 (sData i))
        (affineVecParam b0 b1 (sData i)) (c (sData i)) (xData i) (γ i) (z i) (lam i)) ∧
      v = ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (‖γ i‖ : EReal)}

private lemma repairedSimplexMILP_pointwise_iff {n p : ℕ} (hp : 0 < p)
    (A : Matrix (Fin n) (Fin p) ℝ) (b c x γ : EuclideanSpace ℝ (Fin n)) :
    (conicConstraint A b (binSimplexSet p) (x + γ) ≤ 0 ∧
        linearSubopt c A b (binSimplexSet p) (x + γ) ≤ 0) ↔
      ∃ (z : EuclideanSpace ℝ (Fin p)) (lam : ℝ),
        repairedSimplexMILPSampleFeasible A b c x γ z lam := by
  have himg_cl : IsClosed ((fun z ↦ matMulCLM A z + b) '' binSimplexSet p) :=
    (isCompact_binSimplexSet.image ((matMulCLM A).continuous.add continuous_const)).isClosed
  change (conicConstraint A b (binSimplexSet p) (x + γ) ≤ 0 ∧
      linearSubopt c A b (binSimplexSet p) (x + γ) ≤ ((0 : ℝ) : EReal)) ↔ _
  rw [conicConstraint_le_zero_iff (binSimplexSet_nonempty hp) isCompact_binSimplexSet,
    linearSubopt_le_iff_of_isClosed (binSimplexSet_nonempty hp) himg_cl]
  constructor
  · rintro ⟨⟨z, hz, hxy⟩, hopt⟩
    obtain ⟨j₀, _, hj₀⟩ := (Finset.univ : Finset (Fin p)).exists_min_image
      (fun j ↦ (matMulCLM Aᵀ c).ofLp j) ⟨⟨0, hp⟩, Finset.mem_univ _⟩
    let lam : ℝ := -((matMulCLM Aᵀ c).ofLp j₀)
    refine ⟨z, lam, hxy, hz.1, hz.2, ?_, fun j ↦ by
      change 0 ≤ (matMulCLM Aᵀ c).ofLp j - (matMulCLM Aᵀ c).ofLp j₀
      exact sub_nonneg.mpr (hj₀ j (Finset.mem_univ _))⟩
    have hle := hopt (EuclideanSpace.single j₀ 1)
      (mem_binSimplexSet_iff_exists_single.mpr ⟨j₀, rfl⟩)
    rw [sub_zero] at hle
    have hval : inner ℝ c (matMulCLM A (EuclideanSpace.single j₀ 1) + b) =
        (matMulCLM Aᵀ c).ofLp j₀ + inner ℝ c b := by
      rw [inner_add_right, inner_matMulCLM_right, inner_eq_dotProduct, dotProduct]; simp
    rw [hval] at hle
    dsimp [lam]; change inner ℝ c (x + γ) - inner ℝ c b + -((matMulCLM Aᵀ c).ofLp j₀) ≤ 0
    linarith
  · rintro ⟨z, lam, hxy, hz01, hzsum, hineq, hdual⟩
    refine ⟨⟨z, ⟨hz01, hzsum⟩, hxy⟩, fun z' hz' ↦ ?_⟩
    obtain ⟨j, rfl⟩ := mem_binSimplexSet_iff_exists_single.mp hz'
    have hdj := hdual j
    have hval : inner ℝ c (matMulCLM A (EuclideanSpace.single j 1) + b) =
        (matMulCLM Aᵀ c).ofLp j + inner ℝ c b := by
      rw [inner_add_right, inner_matMulCLM_right, inner_eq_dotProduct, dotProduct]; simp
    rw [sub_zero, hval]
    change 0 ≤ (matMulCLM Aᵀ c).ofLp j + lam at hdj
    linarith

/-- Unconditional pointwise exactness of `repairedSimplexMILPOptVal` for `conicPredLoss` over
`binSimplexSet p` (`0 < p`). -/
theorem repairedSimplexMILPOptVal_eq_conicPredLoss_binSimplex {n p : ℕ} (hp : 0 < p)
    (A : Matrix (Fin n) (Fin p) ℝ) (b c x : EuclideanSpace ℝ (Fin n)) :
    repairedSimplexMILPOptVal A b c x = conicPredLoss A b c (binSimplexSet p) x := by
  rw [repairedSimplexMILPOptVal, conicPredLoss_def]
  congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨γ, z, lam, hfeas, rfl⟩
    exact ⟨γ, (repairedSimplexMILP_pointwise_iff hp A b c x γ).mpr ⟨z, lam, hfeas⟩, rfl⟩
  · rintro ⟨γ, hfeas, rfl⟩
    obtain ⟨z, lam, hmilp⟩ := (repairedSimplexMILP_pointwise_iff hp A b c x γ).mp hfeas
    exact ⟨γ, z, lam, hmilp, rfl⟩

/-- Unconditional empirical-ERM exactness of `repairedSimplexMILPErmOptVal` for `ermPredOptVal`
over `binSimplexSet p` (`0 < N`, `0 < p`). -/
theorem repairedSimplexMILPErmOptVal_eq_ermPredOptVal_binSimplex {n p K N : ℕ}
    (hN : 0 < N) (hp : 0 < p)
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K)) :
    repairedSimplexMILPErmOptVal (p := p) c xData sData =
      ermPredOptVal c (binSimplexSet p) xData sData := by
  have hermP (A0 : Matrix (Fin n) (Fin p) ℝ) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ)
      (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n)) :
      ermPredLoss A0 A1 b0 b1 c (binSimplexSet p) xData sData =
        sInf {v : EReal | ∃ (γ : Fin N → EuclideanSpace ℝ (Fin n))
          (z : Fin N → EuclideanSpace ℝ (Fin p)) (lam : Fin N → ℝ),
          (∀ i, repairedSimplexMILPSampleFeasible (affineMatrixParam A0 A1 (sData i))
            (affineVecParam b0 b1 (sData i)) (c (sData i)) (xData i) (γ i) (z i) (lam i)) ∧
          v = ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (‖γ i‖ : EReal)} := by
    let P : Fin N → EuclideanSpace ℝ (Fin n) → Prop := fun i γ ↦
      conicConstraint (affineMatrixParam A0 A1 (sData i)) (affineVecParam b0 b1 (sData i))
        (binSimplexSet p) (xData i + γ) ≤ 0 ∧
      linearSubopt (c (sData i)) (affineMatrixParam A0 A1 (sData i))
        (affineVecParam b0 b1 (sData i)) (binSimplexSet p) (xData i + γ) ≤ 0
    have hloss_eq : ermPredLoss A0 A1 b0 b1 c (binSimplexSet p) xData sData =
        ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N,
          sInf ((fun γ : EuclideanSpace ℝ (Fin n) ↦ (‖γ‖ : EReal)) '' {γ | P i γ}) := rfl
    rw [hloss_eq, avg_sInf_norm_eq_of_pointwise hN P]
    congr 1; ext v; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨γ, hP, hv⟩
      have hzl : ∀ i, ∃ q : EuclideanSpace ℝ (Fin p) × ℝ,
          repairedSimplexMILPSampleFeasible (affineMatrixParam A0 A1 (sData i))
            (affineVecParam b0 b1 (sData i)) (c (sData i)) (xData i) (γ i) q.1 q.2 := fun i ↦
        let ⟨z', lam', h'⟩ := (repairedSimplexMILP_pointwise_iff hp _ _ _ _ _).mp (hP i)
        ⟨(z', lam'), h'⟩
      choose zl hzl using hzl
      exact ⟨γ, fun i ↦ (zl i).1, fun i ↦ (zl i).2, hzl, hv⟩
    · rintro ⟨γ, z, lam, hfeas, hv⟩
      exact ⟨γ, fun i ↦ (repairedSimplexMILP_pointwise_iff hp _ _ _ _ _).mpr
        ⟨z i, lam i, hfeas i⟩, hv⟩
  rw [repairedSimplexMILPErmOptVal, ermPredOptVal_def]
  refine le_antisymm
    (le_sInf fun v ⟨A0, A1, b0, b1, hv⟩ ↦ by
      rw [hv, hermP A0 A1 b0 b1]
      exact le_sInf fun w ⟨γ, z, lam, hfeas, hw⟩ ↦ sInf_le ⟨A0, A1, b0, b1, γ, z, lam, hfeas, hw⟩)
    (le_sInf fun v ⟨A0, A1, b0, b1, γ, z, lam, hfeas, hv⟩ ↦ ?_)
  have hmem : ermPredLoss A0 A1 b0 b1 c (binSimplexSet p) xData sData ∈
      {v : EReal | ∃ A0 A1 b0 b1, v = ermPredLoss A0 A1 b0 b1 c (binSimplexSet p) xData sData} :=
    ⟨A0, A1, b0, b1, rfl⟩
  exact (sInf_le hmem).trans (hv ▸ (hermP A0 A1 b0 b1).trans_le (sInf_le ⟨γ, z, lam, hfeas, rfl⟩))

/-- McCormick envelope inequalities linearizing `w = x * y` for `x ∈ [0, 1]` and `y ∈ [L, U]`. -/
def IsBilinearMcCormick (x y w L U : ℝ) : Prop :=
  L * x ≤ w ∧ w ≤ U * x ∧ y - U * (1 - x) ≤ w ∧ w ≤ y - L * (1 - x)

private lemma isBilinearMcCormick_eq_mul_of_isBinary {x y w L U : ℝ}
    (hx : x = 0 ∨ x = 1) (hL : L ≤ y) (hU : y ≤ U) :
    IsBilinearMcCormick x y w L U ↔ w = x * y := by
  rcases hx with rfl | rfl
  · simp only [IsBilinearMcCormick, mul_zero, sub_zero, mul_one, zero_mul]
    constructor
    · rintro ⟨h1, h2, _, _⟩
      exact le_antisymm h2 h1
    · rintro rfl
      exact ⟨le_rfl, le_rfl, sub_nonpos.mpr hU, sub_nonneg.mpr hL⟩
  · simp only [IsBilinearMcCormick, mul_one, sub_self, mul_zero, sub_zero, one_mul]
    constructor
    · rintro ⟨_, _, h3, h4⟩
      exact le_antisymm h4 h3
    · rintro rfl
      exact ⟨hL, hU, le_rfl, le_rfl⟩

/-- Exact MILP linearization of `x + γ = A z + b` when `L i j ≤ A i j ≤ U i j` and
`z ∈ binSimplexSet p`. -/
theorem matrix_mul_binSimplex_mccormick_iff {n p : ℕ} (L U A : Matrix (Fin n) (Fin p) ℝ)
    (hL : ∀ i j, L i j ≤ A i j) (hU : ∀ i j, A i j ≤ U i j)
    (b x γ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin p))
    (hz : z ∈ binSimplexSet p) :
    x + γ = matMulCLM A z + b ↔
      ∃ W : Matrix (Fin n) (Fin p) ℝ,
        (∀ i j, IsBilinearMcCormick (z.ofLp j) (A i j) (W i j) (L i j) (U i j)) ∧
        ∀ i : Fin n, x.ofLp i + γ.ofLp i = (∑ j : Fin p, W i j) + b.ofLp i := by
  constructor
  · intro hxy
    refine ⟨Matrix.of fun i j ↦ z.ofLp j * A i j, fun i j ↦
      (isBilinearMcCormick_eq_mul_of_isBinary (hz.1 j) (hL i j) (hU i j)).mpr rfl, fun i ↦ ?_⟩
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hxy
    simpa [matMulCLM_ofLp_apply, Matrix.mulVec, dotProduct, mul_comm] using hi
  · rintro ⟨W, hW, hsum⟩
    ext i
    have hW_eq : ∀ j, W i j = A i j * z.ofLp j := fun j ↦ by
      rw [mul_comm]
      exact (isBilinearMcCormick_eq_mul_of_isBinary (hz.1 j) (hL i j) (hU i j)).mp (hW i j)
    simpa [matMulCLM_ofLp_apply, Matrix.mulVec, dotProduct, hW_eq] using hsum i

/-- Exact McCormick envelope linearization of `x + γ = A *ᵥ z + b` when `A ∈ {0, 1}^{n × p}` and
`z ∈ [L, U]^p`. -/
theorem binaryMatrix_mul_box_mccormick_iff {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (L U z : Fin p → ℝ)
    (hz : ∀ j, L j ≤ z j ∧ z j ≤ U j) (b x γ : Fin n → ℝ) :
    x + γ = A *ᵥ z + b ↔
      ∃ W : Matrix (Fin n) (Fin p) ℝ,
        (∀ i j, IsBilinearMcCormick (A i j) (z j) (W i j) (L j) (U j)) ∧
        ∀ i : Fin n, x i + γ i = (∑ j : Fin p, W i j) + b i := by
  constructor
  · intro hxy
    refine ⟨Matrix.of fun i j ↦ A i j * z j, fun i j ↦
      (isBilinearMcCormick_eq_mul_of_isBinary (hA i j) (hz j).1 (hz j).2).mpr rfl, fun i ↦ ?_⟩
    have hi := congrFun hxy i
    simpa [Matrix.mulVec, dotProduct] using hi
  · rintro ⟨W, hW, hsum⟩
    ext i
    have hW_eq : ∀ j, W i j = A i j * z j := fun j ↦
      (isBilinearMcCormick_eq_mul_of_isBinary (hA i j) (hz j).1 (hz j).2).mp (hW i j)
    simpa [Matrix.mulVec, dotProduct, hW_eq] using hsum i

/-- Exact McCormick envelope linearization for a difference of two binary matrices
`Apos, Aneg ∈ {0, 1}^{n × p}` multiplying a box-bounded vector `z ∈ [L, U]^p`. -/
theorem sub_binaryMatrix_mul_box_mccormick_iff {n p : ℕ}
    (Apos Aneg : Matrix (Fin n) (Fin p) ℝ)
    (hApos : ∀ i j, Apos i j = 0 ∨ Apos i j = 1)
    (hAneg : ∀ i j, Aneg i j = 0 ∨ Aneg i j = 1)
    (L U z : Fin p → ℝ) (hz : ∀ j, L j ≤ z j ∧ z j ≤ U j) (b x γ : Fin n → ℝ) :
    x + γ = (Apos - Aneg) *ᵥ z + b ↔
      ∃ Wpos Wneg : Matrix (Fin n) (Fin p) ℝ,
        (∀ i j, IsBilinearMcCormick (Apos i j) (z j) (Wpos i j) (L j) (U j)) ∧
        (∀ i j, IsBilinearMcCormick (Aneg i j) (z j) (Wneg i j) (L j) (U j)) ∧
        ∀ i : Fin n, x i + γ i = (∑ j : Fin p, (Wpos i j - Wneg i j)) + b i := by
  constructor
  · intro hxy
    refine ⟨Matrix.of fun i j ↦ Apos i j * z j, Matrix.of fun i j ↦ Aneg i j * z j,
      fun i j ↦ (isBilinearMcCormick_eq_mul_of_isBinary (hApos i j) (hz j).1 (hz j).2).mpr rfl,
      fun i j ↦ (isBilinearMcCormick_eq_mul_of_isBinary (hAneg i j) (hz j).1 (hz j).2).mpr rfl,
      fun i ↦ ?_⟩
    have hi := congrFun hxy i
    simpa [Matrix.sub_mulVec, Matrix.mulVec, dotProduct, Finset.sum_sub_distrib] using hi
  · rintro ⟨Wpos, Wneg, hWp, hWn, hsum⟩
    ext i
    have hWp_eq : ∀ j, Wpos i j = Apos i j * z j := fun j ↦
      (isBilinearMcCormick_eq_mul_of_isBinary (hApos i j) (hz j).1 (hz j).2).mp (hWp i j)
    have hWn_eq : ∀ j, Wneg i j = Aneg i j * z j := fun j ↦
      (isBilinearMcCormick_eq_mul_of_isBinary (hAneg i j) (hz j).1 (hz j).2).mp (hWn i j)
    have hi := hsum i
    simp only [hWp_eq, hWn_eq, Finset.sum_sub_distrib] at hi
    simpa [Matrix.sub_mulVec, Matrix.mulVec, dotProduct] using hi

/-- Exact MILP linearization for a ternary connectivity matrix `A ∈ {-1, 0, 1}^{n × p}` multiplying
a box-bounded vector `z ∈ [L, U]^p`, decomposing `A = Apos - Aneg` into disjoint binary matrices
(`Apos i j + Aneg i j ≤ 1`) with McCormick envelopes on both parts. -/
theorem ternaryMatrix_mul_box_mccormick_iff {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (L U z : Fin p → ℝ) (hz : ∀ j, L j ≤ z j ∧ z j ≤ U j) (b x γ : Fin n → ℝ) :
    ((∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧ x + γ = A *ᵥ z + b) ↔
      ∃ Apos Aneg Wpos Wneg : Matrix (Fin n) (Fin p) ℝ,
        (∀ i j, Apos i j = 0 ∨ Apos i j = 1) ∧
        (∀ i j, Aneg i j = 0 ∨ Aneg i j = 1) ∧
        (∀ i j, Apos i j + Aneg i j ≤ 1) ∧
        A = Apos - Aneg ∧
        (∀ i j, IsBilinearMcCormick (Apos i j) (z j) (Wpos i j) (L j) (U j)) ∧
        (∀ i j, IsBilinearMcCormick (Aneg i j) (z j) (Wneg i j) (L j) (U j)) ∧
        ∀ i : Fin n, x i + γ i = (∑ j : Fin p, (Wpos i j - Wneg i j)) + b i := by
  constructor
  · rintro ⟨hA, hxy⟩
    let Apos : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i j ↦ if A i j = 1 then 1 else 0
    let Aneg : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i j ↦ if A i j = -1 then 1 else 0
    have hAp : ∀ i j, Apos i j = 0 ∨ Apos i j = 1 := fun i j ↦ by
      dsimp [Apos]; split_ifs <;> simp
    have hAn : ∀ i j, Aneg i j = 0 ∨ Aneg i j = 1 := fun i j ↦ by
      dsimp [Aneg]; split_ifs <;> simp
    have hdisj : ∀ i j, Apos i j + Aneg i j ≤ 1 := fun i j ↦ by
      dsimp [Apos, Aneg]; split_ifs with h1 h2 <;> linarith
    have hdecomp : A = Apos - Aneg := by
      ext i j; dsimp [Apos, Aneg]
      rcases hA i j with h | h | h <;> simp [h] <;> norm_num
    rw [hdecomp] at hxy
    obtain ⟨Wpos, Wneg, hWp, hWn, hsum⟩ :=
      (sub_binaryMatrix_mul_box_mccormick_iff Apos Aneg hAp hAn L U z hz b x γ).mp hxy
    exact ⟨Apos, Aneg, Wpos, Wneg, hAp, hAn, hdisj, hdecomp, hWp, hWn, hsum⟩
  · rintro ⟨Apos, Aneg, Wpos, Wneg, hAp, hAn, _, rfl, hWp, hWn, hsum⟩
    refine ⟨fun i j ↦ ?_, (sub_binaryMatrix_mul_box_mccormick_iff Apos Aneg hAp hAn L U z hz
      b x γ).mpr ⟨Wpos, Wneg, hWp, hWn, hsum⟩⟩
    change Apos i j - Aneg i j = -1 ∨ Apos i j - Aneg i j = 0 ∨ Apos i j - Aneg i j = 1
    rcases hAp i j with hp | hp <;> rcases hAn i j with hn | hn <;> simp [hp, hn]

end SimplexMILP

end Papers.arxiv_2505_15025
