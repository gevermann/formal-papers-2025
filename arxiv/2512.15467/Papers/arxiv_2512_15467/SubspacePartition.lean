module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Müller, Yuri Tomilov, "On
   regularity of compressions and diagonals of operator functions", arXiv:2512.15467,
   https://arxiv.org/abs/2512.15467, DOI: https://doi.org/10.1112/jlms.70433. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.EssentialSpectralRadius
public import Papers.arxiv_2512_15467.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Pairing

/-!
# Orthogonal Subspace Splitting and Blaschke Completeness Machinery

Subspace-decomposition, inductive sequence, rank-one perturbation, and Blaschke-completeness
machinery for Vladimir Müller and Yuri Tomilov, *On regularity of compressions and diagonals of
operator functions* (`arXiv:2512.15467`,
`continuous_parameter22.tex`), formalized on canonical carriers
from `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms.

1. **Orthogonal subspace splitting preserving the essential numerical range**: for any continuous
   family `A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)` on a complex Hilbert space `H`, there exists a
   sequence `M : ℕ → Submodule ℂ H` of pairwise orthogonal closed subspaces such that
   `((A t).compression (M k).subtypeL).essentialNumericalRange = (A t).essentialNumericalRange`
   for all `k : ℕ` and `t ∈ [0, 1]`, with constant-operator and self-adjoint corollaries.
2. **Divergent-series partitioning, orthogonal-step decay, and rank-one perturbations**: inductive
   sequence builders, partitioning divergent nonnegative series into countably many divergent
   subseries, closed-subspace membership from exponential orthogonal residual decay, and rank-one
   operator scaling helpers for Blaschke operator pinching.
3. **Intended-domain witness**: open disk inclusion and orthogonal subspace witness on
   `lp (fun _ : ℕ ↦ ℂ) 2` for `ContinuousLinearMap.quadCycleL2`.

## Main declarations

- `Papers.«arxiv-2512.15467».exists_orthogonal_subspaces_essentialNumericalRange_eq`,
  `Papers.«arxiv-2512.15467».exists_orthogonal_subspaces_essentialNumericalRange_const`
- `Papers.«arxiv-2512.15467».exists_orthogonal_subspaces_realEssentialSpectrum_convexHull`,
  `Papers.«arxiv-2512.15467».exists_orthogonal_subspaces_realEssentialSpectrum_convexHull_const`
- `Papers.«arxiv-2512.15467».exists_dep_seq_of_fin_step`,
  `Papers.«arxiv-2512.15467».exists_orthonormal_seq_of_fin_step`
- `Papers.«arxiv-2512.15467».exists_nat_partition_not_summable`,
  `Papers.«arxiv-2512.15467».mem_closed_of_not_summable_step_decay`
- `rankOneProj_apply_self`, `norm_rankOneProj_le_one`
- `Papers.«arxiv-2512.15467».ball_half_subset_quadCycleL2_essentialNumericalRange`,
  `Papers.«arxiv-2512.15467».exists_orthogonal_subspaces_quadCycleL2_witness`

## Source correspondence

- `continuous_parameter22.tex`:
  - Section 6 (`\label{numrangel}`, `lines 1518–1553`):
    `exists_orthogonal_subspaces_essentialNumericalRange_eq`,
    `exists_orthogonal_subspaces_essentialNumericalRange_const`.
  - Section 7 (`lines 1957–1959, 2131–2146`):
    `exists_orthogonal_subspaces_realEssentialSpectrum_convexHull`,
    `exists_orthogonal_subspaces_realEssentialSpectrum_convexHull_const`.
  - Section 1 (`\label{blash_th}`, `lines 242–265`) and Section 6 (`lines 1929–1948`):
    `exists_nat_partition_not_summable`, `mem_closed_of_not_summable_step_decay`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Topology

namespace Papers.arxiv_2512_15467

/-! ### Inductive Sequence Builders and Finite-Codimension Helpers -/

section InductiveBuilders

private noncomputable def depStepSeq {X : ℕ → Type*}
    {P : ∀ k : ℕ, (∀ j : Fin k, X j) → X k → Prop}
    (step : ∀ (k : ℕ) (prev : ∀ j : Fin k, X j), ∃ x : X k, P k prev x) :
    ∀ k : ℕ, ∀ j : Fin k, X j
  | 0 => fun j ↦ Fin.elim0 j
  | k + 1 => Fin.lastCases (motive := fun j : Fin (k + 1) ↦ X j)
      (Classical.choose (step k (depStepSeq step k))) (depStepSeq step k)

/-- Dependent inductive sequence builder: if for every `k : ℕ` and finite prefix
`prev : ∀ j : Fin k, X j` there exists `x : X k` satisfying `P k prev x`, then there exists a
sequence `V : ∀ n : ℕ, X n` satisfying `P k (fun j : Fin k ↦ V j) (V k)` for every `k : ℕ`. -/
theorem exists_dep_seq_of_fin_step {X : ℕ → Type*}
    {P : ∀ k : ℕ, (∀ j : Fin k, X j) → X k → Prop}
    (step : ∀ (k : ℕ) (prev : ∀ j : Fin k, X j), ∃ x : X k, P k prev x) :
    ∃ V : ∀ n : ℕ, X n, ∀ k : ℕ, P k (fun j : Fin k ↦ V j) (V k) := by
  have hcompat : ∀ (k : ℕ) (j : Fin k),
      depStepSeq step (k + 1) j.castSucc = depStepSeq step k j :=
    fun k j ↦ Fin.lastCases_castSucc j
  have hle : ∀ {m n : ℕ} (h : m ≤ n) (j : Fin m),
      depStepSeq step n (Fin.castLE h j) = depStepSeq step m j := by
    intro m n h; induction h with
    | refl => intro _; rfl
    | @step k hk ih => intro j; exact (hcompat k (Fin.castLE hk j)).trans (ih j)
  let V : ∀ n : ℕ, X n := fun n ↦ depStepSeq step (n + 1) (Fin.last n)
  have hV_eq : ∀ k : ℕ, (fun j : Fin k ↦ V j) = depStepSeq step k := fun k ↦
    funext fun j ↦ (hle (Nat.succ_le_of_lt j.isLt) (Fin.last j.1)).symm
  refine ⟨V, fun k ↦ ?_⟩
  have hVk : V k = Classical.choose (step k (depStepSeq step k)) := Fin.lastCases_last
  rw [hV_eq k, hVk]
  exact Classical.choose_spec (step k (depStepSeq step k))

/-- Inductive orthonormal sequence builder: if for every `n : ℕ` and finite prefix `f : Fin n → H`
there exists a unit vector `x : H` orthogonal to all `f i` satisfying `P n f x`, then there exists
an orthonormal sequence `u : ℕ → H` satisfying `P n (fun i : Fin n ↦ u i) (u n)` for all `n`. -/
theorem exists_orthonormal_seq_of_fin_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {P : ∀ n : ℕ, (Fin n → H) → H → Prop}
    (step : ∀ (n : ℕ) (f : Fin n → H),
      ∃ x : H, ‖x‖ = 1 ∧ (∀ i : Fin n, ⟪f i, x⟫_ℂ = 0) ∧ P n f x) :
    ∃ u : ℕ → H, Orthonormal ℂ u ∧ ∀ n, P n (fun i : Fin n ↦ u i) (u n) := by
  obtain ⟨u, hu⟩ := exists_dep_seq_of_fin_step (X := fun _ ↦ H)
    (P := fun n f x ↦ ‖x‖ = 1 ∧ (∀ i : Fin n, ⟪f i, x⟫_ℂ = 0) ∧ P n f x) step
  refine ⟨u, orthonormal_iff_ite.mpr fun i j ↦ ?_, fun n ↦ (hu n).2.2⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij.ne, (hu j).2.1 ⟨i, hij⟩]
  · simp [inner_self_eq_norm_sq_to_K, (hu i).1]
  · simp only [hji.ne', ↓reduceIte]; rw [← inner_conj_symm, (hu i).2.1 ⟨j, hji⟩, map_zero]

/-- If `F ≤ H` is a finite-dimensional subspace of a complex inner product space `H`, then `Fᗮ`
has finite codimension (`FiniteDimensional ℂ (H ⧸ Fᗮ)`). -/
theorem finiteDimensional_quotient_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (F : Submodule ℂ H) [FiniteDimensional ℂ F] :
    FiniteDimensional ℂ (H ⧸ Fᗮ) := by
  have : F.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace F
  exact (Submodule.quotientEquivOfIsCompl Fᗮ F F.isCompl_orthogonal.symm).symm.finiteDimensional

end InductiveBuilders

/-! ### Orthogonal Subspace Splitting Preserving $W_e(A(t))$ -/

section SubspaceSplitting

section SplittingHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma isOrtho_topologicalClosure_span {s₁ s₂ : Set H}
    (horth : ∀ x ∈ s₁, ∀ y ∈ s₂, ⟪x, y⟫_ℂ = 0) :
    (Submodule.span ℂ s₁).topologicalClosure ⟂ (Submodule.span ℂ s₂).topologicalClosure := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  refine Submodule.mem_orthogonal_singleton_iff_inner_right.mp ?_
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun y hy ↦ ?_)
    (Submodule.isClosed_orthogonal _) hv
  rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
  refine inner_eq_zero_symm.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp ?_)
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun x hx ↦ ?_)
    (Submodule.isClosed_orthogonal _) hu
  rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
  exact inner_eq_zero_symm.mp (horth x hx y hy)

private lemma exists_rat_mem_Icc_dist_lt (t : Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : {q : ℚ // (q : ℝ) ∈ Set.Icc (0 : ℝ) 1},
      dist (⟨(q.1 : ℝ), q.2⟩ : Set.Icc (0 : ℝ) 1) t < δ := by
  rcases lt_or_eq_of_le t.2.2 with ht_lt | ht_eq
  · obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_min ht_lt (lt_add_of_pos_right (t : ℝ) hδ))
    refine ⟨⟨q, ⟨t.2.1.trans hq_gt.le, (hq_lt.trans_le (min_le_left _ _)).le⟩⟩, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hq_gt)]
    linarith [min_le_right (1 : ℝ) ((t : ℝ) + δ)]
  · exact ⟨⟨1, by norm_num⟩, by rw [Subtype.dist_eq, ht_eq]; simpa using hδ⟩

private lemma opNorm_compression_isometry_le [CompleteSpace H]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : H →L[ℂ] H) {V : F →L[ℂ] H} (hV : Isometry V) :
    ‖T.compression V‖ ≤ ‖T‖ := by
  have hV_norm : ‖V‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound V zero_le_one fun x ↦ by
    rw [one_mul, (AddMonoidHomClass.isometry_iff_norm V).mp hV x]
  have hadj_norm : ‖ContinuousLinearMap.adjoint V‖ ≤ 1 := by
    rwa [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint V]
  calc ‖T.compression V‖ ≤ ‖ContinuousLinearMap.adjoint V‖ * ‖T ∘L V‖ := by
        rw [ContinuousLinearMap.compression_def]; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖T‖ * ‖V‖) := mul_le_mul hadj_norm (ContinuousLinearMap.opNorm_comp_le _ _)
        (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖T‖ * 1) := by gcongr
    _ = ‖T‖ := by ring

end SplittingHelpers

section MainSplitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For any continuous operator-valued map `A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)` on a complex
Hilbert space `H`, there exists a sequence `M : ℕ → Submodule ℂ H` of pairwise orthogonal closed
subspaces such that the compression `(A t).compression (M k).subtypeL` has the same essential
numerical range as `A t` for all `k : ℕ` and `t ∈ [0, 1]`. -/
theorem exists_orthogonal_subspaces_essentialNumericalRange_eq
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) :
    ∃ (M : ℕ → Submodule ℂ H) (hM : ∀ k, IsClosed (M k : Set H)),
      Pairwise (fun j k ↦ M j ⟂ M k) ∧
      ∀ (k : ℕ) (t : Set.Icc (0 : ℝ) 1),
        have : CompleteSpace (M k) := (hM k).completeSpace_coe
        ((A t).compression (M k).subtypeL).essentialNumericalRange =
          (A t).essentialNumericalRange := by
  by_cases hfin : FiniteDimensional ℂ H
  · have hbot_cl : ∀ _ : ℕ, IsClosed ((⊥ : Submodule ℂ H) : Set H) :=
      fun _ ↦ Submodule.isClosed_of_finiteDimensional ⊥
    refine ⟨fun _ ↦ ⊥, hbot_cl, fun _ _ _ ↦ Submodule.isOrtho_bot_left, fun k _ ↦ ?_⟩
    have : CompleteSpace (⊥ : Submodule ℂ H) := (hbot_cl k).completeSpace_coe
    simp [ContinuousLinearMap.essentialNumericalRange_eq_empty_of_finiteDimensional]
  · let Q := {q : ℚ // (q : ℝ) ∈ Set.Icc (0 : ℝ) 1}
    have : Nonempty Q := ⟨⟨0, by simp⟩⟩
    let tQ : Q → Set.Icc (0 : ℝ) 1 := fun q ↦ ⟨(q.1 : ℝ), q.2⟩
    have hW_ne : ∀ q : Q, Nonempty (A (tQ q)).essentialNumericalRange := fun q ↦
      (ContinuousLinearMap.essentialNumericalRange_nonempty hfin (A (tQ q))).to_subtype
    choose sq hsq_dense using fun q : Q ↦
      @TopologicalSpace.exists_dense_seq (A (tQ q)).essentialNumericalRange _ _ (hW_ne q)
    obtain ⟨enum, henum⟩ := exists_surjective_nat (Q × ℕ × ℕ × ℕ)
    obtain ⟨u, hu_orth, hu_approx⟩ := exists_orthonormal_seq_of_fin_step
      (P := fun n _ x ↦
        ‖⟪x, A (tQ (enum n).1) x⟫_ℂ - (sq (enum n).1 (enum n).2.1 : ℂ)‖ <
          1 / ((enum n).2.2.1 + 1 : ℝ))
      fun n prev ↦ by
        let F : Submodule ℂ H := Submodule.span ℂ (Set.range prev)
        have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range prev)
        obtain ⟨x, hxF, hx1, hxd⟩ :=
          (codim_a_iff (A (tQ (enum n).1)) (sq (enum n).1 (enum n).2.1 : ℂ)).mp
            (sq (enum n).1 (enum n).2.1).2 (1 / ((enum n).2.2.1 + 1 : ℝ)) (by positivity) Fᗮ
            F.isClosed_orthogonal (finiteDimensional_quotient_orthogonal F)
        exact ⟨x, hx1, fun i ↦ hxF (prev i) (Submodule.subset_span ⟨i, rfl⟩), hxd⟩
    let M : ℕ → Submodule ℂ H := fun k ↦
      (Submodule.span ℂ (u '' {n : ℕ | (enum n).2.2.2 = k})).topologicalClosure
    have hM : ∀ k, IsClosed (M k : Set H) := fun _ ↦ Submodule.isClosed_topologicalClosure _
    have hM_ortho : Pairwise (fun j k ↦ M j ⟂ M k) := fun j k hjk ↦
      isOrtho_topologicalClosure_span <| by
        rintro _ ⟨n₁, hn₁, rfl⟩ _ ⟨n₂, hn₂, rfl⟩
        exact hu_orth.2 fun h ↦ hjk (hn₁.symm.trans (by simpa [h] using hn₂))
    have hM_rat : ∀ (k : ℕ) (q : Q),
        have : CompleteSpace (M k) := (hM k).completeSpace_coe
        ((A (tQ q)).compression (M k).subtypeL).essentialNumericalRange =
          (A (tQ q)).essentialNumericalRange := fun k q ↦ by
      have : CompleteSpace (M k) := (hM k).completeSpace_coe
      refine Set.Subset.antisymm
        ((A (tQ q)).essentialNumericalRange_compression_subset (M k).subtypeₗᵢ.isometry) ?_
      have hsq_mem : ∀ m : ℕ,
          (sq q m : ℂ) ∈ ((A (tQ q)).compression (M k).subtypeL).essentialNumericalRange := by
        intro m
        choose idx hidx using fun j : ℕ ↦ henum (q, m, j, k)
        have hidx_inj : Function.Injective idx := fun j₁ j₂ h ↦
          (congrArg (fun p ↦ p.2.2.1) (hidx j₁)).symm.trans
            ((congrArg (fun n ↦ (enum n).2.2.1) h).trans (congrArg (fun p ↦ p.2.2.1) (hidx j₂)))
        let w : ℕ → M k := fun j ↦ ⟨u (idx j), Submodule.le_topologicalClosure _ <|
          Submodule.subset_span ⟨idx j, congrArg (fun p ↦ p.2.2.2) (hidx j), rfl⟩⟩
        have hw_orth : Orthonormal ℂ w := orthonormal_iff_ite.mpr fun j₁ j₂ ↦ by
          rw [Submodule.coe_inner, orthonormal_iff_ite.mp hu_orth (idx j₁) (idx j₂)]
          by_cases hj : j₁ = j₂ <;> simp [hj, hidx_inj.eq_iff]
        refine ContinuousLinearMap.mem_essentialNumericalRange_iff.mpr ⟨w, hw_orth, ?_⟩
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
          tendsto_one_div_add_atTop_nhds_zero_nat
        rw [(A (tQ q)).inner_compression_apply (M k).subtypeL (w j) (w j)]
        have hap := hu_approx (idx j)
        rw [congrArg Prod.fst (hidx j), congrArg (fun p ↦ p.2.1) (hidx j),
          congrArg (fun p ↦ p.2.2.1) (hidx j)] at hap
        exact hap.le
      intro z hz
      rw [← ((A (tQ q)).compression (M k).subtypeL).isClosed_essentialNumericalRange.closure_eq,
        Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨m, hm⟩ := Metric.mem_closure_range_iff.mp (hsq_dense q ⟨z, hz⟩) ε hε
      exact ⟨sq q m, hsq_mem m, by simpa [Subtype.dist_eq] using hm⟩
    refine ⟨M, hM, hM_ortho, fun k t ↦ ?_⟩
    have : CompleteSpace (M k) := (hM k).completeSpace_coe
    have hinf_Mk : ¬ FiniteDimensional ℂ (M k) := fun hfinM ↦ by
      let q₀ : Q := ⟨0, by simp⟩
      have hne := ContinuousLinearMap.essentialNumericalRange_nonempty hfin (A (tQ q₀))
      rw [← hM_rat k q₀,
        ContinuousLinearMap.essentialNumericalRange_eq_empty_of_finiteDimensional] at hne
      exact Set.not_nonempty_empty hne
    refine Set.Subset.antisymm
      ((A t).essentialNumericalRange_compression_subset (M k).subtypeₗᵢ.isometry) fun z hz ↦ ?_
    rw [← ((A t).compression (M k).subtypeL).isClosed_essentialNumericalRange.closure_eq,
      Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuousAt_iff.mp A.continuous.continuousAt
      (ε / 2) (half_pos hε)
    obtain ⟨q, hqt⟩ := exists_rat_mem_Icc_dist_lt t hδ_pos
    have hnorm_lt : ‖A (tQ q) - A t‖ < ε / 2 := by simpa [dist_eq_norm] using hδ_cont hqt
    have hhaus1 : Metric.hausdorffDist (A t).essentialNumericalRange
        (A (tQ q)).essentialNumericalRange < ε / 2 :=
      (ContinuousLinearMap.hausdorffDist_essentialNumericalRange_le _ _).trans_lt
        (by rwa [norm_sub_rev])
    have hEDist1 : Metric.hausdorffEDist (A t).essentialNumericalRange
        (A (tQ q)).essentialNumericalRange ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (ContinuousLinearMap.essentialNumericalRange_nonempty hfin _)
        (ContinuousLinearMap.essentialNumericalRange_nonempty hfin _)
        (A t).isBounded_essentialNumericalRange (A (tQ q)).isBounded_essentialNumericalRange
    obtain ⟨y, hy, hzy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hz hhaus1 hEDist1
    rw [← hM_rat k q] at hy
    have hhaus2 : Metric.hausdorffDist
        ((A (tQ q)).compression (M k).subtypeL).essentialNumericalRange
        ((A t).compression (M k).subtypeL).essentialNumericalRange < ε / 2 := by
      refine (ContinuousLinearMap.hausdorffDist_essentialNumericalRange_le _ _).trans_lt ?_
      rw [← ContinuousLinearMap.compression_sub]
      exact (opNorm_compression_isometry_le _ (M k).subtypeₗᵢ.isometry).trans_lt hnorm_lt
    have hEDist2 : Metric.hausdorffEDist
        ((A (tQ q)).compression (M k).subtypeL).essentialNumericalRange
        ((A t).compression (M k).subtypeL).essentialNumericalRange ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (ContinuousLinearMap.essentialNumericalRange_nonempty hinf_Mk _)
        (ContinuousLinearMap.essentialNumericalRange_nonempty hinf_Mk _)
        ((A (tQ q)).compression (M k).subtypeL).isBounded_essentialNumericalRange
        ((A t).compression (M k).subtypeL).isBounded_essentialNumericalRange
    obtain ⟨w, hw, hyw⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy hhaus2 hEDist2
    exact ⟨w, hw, (dist_triangle z y w).trans_lt ((add_lt_add hzy hyw).trans_eq (add_halves ε))⟩

/-- Constant-operator specialization of `exists_orthogonal_subspaces_essentialNumericalRange_eq`:
for any bounded operator `A : H →L[ℂ] H` on a complex Hilbert space `H`, there exists a sequence
of pairwise orthogonal closed subspaces `M : ℕ → Submodule ℂ H` preserving `W_e(A)`. -/
theorem exists_orthogonal_subspaces_essentialNumericalRange_const (A : H →L[ℂ] H) :
    ∃ (M : ℕ → Submodule ℂ H) (hM : ∀ k, IsClosed (M k : Set H)),
      Pairwise (fun j k ↦ M j ⟂ M k) ∧
      ∀ k : ℕ,
        have : CompleteSpace (M k) := (hM k).completeSpace_coe
        (A.compression (M k).subtypeL).essentialNumericalRange = A.essentialNumericalRange := by
  obtain ⟨M, hM, horth, hwe⟩ := exists_orthogonal_subspaces_essentialNumericalRange_eq
    (ContinuousMap.const (Set.Icc (0 : ℝ) 1) A)
  exact ⟨M, hM, horth, fun k ↦ hwe k ⟨0, ⟨le_rfl, zero_le_one⟩⟩⟩

private lemma realEssentialSpectrum_eq_empty_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S : E →L[ℂ] E) : S.realEssentialSpectrum = ∅ := by
  ext x
  rw [ContinuousLinearMap.mem_realEssentialSpectrum_iff,
    ContinuousLinearMap.essentialSpectrum_eq_empty_of_finiteDimensional]
  simp

private lemma convexHull_realEssentialSpectrum_eq_of_essentialNumericalRange_eq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {S : E →L[ℂ] E} {T : F →L[ℂ] F} (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
    (hW : S.essentialNumericalRange = T.essentialNumericalRange) :
    convexHull ℝ S.realEssentialSpectrum = convexHull ℝ T.realEssentialSpectrum := by
  by_cases hfinE : FiniteDimensional ℂ E
  · have hTE : T.essentialNumericalRange = ∅ :=
      hW.symm.trans S.essentialNumericalRange_eq_empty_of_finiteDimensional
    have hfinF : FiniteDimensional ℂ F := by
      by_contra hinfF
      exact Set.not_nonempty_empty
        (hTE ▸ ContinuousLinearMap.essentialNumericalRange_nonempty hinfF T)
    rw [realEssentialSpectrum_eq_empty_of_finiteDimensional S,
      realEssentialSpectrum_eq_empty_of_finiteDimensional T]
  · have hinfF : ¬ FiniteDimensional ℂ F := fun hfinF ↦ by
      have hne := ContinuousLinearMap.essentialNumericalRange_nonempty hfinE S
      rw [hW, T.essentialNumericalRange_eq_empty_of_finiteDimensional] at hne
      exact Set.not_nonempty_empty hne
    rw [hS.convexHull_realEssentialSpectrum_eq_Icc hfinE,
      ← hS.ofReal_preimage_essentialNumericalRange_eq_Icc hfinE, hW,
      hT.ofReal_preimage_essentialNumericalRange_eq_Icc hinfF,
      ← hT.convexHull_realEssentialSpectrum_eq_Icc hinfF]

private lemma isSelfAdjoint_compression_of_isSelfAdjoint
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) (V : F →L[ℂ] E) :
    IsSelfAdjoint (T.compression V) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_compression]
  have hTadj : ContinuousLinearMap.adjoint T = T := by
    rwa [← ContinuousLinearMap.star_eq_adjoint, ← isSelfAdjoint_iff]
  rw [hTadj]

/-- Self-adjoint spectral corollary of `exists_orthogonal_subspaces_essentialNumericalRange_eq`:
for any continuous self-adjoint family `A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)`, there exist pairwise
orthogonal closed subspaces `M : ℕ → Submodule ℂ H` preserving both the essential numerical range
and `interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum ...))` on `[0, 1]`. -/
theorem exists_orthogonal_subspaces_realEssentialSpectrum_convexHull
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (hA : ∀ t, IsSelfAdjoint (A t)) :
    ∃ (M : ℕ → Submodule ℂ H) (hM : ∀ k, IsClosed (M k : Set H)),
      Pairwise (fun j k ↦ M j ⟂ M k) ∧
      ∀ (k : ℕ) (t : Set.Icc (0 : ℝ) 1),
        have : CompleteSpace (M k) := (hM k).completeSpace_coe
        ((A t).compression (M k).subtypeL).essentialNumericalRange =
          (A t).essentialNumericalRange ∧
        interior (convexHull ℝ
          (ContinuousLinearMap.realEssentialSpectrum ((A t).compression (M k).subtypeL))) =
          interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum (A t))) := by
  obtain ⟨M, hM, horth, hwe⟩ := exists_orthogonal_subspaces_essentialNumericalRange_eq A
  refine ⟨M, hM, horth, fun k t ↦ ?_⟩
  have : CompleteSpace (M k) := (hM k).completeSpace_coe
  exact ⟨hwe k t, congrArg interior
    (convexHull_realEssentialSpectrum_eq_of_essentialNumericalRange_eq
      (isSelfAdjoint_compression_of_isSelfAdjoint (hA t) (M k).subtypeL) (hA t) (hwe k t))⟩

/-- Constant self-adjoint specialization of
`exists_orthogonal_subspaces_realEssentialSpectrum_convexHull`. -/
theorem exists_orthogonal_subspaces_realEssentialSpectrum_convexHull_const
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) :
    ∃ (M : ℕ → Submodule ℂ H) (hM : ∀ k, IsClosed (M k : Set H)),
      Pairwise (fun j k ↦ M j ⟂ M k) ∧
      ∀ k : ℕ,
        have : CompleteSpace (M k) := (hM k).completeSpace_coe
        (A.compression (M k).subtypeL).essentialNumericalRange = A.essentialNumericalRange ∧
        interior (convexHull ℝ
          (ContinuousLinearMap.realEssentialSpectrum (A.compression (M k).subtypeL))) =
          interior (convexHull ℝ (ContinuousLinearMap.realEssentialSpectrum A)) := by
  obtain ⟨M, hM, horth, hspec⟩ := exists_orthogonal_subspaces_realEssentialSpectrum_convexHull
    (ContinuousMap.const (Set.Icc (0 : ℝ) 1) A) (fun _ ↦ hA)
  exact ⟨M, hM, horth, fun k ↦ hspec k ⟨0, ⟨le_rfl, zero_le_one⟩⟩⟩

end MainSplitting

end SubspaceSplitting

/-! ### Divergent-Series Partitioning and Hilbert-Space Orthogonal-Step Completeness -/

section BlaschkeCompletenessTools

/-- Truncating a divergent real series `f : ℕ → ℝ` at `1 / 2` preserves non-summability. -/
theorem not_summable_min_half_of_not_summable {f : ℕ → ℝ} (hf : ¬ Summable f) :
    ¬ Summable (fun n ↦ min (1 / 2) (f n)) := fun hsum ↦ by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero (1 / 2) (by norm_num)
  have heq : (fun k ↦ min (1 / 2) (f (k + N))) = fun k ↦ f (k + N) := funext fun k ↦ by
    have hlt : dist (min (1 / 2) (f (k + N))) 0 < 1 / 2 := hN (k + N) (Nat.le_add_left N k)
    rw [Real.dist_eq, sub_zero] at hlt
    have hm : min (1 / 2) (f (k + N)) < 1 / 2 := (le_abs_self _).trans_lt hlt
    exact min_eq_right ((not_le.mp fun hge ↦ hm.ne (min_eq_left hge)).le)
  exact hf ((summable_nat_add_iff N).mp (heq ▸ (summable_nat_add_iff N).mpr hsum))

private lemma exists_finset_Ico_sum_ge_one {θ : ℕ → ℝ} (hθ0 : ∀ n, 0 ≤ θ n)
    (hdiv : ¬ Summable θ) (a : ℕ) :
    ∃ b : ℕ, a < b ∧ 1 ≤ ∑ n ∈ Finset.Ico a b, θ n := by
  by_contra hno; push Not at hno
  refine hdiv ((summable_nat_add_iff a).mp (summable_of_sum_range_le (c := 1)
    (fun k ↦ hθ0 (k + a)) fun N ↦ ?_))
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hsum_eq : ∑ k ∈ Finset.range N, θ (k + a) = ∑ n ∈ Finset.Ico a (a + N), θ n := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]
    exact hsum_eq ▸ (hno (a + N) (Nat.lt_add_of_pos_right hN)).le

private noncomputable def divergentBlockEnd {θ : ℕ → ℝ} (hθ0 : ∀ n, 0 ≤ θ n)
    (hdiv : ¬ Summable θ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
      Classical.choose (exists_finset_Ico_sum_ge_one hθ0 hdiv (divergentBlockEnd hθ0 hdiv j))

/-- Every divergent sequence `θ : ℕ → ℝ` of nonnegative reals admits a partition map
`assigned : ℕ → ℕ` such that, for every `m : ℕ`, the restricted series
`fun k ↦ if assigned k = m then θ k else 0` still diverges. -/
theorem exists_nat_partition_not_summable {θ : ℕ → ℝ} (hθ0 : ∀ n, 0 ≤ θ n)
    (hdiv : ¬ Summable θ) :
    ∃ assigned : ℕ → ℕ, ∀ m : ℕ, ¬ Summable (fun k ↦ if assigned k = m then θ k else 0) := by
  classical
  let B : ℕ → ℕ := divergentBlockEnd hθ0 hdiv
  have hB_spec : ∀ j : ℕ, B j < B (j + 1) ∧ 1 ≤ ∑ n ∈ Finset.Ico (B j) (B (j + 1)), θ n :=
    fun j ↦ Classical.choose_spec (exists_finset_Ico_sum_ge_one hθ0 hdiv (B j))
  have hB_strict : StrictMono B := strictMono_nat_of_lt_succ fun j ↦ (hB_spec j).1
  have hex_block : ∀ k : ℕ, ∃ j : ℕ, k < B (j + 1) :=
    fun k ↦ ⟨k, (hB_strict.id_le k).trans_lt (hB_spec k).1⟩
  let blockOf : ℕ → ℕ := fun k ↦ Nat.find (hex_block k)
  have hblock_eq : ∀ j k : ℕ, k ∈ Finset.Ico (B j) (B (j + 1)) → blockOf k = j := by
    intro j k hk; rw [Finset.mem_Ico] at hk
    refine le_antisymm (Nat.find_min' (hex_block k) hk.2) ?_
    by_contra hlt
    exact not_lt_of_ge
      ((hB_strict.monotone (Nat.succ_le_of_lt (not_le.mp hlt))).trans hk.1)
      (Nat.find_spec (hex_block k))
  let assigned : ℕ → ℕ := fun k ↦ (Nat.unpair (blockOf k)).1
  refine ⟨assigned, fun m hsum ↦ ?_⟩
  let f : ℕ → ℝ := fun k ↦ if assigned k = m then θ k else 0
  have hf0 : ∀ k, 0 ≤ f k := fun k ↦ by dsimp only [f]; split_ifs <;> [exact hθ0 k; exact le_rfl]
  obtain ⟨s, hs⟩ := exists_nat_gt (∑' k, f k)
  let blk : ℕ → Finset ℕ := fun r ↦ Finset.Ico (B (Nat.pair m r)) (B (Nat.pair m r + 1))
  have hpair_inj : Function.Injective (Nat.pair m) := fun r₁ r₂ h ↦ by
    simpa [Nat.unpair_pair] using congrArg Nat.unpair h
  have hdisj : (↑(Finset.range (s + 1)) : Set ℕ).PairwiseDisjoint blk := by
    intro r₁ _ r₂ _ hne; change Disjoint (blk r₁) (blk r₂); rw [Finset.disjoint_left]
    intro k hk₁ hk₂; rw [Finset.mem_Ico] at hk₁ hk₂
    rcases lt_or_gt_of_ne (hpair_inj.ne hne) with hlt | hgt
    · have : B (Nat.pair m r₁ + 1) ≤ B (Nat.pair m r₂) := hB_strict.monotone hlt; omega
    · have : B (Nat.pair m r₂ + 1) ≤ B (Nat.pair m r₁) := hB_strict.monotone hgt; omega
  have hblk_ge : ∀ r : ℕ, (1 : ℝ) ≤ ∑ k ∈ blk r, f k := fun r ↦ by
    rw [Finset.sum_congr (g := θ) rfl fun k hk ↦ by
      simp [f, assigned, hblock_eq (Nat.pair m r) k hk, Nat.unpair_pair]]
    exact (hB_spec (Nat.pair m r)).2
  have hbig : ((s + 1 : ℕ) : ℝ) ≤ ∑ k ∈ (Finset.range (s + 1)).biUnion blk, f k := by
    rw [Finset.sum_biUnion hdisj]
    exact (by simp : ((s + 1 : ℕ) : ℝ) = ∑ _r ∈ Finset.range (s + 1), (1 : ℝ)).trans_le
      (Finset.sum_le_sum fun r _ ↦ hblk_ge r)
  have hle_tsum := hbig.trans (hsum.sum_le_tsum _ fun k _ ↦ hf0 k)
  have hcast : (s : ℝ) < ((s + 1 : ℕ) : ℝ) := by push_cast; linarith
  linarith

section HilbertProjectionDecay

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pythagorean identity for subtracting the component of `w` along a unit vector `v`:
`‖w - ⟪v, w⟫_ℂ • v‖ ^ 2 = ‖w‖ ^ 2 - ‖⟪v, w⟫_ℂ‖ ^ 2`. -/
theorem norm_sub_unit_proj_sq_eq {v : H} (hv : ‖v‖ = 1) (w : H) :
    ‖w - ⟪v, w⟫_ℂ • v‖ ^ 2 = ‖w‖ ^ 2 - ‖⟪v, w⟫_ℂ‖ ^ 2 := by
  have horth : ⟪w - ⟪v, w⟫_ℂ • v, ⟪v, w⟫_ℂ • v⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hv, inner_conj_symm]
    push_cast; ring
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [sub_add_cancel, norm_smul, hv, mul_one] at hpyth
  linarith

variable [CompleteSpace H]

/-- Best-approximation inequality for the orthogonal projection onto a closed subspace `M ≤ H`:
for every `y : H` and `z ∈ M`, `‖y - M.starProjection y‖ ^ 2 ≤ ‖y - z‖ ^ 2`. -/
theorem norm_sub_starProjection_sq_le_of_mem {M : Submodule ℂ H} (hM : IsClosed (M : Set H))
    (y : H) {z : H} (hz : z ∈ M) :
    have : CompleteSpace M := hM.completeSpace_coe
    have : M.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace M
    ‖y - M.starProjection y‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
  have : CompleteSpace M := hM.completeSpace_coe
  have : M.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace M
  have horth : ⟪y - M.starProjection y, M.starProjection y - z⟫_ℂ = 0 :=
    Submodule.starProjection_inner_eq_zero y _ (M.sub_mem (M.starProjection_apply_mem y) hz)
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [show (y - M.starProjection y) + (M.starProjection y - z) = y - z by abel] at hpyth
  nlinarith [sq_nonneg ‖M.starProjection y - z‖]

/-- Let `K : ℕ → Submodule ℂ H` be a chain of closed subspaces contained in a closed subspace
`K_inf ≤ H`. If `β : ℕ → ℝ` is nonnegative, `¬ Summable β`, and at every step `k` there exists
`z ∈ K (k + 1)` with `‖y - z‖ ^ 2 ≤ Real.exp (-β k) * ‖y - (K k).starProjection y‖ ^ 2`, then
`y ∈ K_inf`. -/
theorem mem_closed_of_not_summable_step_decay
    (K : ℕ → Submodule ℂ H) (hK : ∀ k, IsClosed (K k : Set H))
    {K_inf : Submodule ℂ H} (hK_inf : IsClosed (K_inf : Set H)) (hle_inf : ∀ k, K k ≤ K_inf)
    {β : ℕ → ℝ} (hβ0 : ∀ k, 0 ≤ β k) (hβ_div : ¬ Summable β) (y : H)
    (hstep : ∀ k : ℕ,
      have : CompleteSpace (K k) := (hK k).completeSpace_coe
      have : (K k).HasOrthogonalProjection := .ofCompleteSpace (K k)
      ∃ z ∈ K (k + 1), ‖y - z‖ ^ 2 ≤ Real.exp (-β k) * ‖y - (K k).starProjection y‖ ^ 2) :
    y ∈ K_inf := by
  let proj : ℕ → H := fun k ↦
    have : CompleteSpace (K k) := (hK k).completeSpace_coe
    have : (K k).HasOrthogonalProjection := .ofCompleteSpace (K k)
    (K k).starProjection y
  have hproj_mem : ∀ k : ℕ, proj k ∈ K_inf := fun k ↦ by
    have : CompleteSpace (K k) := (hK k).completeSpace_coe
    have : (K k).HasOrthogonalProjection := .ofCompleteSpace (K k)
    exact hle_inf k ((K k).starProjection_apply_mem y)
  let r : ℕ → ℝ := fun k ↦ ‖y - proj k‖ ^ 2
  have hr_step : ∀ k : ℕ, r (k + 1) ≤ Real.exp (-β k) * r k := fun k ↦ by
    have : CompleteSpace (K k) := (hK k).completeSpace_coe
    have : (K k).HasOrthogonalProjection := .ofCompleteSpace (K k)
    obtain ⟨z, hz, hbd⟩ := hstep k
    exact (norm_sub_starProjection_sq_le_of_mem (hK (k + 1)) y hz).trans hbd
  have hr_bound : ∀ N : ℕ, r N ≤ Real.exp (-∑ k ∈ Finset.range N, β k) * r 0 := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      refine (hr_step N).trans ((mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)).trans_eq ?_)
      rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ]; ring_nf
  have hr_zero : Filter.Tendsto r Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_cases hr0 : r 0 = 0
    · refine ⟨0, fun n _ ↦ ?_⟩
      have heq0 : r n = 0 := le_antisymm ((hr_bound n).trans (by simp [hr0])) (sq_nonneg _)
      simpa [heq0] using hε
    · have hr0_pos : 0 < r 0 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hr0)
      have ⟨N, hN⟩ : ∃ N : ℕ, Real.log (r 0 / ε) < ∑ k ∈ Finset.range N, β k := by
        by_contra hbdd; push Not at hbdd
        exact hβ_div (summable_of_sum_range_le hβ0 hbdd)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hlt_sum : Real.log (r 0 / ε) < ∑ k ∈ Finset.range n, β k :=
        hN.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
          fun k _ _ ↦ hβ0 k)
      have hexp_lt : Real.exp (-∑ k ∈ Finset.range n, β k) < ε / r 0 := by
        have hlog_inv : Real.log (ε / r 0) = -Real.log (r 0 / ε) := by
          rw [← Real.log_inv, inv_div]
        exact (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log (div_pos hε hr0_pos))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
      exact (hr_bound n).trans_lt ((mul_lt_mul_of_pos_right hexp_lt hr0_pos).trans_eq
        (div_mul_cancel₀ ε hr0))
  have hnorm_zero : Filter.Tendsto (fun k ↦ ‖y - proj k‖) Filter.atTop (nhds 0) := by
    simpa [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hr_zero).congr
      fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hlim : Filter.Tendsto proj Filter.atTop (nhds y) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (hnorm_zero.congr fun k ↦ norm_sub_rev y (proj k))
  exact hK_inf.mem_of_tendsto hlim (Filter.Eventually.of_forall hproj_mem)

end HilbertProjectionDecay

end BlaschkeCompletenessTools

/-! ### Rank-One Projections and Subspace-Avoiding Isometric Compressions -/

section RankOneAndCompressionHelpers

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- Fixed-point property `ContinuousLinearMap.rankOneProj x₀ x₀ = x₀` for a unit vector `x₀`. -/
theorem rankOneProj_apply_self {x₀ : X} (hx₀ : ‖x₀‖ = 1) :
    ContinuousLinearMap.rankOneProj x₀ x₀ = x₀ := by
  simp [inner_self_eq_norm_sq_to_K, hx₀]

/-- Operator-norm bound `‖ContinuousLinearMap.rankOneProj x₀‖ ≤ 1` for a unit vector `x₀`. -/
theorem norm_rankOneProj_le_one {x₀ : X} (hx₀ : ‖x₀‖ = 1) :
    ‖ContinuousLinearMap.rankOneProj x₀‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [norm_smul, hx₀] using norm_inner_le_norm x₀ x

/-- Squared-norm identity for `(1 - ContinuousLinearMap.rankOneProj x₀) + c • ...` when
`‖x₀‖ = 1`. -/
theorem norm_one_sub_add_smul_rankOneProj_sq {x₀ : X} (hx₀ : ‖x₀‖ = 1) (c : ℝ) (x : X) :
    ‖((1 - ContinuousLinearMap.rankOneProj x₀) +
        (c : ℂ) • ContinuousLinearMap.rankOneProj x₀) x‖ ^ 2 =
      ‖(1 - ContinuousLinearMap.rankOneProj x₀) x‖ ^ 2 +
        c ^ 2 * ‖ContinuousLinearMap.rankOneProj x₀ x‖ ^ 2 := by
  rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply]
  have horth : ⟪(1 - ContinuousLinearMap.rankOneProj x₀) x,
      (c : ℂ) • ContinuousLinearMap.rankOneProj x₀ x⟫_ℂ = 0 := by
    rw [inner_smul_right, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.rankOneProj_apply, inner_sub_left,
      inner_smul_right, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hx₀,
      inner_conj_symm]
    push_cast; ring
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hsmul : ‖(c : ℂ) • ContinuousLinearMap.rankOneProj x₀ x‖ ^ 2 =
      c ^ 2 * ‖ContinuousLinearMap.rankOneProj x₀ x‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  nlinarith

/-- Pythagorean decomposition for `ContinuousLinearMap.rankOneProj x₀` when `‖x₀‖ = 1`. -/
theorem norm_split_rankOneProj_sq {x₀ : X} (hx₀ : ‖x₀‖ = 1) (x : X) :
    ‖(1 - ContinuousLinearMap.rankOneProj x₀) x‖ ^ 2 +
      ‖ContinuousLinearMap.rankOneProj x₀ x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := norm_one_sub_add_smul_rankOneProj_sq hx₀ 1 x
  have hsum : ((1 - ContinuousLinearMap.rankOneProj x₀) +
      ((1 : ℝ) : ℂ) • ContinuousLinearMap.rankOneProj x₀) x = x := by simp
  rw [hsum, one_pow, one_mul] at h
  exact h.symm

/-- Operator-norm bound `‖(1 - ContinuousLinearMap.rankOneProj x₀) + c • ...‖ ≤ c` for
`‖x₀‖ = 1` and `1 ≤ c`. -/
theorem opNorm_one_sub_add_smul_rankOneProj_le {x₀ : X} (hx₀ : ‖x₀‖ = 1) {c : ℝ} (hc : 1 ≤ c) :
    ‖(1 - ContinuousLinearMap.rankOneProj x₀) + (c : ℂ) • ContinuousLinearMap.rankOneProj x₀‖ ≤
      c := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun x ↦ ?_
  have hsq : ‖((1 - ContinuousLinearMap.rankOneProj x₀) +
      (c : ℂ) • ContinuousLinearMap.rankOneProj x₀) x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    rw [norm_one_sub_add_smul_rankOneProj_sq hx₀ c x, mul_pow, ← norm_split_rankOneProj_sq hx₀ x]
    nlinarith [sq_nonneg ‖(1 - ContinuousLinearMap.rankOneProj x₀) x‖, show 1 ≤ c ^ 2 by nlinarith]
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hc0 (norm_nonneg x))).2

/-- Multiplicativity of rank-one scalings `(1 - P₀) + a • P₀` where `P₀ = rankOneProj x₀` for a
unit vector `x₀`. -/
theorem scaleOp_comp_mul {x₀ : X} (hx₀ : ‖x₀‖ = 1) (a b : ℂ) :
    ((1 - ContinuousLinearMap.rankOneProj x₀) + a • ContinuousLinearMap.rankOneProj x₀) ∘L
        ((1 - ContinuousLinearMap.rankOneProj x₀) + b • ContinuousLinearMap.rankOneProj x₀) =
      (1 - ContinuousLinearMap.rankOneProj x₀) + (a * b) • ContinuousLinearMap.rankOneProj x₀ := by
  ext x
  have hpx : ContinuousLinearMap.rankOneProj x₀ (ContinuousLinearMap.rankOneProj x₀ x) =
      ContinuousLinearMap.rankOneProj x₀ x := by
    simp [inner_self_eq_norm_sq_to_K, hx₀]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply, map_add, map_sub, map_smul, hpx]
  rw [sub_self, zero_add, smul_smul, mul_comm b a]
  abel

/-- Realizing a strict contraction `D_target : X →L[ℂ] X` as an isometric compression of `A`
inside a closed subspace `Nk ≤ H` whose compression contains `Metric.ball 0 1` in its essential
numerical range, while remaining orthogonal to any finite subset `S_fin ⊆ H`. -/
theorem exists_isometry_compression_in_subspace_orth_finite {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (A : H →L[ℂ] H) {Nk : Submodule ℂ H} (hNk : IsClosed (Nk : Set H))
    (hball : Metric.ball (0 : ℂ) 1 ⊆
      (have : CompleteSpace Nk := hNk.completeSpace_coe
       (A.compression Nk.subtypeL).essentialNumericalRange))
    (S_fin : Set H) (hS_fin : S_fin.Finite)
    (D_target : X →L[ℂ] X) (hD_lt : ‖D_target‖ < 1) :
    ∃ U : X →L[ℂ] H, Isometry U ∧ (∀ x, U x ∈ Nk) ∧
      (∀ x, ∀ s ∈ S_fin, ⟪s, U x⟫_ℂ = 0) ∧ A.compression U = D_target := by
  have : CompleteSpace Nk := hNk.completeSpace_coe
  have : Nk.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Nk
  let G : Submodule ℂ Nk := Submodule.span ℂ (Nk.orthogonalProjectionOnto '' S_fin)
  have : FiniteDimensional ℂ G := FiniteDimensional.span_of_finite ℂ (hS_fin.image _)
  have : FiniteDimensional ℂ (Nk ⧸ Gᗮ) := finiteDimensional_quotient_orthogonal G
  obtain ⟨U₀, hU₀_iso, hU₀_mem, hU₀_comp⟩ :=
    isometry_compression_ball_subset_essentialNumericalRange (A.compression Nk.subtypeL)
      zero_lt_one hball D_target hD_lt Gᗮ G.isClosed_orthogonal
  refine ⟨Nk.subtypeL ∘L U₀, Nk.subtypeₗᵢ.isometry.comp hU₀_iso, fun x ↦ (U₀ x).2,
    fun x s hs ↦ ?_, by rw [ContinuousLinearMap.compression_comp, hU₀_comp]⟩
  have horth_proj : ⟪Nk.orthogonalProjectionOnto s, U₀ x⟫_ℂ = 0 :=
    hU₀_mem x (Nk.orthogonalProjectionOnto s) (Submodule.subset_span ⟨s, hs, rfl⟩)
  rwa [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] at horth_proj

end RankOneAndCompressionHelpers

/-! ### Intended-Domain Witness on `ℓ²(ℕ, ℂ)` -/

section SubspaceWitness

/-- The essential numerical range of `ContinuousLinearMap.quadCycleL2` on `lp (fun _ : ℕ ↦ ℂ) 2`
contains the open disk `Metric.ball (0 : ℂ) (1 / 2)`. -/
theorem ball_half_subset_quadCycleL2_essentialNumericalRange :
    Metric.ball (0 : ℂ) (1 / 2) ⊆ ContinuousLinearMap.quadCycleL2.essentialNumericalRange := by
  have hconv := ContinuousLinearMap.convex_essentialNumericalRange ContinuousLinearMap.quadCycleL2
  have hmem : ∀ r : ℕ, ContinuousLinearMap.quadWeight r ∈
      ContinuousLinearMap.quadCycleL2.essentialNumericalRange := fun r ↦ by
    let u : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun k ↦ lp.single 2 (4 * k + r) (1 : ℂ)
    have horth : Orthonormal ℂ u := orthonormal_iff_ite.mpr fun i j ↦ by
      split_ifs with hij
      · subst hij; simp [u, inner_self_eq_norm_sq_to_K, lp.norm_single]
      · simp [u, lp.inner_single_left, lp.single_apply,
          Pi.single_eq_of_ne (show 4 * i + r ≠ 4 * j + r by omega)]
    refine ContinuousLinearMap.mem_essentialNumericalRange_iff.mpr ⟨u, horth, ?_⟩
    have hval : ∀ k, ⟪u k, ContinuousLinearMap.quadCycleL2 (u k)⟫_ℂ =
        ContinuousLinearMap.quadWeight r := fun k ↦ by
      simp only [u, lp.inner_single_left, ContinuousLinearMap.quadCycleL2_apply_coord,
        lp.single_apply_self, mul_one, RCLike.inner_apply, map_one]
      rw [ContinuousLinearMap.quadWeight_def, ContinuousLinearMap.quadWeight_def,
        show (4 * k + r) % 4 = r % 4 by omega]
    simp_rw [hval]; exact tendsto_const_nhds
  have h1 : (1 : ℂ) ∈ ContinuousLinearMap.quadCycleL2.essentialNumericalRange := by
    simpa [ContinuousLinearMap.quadWeight_def] using hmem 0
  have hm1 : (-1 : ℂ) ∈ ContinuousLinearMap.quadCycleL2.essentialNumericalRange := by
    simpa [ContinuousLinearMap.quadWeight_def] using hmem 1
  have hI : Complex.I ∈ ContinuousLinearMap.quadCycleL2.essentialNumericalRange := by
    simpa [ContinuousLinearMap.quadWeight_def] using hmem 2
  have hmI : -Complex.I ∈ ContinuousLinearMap.quadCycleL2.essentialNumericalRange := by
    simpa [ContinuousLinearMap.quadWeight_def] using hmem 3
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hre : |z.re| < 1 / 2 := (Complex.abs_re_le_norm z).trans_lt hz
  have him : |z.im| < 1 / 2 := (Complex.abs_im_le_norm z).trans_lt hz
  have hpt1 : (2 * z.re : ℂ) ∈ ContinuousLinearMap.quadCycleL2.essentialNumericalRange := by
    convert hconv h1 hm1 (show 0 ≤ (1 + 2 * z.re) / 2 by linarith [(abs_lt.mp hre).1])
      (show 0 ≤ (1 - 2 * z.re) / 2 by linarith [(abs_lt.mp hre).2]) (by ring) using 1
    simp only [Complex.real_smul]; push_cast; ring
  have hpt2 : ((2 * z.im : ℝ) : ℂ) * Complex.I ∈
      ContinuousLinearMap.quadCycleL2.essentialNumericalRange := by
    convert hconv hI hmI (show 0 ≤ (1 + 2 * z.im) / 2 by linarith [(abs_lt.mp him).1])
      (show 0 ≤ (1 - 2 * z.im) / 2 by linarith [(abs_lt.mp him).2]) (by ring) using 1
    simp only [Complex.real_smul]; push_cast; ring
  convert hconv hpt1 hpt2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) using 1
  apply Complex.ext <;> simp [Complex.real_smul]

/-- Non-vacuity witness on `lp (fun _ : ℕ ↦ ℂ) 2`: decomposing `lp (fun _ : ℕ ↦ ℂ) 2` into
pairwise orthogonal closed subspaces `M k` on each of which `quadCycleL2` retains `0` in the
interior of its essential numerical range (hence each `M k` is infinite-dimensional). -/
theorem exists_orthogonal_subspaces_quadCycleL2_witness :
    ∃ (M : ℕ → Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
      (hM : ∀ k, IsClosed (M k : Set (lp (fun _ : ℕ ↦ ℂ) 2))),
      Pairwise (fun j k ↦ M j ⟂ M k) ∧
      ∀ k : ℕ,
        have : CompleteSpace (M k) := (hM k).completeSpace_coe
        (0 : ℂ) ∈ interior
          (ContinuousLinearMap.quadCycleL2.compression (M k).subtypeL).essentialNumericalRange ∧
        ¬ FiniteDimensional ℂ (M k) := by
  obtain ⟨M, hM, horth, hwe⟩ := exists_orthogonal_subspaces_essentialNumericalRange_const
    ContinuousLinearMap.quadCycleL2
  refine ⟨M, hM, horth, fun k ↦ ?_⟩
  have : CompleteSpace (M k) := (hM k).completeSpace_coe
  have h0 : (0 : ℂ) ∈ interior
      (ContinuousLinearMap.quadCycleL2.compression (M k).subtypeL).essentialNumericalRange := by
    rw [hwe k]
    exact ContinuousLinearMap.zero_mem_interior_essentialNumericalRange_quadCycleL2
  refine ⟨h0, fun hfin ↦ ?_⟩
  have hemp :
      (ContinuousLinearMap.quadCycleL2.compression (M k).subtypeL).essentialNumericalRange = ∅ :=
    ContinuousLinearMap.essentialNumericalRange_eq_empty_of_finiteDimensional _
  rw [hemp, interior_empty] at h0
  exact Set.notMem_empty 0 h0

end SubspaceWitness

end Papers.arxiv_2512_15467
