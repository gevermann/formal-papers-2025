module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Yin Lee, Samy Tindel, "On the Fourier
   dimension of fractional Brownian graphs", arXiv:2510.09818, https://arxiv.org/abs/2510.09818v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09818.Defs
public import Papers.arxiv_2510_09818.SimplexFaaDiBruno
public import Papers.arxiv_2510_09818.SimplexIndices

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2510_09818.SimplexDerivs
import Papers.arxiv_2510_09818.SimplexIntegrability
import Papers.arxiv_2510_09818.VarianceDerivatives

/-!
# Partition-Sum Upper Bound (`pr:I[sigma,G]`) and Worked Examples (`ex:b5`, `ex:b6`)

This module establishes Proposition `pr:I[sigma,G]` (`norm_sigmaOscIntegral_le_sum_twoPartitions`)
and the 8-dimensional worked examples (`ex:b5`, `ex:b6`, `\eqref{b7}`) from `arXiv:2510.09818v1`:

- `norm_sigmaOscIntegral_le_sum_twoPartitions` (`pr:I[sigma,G]`): bounds `‖sigmaOscIntegral‖`
  by `T ^ (2 * q - (J1 σ ∪ J2 σ).card - I)` times the sum over
  `twoPartitions (sigmaDiffSet σ ε)` of
  `(2 * Real.pi ^ 2) ^ P.card * ∫ s in simplexDelta I T, exp (2π² g_a(s)) * ∏ B ∈ P, |g_a^(B)(s)|`.
- `exampleEps8`, `exampleSigma4`, `example_b5_b6_spec` (`ex:b5`, `ex:b6`): concrete verification of
  `J1`, `J2`, `J3`, `applySigmaSigns`, `nonZeroCoeffs`, `sigmaDiffSet`, and `twoPartitions`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2510_09818

/-! ### 1. Partition-Sum Bound (`pr:I[sigma,G]`) -/

section SigmaPartitionBound

/-- **Proposition (`pr:I[sigma,G]`)**: bounds `‖sigmaOscIntegral T lam σ ε (fbmGaussianExp H ε)‖`
by `T ^ (2 * q - (J1 σ ∪ J2 σ).card - I)` times the sum over `P ∈ twoPartitions (sigmaDiffSet σ ε)`
of `(2 * Real.pi ^ 2) ^ P.card * ∫ s in simplexDelta I T, exp (2π² g_a(s)) * ∏ B ∈ P, |g_a^(B)(s)|`.
(Uses the repaired `2 * Real.pi ^ 2` factor in place of the paper's `π` typo.) -/
theorem norm_sigmaOscIntegral_le_sum_twoPartitions {q : ℕ} {H T lam : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1) (hT : 0 < T) {ε : Fin (2 * q) → ℤ} (hε : ε ∈ rademacherSet (2 * q))
    (σ : SigmaChoice q) :
    let α := applySigmaSigns σ ε
    let a : Fin (nonZeroPositions α).card → ℝ := fun i ↦ (nonZeroCoeffs α i : ℝ)
    ‖sigmaOscIntegral T lam σ ε (fbmGaussianExp H (fun i ↦ some (ε i)))‖ ≤
      T ^ (2 * q - (J1 σ ∪ J2 σ).card - (nonZeroPositions α).card) *
        ∑ P ∈ twoPartitions (sigmaDiffSet σ ε),
          (2 * Real.pi ^ 2) ^ P.card *
            ∫ s in simplexDelta (nonZeroPositions α).card T,
              Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
                ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s| := by
  intro α a
  let S := sigmaDiffSet σ ε
  let L := sigmaDiffList σ ε
  have hS_last : ∀ p ∈ S, p.1 + 1 < (nonZeroPositions α).card := fun p hp ↦ by
    obtain ⟨j, hj, _⟩ := mem_sigmaDiffSet_iff.mp hp
    exact (nonZeroPos_last_not_diff hε (Fin.pos j) ⟨j, hj⟩).2 p hp
  have hS_sep : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ < p₂ → p₁.1 + 1 < p₂.1 := fun _ h1 _ h2 h12 ↦
    nonZeroPos_diff_sep hε h1 h2 h12
  have hcard_emb : (activePositions α).card = 2 * q - (J1 σ ∪ J2 σ).card := by
    have h1 : (activePositions α).card = q + (J3 σ).card :=
      card_activePositions_applySigmaSigns σ ε
    have h2 := card_J1_union_J2_add_J3 σ
    have h3 : (J3 σ).card ≤ q := (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
    omega
  let F : (Fin (nonZeroPositions α).card → ℝ) → ℝ := fun s ↦
    iteratedPartialDeriv L (fun y ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a y)) s
  have hsum_int : ∀ P ∈ twoPartitions S,
      IntegrableOn (fun s ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
          ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s|)
        (simplexDelta (nonZeroPositions α).card T) volume := fun P hP ↦
    integrableOn_simplexDelta_blockDeriv_prod hH0 hH1 hT a hS_last hS_sep hP
  have htot_int : IntegrableOn (fun s ↦ ∑ P ∈ twoPartitions S,
      (2 * Real.pi ^ 2) ^ P.card *
        (Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
          ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s|))
      (simplexDelta (nonZeroPositions α).card T) volume :=
    MeasureTheory.integrable_finsetSum _ fun P hP ↦ (hsum_int P hP).const_mul _
  have hF_int : IntegrableOn (fun s ↦ |F s|) (simplexDelta (nonZeroPositions α).card T) volume := by
    have hcont : ContinuousOn (fun s ↦ |F s|) (simplexDelta (nonZeroPositions α).card T) :=
      ((contDiffOn_iteratedPartialDeriv_of_isOpen (isOpen_positiveSimplex _)
        (contDiffOn_fbmGaussianExp H a) L).continuousOn.mono
        simplexDelta_subset_positiveSimplex).abs
    refine htot_int.mono' (hcont.aestronglyMeasurable (measurableSet_simplexDelta _ _))
      (ae_restrict_of_forall_mem (measurableSet_simplexDelta _ _) fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    dsimp only [F, L]
    rw [iteratedPartialDeriv_fbmGaussianExp_eq_sum_twoPartitions H a (sigmaDiffList_nodup σ ε)
      (simplexDelta_subset_positiveSimplex hs), sigmaDiffList_toFinset]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (by positivity) _),
      abs_of_pos (Real.exp_pos _), Finset.abs_prod]
    exact le_of_eq (mul_assoc _ _ _)
  have hcomp := (setIntegral_comp_orderEmb_le (nonZeroInActiveEmb α) hT.le
    (fun _ _ ↦ abs_nonneg _) hF_int).2
  have h_eq_on : Set.EqOn
      (fun u ↦ |applySigmaFun T σ (fbmGaussianExp H (fun i ↦ some (ε i))) (extendVar α u)|)
      (fun u ↦ |F (fun i ↦ u (nonZeroInActiveEmb α i))|)
      (simplexDelta (activePositions α).card T) := fun u hu ↦ by
    dsimp only [F, L, a]
    rw [applySigmaFun_fbmGaussianExp_eq hH0 hH1 hε σ hT hu]
    congr 2; ext i; exact restrictNonZero_extendVar_apply α u i
  have h_red_int : (∫ s in simplexDelta (nonZeroPositions α).card T, |F s|) ≤
      ∑ P ∈ twoPartitions S, (2 * Real.pi ^ 2) ^ P.card *
        ∫ s in simplexDelta (nonZeroPositions α).card T,
          Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
            ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s| := by
    have h1 := setIntegral_mono_on hF_int htot_int (measurableSet_simplexDelta _ _) fun s hs ↦ by
      dsimp only [F, L]
      rw [iteratedPartialDeriv_fbmGaussianExp_eq_sum_twoPartitions H a (sigmaDiffList_nodup σ ε)
        (simplexDelta_subset_positiveSimplex hs), sigmaDiffList_toFinset]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (by positivity) _),
        abs_of_pos (Real.exp_pos _), Finset.abs_prod]
      exact le_of_eq (mul_assoc _ _ _)
    refine h1.trans_eq ?_
    rw [MeasureTheory.integral_finsetSum _ fun P hP ↦ (hsum_int P hP).const_mul _]
    exact Finset.sum_congr rfl fun P _ ↦ integral_const_mul _ _
  calc ‖sigmaOscIntegral T lam σ ε (fbmGaussianExp H (fun i ↦ some (ε i)))‖
      ≤ ∫ u in simplexDelta (activePositions α).card T,
          |applySigmaFun T σ (fbmGaussianExp H (fun i ↦ some (ε i))) (extendVar α u)| :=
        norm_sigmaOscIntegral_le T lam σ ε _
    _ = ∫ u in simplexDelta (activePositions α).card T,
          |F (fun i ↦ u (nonZeroInActiveEmb α i))| :=
        setIntegral_congr_fun (measurableSet_simplexDelta _ _) h_eq_on
    _ ≤ T ^ ((activePositions α).card - (nonZeroPositions α).card) *
          ∫ s in simplexDelta (nonZeroPositions α).card T, |F s| := hcomp
    _ ≤ T ^ (2 * q - (J1 σ ∪ J2 σ).card - (nonZeroPositions α).card) *
          ∑ P ∈ twoPartitions S, (2 * Real.pi ^ 2) ^ P.card *
            ∫ s in simplexDelta (nonZeroPositions α).card T,
              Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
                ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s| := by
        rw [hcard_emb]
        exact mul_le_mul_of_nonneg_left h_red_int (pow_nonneg hT.le _)

end SigmaPartitionBound

/-! ### 2. Worked 8-Dimensional Examples (`ex:b5` and `ex:b6`) -/

section WorkedExamples

/-- Concrete Rademacher tuple `ε = (1, -1, -1, -1, 1, 1, 1, -1)` from `ex:b5` (`fig:f1`). -/
def exampleEps8 : Fin 8 → ℤ := ![1, -1, -1, -1, 1, 1, 1, -1]

/-- Concrete operation choice `σ = (Φ₁^+, ∂_{u₃}, Φ₅^-, ∂_{u₇})` from `ex:b5` (`fig:f1`). -/
def exampleSigma4 : SigmaChoice 4 := ![.phiPlus, .deriv, .phiMinus, .deriv]

/-- **Examples `ex:b5` and `ex:b6` (`\eqref{b7}`)**: exact verification of `J1`, `J2`, `J3`,
`applySigmaSigns`, `nonZeroCoeffs`, `sigmaDiffSet`, and `twoPartitions` for `fig:f1` and
`fig:f2`. -/
theorem example_b5_b6_spec :
    exampleEps8 ∈ rademacherZeroSum 4 ∧
      J1 exampleSigma4 = {2} ∧
      J2 exampleSigma4 = {0} ∧
      J3 exampleSigma4 = {1, 3} ∧
      (∀ i : Fin 8, applySigmaSigns exampleSigma4 exampleEps8 i =
        ![none, some 0, some (-1), some 0, none, some 1, some 1, some (-1)] i) ∧
      (nonZeroPositions (applySigmaSigns exampleSigma4 exampleEps8)).card = 4 ∧
      (∀ h : (nonZeroPositions (applySigmaSigns exampleSigma4 exampleEps8)).card = 4,
        ∀ i : Fin 4,
          nonZeroCoeffs (applySigmaSigns exampleSigma4 exampleEps8) (i.cast h.symm) =
            ![(-1 : ℤ), 1, 1, -1] i) ∧
      (∀ h : (nonZeroPositions (applySigmaSigns exampleSigma4 exampleEps8)).card = 4,
        (sigmaDiffSet exampleSigma4 exampleEps8).image (Fin.cast h) = {0, 2}) ∧
      twoPartitions ({0, 2} : Finset (Fin 4)) = {{{0}, {2}}, {{0, 2}}} := by
  have heps : exampleEps8 ∈ rademacherZeroSum 4 := by
    rw [mem_rademacherZeroSum_iff]
    refine ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩
  have hJ1 : J1 exampleSigma4 = {2} := by
    ext i; rw [mem_J1_iff]; fin_cases i <;> decide
  have hJ2 : J2 exampleSigma4 = {0} := by
    ext i; rw [mem_J2_iff]; fin_cases i <;> decide
  have hJ3 : J3 exampleSigma4 = {1, 3} := by
    ext i; rw [mem_J3_iff]; fin_cases i <;> decide
  have hα : ∀ i : Fin 8, applySigmaSigns exampleSigma4 exampleEps8 i =
      ![none, some 0, some (-1), some 0, none, some 1, some 1, some (-1)] i := by
    have hev : ∀ j : Fin 4, applySigmaSigns exampleSigma4 exampleEps8 ⟨2 * j.1, by omega⟩ =
        ![none, some 0, some (-1), some 0, none, some 1, some 1, some (-1)]
          ⟨2 * j.1, by omega⟩ := fun j ↦ by
      rw [applySigmaSigns_even]; fin_cases j <;> decide
    have hod : ∀ j : Fin 4, applySigmaSigns exampleSigma4 exampleEps8 ⟨2 * j.1 + 1, by omega⟩ =
        ![none, some 0, some (-1), some 0, none, some 1, some 1, some (-1)]
          ⟨2 * j.1 + 1, by omega⟩ := fun j ↦ by
      rw [applySigmaSigns_odd]; fin_cases j <;> decide
    intro i; fin_cases i
    · exact hev 0
    · exact hod 0
    · exact hev 1
    · exact hod 1
    · exact hev 2
    · exact hod 2
    · exact hev 3
    · exact hod 3
  have hα_fn : applySigmaSigns exampleSigma4 exampleEps8 =
      ![none, some 0, some (-1), some 0, none, some 1, some 1, some (-1)] := funext hα
  have hpos : nonZeroPositions (applySigmaSigns exampleSigma4 exampleEps8) = {2, 5, 6, 7} := by
    rw [hα_fn]; ext i; rw [mem_nonZeroPositions_iff]; fin_cases i <;> decide
  have hcard : (nonZeroPositions (applySigmaSigns exampleSigma4 exampleEps8)).card = 4 := by
    rw [hpos]; decide
  let emb4 : Fin 4 → Fin 8 := fun i ↦
    nonZeroEmb (applySigmaSigns exampleSigma4 exampleEps8) (i.cast hcard.symm)
  have hemb_mono : StrictMono emb4 := fun i j hij ↦
    (nonZeroEmb (applySigmaSigns exampleSigma4 exampleEps8)).strictMono (Fin.lt_def.mp hij)
  have hemb_mem : ∀ k : Fin 4, emb4 k ∈ ({2, 5, 6, 7} : Finset (Fin 8)) := fun k ↦
    hpos ▸ nonZeroEmb_mem _ _
  have h01 : (emb4 0).1 < (emb4 1).1 := hemb_mono (by decide)
  have h12 : (emb4 1).1 < (emb4 2).1 := hemb_mono (by decide)
  have h23 : (emb4 2).1 < (emb4 3).1 := hemb_mono (by decide)
  have hm0 : (emb4 0).1 ∈ ({2, 5, 6, 7} : Finset ℕ) := by
    have := hemb_mem 0; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with h | h | h | h <;> simp [congrArg Fin.val h]
  have hm1 : (emb4 1).1 ∈ ({2, 5, 6, 7} : Finset ℕ) := by
    have := hemb_mem 1; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with h | h | h | h <;> simp [congrArg Fin.val h]
  have hm2 : (emb4 2).1 ∈ ({2, 5, 6, 7} : Finset ℕ) := by
    have := hemb_mem 2; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with h | h | h | h <;> simp [congrArg Fin.val h]
  have hm3 : (emb4 3).1 ∈ ({2, 5, 6, 7} : Finset ℕ) := by
    have := hemb_mem 3; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with h | h | h | h <;> simp [congrArg Fin.val h]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2 hm3
  have hemb : ∀ i : Fin 4, emb4 i = ![(2 : Fin 8), 5, 6, 7] i := fun i ↦ by
    apply Fin.ext
    fin_cases i <;> dsimp <;> omega
  have hpart : twoPartitions ({0, 2} : Finset (Fin 4)) = {{{0}, {2}}, {{0, 2}}} := by
    ext P; rw [mem_twoPartitions_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hc, hd, hu⟩ ↦ ?_, ?_⟩
    · have h0P : (0 : Fin 4) ∈ P.biUnion id := by rw [hu]; simp
      rw [Finset.mem_biUnion] at h0P
      obtain ⟨B₀, hB₀P, h0B₀⟩ := h0P
      have hB₀_sub : B₀ ⊆ {0, 2} := hu ▸ Finset.subset_biUnion_of_mem id hB₀P
      rcases hc B₀ hB₀P with h1 | h2
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        have hx0 : x = 0 := (Finset.mem_singleton.mp h0B₀).symm
        subst hx0
        have h2P : (2 : Fin 4) ∈ P.biUnion id := by rw [hu]; simp
        rw [Finset.mem_biUnion] at h2P
        obtain ⟨B₂, hB₂P, h2B₂⟩ := h2P
        have hB₂_sub : B₂ ⊆ {0, 2} := hu ▸ Finset.subset_biUnion_of_mem id hB₂P
        have hB₀₂ : ({0} : Finset (Fin 4)) ≠ B₂ := fun heq ↦ by
          have : (2 : Fin 4) ∈ ({0} : Finset (Fin 4)) := heq ▸ h2B₂
          simp at this
        have hdisj := Finset.disjoint_left.mp (hd {0} hB₀P B₂ hB₂P hB₀₂)
          (Finset.mem_singleton_self 0)
        have hB₂_eq : B₂ = {2} := by
          ext y; simp only [Finset.mem_singleton]
          refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ h2B₂⟩
          have hy' := hB₂_sub hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
          rcases hy' with rfl | rfl
          · exact False.elim (hdisj hy)
          · rfl
        subst hB₂_eq
        refine Or.inl ?_
        ext B; simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hBP ↦ ?_, fun h ↦ ?_⟩
        · have hB_sub : B ⊆ {0, 2} := hu ▸ Finset.subset_biUnion_of_mem id hBP
          rcases hc B hBP with hb1 | hb2
          · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hb1
            have hy : y ∈ ({0, 2} : Finset (Fin 4)) := hB_sub (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> simp
          · have hB_eq : B = {0, 2} :=
              Finset.eq_of_subset_of_card_le hB_sub (by rw [hb2]; decide)
            subst hB_eq
            have hne : ({0} : Finset (Fin 4)) ≠ {0, 2} := by decide
            exact False.elim (Finset.disjoint_left.mp (hd {0} hB₀P {0, 2} hBP hne)
              (Finset.mem_singleton_self 0) (Finset.mem_insert_self 0 {2}))
        · rcases h with rfl | rfl <;> assumption
      · have hB₀_eq : B₀ = {0, 2} :=
          Finset.eq_of_subset_of_card_le hB₀_sub (by rw [h2]; decide)
        subst hB₀_eq
        refine Or.inr ?_
        ext B; simp only [Finset.mem_singleton]
        refine ⟨fun hBP ↦ ?_, fun h ↦ h ▸ hB₀P⟩
        by_contra hne
        have hdisj := hd {0, 2} hB₀P B hBP (Ne.symm hne)
        have hB_sub : B ⊆ {0, 2} := hu ▸ Finset.subset_biUnion_of_mem id hBP
        have hB_ne : B.Nonempty := by
          rcases hc B hBP with hb1 | hb2 <;> [exact Finset.card_pos.mp (by omega);
            exact Finset.card_pos.mp (by omega)]
        obtain ⟨y, hy⟩ := hB_ne
        exact Finset.disjoint_left.mp hdisj (hB_sub hy) hy
    · rintro (rfl | rfl)
      · refine ⟨fun B hB ↦ ?_, fun B₁ h1 B₂ h2 hne ↦ ?_, by decide⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl <;> decide
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all
      · refine ⟨fun B hB ↦ ?_, fun B₁ h1 B₂ h2 hne ↦ ?_, by decide⟩
        · simp only [Finset.mem_singleton] at hB; subst hB; decide
        · simp only [Finset.mem_singleton] at h1 h2; subst h1; subst h2; exact absurd rfl hne
  refine ⟨heps, hJ1, hJ2, hJ3, hα, hcard, fun h i ↦ ?_, fun h ↦ ?_, hpart⟩
  · have hcast : (i.cast h.symm : Fin _) = i.cast hcard.symm := rfl
    rw [hcast, nonZeroCoeffs_apply]
    change (applySigmaSigns exampleSigma4 exampleEps8 (emb4 i)).getD 0 = ![-1, 1, 1, -1] i
    rw [hemb i, hα_fn]
    fin_cases i <;> decide
  · ext x; simp only [Finset.mem_image, mem_sigmaDiffSet_iff, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, ⟨j, hj, hpj⟩, rfl⟩
      have he : nonZeroEmb (applySigmaSigns exampleSigma4 exampleEps8) p =
          ![(2 : Fin 8), 5, 6, 7] (p.cast h) := by
        simpa [emb4] using hemb (p.cast h)
      rw [he] at hpj
      rw [hJ3] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · left; revert hpj; generalize p.cast h = q; fin_cases q <;> decide
      · right; revert hpj; generalize p.cast h = q; fin_cases q <;> decide
    · rintro (rfl | rfl)
      · refine ⟨(0 : Fin 4).cast h.symm, ⟨1, by simp [hJ3], ?_⟩, by ext; rfl⟩
        have he : nonZeroEmb (applySigmaSigns exampleSigma4 exampleEps8) ((0 : Fin 4).cast h.symm) =
            2 := by simpa [emb4] using hemb 0
        rw [he]; rfl
      · refine ⟨(2 : Fin 4).cast h.symm, ⟨3, by simp [hJ3], ?_⟩, by ext; rfl⟩
        have he : nonZeroEmb (applySigmaSigns exampleSigma4 exampleEps8) ((2 : Fin 4).cast h.symm) =
            6 := by simpa [emb4] using hemb 2
        rw [he]; rfl

end WorkedExamples

end Papers.arxiv_2510_09818
