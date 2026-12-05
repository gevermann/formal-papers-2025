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
public import Papers.arxiv_2510_09818.SingularityIntegral

import PaperLib.Probability.StochasticProcess.FractionalNondeterminism
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2510_09818.KahaneMoment
import Papers.arxiv_2510_09818.KahaneReduction
import Papers.arxiv_2510_09818.SigmaPartition
import Papers.arxiv_2510_09818.SimplexIBP
import Papers.arxiv_2510_09818.SimplexIntegrability
import Papers.arxiv_2510_09818.SingularityPeeling
import Papers.arxiv_2510_09818.SupercriticalBound

/-!
# Main Theorem: Fourier Dimension of Fractional Brownian Graphs (`th:main`)

This module completes the formalization of Lee and Tindel (`arXiv:2510.09818v1`):

1. **Combinatorial counts & block-derivative expansion**: pointwise expansion of
   `∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s|` into `uTwoFactor` and `uOneFactor` over
   `θ ∈ thetaSet P` (reusing `card_twoPartitions_le` and `card_thetaSet_le` from
   `SingularityIntegral`).
2. **Uniform oscillatory integral bound (`lem:I:UB`)**: `norm_sigmaOscIntegral_le_pow_q_sq`
   proves `‖sigmaOscIntegral T lam σ ε (fbmGaussianExp H ε)‖ ≤ C ^ (q ^ 2) * T ^ q` for all
   `0 < H < 1 / 2`, `1 ≤ q`, `0 < T`, `lam : ℝ`, and `ε ∈ rademacherZeroSum q`, together with
   the `H = 1 / 2` bound `norm_sigmaOscIntegral_half_le_pow_q_sq` and worked example
   `example_I_bd_spec` (`ex:I:bd`).
3. **Horizontal `2q`-moment bounds (`E:horizontal`)**: `moment_graphFourier_horizontal_le`
   proves `∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₁| ^ (-q)` for all `ξ₁ ≠ 0`,
   `ξ₂ : ℝ` (including `ξ₂ = 0`), and `0 < H ≤ 1 / 2`.
4. **Main theorem (`th:main`)**:
   - `ae_euclideanFourierDim_graph_eq_one_of_le_half`: unconditional under standard Lean axioms
     (`propext`, `Classical.choice`, `Quot.sound`) for all `0 < H ≤ 1 / 2`.
   - `ae_euclideanFourierDim_graph_eq_one`: full range `0 < H < 1` proved unconditionally under
     standard Lean axioms by combining `ae_euclideanFourierDim_graph_eq_one_of_le_half`
     (`0 < H ≤ 1 / 2`) and `ae_euclideanFourierDim_graph_eq_one_of_gt_half` (`1 / 2 < H < 1`).
   - `nonvacuity_fbm_graph_fourierDim`: unconditional standing-hypothesis witness at `H = 1 / 4`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2510_09818

open scoped Papers.arxiv_2510_09818

/-! ### 1. Block-Derivative Expansion over `2`-Partitions and `thetaSet` -/

section BlockDerivativeExpansion

/-- Allowed singleton shift set at index `i` for a `2`-partition `P`. -/
def allowedSingletonTheta {I : ℕ} (P : Finset (Finset (Fin I))) (i : Fin I) : Finset ℤ :=
  if ({i} : Finset (Fin I)) ∈ P then (if i.1 = 0 then {1} else {-1, 1}) else {0}

theorem mem_thetaSet_iff_forall_allowed {I : ℕ} {S : Finset (Fin I)}
    {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S)
    (hlast : ∀ i ∈ S, i.1 + 1 < I) (θ : Fin I → ℤ) :
    θ ∈ thetaSet P ↔ ∀ i : Fin I, θ i ∈ allowedSingletonTheta P i := by
  rw [mem_thetaSet_iff]
  refine ⟨fun ⟨_, h⟩ i ↦ ?_, fun hall ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · obtain ⟨hnot, h0, _, hmid⟩ := h i
    dsimp only [allowedSingletonTheta]
    by_cases hiP : ({i} : Finset (Fin I)) ∈ P
    · simp only [hiP, ↓reduceIte]
      have hiS : i ∈ S := (mem_twoPartitions_iff.mp hP).2.2 ▸
        Finset.mem_biUnion.mpr ⟨{i}, hiP, Finset.mem_singleton_self i⟩
      have hilast : i.1 + 1 < I := hlast i hiS
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte]
        exact Finset.mem_singleton.mpr (h0 hiP hi0)
      · simp only [hi0, ↓reduceIte]
        simpa [Finset.mem_insert, Finset.mem_singleton] using
          hmid hiP (Nat.pos_of_ne_zero hi0) hilast
    · simp only [hiP, ↓reduceIte]
      exact Finset.mem_singleton.mpr (hnot hiP)
  · have hi := hall i
    dsimp only [allowedSingletonTheta] at hi
    split_ifs at hi <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hi <;> tauto
  · have hi := hall i
    dsimp only [allowedSingletonTheta] at hi
    refine ⟨fun hiP ↦ ?_, fun hiP hi0 ↦ ?_, fun hiP hilast_eq ↦ ?_, fun hiP hi0 _ ↦ ?_⟩
    · simp only [hiP, ↓reduceIte, Finset.mem_singleton] at hi; exact hi
    · simp only [hiP, ↓reduceIte, hi0, Finset.mem_singleton] at hi; exact hi
    · exfalso
      have hiS : i ∈ S := (mem_twoPartitions_iff.mp hP).2.2 ▸
        Finset.mem_biUnion.mpr ⟨{i}, hiP, Finset.mem_singleton_self i⟩
      have := hlast i hiS
      omega
    · simp only [hiP, ↓reduceIte, hi0.ne', Finset.mem_insert, Finset.mem_singleton] at hi
      exact hi

/-- Pointwise expansion of the block-derivative product over `P ∈ twoPartitions S` into a sum
over `θ ∈ thetaSet P` for `0 < H < 1 / 2`, allowing `|∑ i, a i| ≤ 1` provided either
`∑ i, a i = 0` or `0 < i.1` for every `i ∈ S`. -/
theorem prod_blockDeriv_fbmVarKernel_le {I : ℕ} {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (a : Fin I → ℝ) (ha_sum : |∑ i, a i| ≤ 1)
    {S : Finset (Fin I)} (ha_zero_or_pos : ∑ i, a i = 0 ∨ ∀ i ∈ S, 0 < i.1)
    (ha_bd : ∀ i, |a i| ≤ 3)
    {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S)
    (hlast : ∀ i ∈ S, i.1 + 1 < I) {s : Fin I → ℝ} (hs : s ∈ simplexDelta I T) :
    (∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s|) ≤
      (12 * (I : ℝ)) ^ P.card * ∑ θ ∈ thetaSet P, uTwoFactor H P I s * uOneFactor H I θ s := by
  classical
  have hs_pos : s ∈ positiveSimplex I := simplexDelta_subset_positiveSimplex hs
  have hs_mem := mem_simplexDelta_iff.mp hs
  have hmax_le : maxAbsCoeff a ≤ 3 := (maxAbsCoeff_le_iff (by norm_num)).mpr ha_bd
  let f_single : Fin I → ℤ → ℝ := fun i d ↦
    if ({i} : Finset (Fin I)) ∈ P then |s i - shiftCoord s i d| ^ (2 * H - 1) else 1
  have hblock_le : ∀ B ∈ P, |blockDeriv (fbmVarKernel H a) B s| ≤
      (12 * (I : ℝ)) *
        ((if B.card = 2 then twoTerm H I s B else 1) *
          ∏ i ∈ B, ∑ d ∈ allowedSingletonTheta P i, f_single i d) := by
    intro B hBP
    have hBS : B ⊆ S := (mem_twoPartitions_iff.mp hP).2.2 ▸ Finset.subset_biUnion_of_mem id hBP
    rcases (mem_twoPartitions_iff.mp hP).1 B hBP with hcard1 | hcard2
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hiS : i ∈ S := hBS (Finset.mem_singleton_self i)
      have hilast : i.1 + 1 < I := hlast i hiS
      simp only [Finset.prod_singleton, Finset.card_singleton, Nat.reduceEqDiff, ↓reduceIte,
        one_mul, blockDeriv_singleton]
      have hshift1 : s ⟨i.1 + 1, hilast⟩ - s i = |s i - shiftCoord s i 1| := by
        rw [shiftCoord_one s hilast, abs_sub_comm, abs_of_pos (sub_pos.mpr
          (hs_mem.2.2 (Fin.mk_lt_mk.mpr (by omega))))]
      have hgen := abs_partialDeriv_fbmVarKernel_le_general hH0 hH1 ha_sum hmax_le hs_pos i
      by_cases hi0 : i.1 = 0
      · have hsum_zero : ∑ r, a r = 0 := by
          rcases ha_zero_or_pos with h0 | hpos
          · exact h0
          · exact False.elim ((hpos i hiS).ne' hi0)
        have hsum_single : (∑ d ∈ allowedSingletonTheta P i, f_single i d) =
            |s i - shiftCoord s i 1| ^ (2 * H - 1) := by
          simp [allowedSingletonTheta, hBP, hi0, f_single]
        have hilast' : 1 < I := by omega
        have hshift1' : s ⟨1, hilast'⟩ - s i = |s i - shiftCoord s i 1| := by
          simpa [hi0] using hshift1
        rw [hsum_single]
        simp only [hi0, lt_self_iff_false, ↓reduceDIte, hilast', zero_add, hsum_zero, abs_zero,
          mul_zero, zero_mul, add_zero, ↓reduceIte] at hgen
        rwa [hshift1'] at hgen
      · have hi0' : 0 < i.1 := Nat.pos_of_ne_zero hi0
        have hshift_neg : s i - s ⟨i.1 - 1, by omega⟩ = |s i - shiftCoord s i (-1)| := by
          rw [shiftCoord_neg_one s hi0', abs_of_pos]
          exact sub_pos.mpr (hs_mem.2.2 (Fin.mk_lt_mk.mpr (by omega)))
        have hsum_single : (∑ d ∈ allowedSingletonTheta P i, f_single i d) =
            |s i - shiftCoord s i (-1)| ^ (2 * H - 1) +
              |s i - shiftCoord s i 1| ^ (2 * H - 1) := by
          have hne1 : (-1 : ℤ) ≠ 1 := by decide
          simp [allowedSingletonTheta, hBP, hi0, f_single, Finset.sum_pair hne1]
        rw [hsum_single]
        simp only [hi0', ↓reduceDIte, hilast, hi0, ↓reduceIte, add_zero] at hgen
        rwa [hshift_neg, hshift1] at hgen
    · obtain ⟨j, i, hji, rfl⟩ := Finset.card_eq_two.mp hcard2
      have hI_ge : (1 : ℝ) ≤ (I : ℝ) := by exact_mod_cast Fin.pos j
      have hconst_le : maxAbsCoeff a ^ 2 ≤ 12 * (I : ℝ) := by
        have : maxAbsCoeff a ^ 2 ≤ 9 := by nlinarith [maxAbsCoeff_nonneg a]
        linarith
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · have hnot_mem : ∀ x ∈ ({j, i} : Finset (Fin I)), ({x} : Finset (Fin I)) ∉ P := by
          intro x hx hsing
          have hne : ({x} : Finset (Fin I)) ≠ {j, i} := fun h ↦ by
            have hc := congrArg Finset.card h; simp [Finset.card_pair hlt.ne] at hc
          exact Finset.disjoint_left.mp
            ((mem_twoPartitions_iff.mp hP).2.1 {x} hsing {j, i} hBP hne)
            (Finset.mem_singleton_self x) hx
        have hprod1 : (∏ x ∈ ({j, i} : Finset (Fin I)),
            ∑ d ∈ allowedSingletonTheta P x, f_single x d) = 1 :=
          Finset.prod_eq_one fun x hx ↦ by
            simp [allowedSingletonTheta, hnot_mem x hx, f_single]
        have htwo2 : twoTerm H I s {j, i} = (s i - s j) ^ (2 * H - 2) := by
          have hne_set : ({j, i} : Finset (Fin I)).Nonempty := ⟨j, by simp⟩
          have hmin : ({j, i} : Finset (Fin I)).min' hne_set = j :=
            le_antisymm (Finset.min'_le _ _ (by simp))
              (Finset.le_min' _ _ _ fun x hx ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> omega)
          have hmax : ({j, i} : Finset (Fin I)).max' hne_set = i :=
            le_antisymm
              (Finset.max'_le _ _ _ fun x hx ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> omega)
              (Finset.le_max' _ _ (by simp))
          simp only [twoTerm_def, hne_set, ↓reduceDIte, hmax, hmin, i.2, j.2]
        rw [Finset.card_pair hlt.ne]
        simp only [↓reduceIte]
        rw [hprod1, mul_one, htwo2, blockDeriv_pair_lt (fbmVarKernel H a) hlt]
        calc |partialDeriv j (partialDeriv i (fbmVarKernel H a)) s|
            ≤ maxAbsCoeff a ^ 2 * (s i - s j) ^ (2 * H - 2) :=
              abs_partialDeriv2_fbmVarKernel_le hH0 hH1 a hs_pos hlt
          _ ≤ (12 * (I : ℝ)) * (s i - s j) ^ (2 * H - 2) :=
              mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg
                (sub_nonneg.mpr (hs_mem.2.2 hlt).le) _)
      · exact False.elim (hji rfl)
      · rw [Finset.pair_comm]
        have hnot_mem : ∀ x ∈ ({i, j} : Finset (Fin I)), ({x} : Finset (Fin I)) ∉ P := by
          intro x hx hsing
          have hne : ({x} : Finset (Fin I)) ≠ {j, i} := fun h ↦ by
            have hc := congrArg Finset.card h; simp [Finset.card_pair hji] at hc
          rw [Finset.pair_comm] at hx
          exact Finset.disjoint_left.mp
            ((mem_twoPartitions_iff.mp hP).2.1 {x} hsing {j, i} hBP hne)
            (Finset.mem_singleton_self x) hx
        have hprod1 : (∏ x ∈ ({i, j} : Finset (Fin I)),
            ∑ d ∈ allowedSingletonTheta P x, f_single x d) = 1 :=
          Finset.prod_eq_one fun x hx ↦ by
            simp [allowedSingletonTheta, hnot_mem x hx, f_single]
        have htwo2 : twoTerm H I s {i, j} = (s j - s i) ^ (2 * H - 2) := by
          have hne_set : ({i, j} : Finset (Fin I)).Nonempty := ⟨i, by simp⟩
          have hmin : ({i, j} : Finset (Fin I)).min' hne_set = i :=
            le_antisymm (Finset.min'_le _ _ (by simp))
              (Finset.le_min' _ _ _ fun x hx ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> omega)
          have hmax : ({i, j} : Finset (Fin I)).max' hne_set = j :=
            le_antisymm
              (Finset.max'_le _ _ _ fun x hx ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> omega)
              (Finset.le_max' _ _ (by simp))
          simp only [twoTerm_def, hne_set, ↓reduceDIte, hmax, hmin, j.2, i.2]
        rw [Finset.card_pair hgt.ne]
        simp only [↓reduceIte]
        rw [hprod1, mul_one, htwo2, blockDeriv_pair_lt (fbmVarKernel H a) hgt]
        calc |partialDeriv i (partialDeriv j (fbmVarKernel H a)) s|
            ≤ maxAbsCoeff a ^ 2 * (s j - s i) ^ (2 * H - 2) :=
              abs_partialDeriv2_fbmVarKernel_le hH0 hH1 a hs_pos hgt
          _ ≤ (12 * (I : ℝ)) * (s j - s i) ^ (2 * H - 2) :=
              mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg
                (sub_nonneg.mpr (hs_mem.2.2 hgt).le) _)
  have hprod_le : (∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s|) ≤
      (12 * (I : ℝ)) ^ P.card * uTwoFactor H P I s *
        ∏ B ∈ P, ∏ i ∈ B, ∑ d ∈ allowedSingletonTheta P i, f_single i d := by
    calc (∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s|)
        ≤ ∏ B ∈ P, ((12 * (I : ℝ)) * ((if B.card = 2 then twoTerm H I s B else 1) *
            ∏ i ∈ B, ∑ d ∈ allowedSingletonTheta P i, f_single i d)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hblock_le
      _ = (∏ _B ∈ P, (12 * (I : ℝ))) *
            ((∏ B ∈ P, if B.card = 2 then twoTerm H I s B else 1) *
            ∏ B ∈ P, ∏ i ∈ B, ∑ d ∈ allowedSingletonTheta P i, f_single i d) := by
          simp_rw [Finset.prod_mul_distrib]
      _ = (12 * (I : ℝ)) ^ P.card * uTwoFactor H P I s *
            ∏ B ∈ P, ∏ i ∈ B, ∑ d ∈ allowedSingletonTheta P i, f_single i d := by
          have htwo_eq : (∏ B ∈ P, if B.card = 2 then twoTerm H I s B else 1) =
              uTwoFactor H P I s := by
            rw [uTwoFactor_def, Finset.prod_filter]
            refine Finset.prod_congr rfl fun B _ ↦ ?_
            by_cases h2 : B.card = 2
            · simp [h2]
            · simp [h2]
          rw [Finset.prod_const, htwo_eq, mul_assoc]
  have hbiUnion : (∏ B ∈ P, ∏ i ∈ B, ∑ d ∈ allowedSingletonTheta P i, f_single i d) =
      ∏ i ∈ P.biUnion id, ∑ d ∈ allowedSingletonTheta P i, f_single i d :=
    (Finset.prod_biUnion (mem_twoPartitions_iff.mp hP).2.1).symm
  have huniv_eq : (∏ i ∈ P.biUnion id, ∑ d ∈ allowedSingletonTheta P i, f_single i d) =
      ∏ i : Fin I, ∑ d ∈ allowedSingletonTheta P i, f_single i d := by
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hnotP : ({i} : Finset (Fin I)) ∉ P := fun hsing ↦
      hi (Finset.mem_biUnion.mpr ⟨{i}, hsing, Finset.mem_singleton_self i⟩)
    simp [allowedSingletonTheta, hnotP, f_single]
  have hexpand : (∏ i : Fin I, ∑ d ∈ allowedSingletonTheta P i, f_single i d) =
      ∑ θ ∈ thetaSet P, uOneFactor H I θ s := by
    rw [Finset.prod_univ_sum]
    have hset_eq : Fintype.piFinset (allowedSingletonTheta P) = thetaSet P := by
      ext θ; rw [Fintype.mem_piFinset, mem_thetaSet_iff_forall_allowed hP hlast]
    rw [hset_eq]
    refine Finset.sum_congr rfl fun θ hθ ↦ ?_
    have hmem_all := (mem_thetaSet_iff_forall_allowed hP hlast θ).mp hθ
    have hfg : (∏ i : Fin I, f_single i (θ i)) =
        ∏ i : Fin I, if θ i ≠ 0 then |s i - shiftCoord s i (θ i)| ^ (2 * H - 1) else 1 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hmi := hmem_all i
      dsimp only [allowedSingletonTheta] at hmi
      by_cases hiP : ({i} : Finset (Fin I)) ∈ P
      · have hne0 : θ i ≠ 0 := by
          simp only [hiP, ↓reduceIte] at hmi
          split_ifs at hmi <;> simp only [Finset.mem_singleton, Finset.mem_insert] at hmi
          · rw [hmi]; decide
          · rcases hmi with h1 | h1 <;> rw [h1] <;> decide
        simp [f_single, hiP, hne0]
      · have heq0 : θ i = 0 := by simpa [hiP] using hmi
        simp [f_single, hiP, heq0]
    rw [hfg, uOneFactor_def, ← Finset.prod_filter]
  calc (∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s|)
      ≤ (12 * (I : ℝ)) ^ P.card * uTwoFactor H P I s *
          ∏ B ∈ P, ∏ i ∈ B, ∑ d ∈ allowedSingletonTheta P i, f_single i d := hprod_le
    _ = (12 * (I : ℝ)) ^ P.card * uTwoFactor H P I s * ∑ θ ∈ thetaSet P, uOneFactor H I θ s := by
        rw [hbiUnion, huniv_eq, hexpand]
    _ = (12 * (I : ℝ)) ^ P.card * ∑ θ ∈ thetaSet P, uTwoFactor H P I s * uOneFactor H I θ s := by
        rw [mul_assoc, Finset.mul_sum]

end BlockDerivativeExpansion

/-! ### 2. Uniform Oscillatory Integral Bounds (`lem:I:UB`, `H = 1 / 2`, and `ex:I:bd`) -/

section OscillatoryIntegralBounds

private lemma two_mul_le_two_pow (q : ℕ) (hq : 1 ≤ q) : 2 * q ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2 : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
    rw [pow_succ]; omega

private lemma nat_add_one_le_two_pow (q : ℕ) : q + 1 ≤ 2 ^ q := by
  induction q with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]; omega

private lemma exp_fbmVarKernel_le_uExpFactor {I q : ℕ} {H C₀ : ℝ} (_hH0 : 0 < H)
    (hC₀_pos : 0 < C₀) (hC₀_le : C₀ ≤ 1)
    (hSLND : ∀ {n : ℕ} (hn : 1 ≤ n) {t : Fin n → ℝ≥0}, 0 < t ⟨0, hn⟩ → StrictMono t →
      ∀ (a : Fin n → ℝ), (C₀ ^ (n - 1) / (n : ℝ)) *
        ∑ k : Fin n, (∑ j ∈ Finset.Ici k, a j) ^ 2 *
          ((t k : ℝ) - if _hk : 0 < (k : ℕ) then
            (t ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ : ℝ) else 0) ^ (2 * H) ≤
        ∑ i : Fin n, ∑ j : Fin n, a i * a j * fbmCov H (t i) (t j))
    (hq : 1 ≤ q) (hI_le_2q : I ≤ 2 * q) {T : ℝ}
    {α : Fin I → Option ℤ} (_hα : ∀ i : Fin I, α i ≠ none ∧ α i ≠ some 0)
    {s : Fin I → ℝ} (hs : s ∈ simplexDelta I T) :
    let a : Fin I → ℝ := fun i ↦ ((α i).getD 0 : ℝ)
    Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) ≤
      uExpFactor H ((1 / 2 : ℝ) * C₀ ^ 2) q I (jstarSet a) I le_rfl s := by
  intro a
  let K : ℝ := (1 / 2 : ℝ) * C₀ ^ 2
  rw [uExpFactor_def, Real.exp_le_exp]
  have hfilt_eq : Finset.univ.filter
      (fun i : Fin I ↦ (⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩ : Fin I) ∈ jstarSet a) = jstarSet a := by
    ext i; simp
  rw [hfilt_eq]
  rcases Nat.eq_zero_or_pos I with hI0 | hI_pos
  · have hj_empty : jstarSet a = ∅ := by ext i; exact Fin.elim0 (hI0 ▸ i)
    have hvar0 : fbmVarKernel H a s = 0 := by
      rw [fbmVarKernel_apply]
      have : (Finset.univ : Finset (Fin I)) = ∅ := Finset.univ_eq_empty_iff.mpr
        ⟨fun i ↦ Fin.elim0 (hI0 ▸ i)⟩
      simp [this]
    simp [hj_empty, hvar0]
  · have hs_mem := mem_simplexDelta_iff.mp hs
    let t : Fin I → ℝ≥0 := fun i ↦ (s i).toNNReal
    have ht0 : 0 < t ⟨0, hI_pos⟩ := Real.toNNReal_pos.mpr (hs_mem.1 _)
    have ht_mono : StrictMono t := fun i j hij ↦ by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hs_mem.1 i).le,
        Real.coe_toNNReal _ (hs_mem.1 j).le]
      exact hs_mem.2.2 hij
    have hslnd := hSLND hI_pos ht0 ht_mono a
    have hgap_eq : ∀ k : Fin I,
        ((t k : ℝ) - if hk : 0 < (k : ℕ) then
          (t ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ : ℝ) else 0) =
        s k - prevCoord s k := fun k ↦ by
      dsimp only [t]; rw [prevCoord_def, Real.coe_toNNReal _ (hs_mem.1 k).le]
      split_ifs <;> simp [Real.coe_toNNReal _ (hs_mem.1 _).le]
    have hgap_nn : ∀ k : Fin I, 0 ≤ s k - prevCoord s k := fun k ↦ by
      rw [prevCoord_def]; split_ifs with hk
      · exact sub_nonneg.mpr (hs_mem.2.2 (Fin.mk_lt_mk.mpr (by omega))).le
      · rw [sub_zero]; exact (hs_mem.1 k).le
    simp_rw [hgap_eq] at hslnd
    have htail_ge : ∀ r ∈ jstarSet a, 1 ≤ (∑ j ∈ Finset.Ici r, a j) ^ 2 := fun r hr ↦ by
      rw [mem_jstarSet_iff] at hr
      have hint_ne : (∑ j ∈ Finset.Ici r, (α j).getD 0) ≠ 0 := by
        intro h0; apply hr; dsimp only [a]; exact_mod_cast h0
      have hint_sq : (1 : ℤ) ≤ (∑ j ∈ Finset.Ici r, (α j).getD 0) ^ 2 := by
        by_contra hlt
        exact hint_ne (by nlinarith)
      have hcast : ((∑ j ∈ Finset.Ici r, (α j).getD 0) ^ 2 : ℤ) =
          (∑ j ∈ Finset.Ici r, a j) ^ 2 := by dsimp only [a]; push_cast; rfl
      rw [← hcast]; exact_mod_cast hint_sq
    have hsum_ge : (∑ r ∈ jstarSet a, (s r - prevCoord s r) ^ (2 * H)) ≤
        ∑ k : Fin I, (∑ j ∈ Finset.Ici k, a j) ^ 2 * (s k - prevCoord s k) ^ (2 * H) :=
      (Finset.sum_le_sum fun r hr ↦ le_mul_of_one_le_left
        (Real.rpow_nonneg (hgap_nn r) _) (htail_ge r hr)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
          mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hgap_nn k) _))
    have hK_le : K ^ q ≤ 2 * Real.pi ^ 2 * (C₀ ^ (I - 1) / (I : ℝ)) := by
      have hhalf_pow : (1 / 2 : ℝ) ^ q ≤ 1 / ((2 * q : ℕ) : ℝ) := by
        rw [one_div_pow, one_div, one_div]
        exact inv_anti₀ (by positivity)
          (show ((2 * q : ℕ) : ℝ) ≤ (2 : ℝ) ^ q by exact_mod_cast two_mul_le_two_pow q hq)
      have hI_inv : 1 / ((2 * q : ℕ) : ℝ) ≤ 1 / (I : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hI_le_2q)
      have hC₀_pow : C₀ ^ (2 * q) ≤ C₀ ^ (I - 1) :=
        pow_le_pow_of_le_one hC₀_pos.le hC₀_le (by omega)
      have hpi2 : (1 : ℝ) ≤ 2 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
      calc K ^ q = (1 / 2 : ℝ) ^ q * C₀ ^ (2 * q) := by
            dsimp only [K]; rw [mul_pow, ← pow_mul]
        _ ≤ (1 / ((2 * q : ℕ) : ℝ)) * C₀ ^ (I - 1) :=
            mul_le_mul hhalf_pow hC₀_pow (pow_nonneg hC₀_pos.le _) (by positivity)
        _ ≤ (1 / (I : ℝ)) * C₀ ^ (I - 1) :=
            mul_le_mul_of_nonneg_right hI_inv (pow_nonneg hC₀_pos.le _)
        _ = 1 * (C₀ ^ (I - 1) / (I : ℝ)) := by ring
        _ ≤ 2 * Real.pi ^ 2 * (C₀ ^ (I - 1) / (I : ℝ)) :=
            mul_le_mul_of_nonneg_right hpi2 (by positivity)
    have hvar_neg : -fbmVarKernel H a s = ∑ i, ∑ j, a i * a j * fbmCov H (t i) (t j) := by
      rw [fbmVarKernel_apply, neg_neg]
    calc 2 * Real.pi ^ 2 * fbmVarKernel H a s
        = -(2 * Real.pi ^ 2 * (-fbmVarKernel H a s)) := by ring
      _ ≤ -(2 * Real.pi ^ 2 * (C₀ ^ (I - 1) / (I : ℝ) *
            ∑ r ∈ jstarSet a, (s r - prevCoord s r) ^ (2 * H))) := by
          gcongr; rw [hvar_neg]
          exact (mul_le_mul_of_nonneg_left hsum_ge (by positivity)).trans hslnd
      _ = -((2 * Real.pi ^ 2 * (C₀ ^ (I - 1) / (I : ℝ))) *
            ∑ r ∈ jstarSet a, (s r - prevCoord s r) ^ (2 * H)) := by ring
      _ ≤ -(K ^ q * ∑ r ∈ jstarSet a, (s r - prevCoord s r) ^ (2 * H)) :=
          neg_le_neg (mul_le_mul_of_nonneg_right hK_le
            (Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (hgap_nn r) _))
      _ = -K ^ q * ∑ r ∈ jstarSet a, (s r - prevCoord s r) ^ (2 * H) := by ring

private lemma uLIntegral_eq_one_of_zero {H K : ℝ} {q I : ℕ} (T : ℝ)
    (P : Finset (Finset (Fin I))) (Jstar : Finset (Fin I)) (θ : Fin I → ℤ)
    (hI0 : I = 0) : uLIntegral H K q I T P Jstar I le_rfl θ = 1 := by
  subst hI0; exact uLIntegral_zero q 0 T P Jstar θ

private lemma uIntegral_eq_uIntegrand (H K : ℝ) (q I : ℕ) (T : ℝ)
    (P : Finset (Finset (Fin I))) (Jstar : Finset (Fin I)) (θ : Fin I → ℤ) :
    uIntegral H K q I T P Jstar θ =
      ∫ s in simplexDelta I T, uIntegrand H K q I P Jstar I le_rfl θ s := by
  rw [uIntegral_def]
  refine setIntegral_congr_fun (measurableSet_simplexDelta I T) fun s _ ↦ ?_
  rw [uIntegrand_def, uExpFactor_def, uTwoFactor_def, uOneFactor_def]
  have hJ : Finset.univ.filter (fun i : Fin I ↦ (⟨i.1, i.2⟩ : Fin I) ∈ Jstar) = Jstar := by
    ext i; simp
  have hP : P.filter (fun B ↦ B.card = 2 ∧ ∀ x ∈ B, x.1 < I) = P.filter (·.card = 2) := by
    ext B; simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun x _ ↦ x.2⟩⟩
  rw [hJ, hP]
  congr 2
  refine Finset.prod_congr rfl fun B _ ↦ ?_
  rw [twoTerm_def]
  by_cases hB : B.Nonempty
  · simp [hB, (B.max' hB).2, (B.min' hB).2]
  · simp [hB]

private lemma twelve_mul_card_pow_le {I q k : ℕ} (hq : 1 ≤ q) (hI : I ≤ 2 * q) (hk : k ≤ q) :
    (12 * (I : ℝ)) ^ k ≤ 24 ^ (q ^ 2) := by
  have hq_le_q2 : q ≤ q ^ 2 := by rw [sq]; exact Nat.le_mul_self q
  have h12I : 12 * (I : ℝ) ≤ 12 * (2 : ℝ) ^ q := by
    have hI_pow : (I : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast hI.trans (two_mul_le_two_pow q hq)
    linarith
  have hge1 : (1 : ℝ) ≤ 12 * (2 : ℝ) ^ q := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
    linarith
  calc (12 * (I : ℝ)) ^ k
      ≤ (12 * (2 : ℝ) ^ q) ^ k := pow_le_pow_left₀ (by positivity) h12I k
    _ ≤ (12 * (2 : ℝ) ^ q) ^ q := pow_le_pow_right₀ hge1 hk
    _ = 12 ^ q * 2 ^ (q ^ 2) := by rw [mul_pow, ← pow_mul, ← sq]
    _ ≤ 12 ^ (q ^ 2) * 2 ^ (q ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hq_le_q2) (by positivity)
    _ = 24 ^ (q ^ 2) := by rw [← mul_pow]; norm_num

private lemma abs_sum_nonZeroCoeffs_le_one {q : ℕ} (σ : SigmaChoice q)
    {ε : Fin (2 * q) → ℤ} (hε : ε ∈ rademacherZeroSum q) :
    |∑ i : Fin (nonZeroPositions (applySigmaSigns σ ε)).card,
      (nonZeroCoeffs (applySigmaSigns σ ε) i : ℝ)| ≤ 1 := by
  have hε_rad : ε ∈ rademacherSet (2 * q) :=
    mem_rademacherSet_iff.mpr (mem_rademacherZeroSum_iff.mp hε).1
  have hsum_int : ∑ i : Fin (nonZeroPositions (applySigmaSigns σ ε)).card,
        nonZeroCoeffs (applySigmaSigns σ ε) i =
      -(if hq0 : 0 < q then if σ ⟨0, hq0⟩ = .phiMinus then ε ⟨0, by omega⟩ else 0 else 0) := by
    have h1 := (sum_nonZeroCoeffs_eq_sum (applySigmaSigns σ ε)).trans (applySigmaSigns_sum_eq σ ε)
    rwa [(mem_rademacherZeroSum_iff.mp hε).2, zero_sub] at h1
  have hreal : (∑ i : Fin (nonZeroPositions (applySigmaSigns σ ε)).card,
        (nonZeroCoeffs (applySigmaSigns σ ε) i : ℝ)) =
      ((∑ i : Fin (nonZeroPositions (applySigmaSigns σ ε)).card,
        nonZeroCoeffs (applySigmaSigns σ ε) i : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hreal, hsum_int]; push_cast; split_ifs with hq0 hσ0
  · rw [abs_neg]; exact_mod_cast (rademacherSet_abs_eq_one hε_rad ⟨0, by omega⟩).le
  · simp
  · simp

private lemma abs_nonZeroCoeffs_le_three {q : ℕ} (σ : SigmaChoice q)
    {ε : Fin (2 * q) → ℤ} (hε : ε ∈ rademacherSet (2 * q))
    (i : Fin (nonZeroPositions (applySigmaSigns σ ε)).card) :
    |(nonZeroCoeffs (applySigmaSigns σ ε) i : ℝ)| ≤ 3 := by
  obtain ⟨z, hz, _⟩ := mem_nonZeroPositions_iff.mp (nonZeroEmb_mem (applySigmaSigns σ ε) i)
  rw [nonZeroCoeffs_apply, hz]
  exact_mod_cast applySigmaSigns_abs_le_three σ hε (nonZeroEmb (applySigmaSigns σ ε) i) z hz

private lemma t_exp_sum_eq {q : ℕ} (σ : SigmaChoice q)
    {ε : Fin (2 * q) → ℤ} (hε : ε ∈ rademacherSet (2 * q)) :
    (2 * q - (J1 σ ∪ J2 σ).card - (nonZeroPositions (applySigmaSigns σ ε)).card) +
      ((nonZeroPositions (applySigmaSigns σ ε)).card - (sigmaDiffSet σ ε).card) = q := by
  have hI_le_act : (nonZeroPositions (applySigmaSigns σ ε)).card ≤
      (activePositions (applySigmaSigns σ ε)).card :=
    Finset.card_le_card fun i hi ↦ by
      obtain ⟨z, hz, _⟩ := mem_nonZeroPositions_iff.mp hi
      rw [mem_activePositions_iff]; simp [hz]
  have hact : (activePositions (applySigmaSigns σ ε)).card = q + (J3 σ).card :=
    card_activePositions_applySigmaSigns σ ε
  have hS_card : (sigmaDiffSet σ ε).card = (J3 σ).card := card_sigmaDiffSet σ hε
  have hS_le_I : (sigmaDiffSet σ ε).card ≤ (nonZeroPositions (applySigmaSigns σ ε)).card :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hJ : (J1 σ ∪ J2 σ).card + (J3 σ).card = q := card_J1_union_J2_add_J3 σ
  omega

/-- **Lemma (`lem:I:UB`)**: for `0 < H < 1 / 2`, there exists a constant `C ≥ 1` depending only on
`H` such that `‖sigmaOscIntegral T lam σ ε (fbmGaussianExp H ε)‖ ≤ C ^ (q ^ 2) * T ^ q` uniformly
for all `q ≥ 1`, `σ : SigmaChoice q`, `ε ∈ rademacherZeroSum q`, `T > 0`, and `lam : ℝ`. -/
theorem norm_sigmaOscIntegral_le_pow_q_sq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {q : ℕ}, 1 ≤ q → ∀ {T : ℝ}, 0 < T → ∀ (lam : ℝ)
        {ε : Fin (2 * q) → ℤ}, ε ∈ rademacherZeroSum q → ∀ (σ : SigmaChoice q),
        ‖sigmaOscIntegral T lam σ ε (fbmGaussianExp H (fun i ↦ some (ε i)))‖ ≤
          C ^ (q ^ 2) * T ^ q := by
  obtain ⟨C₀, hC₀_pos, hC₀_le, hSLND⟩ := fbmCov_strongLocalNondeterminism hH0 (by linarith)
  let K : ℝ := (1 / 2 : ℝ) * C₀ ^ 2
  have hK0 : 0 < K := by positivity
  have hK1 : K ≤ 1 := by
    have : C₀ ^ 2 ≤ 1 := pow_le_one₀ hC₀_pos.le hC₀_le; dsimp only [K]; linarith
  let B₀ : ℝ := 24 * (2 * Real.pi ^ 2)
  have hB₀1 : 1 ≤ B₀ := by dsimp only [B₀]; nlinarith [Real.two_le_pi]
  have hu0 : 0 ≤ uBoundConst H K := zero_le_one.trans (one_le_uBoundConst H K)
  let C : ℝ := uBoundConst H K * B₀ * 18
  have hC1 : 1 ≤ C := by
    have hu1 := one_le_uBoundConst H K; dsimp only [C]; nlinarith
  refine ⟨C, hC1, fun {q} hq {T} hT lam {ε} hε σ ↦ ?_⟩
  have hε_rad : ε ∈ rademacherSet (2 * q) :=
    mem_rademacherSet_iff.mpr (mem_rademacherZeroSum_iff.mp hε).1
  have hε_sum : ∑ i : Fin (2 * q), ε i = 0 := (mem_rademacherZeroSum_iff.mp hε).2
  let α := applySigmaSigns σ ε
  let I : ℕ := (nonZeroPositions α).card
  let a : Fin I → ℝ := fun i ↦ (nonZeroCoeffs α i : ℝ)
  let S : Finset (Fin I) := sigmaDiffSet σ ε
  have hI_le_2q : I ≤ 2 * q := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hS_card : S.card = (J3 σ).card := card_sigmaDiffSet σ hε_rad
  have hS_le_q : S.card ≤ q := hS_card ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
  have hS_last : ∀ i ∈ S, i.1 + 1 < I := fun i hi ↦ by
    obtain ⟨j, hj, _⟩ := mem_sigmaDiffSet_iff.mp hi
    exact (nonZeroPos_last_not_diff hε_rad (Fin.pos j) ⟨j, hj⟩).2 i hi
  have hS_sep : ∀ i j : Fin I, i ∈ S → j ∈ S → i < j → i.1 + 1 < j.1 := fun _ _ hi hj hij ↦
    nonZeroPos_diff_sep hε_rad hi hj hij
  have ha_sum : |∑ i, a i| ≤ 1 := abs_sum_nonZeroCoeffs_le_one σ hε
  have ha_zero_or_pos : ∑ i, a i = 0 ∨ ∀ i ∈ S, 0 < i.1 := by
    have hq0 : 0 < q := by omega
    by_cases hσ0 : σ ⟨0, hq0⟩ = .phiMinus
    · by_cases hJ3 : (J3 σ).Nonempty
      · right; intro i hi
        have h0 := (nonZeroPos_zero_not_diff_of_phiMinus hε_rad hq0 hσ0 hJ3).2 (Fin.pos i)
        by_contra hle
        exact h0 ((show i = ⟨0, Fin.pos i⟩ from Fin.ext (Nat.eq_zero_of_not_pos hle)) ▸ hi)
      · rw [Finset.not_nonempty_iff_eq_empty] at hJ3
        have hS_emp : S = ∅ := Finset.card_eq_zero.mp (by rw [hS_card, hJ3, Finset.card_empty])
        right; intro i hi; rw [hS_emp] at hi; exact False.elim (Finset.notMem_empty i hi)
    · left
      have hsum0 : ∑ i : Fin I, nonZeroCoeffs α i = 0 :=
        (sum_nonZeroCoeffs_eq_sum α).trans (applySigmaSigns_sum_zero σ ε hε_sum fun _ ↦ hσ0)
      have hreal : ∑ i : Fin I, a i = ((∑ i : Fin I, nonZeroCoeffs α i : ℤ) : ℝ) := by
        dsimp only [a]; push_cast; rfl
      rw [hreal, hsum0, Int.cast_zero]
  have ha_bd : ∀ i, |a i| ≤ 3 := abs_nonZeroCoeffs_le_three σ hε_rad
  have hexp_le : ∀ s ∈ simplexDelta I T,
      Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) ≤
        uExpFactor H K q I (jstarSet a) I le_rfl s := fun s hs ↦ by
    have hα_nz : ∀ i : Fin I, (fun k : Fin I ↦ α (nonZeroEmb α k)) i ≠ none ∧
        (fun k : Fin I ↦ α (nonZeroEmb α k)) i ≠ some 0 := fun i ↦ by
      obtain ⟨z, hz, hzne⟩ := mem_nonZeroPositions_iff.mp (nonZeroEmb_mem α i)
      exact ⟨by simp [hz], fun h0 ↦ hzne (Option.some.inj (hz.symm.trans h0))⟩
    dsimp only [K]
    simpa [a, nonZeroCoeffs_apply] using
      exp_fbmVarKernel_le_uExpFactor hH0 hC₀_pos hC₀_le hSLND hq hI_le_2q hα_nz hs
  have h12I_le : ∀ {k : ℕ}, k ≤ q → (12 * (I : ℝ)) ^ k ≤ 24 ^ (q ^ 2) :=
    fun hk ↦ twelve_mul_card_pow_le hq hI_le_2q hk
  have hpart_le : ∀ P ∈ twoPartitions S,
      (2 * Real.pi ^ 2) ^ P.card *
        (∫ s in simplexDelta I T,
          Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
            ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s|) ≤
      B₀ ^ (q ^ 2) * ∑ θ ∈ thetaSet P, uIntegral H K q I T P (jstarSet a) θ := fun P hP ↦ by
    have hP_card_le : P.card ≤ q := (card_le_of_mem_twoPartitions hP).trans hS_le_q
    have hq_le_q2 : q ≤ q ^ 2 := by rw [sq]; exact Nat.le_mul_self q
    have hpi_ge1 : (1 : ℝ) ≤ 2 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    have hpi_pow : (2 * Real.pi ^ 2) ^ P.card ≤ (2 * Real.pi ^ 2) ^ (q ^ 2) :=
      pow_le_pow_right₀ hpi_ge1 (hP_card_le.trans hq_le_q2)
    have h12_pow : (12 * (I : ℝ)) ^ P.card ≤ 24 ^ (q ^ 2) := h12I_le hP_card_le
    have hint_rhs : IntegrableOn (fun s ↦ (12 * (I : ℝ)) ^ P.card * ∑ θ ∈ thetaSet P,
        uExpFactor H K q I (jstarSet a) I le_rfl s *
          (uTwoFactor H P I s * uOneFactor H I θ s))
        (simplexDelta I T) volume := by
      refine (MeasureTheory.integrable_finsetSum _ fun θ hθ ↦ ?_).const_mul _
      have hfin_L : uLIntegral H K q I T P (jstarSet a) I le_rfl θ ≠ ⊤ := by
        have hpeel_eq : peelTheta P θ I le_rfl = θ := peelTheta_top hP hθ hS_last
        have hsmall_or_large :
            uLIntegral H K q I T P (jstarSet a) I le_rfl (peelTheta P θ I le_rfl) < ⊤ := by
          by_cases hT1 : T ≤ 1
          · exact (uLIntegral_le_smallT hH0 hH1 hK0 q I hT hT1 hP (jstarSet a) hθ hS_sep hS_last
              I le_rfl).trans_lt ENNReal.ofReal_lt_top
          · push Not at hT1
            rcases Nat.eq_zero_or_pos I with hI0 | hI_pos
            · rw [uLIntegral_eq_one_of_zero T P (jstarSet a) _ hI0]
              exact ENNReal.one_lt_top
            · exact ((uLIntegral_peel_top hH0 hH1 hK0 hK1 hq hI_pos hT hP (jstarSet a) hθ hS_last
                hS_sep (nonZeroPos_Jstar_last α hI_pos)).trans
                (mul_le_mul' le_rfl (uLIntegral_le_largeT hH0 hH1 hK0 hK1 hq hT1.le hP
                  (jstarSet a) hθ hS_sep
                  (fun i hi ↦ nonZeroPos_Jstar_adj α (i := ⟨i, by omega⟩) hi)
                  (I - 1) le_rfl))).trans_lt
                (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
        rw [hpeel_eq] at hsmall_or_large; exact hsmall_or_large.ne
      have hmeas_u : AEStronglyMeasurable
          (fun s ↦ uExpFactor H K q I (jstarSet a) I le_rfl s *
            (uTwoFactor H P I s * uOneFactor H I θ s))
          (volume.restrict (simplexDelta I T)) := by
        have hm : AEStronglyMeasurable (uIntegrand H K q I P (jstarSet a) I le_rfl θ)
            (volume.restrict (simplexDelta I T)) :=
          (measurable_uIntegrand H K q I P (jstarSet a) I le_rfl θ).aestronglyMeasurable
        exact hm.congr (Filter.Eventually.of_forall fun s ↦ by rw [uIntegrand_def, mul_assoc])
      refine ⟨hmeas_u, ?_⟩
      have hlint_eq : (∫⁻ s in simplexDelta I T,
          ‖uExpFactor H K q I (jstarSet a) I le_rfl s *
            (uTwoFactor H P I s * uOneFactor H I θ s)‖ₑ) =
          uLIntegral H K q I T P (jstarSet a) I le_rfl θ := by
        rw [uLIntegral_eq_uIntegrand]
        refine setLIntegral_congr_fun (measurableSet_simplexDelta I T) fun s hs ↦ ?_
        have hnn : 0 ≤ uIntegrand H K q I P (jstarSet a) I le_rfl θ s :=
          uIntegrand_nonneg H K q I P (jstarSet a) I le_rfl θ hs
        rw [uIntegrand_def, mul_assoc] at hnn ⊢
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
      dsimp only [HasFiniteIntegral]
      rw [hlint_eq]; exact hfin_L.lt_top
    have hint_lhs : IntegrableOn (fun s ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
        ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s|) (simplexDelta I T) volume :=
      integrableOn_simplexDelta_blockDeriv_prod hH0 (by linarith) hT a hS_last
        (fun _ hi _ hj hij ↦ hS_sep _ _ hi hj hij) hP
    have hmono := setIntegral_mono_on hint_lhs hint_rhs (measurableSet_simplexDelta I T)
      fun s hs ↦ by
        calc Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
                ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s|
            ≤ uExpFactor H K q I (jstarSet a) I le_rfl s *
                ((12 * (I : ℝ)) ^ P.card *
                  ∑ θ ∈ thetaSet P, uTwoFactor H P I s * uOneFactor H I θ s) :=
              mul_le_mul (hexp_le s hs)
                (prod_blockDeriv_fbmVarKernel_le hH0 hH1 a ha_sum ha_zero_or_pos ha_bd
                  hP hS_last hs)
                (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
                (uExpFactor_nonneg ..)
          _ = (12 * (I : ℝ)) ^ P.card * ∑ θ ∈ thetaSet P,
                uExpFactor H K q I (jstarSet a) I le_rfl s *
                  (uTwoFactor H P I s * uOneFactor H I θ s) := by
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun θ _ ↦ ?_
              ring
    have heq_sum : (∫ s in simplexDelta I T, (12 * (I : ℝ)) ^ P.card * ∑ θ ∈ thetaSet P,
        uExpFactor H K q I (jstarSet a) I le_rfl s * (uTwoFactor H P I s * uOneFactor H I θ s)) =
        (12 * (I : ℝ)) ^ P.card * ∑ θ ∈ thetaSet P, uIntegral H K q I T P (jstarSet a) θ := by
      rw [integral_const_mul]
      have h12_ne : (12 * (I : ℝ)) ^ P.card ≠ 0 := by
        rcases Nat.eq_zero_or_pos I with hI0 | hI_pos
        · have hS0 : S = ∅ := Finset.eq_empty_of_forall_notMem fun i _ ↦ Fin.elim0 (hI0 ▸ i)
          have hP0 : P = ∅ := Finset.mem_singleton.mp (by rwa [hS0, twoPartitions_empty] at hP)
          simp [hP0]
        · positivity
      rw [MeasureTheory.integral_finsetSum _ fun θ hθ ↦ ?_]
      · refine congrArg ((12 * (I : ℝ)) ^ P.card * ·) (Finset.sum_congr rfl fun θ _ ↦ ?_)
        rw [uIntegral_eq_uIntegrand]
        refine setIntegral_congr_fun (measurableSet_simplexDelta I T) fun s _ ↦ ?_
        rw [uIntegrand_def]; ring
      · have h1 := hint_rhs.const_mul ((12 * (I : ℝ)) ^ P.card)⁻¹
        have h2 : (fun s ↦ ((12 * (I : ℝ)) ^ P.card)⁻¹ *
            ((12 * (I : ℝ)) ^ P.card * ∑ θ' ∈ thetaSet P,
              uExpFactor H K q I (jstarSet a) I le_rfl s *
                (uTwoFactor H P I s * uOneFactor H I θ' s))) =
            fun s ↦ ∑ θ' ∈ thetaSet P,
              uExpFactor H K q I (jstarSet a) I le_rfl s *
                (uTwoFactor H P I s * uOneFactor H I θ' s) :=
          funext fun s ↦ inv_mul_cancel_left₀ h12_ne _
        rw [h2] at h1
        refine h1.mono' ?_
          (ae_restrict_of_forall_mem (measurableSet_simplexDelta I T) fun s hs ↦ ?_)
        · have hm : AEStronglyMeasurable (uIntegrand H K q I P (jstarSet a) I le_rfl θ)
              (volume.restrict (simplexDelta I T)) :=
            (measurable_uIntegrand H K q I P (jstarSet a) I le_rfl θ).aestronglyMeasurable
          exact hm.congr (Filter.Eventually.of_forall fun s ↦ by rw [uIntegrand_def, mul_assoc])
        · have hnn1 : 0 ≤ uExpFactor H K q I (jstarSet a) I le_rfl s *
              (uTwoFactor H P I s * uOneFactor H I θ s) :=
            mul_nonneg (uExpFactor_nonneg ..)
              (mul_nonneg (uTwoFactor_nonneg H P I hs) (uOneFactor_nonneg ..))
          rw [Real.norm_of_nonneg hnn1]
          exact Finset.single_le_sum
            (f := fun θ' ↦ uExpFactor H K q I (jstarSet a) I le_rfl s *
              (uTwoFactor H P I s * uOneFactor H I θ' s))
            (fun θ' _ ↦ mul_nonneg (uExpFactor_nonneg ..)
              (mul_nonneg (uTwoFactor_nonneg H P I hs) (uOneFactor_nonneg ..))) hθ
    have hsum_nn : 0 ≤ ∑ θ ∈ thetaSet P, uIntegral H K q I T P (jstarSet a) θ :=
      Finset.sum_nonneg fun θ _ ↦ by
        rw [uIntegral_eq_uIntegrand]
        exact setIntegral_nonneg (measurableSet_simplexDelta I T) fun s hs ↦
          uIntegrand_nonneg H K q I P (jstarSet a) I le_rfl θ hs
    calc (2 * Real.pi ^ 2) ^ P.card *
            (∫ s in simplexDelta I T,
              Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
                ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s|)
        ≤ (2 * Real.pi ^ 2) ^ P.card *
            ((12 * (I : ℝ)) ^ P.card * ∑ θ ∈ thetaSet P, uIntegral H K q I T P (jstarSet a) θ) :=
          mul_le_mul_of_nonneg_left (hmono.trans_eq heq_sum) (by positivity)
      _ ≤ (2 * Real.pi ^ 2) ^ (q ^ 2) *
            (24 ^ (q ^ 2) * ∑ θ ∈ thetaSet P, uIntegral H K q I T P (jstarSet a) θ) :=
          mul_le_mul hpi_pow (mul_le_mul_of_nonneg_right h12_pow hsum_nn)
            (by positivity) (by positivity)
      _ = B₀ ^ (q ^ 2) * ∑ θ ∈ thetaSet P, uIntegral H K q I T P (jstarSet a) θ := by
          dsimp only [B₀]; simp_rw [mul_pow]; ring
  have hT_exp := t_exp_sum_eq σ hε_rad
  have htwo_card : ((twoPartitions S).card : ℝ) ≤ 2 ^ (q ^ 2) := by
    exact_mod_cast card_twoPartitions_le_of_card_le hS_le_q
  have htheta_card : ∀ P : Finset (Finset (Fin I)), ((thetaSet P).card : ℝ) ≤ 9 ^ (q ^ 2) :=
    fun P ↦ by
    have hq_le_q2 : q ≤ q ^ 2 := by rw [sq]; exact Nat.le_mul_self q
    have h1 : (thetaSet P).card ≤ 3 ^ (2 * q) :=
      (card_thetaSet_le P).trans (Nat.pow_le_pow_right (by norm_num) hI_le_2q)
    rw [pow_mul, show (3 : ℕ) ^ 2 = 9 by norm_num] at h1
    exact_mod_cast h1.trans (Nat.pow_le_pow_right (by norm_num) hq_le_q2)
  have hsum_all : (∑ P ∈ twoPartitions S, (2 * Real.pi ^ 2) ^ P.card *
      ∫ s in simplexDelta I T,
        Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
          ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s|) ≤
      C ^ (q ^ 2) * T ^ (I - S.card) := by
    calc ∑ P ∈ twoPartitions S, (2 * Real.pi ^ 2) ^ P.card *
            ∫ s in simplexDelta I T,
              Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
                ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s|
        ≤ ∑ P ∈ twoPartitions S, B₀ ^ (q ^ 2) *
            ∑ θ ∈ thetaSet P, uIntegral H K q I T P (jstarSet a) θ :=
          Finset.sum_le_sum hpart_le
      _ ≤ ∑ _P ∈ twoPartitions S, B₀ ^ (q ^ 2) *
            (9 ^ (q ^ 2) * (uBoundConst H K ^ (q ^ 2) * T ^ (I - S.card))) := by
          refine Finset.sum_le_sum fun P hP ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ θ ∈ thetaSet P, uIntegral H K q I T P (jstarSet a) θ
              ≤ ∑ _θ ∈ thetaSet P, uBoundConst H K ^ (q ^ 2) * T ^ (I - S.card) :=
                Finset.sum_le_sum fun θ hθ ↦ uIntegral_le hH0 hH1 hK0 hK1 hq hI_le_2q hT hP
                  (jstarSet a) hθ hS_last hS_sep
                  (fun hI_pos ↦ nonZeroPos_Jstar_last α hI_pos)
                  (fun i hi ↦ nonZeroPos_Jstar_adj α hi)
            _ = ((thetaSet P).card : ℝ) * (uBoundConst H K ^ (q ^ 2) * T ^ (I - S.card)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 9 ^ (q ^ 2) * (uBoundConst H K ^ (q ^ 2) * T ^ (I - S.card)) :=
                mul_le_mul_of_nonneg_right (htheta_card P) (by positivity)
      _ = ((twoPartitions S).card : ℝ) * (B₀ ^ (q ^ 2) *
            (9 ^ (q ^ 2) * (uBoundConst H K ^ (q ^ 2) * T ^ (I - S.card)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ (q ^ 2) * (B₀ ^ (q ^ 2) *
            (9 ^ (q ^ 2) * (uBoundConst H K ^ (q ^ 2) * T ^ (I - S.card)))) :=
          mul_le_mul_of_nonneg_right htwo_card (by positivity)
      _ = C ^ (q ^ 2) * T ^ (I - S.card) := by
          dsimp only [C, B₀]; simp_rw [mul_pow]
          rw [show (18 : ℝ) = 2 * 9 by norm_num, mul_pow]; ring
  calc ‖sigmaOscIntegral T lam σ ε (fbmGaussianExp H (fun i ↦ some (ε i)))‖
      ≤ T ^ (2 * q - (J1 σ ∪ J2 σ).card - I) *
          ∑ P ∈ twoPartitions S, (2 * Real.pi ^ 2) ^ P.card *
            ∫ s in simplexDelta I T,
              Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
                ∏ B ∈ P, |blockDeriv (fbmVarKernel H a) B s| :=
        norm_sigmaOscIntegral_le_sum_twoPartitions hH0 (by linarith) hT hε_rad σ
    _ ≤ T ^ (2 * q - (J1 σ ∪ J2 σ).card - I) * (C ^ (q ^ 2) * T ^ (I - S.card)) :=
        mul_le_mul_of_nonneg_left hsum_all (pow_nonneg hT.le _)
    _ = C ^ (q ^ 2) * (T ^ (2 * q - (J1 σ ∪ J2 σ).card - I) * T ^ (I - S.card)) := by ring
    _ = C ^ (q ^ 2) * T ^ q := by rw [← pow_add, hT_exp]

private lemma lintegral_Ioo_exp_neg_mul_le {a T c : ℝ} (hc : 0 < c) :
    (∫⁻ t in Set.Ioo a T, ENNReal.ofReal (Real.exp (-c * (t - a)))) ≤ ENNReal.ofReal c⁻¹ := by
  by_cases haT : a ≤ T
  · have hexp_one : expIntegralConst (1 / 2) = 1 := by
      rw [expIntegralConst_def]
      have hint : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi (0 : ℝ)) := by
        simpa [Real.rpow_zero, Real.rpow_one, neg_mul] using
          integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (b := 1)
            (by norm_num) zero_lt_one zero_lt_one
      have htend : Filter.Tendsto (fun u : ℝ ↦ -Real.exp (-u)) Filter.atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).neg
      have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun x _ ↦ (((hasDerivAt_neg x).exp).neg).congr_deriv (by ring)) hint htend
      have heq : (fun u : ℝ ↦ Real.exp (-u ^ (2 * (1 / 2 : ℝ)))) = fun u ↦ Real.exp (-u) := by
        ext u; simp
      rw [heq, hval]; simp
    have hle := lintegral_Ioo_exp_sub_rpow_le (H := 1 / 2) haT (by norm_num) hc
    rw [hexp_one, one_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one,
      Real.rpow_neg_one] at hle
    simp_rw [Real.rpow_one] at hle; exact hle
  · push Not at haT
    simp [Set.Ioo_eq_empty (not_lt.mpr haT.le)]

private lemma uLIntegral_half_empty_le {K T : ℝ} (hK0 : 0 < K) (hK1 : K ≤ 1)
    {q I : ℕ} (_hq : 1 ≤ q) (hT : 0 < T) (Jstar : Finset (Fin I)) :
    uLIntegral (1 / 2) K q I T ∅ Jstar I le_rfl (fun _ ↦ 0) ≤
      ENNReal.ofReal ((K⁻¹ ^ q) ^ Jstar.card * T ^ (I - Jstar.card)) := by
  let M : ℝ := K⁻¹ ^ q
  have hK_pow_pos : 0 < K ^ q := pow_pos hK0 q
  have hM1 : 1 ≤ M := one_le_pow₀ ((one_le_inv₀ hK0).mpr hK1)
  have hsimp : ∀ (m : ℕ) (hm : m ≤ I) (v : Fin m → ℝ),
      uIntegrand (1 / 2) K q I ∅ Jstar m hm (fun _ ↦ 0) v =
        uExpFactor (1 / 2) K q I Jstar m hm v := fun _ _ _ ↦ by
    simp [uIntegrand_def, uTwoFactor_def, uOneFactor_def]
  have h_ind : ∀ (n : ℕ) (hn : n ≤ I),
      uLIntegral (1 / 2) K q I T ∅ Jstar n hn (fun _ ↦ 0) ≤
        ENNReal.ofReal (M ^ (Jstar.filter (·.1 < n)).card *
          T ^ (n - (Jstar.filter (·.1 < n)).card)) := by
    intro n; induction n with
    | zero =>
      intro hn
      have h0 : Jstar.filter (·.1 < 0) = ∅ := by ext x; simp
      rw [h0, Finset.card_empty, pow_zero, Nat.sub_zero, pow_zero, mul_one, ENNReal.ofReal_one,
        uLIntegral_zero]
    | succ n ih =>
      intro hn1
      have hn : n ≤ I := Nat.le_of_succ_le hn1
      let nIdx : Fin I := ⟨n, hn1⟩
      let Jn := Jstar.filter (·.1 < n)
      let Jn1 := Jstar.filter (·.1 < n + 1)
      have hJn_le : Jn.card ≤ n := (Finset.card_le_card_of_injOn Fin.val
        (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
        fun _ _ _ _ ↦ Fin.ext).trans_eq (Finset.card_range n)
      have hC_nn : 0 ≤ (if nIdx ∈ Jstar then M else T) := by
        split_ifs; exacts [zero_le_one.trans hM1, hT.le]
      have hstep := uLIntegral_snoc_mono (H := 1 / 2) (K := K) q I T
        (if nIdx ∈ Jstar then M else T) hC_nn ∅ Jstar n hn1 (fun _ ↦ 0) (fun _ ↦ 0)
        fun w hw ↦ by
          have hnn_w : 0 ≤ uIntegrand (1 / 2) K q I ∅ Jstar n hn (fun _ ↦ 0) w :=
            uIntegrand_nonneg (1 / 2) K q I ∅ Jstar n hn (fun _ ↦ 0) hw
          let g : ℝ → ℝ := fun t ↦ if nIdx ∈ Jstar then
            Real.exp (-K ^ q * (t - simplexLower n w) ^ (2 * (1 / 2 : ℝ))) else 1
          have hfactor : ∀ t ∈ Set.Ioo (simplexLower n w) T,
              ENNReal.ofReal (uIntegrand (1 / 2) K q I ∅ Jstar (n + 1) hn1 (fun _ ↦ 0)
                (Fin.snoc w t)) ≤
              ENNReal.ofReal (uIntegrand (1 / 2) K q I ∅ Jstar n hn (fun _ ↦ 0) w) *
                ENNReal.ofReal (g t) := fun t _ ↦ by
            rw [← ENNReal.ofReal_mul hnn_w]
            exact ENNReal.ofReal_le_ofReal (by rw [hsimp, hsimp, uExpFactor_snoc])
          calc (∫⁻ t in Set.Ioo (simplexLower n w) T,
                  ENNReal.ofReal (uIntegrand (1 / 2) K q I ∅ Jstar (n + 1) hn1
                    (fun _ ↦ 0) (Fin.snoc w t)))
              ≤ ∫⁻ t in Set.Ioo (simplexLower n w) T,
                  ENNReal.ofReal (uIntegrand (1 / 2) K q I ∅ Jstar n hn (fun _ ↦ 0) w) *
                    ENNReal.ofReal (g t) := setLIntegral_mono' measurableSet_Ioo hfactor
            _ = ENNReal.ofReal (uIntegrand (1 / 2) K q I ∅ Jstar n hn (fun _ ↦ 0) w) *
                  ∫⁻ t in Set.Ioo (simplexLower n w) T, ENNReal.ofReal (g t) :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ ENNReal.ofReal (uIntegrand (1 / 2) K q I ∅ Jstar n hn (fun _ ↦ 0) w) *
                  ENNReal.ofReal (if nIdx ∈ Jstar then M else T) := by
                gcongr; dsimp only [g]
                have ha0 : 0 ≤ simplexLower n w := simplexLower_nonneg hw
                by_cases hnJ : nIdx ∈ Jstar
                · simp only [hnJ, ↓reduceIte, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
                  exact (lintegral_Ioo_exp_neg_mul_le hK_pow_pos).trans_eq (by simp [M, inv_pow])
                · simp only [hnJ, ↓reduceIte]; simpa using lintegral_one_Ioo_le ha0
            _ = ENNReal.ofReal ((if nIdx ∈ Jstar then M else T) *
                  uIntegrand (1 / 2) K q I ∅ Jstar n hn (fun _ ↦ 0) w) := by
                rw [mul_comm, ← ENNReal.ofReal_mul hC_nn]
      by_cases hnJ : nIdx ∈ Jstar
      · have hJn1_eq : Jn1 = insert nIdx Jn := by
          ext x; simp only [Jn1, Jn, Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hJ, hl⟩ ↦ if hx : x.1 = n then Or.inl (Fin.ext hx) else Or.inr ⟨hJ, by omega⟩,
            fun h ↦ h.elim (· ▸ ⟨hnJ, Nat.lt_succ_self n⟩) fun ⟨hJ, hl⟩ ↦ ⟨hJ,
              Nat.lt_succ_of_lt hl⟩⟩
        simp only [hnJ, ↓reduceIte] at hstep
        refine hstep.trans ((mul_le_mul' le_rfl (ih hn)).trans_eq ?_)
        rw [← ENNReal.ofReal_mul (zero_le_one.trans hM1),
          show Jstar.filter (·.1 < n + 1) = insert nIdx Jn from hJn1_eq,
          Finset.card_insert_of_notMem (by simp [Jn, nIdx]), Nat.succ_sub_succ, pow_succ]
        dsimp only [Jn]; ring_nf
      · have hJn1_eq : Jn1 = Jn := by
          ext x; simp only [Jn1, Jn, Finset.mem_filter]
          exact ⟨fun ⟨hJ, hl⟩ ↦ ⟨hJ, by_contra fun hg ↦
            hnJ ((Fin.ext (by dsimp [nIdx]; omega) : x = nIdx) ▸ hJ)⟩,
            fun ⟨hJ, hl⟩ ↦ ⟨hJ, Nat.lt_succ_of_lt hl⟩⟩
        simp only [hnJ, ↓reduceIte] at hstep
        refine hstep.trans ((mul_le_mul' le_rfl (ih hn)).trans_eq ?_)
        rw [← ENNReal.ofReal_mul hT.le, show Jstar.filter (·.1 < n + 1) = Jn from hJn1_eq,
          Nat.sub_add_comm hJn_le, pow_succ]
        dsimp only [Jn]; ring_nf
  have htop := h_ind I le_rfl
  have hJI : Jstar.filter (·.1 < I) = Jstar := by ext x; simp
  rwa [hJI] at htop

private lemma uIntegral_half_empty_le {K T : ℝ} (hK0 : 0 < K) (hK1 : K ≤ 1)
    {q I : ℕ} (hq : 1 ≤ q) (hT : 0 < T) (Jstar : Finset (Fin I)) :
    uIntegral (1 / 2) K q I T ∅ Jstar (fun _ ↦ 0) ≤
      (K⁻¹ ^ q) ^ Jstar.card * T ^ (I - Jstar.card) :=
  (uIntegral_le_uLIntegral_toReal ..).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) (uLIntegral_half_empty_le hK0 hK1 hq hT Jstar))

/-- **Standard Brownian motion (`H = 1 / 2`) oscillatory integral bound**: at `H = 1 / 2`, all
second partial derivatives of `fbmVarKernel (1 / 2) a` vanish and first partial derivatives are
uniformly bounded by `12 * I`, giving `‖sigmaOscIntegral T lam σ ε (fbmGaussianExp (1/2) ε)‖ ≤
  C ^ (q ^ 2) * T ^ q` for all `ε ∈ rademacherZeroSum q`. -/
theorem norm_sigmaOscIntegral_half_le_pow_q_sq :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {q : ℕ}, 1 ≤ q → ∀ {T : ℝ}, 0 < T → ∀ (_lam : ℝ)
        {ε : Fin (2 * q) → ℤ}, ε ∈ rademacherZeroSum q → ∀ (σ : SigmaChoice q),
        ‖sigmaOscIntegral T _lam σ ε (fbmGaussianExp (1 / 2) (fun i ↦ some (ε i)))‖ ≤
          C ^ (q ^ 2) * T ^ q := by
  obtain ⟨C₀, hC₀_pos, hC₀_le, hSLND⟩ :=
    fbmCov_strongLocalNondeterminism (H := 1 / 2) (by norm_num) (by norm_num)
  let K : ℝ := (1 / 2 : ℝ) * C₀ ^ 2
  have hK0 : 0 < K := by positivity
  have hK1 : K ≤ 1 := by
    have : C₀ ^ 2 ≤ 1 := pow_le_one₀ hC₀_pos.le hC₀_le; dsimp only [K]; linarith
  let B₀ : ℝ := 24 * (2 * Real.pi ^ 2)
  have hB₀1 : 1 ≤ B₀ := by dsimp only [B₀]; nlinarith [Real.two_le_pi]
  let C : ℝ := B₀ * K⁻¹
  have hK_inv1 : 1 ≤ K⁻¹ := (one_le_inv₀ hK0).mpr hK1
  have hC1 : 1 ≤ C := by dsimp only [C]; nlinarith
  refine ⟨C, hC1, fun {q} hq {T} hT lam {ε} hε σ ↦ ?_⟩
  have hε_rad : ε ∈ rademacherSet (2 * q) :=
    mem_rademacherSet_iff.mpr (mem_rademacherZeroSum_iff.mp hε).1
  let α := applySigmaSigns σ ε
  let I : ℕ := (nonZeroPositions α).card
  let a : Fin I → ℝ := fun i ↦ (nonZeroCoeffs α i : ℝ)
  let S : Finset (Fin I) := sigmaDiffSet σ ε
  have hI_le_2q : I ≤ 2 * q := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hS_card : S.card = (J3 σ).card := card_sigmaDiffSet σ hε_rad
  have hS_le_q : S.card ≤ q := hS_card ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
  have hS_last : ∀ i ∈ S, i.1 + 1 < I := fun i hi ↦ by
    obtain ⟨j, hj, _⟩ := mem_sigmaDiffSet_iff.mp hi
    exact (nonZeroPos_last_not_diff hε_rad (Fin.pos j) ⟨j, hj⟩).2 i hi
  have hS_sep : ∀ i j : Fin I, i ∈ S → j ∈ S → i < j → i.1 + 1 < j.1 := fun _ _ hi hj hij ↦
    nonZeroPos_diff_sep hε_rad hi hj hij
  have ha_sum : |∑ i, a i| ≤ 1 := abs_sum_nonZeroCoeffs_le_one σ hε
  have ha_bd : ∀ i, |a i| ≤ 3 := abs_nonZeroCoeffs_le_three σ hε_rad
  have hmax_le : maxAbsCoeff a ≤ 3 := (maxAbsCoeff_le_iff (by norm_num)).mpr ha_bd
  have hexp_le : ∀ s ∈ simplexDelta I T,
      Real.exp (2 * Real.pi ^ 2 * fbmVarKernel (1 / 2) a s) ≤
        uExpFactor (1 / 2) K q I (jstarSet a) I le_rfl s := fun s hs ↦ by
    have hα_nz : ∀ i : Fin I, (fun k : Fin I ↦ α (nonZeroEmb α k)) i ≠ none ∧
        (fun k : Fin I ↦ α (nonZeroEmb α k)) i ≠ some 0 := fun i ↦ by
      obtain ⟨z, hz, hzne⟩ := mem_nonZeroPositions_iff.mp (nonZeroEmb_mem α i)
      exact ⟨by simp [hz], fun h0 ↦ hzne (Option.some.inj (hz.symm.trans h0))⟩
    dsimp only [K]
    simpa [a, nonZeroCoeffs_apply] using
      exp_fbmVarKernel_le_uExpFactor (by norm_num) hC₀_pos hC₀_le hSLND hq hI_le_2q hα_nz hs
  let φ : S → Fin I := fun x ↦
    if x.1 ∈ jstarSet a then x.1 else ⟨x.1.1 + 1, hS_last x.1 x.2⟩
  have hφ_mem : ∀ x : S, φ x ∈ jstarSet a := fun x ↦ by
    dsimp only [φ]; split_ifs with h
    · exact h
    · exact (nonZeroPos_Jstar_adj α (hS_last x.1 x.2)).resolve_left h
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    by_contra hne
    have hval_ne : x.1.1 ≠ y.1.1 := fun hv ↦ hne (Subtype.ext (Fin.ext hv))
    have hsep := hS_sep x.1 y.1 x.2 y.2
    have hsep' := hS_sep y.1 x.1 y.2 x.2
    dsimp only [φ] at hxy
    split_ifs at hxy <;> simp only [Fin.ext_iff] at hxy <;> omega
  let A : Finset (Fin I) := Finset.univ.image φ
  have hA_sub : A ⊆ jstarSet a := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩; exact hφ_mem x
  have hA_card : A.card = S.card :=
    (Finset.card_image_of_injective _ hφ_inj).trans (Fintype.card_coe S)
  let P_sing : Finset (Finset (Fin I)) := S.image fun i ↦ {i}
  have hP_sing_mem : P_sing ∈ twoPartitions S := by
    rw [mem_twoPartitions_iff]
    refine ⟨fun B hB ↦ ?_, fun B₁ h1 B₂ h2 hne ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩; exact Or.inl (Finset.card_singleton i)
    · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
      exact Finset.disjoint_singleton.mpr fun hij ↦ hne (hij ▸ rfl)
    · ext x; simp [P_sing]
  have hother_zero : ∀ P ∈ twoPartitions S, P ≠ P_sing →
      (2 * Real.pi ^ 2) ^ P.card *
        ∫ s in simplexDelta I T,
          Real.exp (2 * Real.pi ^ 2 * fbmVarKernel (1 / 2) a s) *
            ∏ B ∈ P, |blockDeriv (fbmVarKernel (1 / 2) a) B s| = 0 := by
    intro P hP hne
    have hex2 : ∃ B ∈ P, B.card = 2 := by
      by_contra hno2
      have hall1 : ∀ B ∈ P, B.card = 1 := fun B hB ↦
        ((mem_twoPartitions_iff.mp hP).1 B hB).resolve_right fun hc2 ↦ hno2 ⟨B, hB, hc2⟩
      apply hne; ext B; refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (hall1 B hB)
        have hxS : x ∈ S := (mem_twoPartitions_iff.mp hP).2.2 ▸
          Finset.mem_biUnion.mpr ⟨{x}, hB, Finset.mem_singleton_self x⟩
        exact Finset.mem_image.mpr ⟨x, hxS, rfl⟩
      · rcases Finset.mem_image.mp hB with ⟨x, hxS, rfl⟩
        have hxU : x ∈ P.biUnion id := (mem_twoPartitions_iff.mp hP).2.2.symm ▸ hxS
        obtain ⟨B', hB'P, hxB'⟩ := Finset.mem_biUnion.mp hxU
        obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp (hall1 B' hB'P)
        rw [Finset.mem_singleton.mp hxB']; exact hB'P
    obtain ⟨B₀', hB₀'P, hB₀'c⟩ := hex2
    obtain ⟨j, i, hji, rfl⟩ := Finset.card_eq_two.mp hB₀'c
    have hzero_int : ∀ s ∈ simplexDelta I T,
        Real.exp (2 * Real.pi ^ 2 * fbmVarKernel (1 / 2) a s) *
          ∏ B ∈ P, |blockDeriv (fbmVarKernel (1 / 2) a) B s| = 0 := fun s hs ↦ by
      have hs_pos := simplexDelta_subset_positiveSimplex hs
      have hblock0 : blockDeriv (fbmVarKernel (1 / 2) a) {j, i} s = 0 := by
        rcases lt_trichotomy j i with hlt | rfl | hgt
        · rw [blockDeriv_pair_lt _ hlt]
          exact partialDeriv2_fbmVarKernel_half_eq_zero a hs_pos j i
        · exact False.elim (hji rfl)
        · rw [Finset.pair_comm, blockDeriv_pair_lt _ hgt]
          exact partialDeriv2_fbmVarKernel_half_eq_zero a hs_pos i j
      have hprod0 : (∏ B ∈ P, |blockDeriv (fbmVarKernel (1 / 2) a) B s|) = 0 :=
        Finset.prod_eq_zero hB₀'P (by simpa [one_div] using hblock0)
      rw [hprod0, mul_zero]
    rw [setIntegral_eq_zero_of_forall_eq_zero hzero_int, mul_zero]
  have h12I_le : (12 * (I : ℝ)) ^ S.card ≤ 24 ^ (q ^ 2) :=
    twelve_mul_card_pow_le hq hI_le_2q hS_le_q
  have hsum_P : (∑ P ∈ twoPartitions S, (2 * Real.pi ^ 2) ^ P.card *
      ∫ s in simplexDelta I T,
        Real.exp (2 * Real.pi ^ 2 * fbmVarKernel (1 / 2) a s) *
          ∏ B ∈ P, |blockDeriv (fbmVarKernel (1 / 2) a) B s|) ≤
      C ^ (q ^ 2) * T ^ (I - S.card) := by
    rw [Finset.sum_eq_single P_sing (fun P hP hne ↦ hother_zero P hP hne)
      (fun hnot ↦ absurd hP_sing_mem hnot)]
    have hP_card : P_sing.card = S.card :=
      Finset.card_image_of_injective S fun _ _ h ↦ Finset.singleton_injective h
    have hint_lhs : IntegrableOn (fun s ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernel (1 / 2) a s) *
        ∏ B ∈ P_sing, |blockDeriv (fbmVarKernel (1 / 2) a) B s|) (simplexDelta I T) volume :=
      integrableOn_simplexDelta_blockDeriv_prod (by norm_num) (by norm_num) hT a hS_last
        (fun _ hi _ hj hij ↦ hS_sep _ _ hi hj hij) hP_sing_mem
    have hint_rhs : IntegrableOn (fun s ↦ (12 * (I : ℝ)) ^ S.card *
        uIntegrand (1 / 2) K q I ∅ A I le_rfl (fun _ ↦ 0) s) (simplexDelta I T) volume := by
      refine (Integrable.const_mul ?_ _)
      have hfin_L : uLIntegral (1 / 2) K q I T ∅ A I le_rfl (fun _ ↦ 0) ≠ ⊤ :=
        ((uLIntegral_half_empty_le hK0 hK1 hq hT A).trans_lt ENNReal.ofReal_lt_top).ne
      refine ⟨(measurable_uIntegrand ..).aestronglyMeasurable, ?_⟩
      have hlint_eq : (∫⁻ s in simplexDelta I T,
          ‖uIntegrand (1 / 2) K q I ∅ A I le_rfl (fun _ ↦ 0) s‖ₑ) =
          uLIntegral (1 / 2) K q I T ∅ A I le_rfl (fun _ ↦ 0) := by
        rw [uLIntegral_eq_uIntegrand]
        refine setLIntegral_congr_fun (measurableSet_simplexDelta I T) fun s hs ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (uIntegrand_nonneg (1 / 2) K q I ∅ A I le_rfl (fun _ ↦ 0) hs)]
      dsimp only [HasFiniteIntegral]
      rw [hlint_eq]; exact hfin_L.lt_top
    have hmono := setIntegral_mono_on hint_lhs hint_rhs (measurableSet_simplexDelta I T)
      fun s hs ↦ by
        have hs_mem := mem_simplexDelta_iff.mp hs
        have hgap_nn : ∀ k : Fin I, 0 ≤ s k - prevCoord s k := fun k ↦ by
          rw [prevCoord_def]; split_ifs with hk
          · exact sub_nonneg.mpr (hs_mem.2.2 (Fin.mk_lt_mk.mpr (by omega))).le
          · rw [sub_zero]; exact (hs_mem.1 k).le
        have hexp_sub : uExpFactor (1 / 2) K q I (jstarSet a) I le_rfl s ≤
            uExpFactor (1 / 2) K q I A I le_rfl s := by
          rw [uExpFactor_def, uExpFactor_def, Real.exp_le_exp]
          have hsub : Finset.univ.filter
                (fun i : Fin I ↦ (⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩ : Fin I) ∈ A) ⊆
              Finset.univ.filter
                (fun i : Fin I ↦ (⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩ : Fin I) ∈ jstarSet a) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hA_sub hi
          have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun r : Fin I ↦ (s r - prevCoord s r) ^ (2 * (1 / 2 : ℝ))) hsub
            fun r _ _ ↦ Real.rpow_nonneg (hgap_nn r) _
          have := mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hK0.le q)
          linarith
        have hprod12 : (∏ B ∈ P_sing, |blockDeriv (fbmVarKernel (1 / 2) a) B s|) ≤
            (12 * (I : ℝ)) ^ S.card := by
          rw [← hP_card, ← Finset.prod_const]
          refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun B hB ↦ ?_
          rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩
          rw [blockDeriv_singleton]
          exact abs_partialDeriv_fbmVarKernel_half_le_twelve ha_sum hmax_le
            (simplexDelta_subset_positiveSimplex hs) i
        have hu_eq : uIntegrand (1 / 2) K q I ∅ A I le_rfl (fun _ ↦ 0) s =
            uExpFactor (1 / 2) K q I A I le_rfl s := by
          rw [uIntegrand_def, uTwoFactor_def, uOneFactor_def]
          simp [mul_one]
        rw [hu_eq]
        calc Real.exp (2 * Real.pi ^ 2 * fbmVarKernel (1 / 2) a s) *
                ∏ B ∈ P_sing, |blockDeriv (fbmVarKernel (1 / 2) a) B s|
            ≤ uExpFactor (1 / 2) K q I A I le_rfl s * (12 * (I : ℝ)) ^ S.card :=
              mul_le_mul ((hexp_le s hs).trans hexp_sub) hprod12
                (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (uExpFactor_nonneg ..)
          _ = (12 * (I : ℝ)) ^ S.card * uExpFactor (1 / 2) K q I A I le_rfl s := mul_comm _ _
    have hq_le_q2 : q ≤ q ^ 2 := by rw [sq]; exact Nat.le_mul_self q
    have hpi_ge1 : (1 : ℝ) ≤ 2 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    have hpi_pow : (2 * Real.pi ^ 2) ^ S.card ≤ (2 * Real.pi ^ 2) ^ (q ^ 2) :=
      pow_le_pow_right₀ hpi_ge1 (hS_le_q.trans hq_le_q2)
    have hu_nn : 0 ≤ uIntegral (1 / 2) K q I T ∅ A (fun _ ↦ 0) := by
      rw [uIntegral_eq_uIntegrand]
      exact setIntegral_nonneg (measurableSet_simplexDelta I T) fun s hs ↦
        uIntegrand_nonneg (1 / 2) K q I ∅ A I le_rfl (fun _ ↦ 0) hs
    calc (2 * Real.pi ^ 2) ^ P_sing.card *
            ∫ s in simplexDelta I T,
              Real.exp (2 * Real.pi ^ 2 * fbmVarKernel (1 / 2) a s) *
                ∏ B ∈ P_sing, |blockDeriv (fbmVarKernel (1 / 2) a) B s|
        ≤ (2 * Real.pi ^ 2) ^ S.card *
            ((12 * (I : ℝ)) ^ S.card * uIntegral (1 / 2) K q I T ∅ A (fun _ ↦ 0)) := by
          rw [hP_card, uIntegral_eq_uIntegrand]
          conv_rhs => rw [← integral_const_mul]
          exact mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ (2 * Real.pi ^ 2) ^ (q ^ 2) *
            (24 ^ (q ^ 2) * uIntegral (1 / 2) K q I T ∅ A (fun _ ↦ 0)) :=
          mul_le_mul hpi_pow (mul_le_mul_of_nonneg_right h12I_le hu_nn)
            (by positivity) (by positivity)
      _ ≤ (2 * Real.pi ^ 2) ^ (q ^ 2) *
            (24 ^ (q ^ 2) * ((K⁻¹ ^ q) ^ A.card * T ^ (I - A.card))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (uIntegral_half_empty_le hK0 hK1 hq hT A) (by positivity)) (by positivity)
      _ = B₀ ^ (q ^ 2) * ((K⁻¹ ^ q) ^ S.card * T ^ (I - S.card)) := by
          rw [hA_card]; dsimp only [B₀]; simp_rw [mul_pow]; ring
      _ ≤ B₀ ^ (q ^ 2) * ((K⁻¹ ^ q) ^ q * T ^ (I - S.card)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ hK_inv1) hS_le_q)
              (pow_nonneg hT.le _))
            (by positivity)
      _ = C ^ (q ^ 2) * T ^ (I - S.card) := by
          rw [← pow_mul, ← sq]; dsimp only [C, B₀]; simp_rw [mul_pow]; ring
  have hT_exp := t_exp_sum_eq σ hε_rad
  calc ‖sigmaOscIntegral T lam σ ε (fbmGaussianExp (1 / 2) (fun i ↦ some (ε i)))‖
      ≤ T ^ (2 * q - (J1 σ ∪ J2 σ).card - I) *
          ∑ P ∈ twoPartitions S, (2 * Real.pi ^ 2) ^ P.card *
            ∫ s in simplexDelta I T,
              Real.exp (2 * Real.pi ^ 2 * fbmVarKernel (1 / 2) a s) *
                ∏ B ∈ P, |blockDeriv (fbmVarKernel (1 / 2) a) B s| :=
        norm_sigmaOscIntegral_le_sum_twoPartitions (by norm_num) (by norm_num) hT hε_rad σ
    _ ≤ T ^ (2 * q - (J1 σ ∪ J2 σ).card - I) * (C ^ (q ^ 2) * T ^ (I - S.card)) :=
        mul_le_mul_of_nonneg_left hsum_P (pow_nonneg hT.le _)
    _ = C ^ (q ^ 2) * (T ^ (2 * q - (J1 σ ∪ J2 σ).card - I) * T ^ (I - S.card)) := by ring
    _ = C ^ (q ^ 2) * T ^ q := by rw [← pow_add, hT_exp]

end OscillatoryIntegralBounds

/-! ### 3. Horizontal `2q`-Moment Bounds (`E:horizontal`) and Main Theorems (`th:main`) -/

section HorizontalMomentsAndMain

private lemma norm_graphFourier_zero_le {B : ℝ≥0 → ℝ}
    (hB : AEMeasurable (fun t : ℝ ↦ B t.toNNReal) (volume.restrict (Set.Icc (0 : ℝ) 1)))
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ≠ 0) :
    ‖graphFourier B ξ₁ 0‖ ≤ (Real.pi * |ξ₁|)⁻¹ := by
  rw [graphFourier_eq_integral hB ξ₁ 0]
  simp only [zero_mul, add_zero]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let c : ℂ := -((2 * Real.pi * ξ₁ : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ₁))) Complex.I_ne_zero
  have heq : (∫ t in (0 : ℝ)..1, Complex.exp (-((2 * Real.pi * (ξ₁ * t) : ℝ) : ℂ) * Complex.I)) =
      (Complex.exp c - 1) / c := by
    have hfun : (fun t : ℝ ↦ Complex.exp (-((2 * Real.pi * (ξ₁ * t) : ℝ) : ℂ) * Complex.I)) =
        fun t : ℝ ↦ Complex.exp (c * t) := funext fun t ↦ by
      dsimp only [c]; congr 1; push_cast; ring
    rw [hfun, integral_exp_mul_complex hc]
    simp
  rw [heq, norm_div]
  have hnum : ‖Complex.exp c - 1‖ ≤ 2 := by
    calc ‖Complex.exp c - 1‖
        ≤ ‖Complex.exp c‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by
          dsimp only [c]
          rw [show -((2 * Real.pi * ξ₁ : ℝ) : ℂ) * Complex.I =
              ((-(2 * Real.pi * ξ₁) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, norm_one]
      _ = 2 := by norm_num
  have hden : ‖c‖ = 2 * Real.pi * |ξ₁| := by
    dsimp only [c]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
  rw [hden]
  calc ‖Complex.exp c - 1‖ / (2 * Real.pi * |ξ₁|)
      ≤ 2 / (2 * Real.pi * |ξ₁|) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = (Real.pi * |ξ₁|)⁻¹ := by field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hξ₁]

/-- **Uniform horizontal `2q`-moment bound (`E:horizontal`)**: for every `0 < H ≤ 1 / 2`, every
continuous fractional Brownian motion `B` with Hurst parameter `H`, and every `1 ≤ q`, there exists
`C > 0` such that `∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₁| ^ (-(q : ℝ))`
uniformly for all `ξ₁ ≠ 0` and all `ξ₂ : ℝ` (including `ξ₂ = 0`). -/
theorem moment_graphFourier_horizontal_le
    {Ω : Type*} [MeasurableSpace Ω] {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2)
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsFractionalBrownianMotion H B P)
    (hB_cont : ∀ ω, Continuous (B · ω)) {q : ℕ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ξ₁ ξ₂ : ℝ), ξ₁ ≠ 0 →
        ∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₁| ^ (-(q : ℝ)) := by
  have hprob : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨C_ibp, hC_ibp1, h_ibp⟩ : ∃ C : ℝ, 1 ≤ C ∧
      ∀ {T : ℝ} (hT : 0 < T) (lam : ℝ)
        {ε : Fin (2 * q) → ℤ} (hε : ε ∈ rademacherZeroSum q) (σ : SigmaChoice q),
        ‖sigmaOscIntegral T lam σ ε (fbmGaussianExp H (fun i ↦ some (ε i)))‖ ≤
          C ^ (q ^ 2) * T ^ q := by
    rcases lt_or_eq_of_le hH1 with hlt | rfl
    · obtain ⟨C, hC1, hb⟩ := norm_sigmaOscIntegral_le_pow_q_sq hH0 hlt
      exact ⟨C, hC1, fun {T} hT lam {ε} hε σ ↦ hb hq hT lam hε σ⟩
    · obtain ⟨C, hC1, hb⟩ := norm_sigmaOscIntegral_half_le_pow_q_sq
      exact ⟨C, hC1, fun {T} hT lam {ε} hε σ ↦ hb hq hT lam hε σ⟩
  let C_nz : ℝ := ((q.factorial : ℝ) ^ 2) * ((rademacherZeroSum q).card : ℝ) *
    ((1 / (2 * Real.pi)) ^ q) * ((3 : ℝ) ^ q) * C_ibp ^ (q ^ 2)
  let C_z : ℝ := max 1 (Real.pi⁻¹ ^ (2 * q))
  let C : ℝ := max C_nz C_z
  have hC_pos : 0 < C := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (le_max_right _ _)
  refine ⟨C, hC_pos, fun ξ₁ ξ₂ hξ₁ ↦ ?_⟩
  have hξ₁_pos : 0 < |ξ₁| := abs_pos.mpr hξ₁
  by_cases hξ₂ : ξ₂ = 0
  · subst hξ₂
    have hpw : ∀ ω : Ω, ‖graphFourier (B · ω) ξ₁ 0‖ ^ (2 * q) ≤ C_z * |ξ₁| ^ (-(q : ℝ)) := by
      intro ω
      have hae : AEMeasurable (fun t : ℝ ↦ B t.toNNReal ω) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
        ((hB_cont ω).comp continuous_real_toNNReal).aemeasurable
      by_cases hge1 : 1 ≤ |ξ₁|
      · have h1 := norm_graphFourier_zero_le (B := fun t ↦ B t ω) hae hξ₁
        have h2 : ‖graphFourier (B · ω) ξ₁ 0‖ ^ (2 * q) ≤ (Real.pi * |ξ₁|)⁻¹ ^ (2 * q) :=
          pow_le_pow_left₀ (norm_nonneg _) h1 (2 * q)
        have h3 : (Real.pi * |ξ₁|)⁻¹ ^ (2 * q) = Real.pi⁻¹ ^ (2 * q) * (|ξ₁|⁻¹) ^ (2 * q) := by
          rw [mul_inv, mul_pow]
        have h4 : (|ξ₁|⁻¹) ^ (2 * q) ≤ (|ξ₁|⁻¹) ^ q :=
          pow_le_pow_of_le_one (inv_nonneg.mpr hξ₁_pos.le)
            ((inv_le_one₀ hξ₁_pos).mpr hge1) (by omega)
        have h5 : (|ξ₁|⁻¹) ^ q = |ξ₁| ^ (-(q : ℝ)) := by
          rw [← Real.rpow_natCast, Real.inv_rpow hξ₁_pos.le, ← Real.rpow_neg hξ₁_pos.le]
        calc ‖graphFourier (B · ω) ξ₁ 0‖ ^ (2 * q)
            ≤ Real.pi⁻¹ ^ (2 * q) * (|ξ₁|⁻¹) ^ (2 * q) := h2.trans_eq h3
          _ ≤ Real.pi⁻¹ ^ (2 * q) * |ξ₁| ^ (-(q : ℝ)) :=
              mul_le_mul_of_nonneg_left (h4.trans_eq h5) (by positivity)
          _ ≤ C_z * |ξ₁| ^ (-(q : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hξ₁_pos.le _)
      · push Not at hge1
        have h1 : ‖graphFourier (B · ω) ξ₁ 0‖ ^ (2 * q) ≤ 1 :=
          pow_le_one₀ (norm_nonneg _) (norm_graphFourier_le_one _ _ _)
        have h2 : (1 : ℝ) ≤ |ξ₁| ^ (-(q : ℝ)) := by
          rw [Real.rpow_neg hξ₁_pos.le, Real.rpow_natCast]
          exact (one_le_inv₀ (pow_pos hξ₁_pos q)).mpr (pow_le_one₀ hξ₁_pos.le hge1.le)
        calc ‖graphFourier (B · ω) ξ₁ 0‖ ^ (2 * q)
            ≤ 1 := h1
          _ ≤ 1 * |ξ₁| ^ (-(q : ℝ)) := by linarith
          _ ≤ C_z * |ξ₁| ^ (-(q : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hξ₁_pos.le _)
    have hint_bd : Integrable (fun ω : Ω ↦ ‖graphFourier (B · ω) ξ₁ 0‖ ^ (2 * q)) P := by
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
      · exact ((aemeasurable_graphFourier hB.aemeasurable hB.ae_continuous ξ₁ 0).norm.pow_const
          (2 * q)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_one₀ (norm_nonneg _) (norm_graphFourier_le_one _ _ _)
    calc ∫ ω, ‖graphFourier (B · ω) ξ₁ 0‖ ^ (2 * q) ∂P
        ≤ ∫ _ω, C_z * |ξ₁| ^ (-(q : ℝ)) ∂P :=
          integral_mono hint_bd (integrable_const _) hpw
      _ = C_z * |ξ₁| ^ (-(q : ℝ)) := by simp
      _ ≤ C * |ξ₁| ^ (-(q : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hξ₁_pos.le _)
  · have hξ₂_pos : 0 < |ξ₂| := abs_pos.mpr hξ₂
    let T : ℝ := |ξ₂| ^ (1 / H)
    let lam : ℝ := ξ₁ / T
    have hT_pos : 0 < T := Real.rpow_pos_of_pos hξ₂_pos _
    have hlam_ne : lam ≠ 0 := div_ne_zero hξ₁ hT_pos.ne'
    have hmom_eq := moment_graphFourier_eq hH0 (by linarith) hB hB_cont hq ξ₁ hξ₂
    have hnorm_eq : (∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P) =
        ((q.factorial : ℝ) ^ 2 / |ξ₂| ^ (2 * (q : ℝ) / H)) *
          ‖∑ ε ∈ rademacherZeroSum q,
            simplexOscIntegral T lam (fun i ↦ some (ε i))
              (fbmGaussianExp H (fun i ↦ some (ε i)))‖ := by
      have h1 := congrArg (‖·‖) hmom_eq
      simp_rw [← Complex.ofReal_pow] at h1
      rw [integral_complex_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _),
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
      exact h1
    have heach_ε : ∀ ε ∈ rademacherZeroSum q,
        ‖simplexOscIntegral T lam (fun i ↦ some (ε i))
          (fbmGaussianExp H (fun i ↦ some (ε i)))‖ ≤
        ((1 / (2 * Real.pi)) ^ q) * ((3 : ℝ) ^ q) * C_ibp ^ (q ^ 2) * T ^ q * |lam| ^ (-(q : ℝ)) :=
      fun ε hε ↦ by
        have hε_rad : ε ∈ rademacherSet (2 * q) :=
          mem_rademacherSet_iff.mpr (mem_rademacherZeroSum_iff.mp hε).1
        rw [simplexOscIntegral_eq_sum_sigmaOscIntegral hH0 (by linarith) hT_pos hlam_ne hε_rad,
          norm_mul, norm_mul, norm_pow, norm_div, norm_one, norm_mul, norm_mul, norm_mul,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have hprod_eps : ‖∏ j : Fin q, (ε ⟨2 * j.1, by omega⟩ : ℂ)⁻¹‖ = 1 := by
          rw [norm_prod]
          refine Finset.prod_eq_one fun j _ ↦ ?_
          rw [norm_inv, Complex.norm_intCast]
          rcases (mem_rademacherSet_iff.mp hε_rad) ⟨2 * j.1, by omega⟩ with h1 | h1 <;>
            simp [h1]
        rw [hprod_eps, mul_one]
        have hsum_σ : ‖∑ σ : SigmaChoice q,
            sigmaOscIntegral T lam σ ε (fbmGaussianExp H (fun i ↦ some (ε i)))‖ ≤
            ((3 : ℝ) ^ q) * (C_ibp ^ (q ^ 2) * T ^ q) := by
          calc ‖∑ σ : SigmaChoice q,
                  sigmaOscIntegral T lam σ ε (fbmGaussianExp H (fun i ↦ some (ε i)))‖
              ≤ ∑ σ : SigmaChoice q,
                  ‖sigmaOscIntegral T lam σ ε (fbmGaussianExp H (fun i ↦ some (ε i)))‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _σ : SigmaChoice q, C_ibp ^ (q ^ 2) * T ^ q :=
                Finset.sum_le_sum fun σ _ ↦ h_ibp hT_pos lam hε σ
            _ = ((Finset.univ : Finset (SigmaChoice q)).card : ℝ) * (C_ibp ^ (q ^ 2) * T ^ q) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((3 : ℝ) ^ q) * (C_ibp ^ (q ^ 2) * T ^ q) := by
                have hcard3 : (Finset.univ : Finset (SigmaChoice q)).card = 3 ^ q := by
                  change Fintype.card (Fin q → SigmaOp) = 3 ^ q
                  rw [Fintype.card_fun, Fintype.card_fin]; rfl
                rw [hcard3, Nat.cast_pow, Nat.cast_ofNat]
        have hlam_pow : (1 / (2 * Real.pi * |lam|)) ^ q =
            ((1 / (2 * Real.pi)) ^ q) * |lam| ^ (-(q : ℝ)) := by
          rw [Real.rpow_neg (abs_nonneg lam), Real.rpow_natCast, ← inv_pow, ← mul_pow]
          congr 1; ring
        calc (1 / (2 * Real.pi * |lam|)) ^ q *
                ‖∑ σ : SigmaChoice q,
                  sigmaOscIntegral T lam σ ε (fbmGaussianExp H (fun i ↦ some (ε i)))‖
            ≤ (((1 / (2 * Real.pi)) ^ q) * |lam| ^ (-(q : ℝ))) *
                (((3 : ℝ) ^ q) * (C_ibp ^ (q ^ 2) * T ^ q)) :=
              mul_le_mul (le_of_eq hlam_pow) hsum_σ (norm_nonneg _) (by positivity)
          _ = ((1 / (2 * Real.pi)) ^ q) * ((3 : ℝ) ^ q) * C_ibp ^ (q ^ 2) *
                T ^ q * |lam| ^ (-(q : ℝ)) := by ring
    have hpow_simp : (T ^ q * |lam| ^ (-(q : ℝ))) / |ξ₂| ^ (2 * (q : ℝ) / H) =
        |ξ₁| ^ (-(q : ℝ)) := by
      have hTq : T ^ q = |ξ₂| ^ ((q : ℝ) / H) := by
        dsimp only [T]; rw [← Real.rpow_natCast, ← Real.rpow_mul hξ₂_pos.le]; congr 1; ring
      have hlam_abs : |lam| = |ξ₁| * T⁻¹ := by
        dsimp only [lam]; rw [abs_div, abs_of_pos hT_pos, div_eq_mul_inv]
      have hlam_rpow : |lam| ^ (-(q : ℝ)) = |ξ₁| ^ (-(q : ℝ)) * |ξ₂| ^ ((q : ℝ) / H) := by
        rw [hlam_abs, Real.mul_rpow hξ₁_pos.le (inv_nonneg.mpr hT_pos.le),
          Real.inv_rpow hT_pos.le, Real.rpow_neg hT_pos.le, inv_inv, Real.rpow_natCast, hTq]
      rw [hTq, hlam_rpow,
        show |ξ₂| ^ ((q : ℝ) / H) * (|ξ₁| ^ (-(q : ℝ)) * |ξ₂| ^ ((q : ℝ) / H)) =
          |ξ₁| ^ (-(q : ℝ)) * (|ξ₂| ^ ((q : ℝ) / H) * |ξ₂| ^ ((q : ℝ) / H)) by ring,
        ← Real.rpow_add hξ₂_pos, show (q : ℝ) / H + (q : ℝ) / H = 2 * (q : ℝ) / H by ring,
        mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hξ₂_pos _).ne']
    rw [hnorm_eq]
    calc ((q.factorial : ℝ) ^ 2 / |ξ₂| ^ (2 * (q : ℝ) / H)) *
            ‖∑ ε ∈ rademacherZeroSum q,
              simplexOscIntegral T lam (fun i ↦ some (ε i))
                (fbmGaussianExp H (fun i ↦ some (ε i)))‖
        ≤ ((q.factorial : ℝ) ^ 2 / |ξ₂| ^ (2 * (q : ℝ) / H)) *
            ∑ ε ∈ rademacherZeroSum q,
              ‖simplexOscIntegral T lam (fun i ↦ some (ε i))
                (fbmGaussianExp H (fun i ↦ some (ε i)))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ((q.factorial : ℝ) ^ 2 / |ξ₂| ^ (2 * (q : ℝ) / H)) *
            (((rademacherZeroSum q).card : ℝ) *
              (((1 / (2 * Real.pi)) ^ q) * ((3 : ℝ) ^ q) * C_ibp ^ (q ^ 2) *
                T ^ q * |lam| ^ (-(q : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.sum_le_sum heach_ε).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ = C_nz * ((T ^ q * |lam| ^ (-(q : ℝ))) / |ξ₂| ^ (2 * (q : ℝ) / H)) := by
          dsimp only [C_nz]; ring
      _ = C_nz * |ξ₁| ^ (-(q : ℝ)) := by rw [hpow_simp]
      _ ≤ C * |ξ₁| ^ (-(q : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hξ₁_pos.le _)

/-- **Main Theorem (`th:main`, subcritical & Brownian regime `0 < H ≤ 1 / 2`)**: for every
`0 < H ≤ 1 / 2` and every fractional Brownian motion `B : ℝ≥0 → Ω → ℝ` with Hurst parameter `H`
on `(Ω, P)`, the Euclidean Fourier dimension of the graph `{(t, B_t) : t ∈ [0, 1]} ⊆ ℝ²` is
almost surely equal to `1`. Proved unconditionally under standard Lean axioms. -/
theorem ae_euclideanFourierDim_graph_eq_one_of_le_half
    {Ω : Type*} [MeasurableSpace Ω] {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1 / 2)
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsFractionalBrownianMotion H B P) :
    ∀ᵐ ω ∂P, MeasureTheory.euclideanFourierDim (pathGraphSet (B · ω)) = 1 := by
  classical
  have hprob : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let B_cont : ℝ≥0 → Ω → ℝ := fun t ω ↦ if Continuous (B · ω) then B t ω else 0
  have hB_cont_all : ∀ ω : Ω, Continuous (B_cont · ω) := fun ω ↦ by
    by_cases hc : Continuous (B · ω)
    · rw [show (fun t ↦ B_cont t ω) = (fun t ↦ B t ω) by funext t; simp [B_cont, hc]]; exact hc
    · rw [show (fun t ↦ B_cont t ω) = fun _ ↦ 0 by funext t; simp [B_cont, hc]]
      exact continuous_const
  have hmod : IsModification P B B_cont := isModification_iff.mpr fun t ↦ by
    filter_upwards [hB.ae_continuous] with ω hc
    simp [B_cont, hc]
  have hB' : IsFractionalBrownianMotion H B_cont P :=
    hB.congr hmod (Filter.Eventually.of_forall hB_cont_all)
  have h_hor : ∀ q : ℕ, 1 ≤ q → ∃ C > 0, ∀ (ξ₁ ξ₂ : ℝ), ξ₁ ≠ 0 →
      ∫ ω, ‖graphFourier (B_cont · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₁| ^ (-(q : ℝ) * 1) := by
    intro q hq
    obtain ⟨C, hC_pos, hbd⟩ := moment_graphFourier_horizontal_le hH0 hH1 hB' hB_cont_all hq
    refine ⟨C, hC_pos, fun ξ₁ ξ₂ hξ₁ ↦ ?_⟩
    simpa [mul_one] using hbd ξ₁ ξ₂ hξ₁
  have h_vert : ∀ q : ℕ, 1 ≤ q → ∃ C > 0, ∀ ξ₂ : ℝ, ξ₂ ≠ 0 →
      ∫ ω, ‖imageFourier (B_cont · ω) ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₂| ^ (-(q : ℝ) * (1 / H)) := by
    intro q hq
    obtain ⟨C, hC_pos, hbd⟩ := moment_imageFourier_vertical_le hH0 (by linarith) hB' hB_cont_all hq
    refine ⟨C, hC_pos, fun ξ₂ hξ₂ ↦ ?_⟩
    simpa [div_eq_mul_inv] using hbd ξ₂ hξ₂
  have h1_le_inv : (1 : ℝ) ≤ 1 / H := (one_le_div hH0).mpr (by linarith)
  have hdim_cont := ae_euclideanFourierDim_graph_eq_one_of_gaussian_moment_bounds le_rfl h1_le_inv
    hB'.isGaussianProcess (fun t ↦ hB'.integral_eval t) hB'.aemeasurable
    (Filter.Eventually.of_forall hB_cont_all) h_vert h_hor
  filter_upwards [hdim_cont, hB.ae_continuous] with ω hω hc
  have hset : pathGraphSet (B_cont · ω) = pathGraphSet (B · ω) := by
    congr 1; ext t; simp [B_cont, hc]
  rwa [← hset]

universe u

/-- **Main Theorem (`th:main`, full range `0 < H < 1`)**: for every Hurst parameter `0 < H < 1`
and every fractional Brownian motion `B : ℝ≥0 → Ω → ℝ` on `(Ω, P)`, the Euclidean Fourier
dimension of the graph `{(t, B_t) : t ∈ [0, 1]} ⊆ ℝ²` is almost surely `1`. Proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem ae_euclideanFourierDim_graph_eq_one
    {Ω : Type u} [MeasurableSpace Ω] {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsFractionalBrownianMotion H B P) :
    ∀ᵐ ω ∂P, MeasureTheory.euclideanFourierDim (pathGraphSet (B · ω)) = 1 := by
  rcases lt_trichotomy H (1 / 2) with hlt | rfl | hgt
  · exact ae_euclideanFourierDim_graph_eq_one_of_le_half hH0 hlt.le hB
  · exact ae_euclideanFourierDim_graph_eq_one_of_le_half (by norm_num) le_rfl hB
  · exact ae_euclideanFourierDim_graph_eq_one_of_gt_half hgt hH1 hB

/-- **Standing-hypothesis non-vacuity witness**: for `H = 1 / 4 ∈ (0, 1 / 2)`, there exist a
probability space `(ℝ≥0 → ℝ, P)` and a fractional Brownian motion `X` satisfying all hypotheses of
`ae_euclideanFourierDim_graph_eq_one_of_le_half` whose graph has Euclidean Fourier dimension `1`
almost surely. -/
theorem nonvacuity_fbm_graph_fourierDim :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P) (X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      IsFractionalBrownianMotion (1 / 4) X P ∧
      ∀ᵐ ω ∂P, MeasureTheory.euclideanFourierDim (pathGraphSet (X · ω)) = 1 := by
  obtain ⟨P, hP, X, hX, _, _, _⟩ :=
    exists_continuous_isFractionalBrownianMotion (H := 1 / 4) (by norm_num) (by norm_num)
  exact ⟨P, hP, X, hX,
    ae_euclideanFourierDim_graph_eq_one_of_le_half (by norm_num) (by norm_num) hX⟩

/-! ### 4. Worked Example of Singularity Integrals (`ex:I:bd`) -/

/-- **Worked Example (`ex:I:bd`, `\eqref{I<U+U+U}`, `\eqref{U:ex}`)**: for `exampleEps8` and
`exampleSigma4`, the `2`-partitions of `{0, 2}` and their admissible shift sets produce the three
`uIntegral` terms `U(4, {{0, 2}}, {1, 3}, (0,0,0,0))`, `U(4, {{0}, {2}}, {1, 3}, (1,0,1,0))`, and
`U(4, {{0}, {2}}, {1, 3}, (1,0,-1,0))`, and the first term equals
`∫ s in simplexDelta 4 T, exp(-K^4 ((s_1 - s_0)^{2H} + (s_3 - s_2)^{2H})) (s_2 - s_0)^{2H - 2}`. -/
theorem example_I_bd_spec (H K T : ℝ) :
    thetaSet ({{0, 2}} : Finset (Finset (Fin 4))) = {![0, 0, 0, 0]} ∧
    thetaSet ({{0}, {2}} : Finset (Finset (Fin 4))) = {![1, 0, 1, 0], ![1, 0, -1, 0]} ∧
    uIntegral H K 4 4 T {{0, 2}} {1, 3} ![0, 0, 0, 0] =
      ∫ s in simplexDelta 4 T,
        Real.exp (-K ^ 4 * ((s 1 - s 0) ^ (2 * H) + (s 3 - s 2) ^ (2 * H))) *
          (s 2 - s 0) ^ (2 * H - 2) := by
  refine ⟨?_, ?_, ?_⟩
  · ext θ
    rw [mem_thetaSet_iff, Finset.mem_singleton]
    refine ⟨fun ⟨_, h⟩ ↦ by ext i; fin_cases i <;> exact (h _).1 (by decide),
      fun h ↦ ⟨fun i ↦ by rw [h]; fin_cases i <;> decide, fun i ↦ ?_⟩⟩
    refine ⟨fun _ ↦ by rw [h]; fin_cases i <;> decide,
      fun hi _ ↦ by exfalso; revert hi; fin_cases i <;> decide,
      fun hi _ ↦ by exfalso; revert hi; fin_cases i <;> decide,
      fun hi _ _ ↦ by exfalso; revert hi; fin_cases i <;> decide⟩
  · ext θ
    rw [mem_thetaSet_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · have hθ0 : θ 0 = 1 := (h 0).2.1 (by decide) rfl
      have hθ1 : θ 1 = 0 := (h 1).1 (by decide)
      have hθ3 : θ 3 = 0 := (h 3).1 (by decide)
      have hθ2 : θ 2 = -1 ∨ θ 2 = 1 := (h 2).2.2.2 (by decide) (by decide) (by decide)
      rcases hθ2 with h2 | h2
      · right; ext i; fin_cases i <;> simp [hθ0, hθ1, h2, hθ3]
      · left; ext i; fin_cases i <;> simp [hθ0, hθ1, h2, hθ3]
    · rcases h with rfl | rfl <;> fin_cases i <;> decide
    · rcases h with rfl | rfl <;>
      · refine ⟨fun hi ↦ by fin_cases i <;> simp at hi ⊢,
          fun hi hi0 ↦ by revert hi hi0; fin_cases i <;> decide,
          fun hi hilast ↦ by revert hi hilast; fin_cases i <;> decide,
          fun hi hi0 hilast ↦ by revert hi hi0 hilast; fin_cases i <;> decide⟩
  · rw [uIntegral_def]
    refine setIntegral_congr_fun (measurableSet_simplexDelta 4 T) fun s hs ↦ ?_
    have hsum_jstar : (∑ r ∈ ({1, 3} : Finset (Fin 4)), (s r - prevCoord s r) ^ (2 * H)) =
        (s 1 - s 0) ^ (2 * H) + (s 3 - s 2) ^ (2 * H) := by
      rw [Finset.sum_pair (by decide)]
      simp [prevCoord_of_pos s (by decide : 0 < (1 : Fin 4).1),
        prevCoord_of_pos s (by decide : 0 < (3 : Fin 4).1)]
    have htwo : (∏ B ∈ ({{0, 2}} : Finset (Finset (Fin 4))).filter (fun B ↦ B.card = 2),
          if hB : B.Nonempty then (s (B.max' hB) - s (B.min' hB)) ^ (2 * H - 2) else 1) =
        (s 2 - s 0) ^ (2 * H - 2) := by
      have hfilt : ({{0, 2}} : Finset (Finset (Fin 4))).filter (fun B ↦ B.card = 2) = {{0, 2}} := by
        decide
      have hne : ({0, 2} : Finset (Fin 4)).Nonempty := ⟨0, by simp⟩
      have hmin : ({0, 2} : Finset (Fin 4)).min' hne = 0 :=
        le_antisymm (Finset.min'_le _ _ (by simp))
          (Finset.le_min' _ _ _ fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> omega)
      have hmax : ({0, 2} : Finset (Fin 4)).max' hne = 2 :=
        le_antisymm
          (Finset.max'_le _ _ _ fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> omega)
          (Finset.le_max' _ _ (by simp))
      rw [hfilt, Finset.prod_singleton]
      simp only [hne, ↓reduceDIte, hmax, hmin]
    have hone : (∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ ![(0 : ℤ), 0, 0, 0] i ≠ 0),
          |s i - shiftCoord s i (![(0 : ℤ), 0, 0, 0] i)| ^ (2 * H - 1)) = 1 := by
      have hfilt : (Finset.univ.filter (fun i : Fin 4 ↦ ![(0 : ℤ), 0, 0, 0] i ≠ 0)) = ∅ := by
        decide
      rw [hfilt, Finset.prod_empty]
    rw [hsum_jstar, htwo, hone, mul_one]

end HorizontalMomentsAndMain

end Papers.arxiv_2510_09818
