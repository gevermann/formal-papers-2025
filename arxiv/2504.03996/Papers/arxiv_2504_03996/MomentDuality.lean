module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Burer, Karthik Natarajan, Rick
   Willemsen, "On the Semidefinite Representability of Continuous Quadratic Submodular
   Minimization With Applications to Pricing and Moment Problems", arXiv:2504.03996v3,
   https://arxiv.org/abs/2504.03996. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03996.MomentCones
public import Papers.arxiv_2504_03996.TightRelaxation

import PaperLib.Optimization.Conic.DualityGap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Conic Duality, SDP Representations, and Ambiguity-Set Feasibility for DRO

This module proves the conic duality and semidefinite representability results of Section 3.1
(`\label{sec:dro}`, `main1.tex:831–1039`) of Burer, Natarajan, and Willemsen
(`arXiv:2504.03996v3`):

- **Proposition**: Mutual inner duality `\mathcal{M}_0^* = \mathcal{K}_0`
  and `\mathcal{K}_0^* = \mathcal{M}_0`
  (`innerDual_momentConeM`, `innerDual_copositiveSubmodConeK`).
- **Proposition**: Unconditional SDP inclusions
  `\mathcal{K}_{\mathrm{SDP}} \subseteq \mathcal{K}_0` and
  `\mathcal{M}_0 \subseteq \mathcal{M}_{\mathrm{SDP}}` for all `n`
  (`copositiveSubmodSDPSet_subset_copositiveSubmodConeK`, `momentConeM_subset_momentSDPSet`),
  together with exact semidefinite representations under `QSMBSDPTightAt n` and unconditionally for
  `n ≤ 3` (`mem_copositiveSubmodConeK_iff_sdp`, `copositiveSubmodConeK_eq_copositiveSubmodSDPSet`,
  `copositiveSubmodConeK_eq_copositiveSubmodSDPSet_of_le_three`, `innerDual_momentSDPCone`,
  `momentSDPCone_eq_momentConeProperM`, `momentConeM_eq_momentSDPSet`,
  `momentConeM_eq_momentSDPSet_of_le_three`).
- **Equation**: Conic nonemptiness of `\mathcal{P}`
  (`nonempty_ambiguitySetP_iff`), unconditional SDP necessity for all `n`
  (`nonempty_ambiguitySetP_only_if_sdp`), and exact SDP characterization under `QSMBSDPTightAt n`
  (`nonempty_ambiguitySetP_iff_sdp`) and unconditionally for `n ≤ 3`
  (`nonempty_ambiguitySetP_iff_sdp_of_le_three`).

## Main declarations

- `Papers.arxiv_2504_03996.innerDual_momentConeM`,
  `Papers.arxiv_2504_03996.innerDual_copositiveSubmodConeK`:
  Proposition.
- `Papers.arxiv_2504_03996.copositiveSubmodSDPSet_subset_copositiveSubmodConeK`,
  `Papers.arxiv_2504_03996.momentConeM_subset_momentSDPSet`:
  Unconditional SDP inclusions in Proposition.
- `Papers.arxiv_2504_03996.mem_copositiveSubmodConeK_iff_sdp`,
  `Papers.arxiv_2504_03996.copositiveSubmodConeK_eq_copositiveSubmodSDPSet`,
  `Papers.arxiv_2504_03996.copositiveSubmodConeK_eq_copositiveSubmodSDPSet_of_le_three`,
  `Papers.arxiv_2504_03996.innerDual_momentSDPCone`,
  `Papers.arxiv_2504_03996.momentSDPCone_eq_momentConeProperM`,
  `Papers.arxiv_2504_03996.momentConeM_eq_momentSDPSet`,
  `Papers.arxiv_2504_03996.momentConeM_eq_momentSDPSet_of_le_three`:
  Proposition.
- `Papers.arxiv_2504_03996.nonempty_ambiguitySetP_iff`,
  `Papers.arxiv_2504_03996.nonempty_ambiguitySetP_only_if_sdp`,
  `Papers.arxiv_2504_03996.nonempty_ambiguitySetP_iff_sdp`,
  `Papers.arxiv_2504_03996.nonempty_ambiguitySetP_iff_sdp_of_le_three`:
  Equation.

## Source correspondence

- `main1.tex`: Section 3.1 (`\label{sec:dro}`, lines 831–1039;
  Proposition `\label{prop:duality}` at lines 950–952, Proposition `\label{prop:sdpmom}` at
  lines 954–981, and Eq. `\label{eq:momfeas}` at lines 1023–1038).
-/

@[expose] public section

namespace Papers.arxiv_2504_03996

open MeasureTheory
open scoped Matrix

section ConicDuality

private lemma integrable_of_continuous_of_unitBox_null {n : ℕ}
    {m : Measure (Fin n → ℝ)} [IsFiniteMeasure m] (hm : m (unitBox n)ᶜ = 0)
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) : Integrable g m := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hm)]
  exact hg.continuousOn.integrableOn_compact (isCompact_unitBox n)

private lemma integrable_finset_sum' {n : ℕ} {ι : Type} {m : Measure (Fin n → ℝ)}
    (s : Finset ι) {f : ι → (Fin n → ℝ) → ℝ} (hf : ∀ i ∈ s, Integrable (f i) m) :
    Integrable (fun ξ ↦ ∑ i ∈ s, f i ξ) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {n : ℕ} {ι : Type} {m : Measure (Fin n → ℝ)}
    (s : Finset ι) {f : ι → (Fin n → ℝ) → ℝ} (hf : ∀ i ∈ s, Integrable (f i) m) :
    (∫ ξ, ∑ i ∈ s, f i ξ ∂m) = ∑ i ∈ s, ∫ ξ, f i ξ ∂m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma eq_mkMomentTriple {n : ℕ} (y : MomentSpace n) :
    y = mkMomentTriple y.ofLp.1 y.ofLp.2.ofLp.1.ofLp y.ofLp.2.ofLp.2.isSymm_toMatrix := by
  apply WithLp.ofLp_injective
  refine Prod.ext rfl ?_
  apply WithLp.ofLp_injective
  refine Prod.ext rfl ?_
  ext i j
  exact congrFun (congrFun
    (mkMomentTriple_snd_snd y.ofLp.1 y.ofLp.2.ofLp.1.ofLp y.ofLp.2.ofLp.2.isSymm_toMatrix).symm i) j

private lemma innerDual_truncatedMomentConeM1 (n : ℕ) :
    ProperCone.innerDual (truncatedMomentConeM1 n) = nonnegPolyConeK1 n := by
  ext y
  rw [ProperCone.mem_innerDual]
  constructor
  · intro hy ξ hξ
    let m : Measure (Fin n → ℝ) := Measure.dirac ξ
    have hm_null : m (unitBox n)ᶜ = 0 := by
      have hmeas : MeasurableSet (unitBox n) := isClosed_Icc.measurableSet
      rw [Measure.dirac_apply' ξ hmeas.compl]
      simp [hξ]
    have hvec_symm : (Matrix.vecMulVec ξ ξ).IsSymm := by
      ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    let z : MomentSpace n := mkMomentTriple 1 ξ hvec_symm
    have hz_mem : z ∈ truncatedMomentConeM1 n := by
      refine ⟨m, inferInstance, hm_null, ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
      · change (mkMomentTriple 1 ξ hvec_symm).ofLp.1 = m.real Set.univ
        rw [mkMomentTriple_fst]
        simp only [m, Measure.real, measure_univ, ENNReal.toReal_one]
      · change (mkMomentTriple 1 ξ hvec_symm).ofLp.2.ofLp.1.ofLp i = ∫ a, a i ∂m
        rw [mkMomentTriple_snd_fst]
        simp only [m, integral_dirac]
      · change (mkMomentTriple 1 ξ hvec_symm).ofLp.2.ofLp.2.toMatrix i j = ∫ a, a i * a j ∂m
        rw [mkMomentTriple_snd_snd]
        simp only [m, integral_dirac, Matrix.vecMulVec_apply]
    have hinner := hy hz_mem
    rw [eq_mkMomentTriple y, inner_mkMomentTriple] at hinner
    rw [quadFun_apply_sum]
    simp only [one_mul, dotProduct, Matrix.vecMulVec_apply, frobInner_eq_sum] at hinner
    have h1 : (∑ i, y.ofLp.2.ofLp.1.ofLp i * ξ i) = ∑ i, ξ i * y.ofLp.2.ofLp.1.ofLp i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have h2 : (∑ i, ∑ j, y.ofLp.2.ofLp.2.toMatrix i j * ξ i * ξ j) =
        ∑ i, ∑ j, ξ i * ξ j * y.ofLp.2.ofLp.2.toMatrix i j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  · intro hy z ⟨m, hm_fin, hm_null, hz0, hzv, hzM⟩
    rw [eq_mkMomentTriple z, eq_mkMomentTriple y, inner_mkMomentTriple, hz0]
    simp only [dotProduct, frobInner_eq_sum, hzv, hzM]
    have hint1 : ∀ i, Integrable (fun ξ : Fin n → ℝ ↦ ξ i) m := fun i ↦
      integrable_of_continuous_of_unitBox_null hm_null (continuous_apply i)
    have hint2 : ∀ i j, Integrable (fun ξ : Fin n → ℝ ↦ ξ i * ξ j) m := fun i j ↦
      integrable_of_continuous_of_unitBox_null hm_null
        ((continuous_apply i).mul (continuous_apply j))
    have hsum1 : (∑ i : Fin n, (∫ ξ, ξ i ∂m) * y.ofLp.2.ofLp.1.ofLp i) =
        ∫ ξ, (∑ i : Fin n, y.ofLp.2.ofLp.1.ofLp i * ξ i) ∂m := by
      rw [integral_finset_sum' _ fun i _ ↦ (hint1 i).const_mul _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, mul_comm]
    have hsum2 : (∑ i : Fin n, ∑ j : Fin n, (∫ ξ, ξ i * ξ j ∂m) * y.ofLp.2.ofLp.2.toMatrix i j) =
        ∫ ξ, (∑ i : Fin n, ∑ j : Fin n, y.ofLp.2.ofLp.2.toMatrix i j * ξ i * ξ j) ∂m := by
      rw [integral_finset_sum' _ fun i _ ↦
        integrable_finset_sum' _ fun j _ ↦ ((hint2 i j).const_mul _).congr
          (Filter.Eventually.of_forall fun ξ ↦ by ring)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finset_sum' _ fun j _ ↦ ((hint2 i j).const_mul _).congr
        (Filter.Eventually.of_forall fun ξ ↦ by ring)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmul : (fun ξ : Fin n → ℝ ↦ y.ofLp.2.ofLp.2.toMatrix i j * ξ i * ξ j) =
          fun ξ ↦ y.ofLp.2.ofLp.2.toMatrix i j * (ξ i * ξ j) := funext fun ξ ↦ by ring
      rw [hmul, integral_const_mul, mul_comm]
    have hconst : m.real Set.univ * y.ofLp.1 = ∫ _ : Fin n → ℝ, y.ofLp.1 ∂m := by
      rw [integral_const, smul_eq_mul]
    have hint_lin : Integrable (fun ξ : Fin n → ℝ ↦ ∑ i, y.ofLp.2.ofLp.1.ofLp i * ξ i) m :=
      integrable_finset_sum' _ fun i _ ↦ (hint1 i).const_mul _
    have hint_quad : Integrable
        (fun ξ : Fin n → ℝ ↦ ∑ i, ∑ j, y.ofLp.2.ofLp.2.toMatrix i j * ξ i * ξ j) m :=
      integrable_finset_sum' _ fun i _ ↦ integrable_finset_sum' _ fun j _ ↦
        ((hint2 i j).const_mul _).congr (Filter.Eventually.of_forall fun ξ ↦ by ring)
    have hadd1 := integral_add (integrable_const (μ := m) y.ofLp.1) hint_lin
    have hadd2 := integral_add ((integrable_const (μ := m) y.ofLp.1).add hint_lin) hint_quad
    dsimp only [Pi.add_apply] at hadd2
    rw [hconst, hsum1, hsum2, ← hadd1, ← hadd2]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_iff.mpr hm_null] with ξ hξ
    have hq := hy ξ hξ
    rw [quadFun_apply_sum] at hq
    simp only [Pi.zero_apply]
    linarith

private lemma innerDual_slackConeM2 (n : ℕ) :
    ProperCone.innerDual ((slackConeM2 n : ProperCone ℝ (MomentSpace n)) : Set (MomentSpace n)) =
      submodularConeK2 n := by
  ext y
  rw [ProperCone.mem_innerDual]
  constructor
  · intro hy i j hij
    let Eij : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦
      if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then (-1 : ℝ) else 0
    have hEij_symm : Eij.IsSymm := by
      ext a b
      simp only [Matrix.transpose_apply, Eij, Matrix.of_apply]
      simp only [show ((b = i ∧ a = j) ∨ (b = j ∧ a = i)) ↔
        ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) by tauto]
    let z : MomentSpace n := mkMomentTriple 0 0 hEij_symm
    have hz_mem : z ∈ slackConeM2 n := by
      refine ⟨mkMomentTriple_fst 0 0 hEij_symm, mkMomentTriple_snd_fst' 0 0 hEij_symm,
        fun a b ↦ ?_, fun a ↦ ?_⟩
      · simp only [z, mkMomentTriple_snd_snd, Eij, Matrix.of_apply]
        split_ifs <;> norm_num
      · simp only [z, mkMomentTriple_snd_snd, Eij, Matrix.of_apply]
        by_cases hai : a = i <;> by_cases haj : a = j <;> simp_all [Ne.symm hij]
    have hinner := hy hz_mem
    have hy_symm : y.ofLp.2.ofLp.2.toMatrix.IsSymm := y.ofLp.2.ofLp.2.isSymm_toMatrix
    have hcalc : inner ℝ z y = -2 * y.ofLp.2.ofLp.2.toMatrix i j := by
      conv_lhs => rw [eq_mkMomentTriple y]
      rw [inner_mkMomentTriple]
      simp only [zero_mul, dotProduct, Pi.zero_apply, Finset.sum_const_zero, zero_add,
        frobInner_eq_sum, Eij, Matrix.of_apply]
      have hsum : (∑ a : Fin n, ∑ b : Fin n,
          (if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then (-1 : ℝ) else 0) *
            y.ofLp.2.ofLp.2.toMatrix a b) =
          -y.ofLp.2.ofLp.2.toMatrix i j - y.ofLp.2.ofLp.2.toMatrix j i := by
        rw [Fintype.sum_eq_add i j hij]
        · have hi : (∑ b : Fin n,
              (if (i = i ∧ b = j) ∨ (i = j ∧ b = i) then (-1 : ℝ) else 0) *
                y.ofLp.2.ofLp.2.toMatrix i b) = -y.ofLp.2.ofLp.2.toMatrix i j := by
            have heq : (∑ b : Fin n,
                (if (i = i ∧ b = j) ∨ (i = j ∧ b = i) then (-1 : ℝ) else 0) *
                  y.ofLp.2.ofLp.2.toMatrix i b) =
                ∑ b : Fin n, if b = j then -y.ofLp.2.ofLp.2.toMatrix i j else 0 :=
              Finset.sum_congr rfl fun b _ ↦ by
                by_cases hb : b = j
                · subst hb; simp
                · simp [hb, hij]
            rw [heq, Finset.sum_ite_eq']; simp
          have hj : (∑ b : Fin n,
              (if (j = i ∧ b = j) ∨ (j = j ∧ b = i) then (-1 : ℝ) else 0) *
                y.ofLp.2.ofLp.2.toMatrix j b) = -y.ofLp.2.ofLp.2.toMatrix j i := by
            have heq : (∑ b : Fin n,
                (if (j = i ∧ b = j) ∨ (j = j ∧ b = i) then (-1 : ℝ) else 0) *
                  y.ofLp.2.ofLp.2.toMatrix j b) =
                ∑ b : Fin n, if b = i then -y.ofLp.2.ofLp.2.toMatrix j i else 0 :=
              Finset.sum_congr rfl fun b _ ↦ by
                by_cases hb : b = i
                · subst hb; simp
                · simp [hb, Ne.symm hij]
            rw [heq, Finset.sum_ite_eq']; simp
          rw [hi, hj]; ring
        · intro a hai
          simp [hai.1, hai.2]
      rw [hsum, hy_symm.apply i j]
      ring
    linarith
  · intro hy z hz
    obtain ⟨hz0, hzv, hz_off, hz_diag⟩ := hz
    rw [eq_mkMomentTriple z, eq_mkMomentTriple y, inner_mkMomentTriple, hz0, hzv]
    simp only [zero_mul, dotProduct, WithLp.ofLp_zero, Pi.zero_apply, Finset.sum_const_zero,
      zero_add, frobInner_eq_sum]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      change 0 ≤ Matrix.SymmFrobenius.toMatrix z.ofLp.2.ofLp.2 i i *
        Matrix.SymmFrobenius.toMatrix y.ofLp.2.ofLp.2 i i
      rw [hz_diag i, zero_mul]
    · exact mul_nonneg_of_nonpos_of_nonpos (hz_off i j) (hy i j hij)

/-- **Proposition (`\label{prop:duality}`, part 1, `main1.tex:950–952`)**: The inner dual of
`\mathcal{M}_0` is `\mathcal{K}_0 = \mathcal{K}_1 \cap \mathcal{K}_2`. -/
theorem innerDual_momentConeM (n : ℕ) :
    ProperCone.innerDual (momentConeM n) = copositiveSubmodConeK n := by
  ext y
  rw [ProperCone.mem_innerDual]
  change (∀ ⦃x : MomentSpace n⦄, x ∈ momentConeM n → 0 ≤ inner ℝ x y) ↔
    y ∈ nonnegPolyConeK1 n ∧ y ∈ submodularConeK2 n
  rw [← innerDual_truncatedMomentConeM1, ← innerDual_slackConeM2,
    ProperCone.mem_innerDual, ProperCone.mem_innerDual]
  constructor
  · intro hy
    refine ⟨fun z1 hz1 ↦ hy ?_, fun z2 hz2 ↦ hy ?_⟩
    · rcases hz1 with ⟨m, hm_fin, hm_null, hz0, hzv, hzM⟩
      exact ⟨m, hm_fin, hm_null, hz0, hzv, fun i j ↦ (hzM i j).le, fun i ↦ hzM i i⟩
    · obtain ⟨hz2_0, hz2_v, hz2_off, hz2_diag⟩ := hz2
      refine ⟨0, inferInstance, by simp, by simpa using hz2_0,
        fun i ↦ by simpa using congrFun (congrArg WithLp.ofLp hz2_v) i,
        fun i j ↦ by simpa using hz2_off i j,
        fun i ↦ by simpa using hz2_diag i⟩
  · rintro ⟨hy1, hy2⟩ z ⟨m, hm_fin, hm_null, hz0, hzv, hzM_le, hzM_diag⟩
    let M1 : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ∫ ξ, ξ i * ξ j ∂m
    have hM1_symm : M1.IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply, M1, Matrix.of_apply]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ mul_comm _ _)
    let z1 : MomentSpace n := mkMomentTriple z.ofLp.1 z.ofLp.2.ofLp.1.ofLp hM1_symm
    let z2 : MomentSpace n := z - z1
    have hz1_mem : z1 ∈ truncatedMomentConeM1 n :=
      ⟨m, hm_fin, hm_null, hz0, fun i ↦ hzv i, fun i j ↦ by
        change
          (mkMomentTriple z.ofLp.1 z.ofLp.2.ofLp.1.ofLp hM1_symm).ofLp.2.ofLp.2.toMatrix i j = _
        rw [mkMomentTriple_snd_snd]
        rfl⟩
    have hz2_mem : z2 ∈ slackConeM2 n := by
      refine ⟨?_, ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
      · exact sub_self z.ofLp.1
      · apply WithLp.ofLp_injective; ext i
        exact sub_self (z.ofLp.2.ofLp.1.ofLp i)
      · simp only [z2, z1, WithLp.ofLp_sub, Prod.snd_sub, map_sub,
          Matrix.sub_apply, mkMomentTriple_snd_snd, M1, Matrix.of_apply]
        linarith [hzM_le i j]
      · simp only [z2, z1, WithLp.ofLp_sub, Prod.snd_sub, map_sub,
          Matrix.sub_apply, mkMomentTriple_snd_snd, M1, Matrix.of_apply]
        linarith [hzM_diag i]
    have hsum : z = z1 + z2 := (add_sub_cancel z1 z).symm
    rw [hsum, inner_add_left]
    linarith [hy1 hz1_mem, hy2 hz2_mem]

/-- **Proposition (`\label{prop:duality}`, part 2, `main1.tex:950–952`)**: By closedness of
`\mathcal{M}_0` and double-dual biconjugation (`ProperCone.innerDual_innerDual`),
`\mathcal{K}_0^* = \mathcal{M}_0`. -/
theorem innerDual_copositiveSubmodConeK (n : ℕ) :
    ProperCone.innerDual (copositiveSubmodConeK n : Set (MomentSpace n)) =
      momentConeProperM n := by
  have hM : (momentConeProperM n : Set (MomentSpace n)) = momentConeM n := rfl
  rw [← innerDual_momentConeM n, ← hM]
  exact ProperCone.innerDual_innerDual (momentConeProperM n)

end ConicDuality

section SemidefiniteRepresentations

/-- **Proposition (`\label{prop:sdpmom}`, part 1, unconditional inner inclusion,
`main1.tex:954–981`)**: For every dimension `n`,
`\mathcal{K}_{\mathrm{SDP}} ⊆ \mathcal{K}_0`. -/
theorem copositiveSubmodSDPSet_subset_copositiveSubmodConeK (n : ℕ) :
    copositiveSubmodSDPSet n ⊆ (copositiveSubmodConeK n : Set (MomentSpace n)) := by
  rintro y ⟨hsub, Z, hZ_nn, hB_psd⟩
  refine ⟨fun ξ hξ ↦ ?_, hsub⟩
  let v : Unit ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ 1) ξ
  have hquad := hB_psd.dotProduct_mulVec_nonneg v
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    Finset.univ_unique, Finset.sum_singleton, v, Sum.elim_inl, Sum.elim_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.replicateRow_apply,
    Matrix.replicateCol_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul, one_mul, mul_one, quadFun_apply_sum, sub_div, Finset.sum_div] at hquad ⊢
  have hZ_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, Z i j * (ξ j - ξ i * ξ j) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    have hxi := mem_unitBox_iff.mp hξ i
    have hxj := mem_unitBox_iff.mp hξ j
    exact mul_nonneg (hZ_nn i j) (by nlinarith)
  have hlin_y : (∑ x : Fin n, y.ofLp.2.ofLp.1.ofLp x / 2 * ξ x) +
      (∑ x : Fin n, ξ x * (y.ofLp.2.ofLp.1.ofLp x / 2)) =
      ∑ i : Fin n, y.ofLp.2.ofLp.1.ofLp i * ξ i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hZ_lin0 : (∑ x : Fin n, ∑ i : Fin n, Z i x / 2 * ξ x) =
      ∑ i : Fin n, ∑ j : Fin n, Z i j / 2 * ξ j :=
    by rw [Finset.sum_comm]
  have hZ_lin1 : (∑ i : Fin n, ∑ j : Fin n, Z i j / 2 * ξ j) +
      (∑ i : Fin n, ∑ j : Fin n, Z i j / 2 * ξ j) =
      ∑ i : Fin n, ∑ j : Fin n, Z i j * ξ j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hZ_lin2 : (∑ x : Fin n, ∑ i : Fin n, ξ x * (Z i x / 2)) =
      ∑ i : Fin n, ∑ j : Fin n, Z i j / 2 * ξ j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hZ_quad1 : (∑ x : Fin n, ∑ i : Fin n, ξ x * (1 / 2 * Z x i * ξ i)) =
      ∑ i : Fin n, ∑ j : Fin n, 1 / 2 * Z i j * (ξ i * ξ j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hZ_quad2 : (∑ x : Fin n, ∑ i : Fin n, ξ x * (1 / 2 * Z i x * ξ i)) =
      ∑ i : Fin n, ∑ j : Fin n, 1 / 2 * Z j i * (ξ i * ξ j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hZ_quad : (∑ i : Fin n, ∑ j : Fin n, 1 / 2 * Z j i * (ξ i * ξ j)) +
      (∑ i : Fin n, ∑ j : Fin n, 1 / 2 * Z i j * (ξ i * ξ j)) =
      ∑ i : Fin n, ∑ j : Fin n, Z i j * (ξ i * ξ j) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hY_quad : (∑ x : Fin n, ∑ i : Fin n,
      ξ x * (y.ofLp.2.ofLp.2.toMatrix x i * ξ i)) =
      ∑ i : Fin n, ∑ j : Fin n, y.ofLp.2.ofLp.2.toMatrix i j * ξ i * ξ j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [mul_add, add_mul, sub_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul] at hquad hZ_nonneg
  linarith

/-- **Proposition (`\label{prop:sdpmom}`, part 1, `main1.tex:954–981`)**: Semidefinite
representation of the cone `\mathcal{K}_0` of submodular quadratic forms nonnegative on
`[0, 1]^n` under `QSMBSDPTightAt n`. -/
theorem mem_copositiveSubmodConeK_iff_sdp {n : ℕ} (htight : QSMBSDPTightAt n)
    (y : MomentSpace n) :
    y ∈ copositiveSubmodConeK n ↔
      IsSubmodularMatrix y.ofLp.2.ofLp.2.toMatrix ∧
        ∃ Z : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ Z i j) ∧
          (Matrix.fromBlocks
            (Matrix.of fun _ _ : Unit ↦ y.ofLp.1)
            (Matrix.replicateRow Unit fun j ↦ (y.ofLp.2.ofLp.1.ofLp j - ∑ i, Z i j) / 2)
            (Matrix.replicateCol Unit fun i ↦ (y.ofLp.2.ofLp.1.ofLp i - ∑ j, Z j i) / 2)
            (y.ofLp.2.ofLp.2.toMatrix + (1 / 2 : ℝ) • (Z + Zᵀ))).PosSemidef := by
  set y₀ : ℝ := y.ofLp.1
  set yv : Fin n → ℝ := y.ofLp.2.ofLp.1.ofLp
  set Y : Matrix (Fin n) (Fin n) ℝ := y.ofLp.2.ofLp.2.toMatrix
  have hY_symm : Y.IsSymm := y.ofLp.2.ofLp.2.isSymm_toMatrix
  constructor
  · rintro ⟨hk1, hk2⟩
    refine ⟨hk2, ?_⟩
    have hopt_nn : 0 ≤ qsmbOptVal Y yv y₀ := by
      refine le_csInf ((nonempty_unitBox n).image _) ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      exact hk1 ξ hξ
    rw [← htight hY_symm hk2 yv y₀] at hopt_nn
    let E := WithLp 2 (Matrix.SymmFrobenius (Unit ⊕ Fin n) × EuclideanSpace ℝ (Fin n × Fin n))
    let Fsp := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n × Fin n))
    let K : ProperCone ℝ E :=
      (ProperCone.psdCone (Unit ⊕ Fin n)).prodLp (ProperCone.nonnegOrthant (Fin n × Fin n))
    let Alin : E →ₗ[ℝ] Fsp :=
      { toFun := fun p ↦ WithLp.toLp 2
          (p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inl ()),
            WithLp.toLp 2 fun ij : Fin n × Fin n ↦
              p.ofLp.1.toMatrix (Sum.inr ij.1) (Sum.inr ij.2) -
                p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inr ij.2) + p.ofLp.2.ofLp ij)
        map_add' := fun p q ↦ by
          apply WithLp.ofLp_injective; refine Prod.ext ?_ ?_
          · change (p.ofLp.1 + q.ofLp.1).toMatrix (Sum.inl ()) (Sum.inl ()) =
              p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inl ()) +
                q.ofLp.1.toMatrix (Sum.inl ()) (Sum.inl ())
            rw [map_add, Matrix.add_apply]
          · ext ij
            change (p.ofLp.1 + q.ofLp.1).toMatrix (Sum.inr ij.1) (Sum.inr ij.2) -
                (p.ofLp.1 + q.ofLp.1).toMatrix (Sum.inl ()) (Sum.inr ij.2) +
                (p.ofLp.2.ofLp ij + q.ofLp.2.ofLp ij) =
              (p.ofLp.1.toMatrix (Sum.inr ij.1) (Sum.inr ij.2) -
                p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inr ij.2) + p.ofLp.2.ofLp ij) +
              (q.ofLp.1.toMatrix (Sum.inr ij.1) (Sum.inr ij.2) -
                q.ofLp.1.toMatrix (Sum.inl ()) (Sum.inr ij.2) + q.ofLp.2.ofLp ij)
            rw [map_add, Matrix.add_apply, Matrix.add_apply]
            ring
        map_smul' := fun r p ↦ by
          apply WithLp.ofLp_injective; refine Prod.ext ?_ ?_
          · change (r • p.ofLp.1).toMatrix (Sum.inl ()) (Sum.inl ()) =
              r * p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inl ())
            rw [map_smul, Matrix.smul_apply, smul_eq_mul]
          · ext ij
            change (r • p.ofLp.1).toMatrix (Sum.inr ij.1) (Sum.inr ij.2) -
                (r • p.ofLp.1).toMatrix (Sum.inl ()) (Sum.inr ij.2) + r * p.ofLp.2.ofLp ij =
              r * (p.ofLp.1.toMatrix (Sum.inr ij.1) (Sum.inr ij.2) -
                p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inr ij.2) + p.ofLp.2.ofLp ij)
            rw [map_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
            ring }
    let A : E →L[ℝ] Fsp := Alin.toContinuousLinearMap
    let b : Fsp := WithLp.toLp 2 (1, 0)
    let Cmat : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ (0 : ℝ))
        (Matrix.replicateRow Unit fun j ↦ yv j / 2)
        (Matrix.replicateCol Unit fun i ↦ yv i / 2) Y
    have hCmat_symm : Cmat.IsSymm := by
      ext p q
      rcases p with _ | i <;> rcases q with _ | j
      · simp only [Cmat, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁]
      · simp only [Cmat, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.replicateRow_apply, Matrix.replicateCol_apply]
      · simp only [Cmat, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.replicateRow_apply, Matrix.replicateCol_apply]
      · simp only [Cmat, Matrix.transpose_apply, Matrix.fromBlocks_apply₂₂]
        exact hY_symm.apply i j
    let c_obj : E := WithLp.toLp 2 (Matrix.SymmFrobenius.ofIsSymm Cmat hCmat_symm, 0)
    have hP : K.HasPrimalSlater A b := by
      let xbar : Fin n → ℝ := fun _ ↦ (1 / 2 : ℝ)
      let Xbar : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.vecMulVec xbar xbar + (1 / 8 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
      let Mbar : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ := borderedMatrix xbar Xbar
      have hMbar_symm : Mbar.IsSymm := by
        rw [isSymm_borderedMatrix_iff]
        ext i j
        simp only [Matrix.transpose_apply, Xbar, Matrix.add_apply, Matrix.vecMulVec_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_comm]
        ring
      have hMbar_pd : Mbar.PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨hMbar_symm, fun v hv ↦ ?_⟩
        set v₀ : ℝ := v (Sum.inl ())
        set u : Fin n → ℝ := fun i ↦ v (Sum.inr i)
        have hquad : star v ⬝ᵥ (Mbar *ᵥ v) =
            (v₀ + ∑ i, u i * xbar i) ^ 2 + (1 / 8 : ℝ) * ∑ i, u i ^ 2 := by
          have hv0 : v (Sum.inl default) = v₀ := rfl
          have hu_def : ∀ i, v (Sum.inr i) = u i := fun _ ↦ rfl
          simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
            Finset.univ_unique, Finset.sum_singleton, hv0, hu_def, Mbar,
            borderedMatrix_apply₁₁, borderedMatrix_apply₁₂,
            borderedMatrix_apply₂₁, borderedMatrix_apply₂₂,
            Xbar, Matrix.add_apply, Matrix.vecMulVec_apply,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, add_mul, mul_add]
          simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
          have hcross1 : (∑ i : Fin n, u i * (xbar i * v₀)) = v₀ * ∑ i, u i * xbar i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          have hcross2 : (∑ i : Fin n, v₀ * (xbar i * u i)) = v₀ * ∑ i, u i * xbar i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          have hsq : (∑ a₂ : Fin n, ∑ i : Fin n, u a₂ * (xbar a₂ * xbar i * u i)) =
              (∑ i : Fin n, u i * xbar i) ^ 2 := by
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun a₂ _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          have hdiag : (∑ i : Fin n, ∑ j : Fin n,
              u i * ((1 / 8 * if i = j then (1 : ℝ) else 0) * u j)) =
              (1 / 8 : ℝ) * ∑ i : Fin n, u i ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have heq : (∑ j : Fin n, u i * ((1 / 8 * if i = j then (1 : ℝ) else 0) * u j)) =
                ∑ j : Fin n, if j = i then (1 / 8 : ℝ) * u i ^ 2 else 0 :=
              Finset.sum_congr rfl fun j _ ↦ by
                by_cases hij : j = i
                · subst hij; simp only [ite_true, mul_one]; ring
                · simp [hij, Ne.symm hij]
            rw [heq, Finset.sum_ite_eq']; simp
          rw [hcross1, hcross2, hsq, hdiag, ← Finset.mul_sum]; ring
        rw [hquad]
        by_cases hu0 : u = 0
        · have hv₀_ne : v₀ ≠ 0 := fun hv₀0 ↦ hv <| funext fun p ↦ by
            rcases p with _ | i
            · exact hv₀0
            · exact congrFun hu0 i
          simp only [hu0, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
          positivity
        · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu0
          have hsum_pos : 0 < ∑ i : Fin n, u i ^ 2 :=
            Finset.sum_pos' (fun i _ ↦ sq_nonneg (u i))
              ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
          linarith [sq_nonneg (v₀ + ∑ i, u i * xbar i)]
      let Sbar : EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 fun ij : Fin n × Fin n ↦
        xbar ij.1 - Xbar ij.1 ij.2
      refine ⟨WithLp.toLp 2 (Matrix.SymmFrobenius.ofIsSymm Mbar hMbar_symm, Sbar), ?_, ?_⟩
      · rw [ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_psdCone_iff,
          ProperCone.mem_interior_nonnegOrthant_iff]
        refine ⟨by simpa using hMbar_pd, fun ij ↦ ?_⟩
        simp only [Sbar, Xbar, Matrix.add_apply, Matrix.vecMulVec_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, xbar]
        by_cases hij : ij.1 = ij.2 <;> simp [hij] <;> norm_num
      · apply WithLp.ofLp_injective
        refine Prod.ext ?_ ?_
        · simp [A, Alin, b, Mbar]
        · ext ij; simp [A, Alin, b, Sbar, Mbar]; ring
    have hprimal_ge : ((-y₀ : ℝ) : EReal) ≤ K.primalOptVal A b c_obj := by
      rw [ProperCone.le_primalOptVal_iff]
      rintro p ⟨hpK, hpA⟩
      rw [ProperCone.mem_prodLp_iff, ProperCone.mem_psdCone_iff,
        ProperCone.mem_nonnegOrthant_iff] at hpK
      have hp00 : p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inl ()) = 1 :=
        congrArg (fun q : Fsp ↦ q.ofLp.1) hpA
      have hp_symm : p.ofLp.1.toMatrix.IsSymm := p.ofLp.1.isSymm_toMatrix
      let x : Fin n → ℝ := fun i ↦ p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inr i)
      let X : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ p.ofLp.1.toMatrix (Sum.inr i) (Sum.inr j)
      have hp_eq_bord : p.ofLp.1.toMatrix = borderedMatrix x X := by
        ext a b
        rcases a with u1 | i <;> rcases b with u2 | j
        · rw [Subsingleton.elim u1 (), Subsingleton.elim u2 ()]
          simpa using hp00
        · rw [Subsingleton.elim u1 ()]; simp [x]
        · rw [Subsingleton.elim u2 (), hp_symm.apply]; simp [x]
        · rfl
      have hxX_feas : (x, X) ∈ qsmbSDPFeasible n := by
        refine ⟨fun i j ↦ ?_, by rw [← hp_eq_bord]; exact hpK.1⟩
        have hji := congrFun (congrArg WithLp.ofLp (congrArg (fun q : Fsp ↦ q.ofLp.2) hpA)) (j, i)
        simp only [A, LinearMap.coe_toContinuousLinearMap', Alin, LinearMap.coe_mk, AddHom.coe_mk,
          WithLp.ofLp_toLp, b, WithLp.ofLp_zero, Pi.zero_apply] at hji
        have hS_nn := hpK.2 (j, i)
        have hX_symm : X i j = X j i := (hp_symm.apply (Sum.inr i) (Sum.inr j)).symm
        dsimp [X, x] at hji hX_symm ⊢
        linarith
      have hcost_eq : inner ℝ c_obj p = sdpObj Y yv y₀ (x, X) - y₀ := by
        dsimp [c_obj]
        rw [WithLp.prod_inner_apply]
        simp only [inner_zero_left, add_zero,
          Matrix.SymmFrobenius.inner_eq_sum, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
          hp_eq_bord, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Cmat,
          borderedMatrix_apply₁₁, borderedMatrix_apply₁₂,
          borderedMatrix_apply₂₁, borderedMatrix_apply₂₂,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
          Matrix.replicateRow_apply, Matrix.replicateCol_apply, zero_mul, zero_add,
          Finset.sum_add_distrib, frobInner_eq_sum, dotProduct]
        have h1 : (∑ j : Fin n, yv j / 2 * x j) + (∑ i : Fin n, yv i / 2 * x i) =
            ∑ i : Fin n, yv i * x i := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        dsimp [X, x] at h1 ⊢
        linarith
      have hle_opt : qsmbSDPOptVal Y yv y₀ ≤ sdpObj Y yv y₀ (x, X) :=
        csInf_le ((isCompact_qsmbSDPFeasible n).image (continuous_sdpObj Y yv y₀)).bddBelow
          ⟨_, hxX_feas, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    obtain ⟨w, hwOpt, hwEq⟩ := hP.exists_isDualOptimal_of_bot_lt_primalOptVal
      ((EReal.bot_lt_coe (-y₀)).trans_le hprimal_ge)
    have hw_feas := (ProperCone.isDualOptimal_iff_dualOptVal_eq.mp hwOpt).1
    rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_prodLp, ProperCone.innerDual_psdCone,
      (ProperCone.isSelfDual_nonnegOrthant (Fin n × Fin n)).innerDual_eq,
      ProperCone.mem_prodLp_iff, ProperCone.mem_psdCone_iff,
      ProperCone.mem_nonnegOrthant_iff] at hw_feas
    have hw_val : -y₀ ≤ w.ofLp.1 := by
      have hle : ((-y₀ : ℝ) : EReal) ≤ (inner ℝ b w : EReal) := by rw [hwEq]; exact hprimal_ge
      rw [EReal.coe_le_coe_iff] at hle
      have hb_eq : inner ℝ b w = w.ofLp.1 := by
        simp only [b]; rw [WithLp.prod_inner_apply]; simp
      linarith
    have hAdj_rel : ∀ p : E, inner ℝ p (A.adjoint w) =
        w.ofLp.1 * p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inl ()) +
          ∑ ij : Fin n × Fin n, w.ofLp.2.ofLp ij *
            (p.ofLp.1.toMatrix (Sum.inr ij.1) (Sum.inr ij.2) -
              p.ofLp.1.toMatrix (Sum.inl ()) (Sum.inr ij.2) + p.ofLp.2.ofLp ij) := by
      intro p
      have h_inner_real : ∀ a b : ℝ, inner ℝ a b = b * a := fun _ _ ↦ rfl
      rw [ContinuousLinearMap.adjoint_inner_right]
      simp only [A, LinearMap.coe_toContinuousLinearMap', Alin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [WithLp.prod_inner_apply, PiLp.inner_apply]
      simp only [h_inner_real]
    let Z : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ -w.ofLp.2.ofLp (i, j)
    refine ⟨Z, fun i j ↦ ?_, ?_⟩
    · let e_ij : E := WithLp.toLp 2
        (0, WithLp.toLp 2 fun ab : Fin n × Fin n ↦ if ab = (i, j) then 1 else 0)
      have hpos : 0 ≤ inner ℝ e_ij (c_obj - A.adjoint w) := by
        have hcomp := hw_feas.2 (i, j)
        rw [WithLp.prod_inner_apply, inner_zero_left, zero_add, PiLp.inner_apply]
        simpa [e_ij] using hcomp
      have hc0 : inner ℝ e_ij c_obj = 0 := by
        simp only [e_ij, c_obj]; rw [WithLp.prod_inner_apply]; simp
      have hAw : inner ℝ e_ij (A.adjoint w) = w.ofLp.2.ofLp (i, j) := by rw [hAdj_rel]; simp [e_ij]
      rw [inner_sub_right, hc0, hAw] at hpos
      change 0 ≤ -w.ofLp.2.ofLp (i, j)
      linarith
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v ↦ ?_⟩
      · ext p q
        rcases p with _ | i <;> rcases q with _ | j
        · simp only [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁, star_trivial]
        · simp only [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
            star_trivial]
        · simp only [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
            star_trivial]
        · simp only [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
            Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, star_trivial]
          rw [hY_symm.apply i j]; ring
      · let Vmat : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ := Matrix.vecMulVec v v
        have hVmat_symm : Vmat.IsSymm := by
          ext a b; simp [Vmat, Matrix.vecMulVec_apply, mul_comm]
        have hVmat_psd : Vmat.PosSemidef := by
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨hVmat_symm, fun w' ↦ ?_⟩
          have hcalc : star w' ⬝ᵥ (Vmat *ᵥ w') = (∑ i, w' i * v i) ^ 2 := by
            simp only [star_trivial, dotProduct, Matrix.mulVec, Vmat, Matrix.vecMulVec_apply,
              Finset.mul_sum, sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hcalc]; exact sq_nonneg _
        let pV : E := WithLp.toLp 2 (Matrix.SymmFrobenius.ofIsSymm Vmat hVmat_symm, 0)
        have hquad_pos : 0 ≤ inner ℝ pV (c_obj - A.adjoint w) := by
          have htr := hw_feas.1.trace_mul_nonneg hVmat_psd
          have hinner_eq : inner ℝ pV (c_obj - A.adjoint w) =
              ((c_obj - A.adjoint w).ofLp.1.toMatrix * Vmat).trace := by
            simp only [pV]
            rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, inner_zero_left,
              add_zero, Matrix.SymmFrobenius.inner_eq_sum, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
              ← frobInner_eq_sum, frobInner_symm_left hVmat_symm, Matrix.trace_mul_comm]
          rw [hinner_eq]; exact htr
        have hcV : inner ℝ pV c_obj =
            (∑ j : Fin n, yv j * (v (Sum.inl ()) * v (Sum.inr j))) +
              ∑ i : Fin n, ∑ j : Fin n, Y i j * (v (Sum.inr i) * v (Sum.inr j)) := by
          have hv0 : v (Sum.inl default) = v (Sum.inl ()) := rfl
          simp only [pV, c_obj]
          rw [WithLp.prod_inner_apply]
          simp only [inner_zero_right, add_zero,
            Matrix.SymmFrobenius.inner_eq_sum, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Vmat,
            Matrix.vecMulVec_apply, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
            hv0, Cmat, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
            Matrix.replicateRow_apply, Matrix.replicateCol_apply, mul_zero, zero_add,
            Finset.sum_add_distrib]
          have h1 : (∑ j : Fin n, v (Sum.inl ()) * v (Sum.inr j) * (yv j / 2)) +
              (∑ i : Fin n, v (Sum.inr i) * v (Sum.inl ()) * (yv i / 2)) =
              ∑ j : Fin n, yv j * (v (Sum.inl ()) * v (Sum.inr j)) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          have h2 : (∑ i : Fin n, ∑ j : Fin n, v (Sum.inr i) * v (Sum.inr j) * Y i j) =
              ∑ i : Fin n, ∑ j : Fin n, Y i j * (v (Sum.inr i) * v (Sum.inr j)) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          linarith
        have hAwV : inner ℝ pV (A.adjoint w) =
            w.ofLp.1 * (v (Sum.inl ()) * v (Sum.inl ())) -
              ∑ i : Fin n, ∑ j : Fin n, Z i j *
                (v (Sum.inr i) * v (Sum.inr j) - v (Sum.inl ()) * v (Sum.inr j)) := by
          rw [hAdj_rel]
          simp only [pV, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Vmat,
            Matrix.vecMulVec_apply, WithLp.ofLp_zero, Pi.zero_apply, add_zero,
            Fintype.sum_prod_type, Z, neg_mul, Finset.sum_neg_distrib]
          ring
        have hquad_V : inner ℝ pV c_obj - inner ℝ pV (A.adjoint w) =
            star v ⬝ᵥ (Matrix.fromBlocks
              (Matrix.of fun _ _ : Unit ↦ -w.ofLp.1)
              (Matrix.replicateRow Unit fun j ↦ (yv j - ∑ i, Z i j) / 2)
              (Matrix.replicateCol Unit fun i ↦ (yv i - ∑ j, Z j i) / 2)
              (Y + (1 / 2 : ℝ) • (Z + Zᵀ)) *ᵥ v) := by
          rw [hcV, hAwV]
          have hv0 : v (Sum.inl default) = v (Sum.inl ()) := rfl
          simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
            Finset.univ_unique, Finset.sum_singleton, hv0, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
            Matrix.of_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
            Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
            sub_div, Finset.sum_div]
          simp only [sub_mul, add_mul, mul_add, mul_sub, Finset.sum_add_distrib,
            Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
          have hlin_y : (∑ i : Fin n, v (Sum.inl ()) * (yv i / 2 * v (Sum.inr i))) +
              (∑ x : Fin n, v (Sum.inr x) * (yv x / 2 * v (Sum.inl ()))) =
              ∑ j : Fin n, yv j * (v (Sum.inl ()) * v (Sum.inr j)) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          have hswap1 :
              (∑ x : Fin n, ∑ i : Fin n, v (Sum.inr x) * (1 / 2 * Z i x * v (Sum.inr i))) =
              ∑ i : Fin n, ∑ j : Fin n, Z i j / 2 * (v (Sum.inr i) * v (Sum.inr j)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          have hswap2 :
              (∑ x : Fin n, ∑ i : Fin n, v (Sum.inr x) * (1 / 2 * Z x i * v (Sum.inr i))) =
              ∑ i : Fin n, ∑ j : Fin n, Z i j / 2 * (v (Sum.inr i) * v (Sum.inr j)) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          have hcol_z : (∑ x : Fin n, ∑ i : Fin n, v (Sum.inl ()) * (Z i x / 2 * v (Sum.inr x))) =
              ∑ i : Fin n, ∑ j : Fin n, Z i j / 2 * (v (Sum.inl ()) * v (Sum.inr j)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          have hrow : (∑ x : Fin n, ∑ i : Fin n, v (Sum.inr x) * (Z i x / 2 * v (Sum.inl ()))) =
              ∑ i : Fin n, ∑ j : Fin n, Z i j / 2 * (v (Sum.inl ()) * v (Sum.inr j)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          have hquad_y : (∑ x : Fin n, ∑ i : Fin n, v (Sum.inr x) * (Y x i * v (Sum.inr i))) =
              ∑ i : Fin n, ∑ j : Fin n, Y i j * (v (Sum.inr i) * v (Sum.inr j)) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          have hZ_half1 : (∑ i : Fin n, ∑ j : Fin n, Z i j / 2 * (v (Sum.inr i) * v (Sum.inr j))) +
              (∑ i : Fin n, ∑ j : Fin n, Z i j / 2 * (v (Sum.inr i) * v (Sum.inr j))) =
              ∑ i : Fin n, ∑ j : Fin n, Z i j * (v (Sum.inr i) * v (Sum.inr j)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          have hZ_half2 : (∑ i : Fin n, ∑ j : Fin n, Z i j / 2 * (v (Sum.inl ()) * v (Sum.inr j))) +
              (∑ i : Fin n, ∑ j : Fin n, Z i j / 2 * (v (Sum.inl ()) * v (Sum.inr j))) =
              ∑ i : Fin n, ∑ j : Fin n, Z i j * (v (Sum.inl ()) * v (Sum.inr j)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          linarith
        rw [inner_sub_right] at hquad_pos
        have hdiff_y0 : star v ⬝ᵥ (Matrix.fromBlocks
            (Matrix.of fun _ _ : Unit ↦ y₀)
            (Matrix.replicateRow Unit fun j ↦ (yv j - ∑ i, Z i j) / 2)
            (Matrix.replicateCol Unit fun i ↦ (yv i - ∑ j, Z j i) / 2)
            (Y + (1 / 2 : ℝ) • (Z + Zᵀ)) *ᵥ v) -
            star v ⬝ᵥ (Matrix.fromBlocks
              (Matrix.of fun _ _ : Unit ↦ -w.ofLp.1)
              (Matrix.replicateRow Unit fun j ↦ (yv j - ∑ i, Z i j) / 2)
              (Matrix.replicateCol Unit fun i ↦ (yv i - ∑ j, Z j i) / 2)
              (Y + (1 / 2 : ℝ) • (Z + Zᵀ)) *ᵥ v) =
            (y₀ + w.ofLp.1) * v (Sum.inl ()) ^ 2 := by
          have hv0 : v (Sum.inl default) = v (Sum.inl ()) := rfl
          simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
            Finset.univ_unique, Finset.sum_singleton, hv0, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
            Matrix.of_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply]
          ring
        have hy0_nn : 0 ≤ (y₀ + w.ofLp.1) * v (Sum.inl ()) ^ 2 :=
          mul_nonneg (by linarith) (sq_nonneg _)
        linarith
  · exact fun hy_sdp ↦ copositiveSubmodSDPSet_subset_copositiveSubmodConeK n hy_sdp

/-- **Proposition (`\label{prop:sdpmom}`, part 1, set equality under `QSMBSDPTightAt n`)**:
`\mathcal{K}_0 = \mathcal{K}_{\mathrm{SDP}}`. -/
theorem copositiveSubmodConeK_eq_copositiveSubmodSDPSet {n : ℕ} (htight : QSMBSDPTightAt n) :
    (copositiveSubmodConeK n : Set (MomentSpace n)) = copositiveSubmodSDPSet n :=
  Set.ext fun y ↦ mem_copositiveSubmodConeK_iff_sdp htight y

/-- **Proposition (`\label{prop:sdpmom}`, part 1, `n ≤ 3`, `main1.tex:979–980`)**:
Unconditional set equality `\mathcal{K}_0 = \mathcal{K}_{\mathrm{SDP}}` for all `n ≤ 3`. -/
theorem copositiveSubmodConeK_eq_copositiveSubmodSDPSet_of_le_three {n : ℕ} (hn : n ≤ 3) :
    (copositiveSubmodConeK n : Set (MomentSpace n)) = copositiveSubmodSDPSet n :=
  copositiveSubmodConeK_eq_copositiveSubmodSDPSet (qsmb_sdp_tight_of_le_three hn)

/-- **Proposition (`\label{prop:sdpmom}`, part 2, unconditional inclusion,
`main1.tex:954–981`)**: For every dimension `n`, `\mathcal{M}_0 ⊆ \mathcal{M}_{\mathrm{SDP}}`. -/
theorem momentConeM_subset_momentSDPSet (n : ℕ) :
    momentConeM n ⊆ momentSDPSet n := by
  rintro z ⟨m, hm_fin, hm_null, hz0, hz1, hz2_le, hz2_diag⟩
  let W : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ∫ ξ, ξ i * ξ j ∂m
  have hint1 : ∀ i, Integrable (fun ξ : Fin n → ℝ ↦ ξ i) m := fun i ↦
    integrable_of_continuous_of_unitBox_null hm_null (continuous_apply i)
  have hint2 : ∀ i j, Integrable (fun ξ : Fin n → ℝ ↦ ξ i * ξ j) m := fun i j ↦
    integrable_of_continuous_of_unitBox_null hm_null ((continuous_apply i).mul (continuous_apply j))
  refine ⟨W, fun i j ↦ by simpa [W] using hz2_le i j, fun i j ↦ ?_,
    fun i ↦ by simpa [W] using hz2_diag i, ?_⟩
  · dsimp [W]
    refine (integral_mono_ae (hint2 i j) (hint1 i) ?_).trans_eq (hz1 i).symm
    filter_upwards [ae_iff.mpr hm_null] with ξ hξ
    have hxi := mem_unitBox_iff.mp hξ i
    have hxj := mem_unitBox_iff.mp hξ j
    nlinarith
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext p q
      rcases p with _ | i <;> rcases q with _ | j
      · simp only [Matrix.conjTranspose_apply, homogBorderedMatrix_apply₁₁, star_trivial]
      · simp only [Matrix.conjTranspose_apply, homogBorderedMatrix_apply₁₂,
          homogBorderedMatrix_apply₂₁, star_trivial]
      · simp only [Matrix.conjTranspose_apply, homogBorderedMatrix_apply₁₂,
          homogBorderedMatrix_apply₂₁, star_trivial]
      · simp only [Matrix.conjTranspose_apply, homogBorderedMatrix_apply₂₂, star_trivial,
          W, Matrix.of_apply]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ mul_comm _ _)
    · set t : ℝ := v (Sum.inl ())
      set u : Fin n → ℝ := fun i ↦ v (Sum.inr i)
      have hquad : star v ⬝ᵥ (homogBorderedMatrix z.ofLp.1 z.ofLp.2.ofLp.1.ofLp W *ᵥ v) =
          ∫ ξ, (t + ∑ i, u i * ξ i) ^ 2 ∂m := by
        have hlin : (∑ i : Fin n, (2 * t * u i) * z.ofLp.2.ofLp.1.ofLp i) =
            ∫ ξ, (∑ i : Fin n, (2 * t * u i) * ξ i) ∂m := by
          rw [integral_finset_sum' _ fun i _ ↦ (hint1 i).const_mul _]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_const_mul, hz1 i]
        have hbilin : (∑ i : Fin n, ∑ j : Fin n, (u i * u j) * W i j) =
            ∫ ξ, (∑ i : Fin n, ∑ j : Fin n, (u i * u j) * (ξ i * ξ j)) ∂m := by
          rw [integral_finset_sum' _ fun i _ ↦
            integrable_finset_sum' _ fun j _ ↦ (hint2 i j).const_mul _]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finset_sum' _ fun j _ ↦ (hint2 i j).const_mul _]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul]; simp [W]
        have hconst : z.ofLp.1 * t ^ 2 = ∫ _ : Fin n → ℝ, t ^ 2 ∂m := by
          rw [integral_const, smul_eq_mul, hz0]
        have heq_fn : (fun ξ : Fin n → ℝ ↦ (t + ∑ i, u i * ξ i) ^ 2) =
            fun ξ ↦ t ^ 2 + (∑ i, (2 * t * u i) * ξ i) +
              ∑ i, ∑ j, (u i * u j) * (ξ i * ξ j) := by
          ext ξ
          have hlin_fn : (∑ i : Fin n, (2 * t * u i) * ξ i) = 2 * t * ∑ i : Fin n, u i * ξ i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          have hsq : (∑ i : Fin n, u i * ξ i) ^ 2 =
              ∑ i, ∑ j, (u i * u j) * (ξ i * ξ j) := by
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          linarith
        have hint_lin : Integrable (fun ξ : Fin n → ℝ ↦ ∑ i, (2 * t * u i) * ξ i) m :=
          integrable_finset_sum' _ fun i _ ↦ (hint1 i).const_mul _
        have hint_quad : Integrable
            (fun ξ : Fin n → ℝ ↦ ∑ i, ∑ j, (u i * u j) * (ξ i * ξ j)) m :=
          integrable_finset_sum' _ fun i _ ↦ integrable_finset_sum' _ fun j _ ↦
            (hint2 i j).const_mul _
        have hadd1 : (∫ ξ, t ^ 2 + (∑ i, (2 * t * u i) * ξ i) +
              ∑ i, ∑ j, (u i * u j) * (ξ i * ξ j) ∂m) =
            (∫ ξ, t ^ 2 + (∑ i, (2 * t * u i) * ξ i) ∂m) +
              ∫ ξ, ∑ i, ∑ j, (u i * u j) * (ξ i * ξ j) ∂m :=
          integral_add ((integrable_const _).add hint_lin) hint_quad
        have hadd2 : (∫ ξ, t ^ 2 + (∑ i, (2 * t * u i) * ξ i) ∂m) =
            (∫ _ : Fin n → ℝ, t ^ 2 ∂m) + ∫ ξ, ∑ i, (2 * t * u i) * ξ i ∂m :=
          integral_add (integrable_const _) hint_lin
        rw [heq_fn, hadd1, hadd2, ← hconst, ← hlin, ← hbilin]
        have hv0 : v (Sum.inl default) = t := rfl
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
          Finset.univ_unique, Finset.sum_singleton, hv0,
          homogBorderedMatrix_apply₁₁, homogBorderedMatrix_apply₁₂,
          homogBorderedMatrix_apply₂₁, homogBorderedMatrix_apply₂₂,
          u, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        have hcross : (∑ i : Fin n, t * (z.ofLp.2.ofLp.1.ofLp i * v (Sum.inr i))) +
            (∑ x : Fin n, v (Sum.inr x) * (z.ofLp.2.ofLp.1.ofLp x * t)) =
            ∑ x : Fin n, 2 * t * v (Sum.inr x) * z.ofLp.2.ofLp.1.ofLp x := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        have hmat : (∑ x : Fin n, ∑ i : Fin n, v (Sum.inr x) * (W x i * v (Sum.inr i))) =
            ∑ x : Fin n, ∑ i : Fin n, v (Sum.inr x) * v (Sum.inr i) * W x i :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        linarith
      rw [hquad]
      exact integral_nonneg fun ξ ↦ sq_nonneg _

/-- The inner dual of the SDP outer cone `\mathcal{M}_{\mathrm{SDP}}` equals `\mathcal{K}_0`
under `QSMBSDPTightAt n`. -/
theorem innerDual_momentSDPCone {n : ℕ} (htight : QSMBSDPTightAt n) :
    ProperCone.innerDual (momentSDPCone n : Set (MomentSpace n)) = copositiveSubmodConeK n := by
  ext y
  constructor
  · intro hy
    rw [← innerDual_momentConeM n, ProperCone.mem_innerDual]
    exact fun z hz ↦ (ProperCone.mem_innerDual.mp hy) (momentConeM_subset_momentSDPSet n hz)
  · intro hy
    rw [ProperCone.mem_innerDual]
    rintro z ⟨W, hW_lo, hW_hi, hW_diag, hMz_psd⟩
    obtain ⟨hY_sub, Z, hZ_nn, hMy_psd⟩ := (mem_copositiveSubmodConeK_iff_sdp htight y).mp hy
    let My : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ y.ofLp.1)
        (Matrix.replicateRow Unit fun j ↦ (y.ofLp.2.ofLp.1.ofLp j - ∑ i, Z i j) / 2)
        (Matrix.replicateCol Unit fun i ↦ (y.ofLp.2.ofLp.1.ofLp i - ∑ j, Z j i) / 2)
        (y.ofLp.2.ofLp.2.toMatrix + (1 / 2 : ℝ) • (Z + Zᵀ))
    let Mz : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
      homogBorderedMatrix z.ofLp.1 z.ofLp.2.ofLp.1.ofLp W
    have hMy_symm : My.IsSymm := Matrix.isHermitian_iff_isSymm.mp hMy_psd.isHermitian
    have hW_symm : W.IsSymm := by
      ext i j; simp only [Matrix.transpose_apply]
      exact (hMz_psd.isHermitian.apply (Sum.inr j) (Sum.inr i)).symm
    have hfrob_nn : 0 ≤ frobInner My Mz := by
      rw [frobInner_symm_left hMy_symm Mz]
      exact hMy_psd.trace_mul_nonneg hMz_psd
    have hfrob_expand : frobInner My Mz = inner ℝ z y +
        (∑ i : Fin n, ∑ j : Fin n, Z i j * (W i j - z.ofLp.2.ofLp.1.ofLp j)) +
        ∑ i : Fin n, ∑ j : Fin n,
          y.ofLp.2.ofLp.2.toMatrix i j * (W i j - z.ofLp.2.ofLp.2.toMatrix i j) := by
      have hinner_eq : inner ℝ z y = z.ofLp.1 * y.ofLp.1 +
          z.ofLp.2.ofLp.1.ofLp ⬝ᵥ y.ofLp.2.ofLp.1.ofLp +
          frobInner z.ofLp.2.ofLp.2.toMatrix y.ofLp.2.ofLp.2.toMatrix := by
        conv_lhs => rw [eq_mkMomentTriple z, eq_mkMomentTriple y]
        rw [inner_mkMomentTriple]
      rw [hinner_eq]
      simp only [frobInner_eq_sum, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, My, Mz, homogBorderedMatrix_apply₁₁,
        homogBorderedMatrix_apply₁₂, homogBorderedMatrix_apply₂₁,
        homogBorderedMatrix_apply₂₂, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, sub_div, Finset.sum_div]
      simp only [sub_mul, add_mul, mul_add, mul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_mul]
      have hmul0 : y.ofLp.1 * z.ofLp.1 = z.ofLp.1 * y.ofLp.1 := mul_comm _ _
      have hlin : (∑ j : Fin n, y.ofLp.2.ofLp.1.ofLp j / 2 * z.ofLp.2.ofLp.1.ofLp j) +
          (∑ i : Fin n, y.ofLp.2.ofLp.1.ofLp i / 2 * z.ofLp.2.ofLp.1.ofLp i) =
          ∑ i : Fin n, z.ofLp.2.ofLp.1.ofLp i * y.ofLp.2.ofLp.1.ofLp i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hZ_row : (∑ x : Fin n, ∑ i : Fin n, Z i x / 2 * z.ofLp.2.ofLp.1.ofLp x) =
          ∑ i : Fin n, ∑ j : Fin n, Z i j / 2 * z.ofLp.2.ofLp.1.ofLp j :=
        by rw [Finset.sum_comm]
      have hZ_col : (∑ i : Fin n, ∑ j : Fin n, Z j i / 2 * z.ofLp.2.ofLp.1.ofLp i) =
          ∑ i : Fin n, ∑ j : Fin n, Z i j / 2 * z.ofLp.2.ofLp.1.ofLp j :=
        by rw [Finset.sum_comm]
      have hZ_lin_half : (∑ i : Fin n, ∑ j : Fin n, Z i j / 2 * z.ofLp.2.ofLp.1.ofLp j) +
          (∑ i : Fin n, ∑ j : Fin n, Z i j / 2 * z.ofLp.2.ofLp.1.ofLp j) =
          ∑ i : Fin n, ∑ j : Fin n, Z i j * z.ofLp.2.ofLp.1.ofLp j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hZ_mat : (∑ i : Fin n, ∑ j : Fin n, 1 / 2 * Z j i * W i j) =
          ∑ i : Fin n, ∑ j : Fin n, 1 / 2 * Z i j * W i j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hW_symm.apply i j]
      have hZ_W_half : (∑ i : Fin n, ∑ j : Fin n, 1 / 2 * Z i j * W i j) +
          (∑ i : Fin n, ∑ j : Fin n, 1 / 2 * Z i j * W i j) =
          ∑ i : Fin n, ∑ j : Fin n, Z i j * W i j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hY_comm :
          (∑ i : Fin n, ∑ j : Fin n,
            y.ofLp.2.ofLp.2.toMatrix i j * z.ofLp.2.ofLp.2.toMatrix i j) =
          ∑ i : Fin n, ∑ j : Fin n, z.ofLp.2.ofLp.2.toMatrix i j * y.ofLp.2.ofLp.2.toMatrix i j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      linarith
    have hZ_nonpos : (∑ i : Fin n, ∑ j : Fin n, Z i j * (W i j - z.ofLp.2.ofLp.1.ofLp j)) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
      have hWij : W i j ≤ z.ofLp.2.ofLp.1.ofLp j := by rw [← hW_symm.apply i j]; exact hW_hi j i
      exact mul_nonpos_of_nonneg_of_nonpos (hZ_nn i j) (sub_nonpos.mpr hWij)
    have hY_nonpos : (∑ i : Fin n, ∑ j : Fin n,
        y.ofLp.2.ofLp.2.toMatrix i j * (W i j - z.ofLp.2.ofLp.2.toMatrix i j)) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [← hW_diag i]
      · exact mul_nonpos_of_nonpos_of_nonneg (hY_sub i j hij) (sub_nonneg.mpr (hW_lo i j))
    linarith

/-- **Proposition (`\label{prop:sdpmom}`, part 2, proper-cone form, `main1.tex:954–981`)**:
`\mathcal{M}_{\mathrm{SDP}} = \mathcal{M}_0` under `QSMBSDPTightAt n`. -/
theorem momentSDPCone_eq_momentConeProperM {n : ℕ} (htight : QSMBSDPTightAt n) :
    momentSDPCone n = momentConeProperM n := by
  rw [← ProperCone.innerDual_innerDual (momentSDPCone n), innerDual_momentSDPCone htight,
    innerDual_copositiveSubmodConeK n]

/-- **Proposition (`\label{prop:sdpmom}`, part 2, `main1.tex:954–981`)**: Semidefinite
representation of the degree-2 moment cone `\mathcal{M}_0` under `QSMBSDPTightAt n`. -/
theorem momentConeM_eq_momentSDPSet {n : ℕ} (htight : QSMBSDPTightAt n) :
    momentConeM n = momentSDPSet n :=
  congrArg SetLike.coe (momentSDPCone_eq_momentConeProperM htight).symm

/-- **Proposition (`\label{prop:sdpmom}`, part 2, `n ≤ 3`, `main1.tex:979–980`)**:
Unconditional equality `\mathcal{M}_0 = \mathcal{M}_{\mathrm{SDP}}` for all `n ≤ 3`. -/
theorem momentConeM_eq_momentSDPSet_of_le_three {n : ℕ} (hn : n ≤ 3) :
    momentConeM n = momentSDPSet n :=
  momentConeM_eq_momentSDPSet (qsmb_sdp_tight_of_le_three hn)

end SemidefiniteRepresentations

section AmbiguitySetFeasibility

/-- **Equation (`\label{eq:momfeas}`, conic form, `main1.tex:862–875`)**: For `SigmaMat ∈ 𝕊ⁿ`,
the moment ambiguity set `\mathcal{P}` is nonempty if and only if
`(1, μ, SigmaMat) ∈ \mathcal{M}_0`. -/
theorem nonempty_ambiguitySetP_iff {n : ℕ} (μ : Fin n → ℝ)
    {SigmaMat : Matrix (Fin n) (Fin n) ℝ} (hSigma : SigmaMat.IsSymm) :
    (ambiguitySetP n μ SigmaMat).Nonempty ↔
      mkMomentTriple 1 μ hSigma ∈ momentConeM n := by
  constructor
  · rintro ⟨ℙ, hprob, hnull, hmean, hdiag, hlo⟩
    refine ⟨ℙ, inferInstance, hnull, ?_, fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
    · simp only [mkMomentTriple_fst, Measure.real, measure_univ, ENNReal.toReal_one]
    · simp only [mkMomentTriple_snd_fst, hmean i]
    · simp only [mkMomentTriple_snd_snd, hlo i j]
    · simp only [mkMomentTriple_snd_snd, hdiag i]
  · rintro ⟨m, hm_fin, hm_null, hm0, hm1, hm2_le, hm2_diag⟩
    simp only [mkMomentTriple_fst, mkMomentTriple_snd_fst,
      mkMomentTriple_snd_snd] at hm0 hm1 hm2_le hm2_diag
    have hm_univ : m Set.univ = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top m Set.univ)]
      change ENNReal.ofReal (m.real Set.univ) = 1
      rw [← hm0, ENNReal.ofReal_one]
    refine ⟨m, ⟨hm_univ⟩, hm_null, fun i ↦ (hm1 i).symm, fun i ↦ (hm2_diag i).symm, hm2_le⟩

/-- **Equation (`\label{eq:momfeas}`, unconditional SDP necessity, `main1.tex:1023–1035`)**:
For every dimension `n` and `SigmaMat ∈ 𝕊ⁿ`, if the moment ambiguity set `\mathcal{P}` is
nonempty, then there exists `W` with `SigmaMat ≤ W ≤ μ eᵀ`, `diag(SigmaMat) = diag(W)`, and
`[[1, μᵀ], [μ, W]] ⪰ 0`. -/
theorem nonempty_ambiguitySetP_only_if_sdp {n : ℕ} (μ : Fin n → ℝ)
    {SigmaMat : Matrix (Fin n) (Fin n) ℝ} (hSigma : SigmaMat.IsSymm)
    (hne : (ambiguitySetP n μ SigmaMat).Nonempty) :
    ∃ W : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, SigmaMat i j ≤ W i j) ∧
      RLTUpperBound μ W ∧
      (∀ i, SigmaMat i i = W i i) ∧
      (borderedMatrix μ W).PosSemidef := by
  have hmem := momentConeM_subset_momentSDPSet n ((nonempty_ambiguitySetP_iff μ hSigma).mp hne)
  simpa only [mem_momentSDPSet_iff, mkMomentTriple_fst, mkMomentTriple_snd_fst',
    mkMomentTriple_snd_snd, homogBorderedMatrix_one_eq_borderedMatrix] using hmem

/-- **Equation (`\label{eq:momfeas}`, SDP form under `QSMBSDPTightAt n`)**: For
`SigmaMat ∈ 𝕊ⁿ`, under `QSMBSDPTightAt n`, the moment ambiguity set `\mathcal{P}` is nonempty
if and only if there exists `W` with `SigmaMat ≤ W ≤ μ eᵀ`, `diag(SigmaMat) = diag(W)`, and
`[[1, μᵀ], [μ, W]] ⪰ 0`. -/
theorem nonempty_ambiguitySetP_iff_sdp {n : ℕ} (htight : QSMBSDPTightAt n) (μ : Fin n → ℝ)
    {SigmaMat : Matrix (Fin n) (Fin n) ℝ} (hSigma : SigmaMat.IsSymm) :
    (ambiguitySetP n μ SigmaMat).Nonempty ↔
      ∃ W : Matrix (Fin n) (Fin n) ℝ,
        (∀ i j, SigmaMat i j ≤ W i j) ∧
        RLTUpperBound μ W ∧
        (∀ i, SigmaMat i i = W i i) ∧
        (borderedMatrix μ W).PosSemidef := by
  rw [nonempty_ambiguitySetP_iff μ hSigma, momentConeM_eq_momentSDPSet htight]
  simp only [mem_momentSDPSet_iff, mkMomentTriple_fst, mkMomentTriple_snd_fst',
    mkMomentTriple_snd_snd, homogBorderedMatrix_one_eq_borderedMatrix]

/-- **Equation (`\label{eq:momfeas}`, SDP form for `n ≤ 3`, `main1.tex:1036–1038`)**: For
`n ≤ 3` and `SigmaMat ∈ 𝕊ⁿ`, the moment ambiguity set `\mathcal{P}` is nonempty if and only if
there exists `W` with `SigmaMat ≤ W ≤ μ eᵀ`, `diag(SigmaMat) = diag(W)`, and
`[[1, μᵀ], [μ, W]] ⪰ 0`. -/
theorem nonempty_ambiguitySetP_iff_sdp_of_le_three {n : ℕ} (hn : n ≤ 3) (μ : Fin n → ℝ)
    {SigmaMat : Matrix (Fin n) (Fin n) ℝ} (hSigma : SigmaMat.IsSymm) :
    (ambiguitySetP n μ SigmaMat).Nonempty ↔
      ∃ W : Matrix (Fin n) (Fin n) ℝ,
        (∀ i j, SigmaMat i j ≤ W i j) ∧
        RLTUpperBound μ W ∧
        (∀ i, SigmaMat i i = W i i) ∧
        (borderedMatrix μ W).PosSemidef :=
  nonempty_ambiguitySetP_iff_sdp (qsmb_sdp_tight_of_le_three hn) μ hSigma

end AmbiguitySetFeasibility

end Papers.arxiv_2504_03996
