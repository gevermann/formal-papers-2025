/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. G. Cabrera-Padilla, A. Jiménez-Vargas,
   A. Keten Çopur, "On p-summability in weighted Banach spaces of holomorphic functions",
   arXiv:2501.15863, https://arxiv.org/abs/2501.15863. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15863.ChevetSaphar
public import Mathlib.Analysis.Normed.Module.Completion

import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Duality for $p$-Summing Weighted Holomorphic Mappings and Weighted $\mathcal{H}_v$-Spaces

The isometric linear embedding of $\Pi_p^{\mathcal{H}_v}(U, F^*)$ into
$(\mathrm{lin}((v\Delta_v)(U)) \widehat{\otimes}_{d_{p^*}^{\mathcal{H}_v}} F)^*$, its
failure to be surjective in general for all $1 \le p \le \infty$, and the unconditional isometric
identification $\mathcal{H}_v(U, F^*) \simeq_{\mathrm{li}}
(\mathrm{lin}((v\Delta_v)(U)) \widehat{\otimes}_{\|\cdot\|} F)^*$.

## Main declarations

* `Papers.«arxiv-2501.15863».chevetSapharDualPreMap` and
  `Papers.«arxiv-2501.15863».chevetSapharDualMap`: the forward linear isometry
  $\Lambda \colon \Pi_p^{\mathcal{H}_v}(U, F^*) \to_{\mathrm{li}}
  (\mathrm{lin}((v\Delta_v)(U)) \widehat{\otimes}_{d_{p^*}^{\mathcal{H}_v}} F)^*$
  for every $1 \le p \le \infty$.
* `Papers.«arxiv-2501.15863».diskEvalZeroFunctional`,
  `Papers.«arxiv-2501.15863».diskEvalZeroFunctional_not_mem_range`,
  `Papers.«arxiv-2501.15863».refute_chevetSapharDualMap_surjective_at`, and
  `Papers.«arxiv-2501.15863».refute_chevetSapharDualMap_surjective`: refutation under standard
  Lean axioms of surjectivity of $\Lambda$ for every $1 \le p \le \infty$ on the open unit disk
  $\mathbb{D}$ with weight $v(z) = 1 - |z|$.
* `Papers.«arxiv-2501.15863».weightedDualSpaceEquiv`,
  `Papers.«arxiv-2501.15863».weightedDualSpaceEquiv_apply_coe`,
  `Papers.«arxiv-2501.15863».weightedDualSpaceEquiv_symm_apply`,
  `Papers.«arxiv-2501.15863».moleculeCompletionEquiv`, and
  `Papers.«arxiv-2501.15863».weightedDualCompletionEquiv`: unconditional isometric isomorphism
  $\mathcal{H}_v(U, F^*) \simeq_{\mathrm{li}}
  (\mathrm{lin}((v\Delta_v)(U)) \widehat{\otimes}_{\|\cdot\|} F)^*$
  both on `(weightedMoleculeSpace v F).topologicalClosure` and on
  `UniformSpace.Completion (weightedMoleculeSpace v F)`.

## Source correspondence

Formalizes Section 2.3 (`arXiv:2501.15863v5`,
`On-p-summability__v2,_March_24_2026_.tex`):
* Theorem 2.8 (`messi-10`/`theo-dual-classic-00`).
* Corollary 2.9 (`theo-dual-classic`).

## Formalization notes

* Theorem 2.8 (`messi-10`/`theo-dual-classic-00`, `On-p-summability__v2,_March_24_2026_.tex`):
  the map $\Lambda$ is a linear isometry into
  $(\mathrm{lin}((v\Delta_v)(U)) \widehat{\otimes}_{d_{p^*}^{\mathcal{H}_v}} F)^*$ for all
  $1 \le p \le \infty$ (`chevetSapharDualMap`), but surjectivity fails in general for every
  $1 \le p \le \infty$ (`diskEvalZeroFunctional_not_mem_range`,
  `refute_chevetSapharDualMap_surjective`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter Metric Set TopologicalSpace Topology
open scoped ENNReal
open WeightedHolomorphicFunctions
open UniformSpace.Completion

namespace Papers.arxiv_2501_15863

section HolderHelpers

private lemma weightedWeakSup_eq_of_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Opens E} (v : HolomorphicWeight U) {q₁ q₂ : ℝ≥0∞}
    (hq : q₁ = q₂) {n : ℕ} (lam : Fin n → ℂ) (x : Fin n → U) :
    weightedWeakSup v q₁ lam x = weightedWeakSup v q₂ lam x := by
  subst hq; rfl

private lemma sum_norm_mul_norm_le_toLp {A B : Type*} [NormedAddCommGroup A]
    [NormedAddCommGroup B] (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    (u : Fin n → A) (w : Fin n → B) :
    ∑ i : Fin n, ‖u i‖ * ‖w i‖ ≤ ‖WithLp.toLp p u‖ * ‖WithLp.toLp (holderConj p) w‖ := by
  rcases eq_or_lt_of_le (Fact.out : 1 ≤ p) with rfl | hp1
  · calc ∑ i : Fin n, ‖u i‖ * ‖w i‖
        ≤ ∑ i : Fin n, ‖u i‖ * ‖WithLp.toLp (holderConj 1) w‖ := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (_root_.norm_nonneg _)
          rw [holderConj_one]
          exact PiLp.norm_apply_le (WithLp.toLp ∞ w) i
      _ = ‖WithLp.toLp 1 u‖ * ‖WithLp.toLp (holderConj 1) w‖ := by
          rw [← Finset.sum_mul, PiLp.norm_eq_of_L1]
  · rcases eq_or_ne p ∞ with rfl | hp_top
    · calc ∑ i : Fin n, ‖u i‖ * ‖w i‖
          ≤ ∑ i : Fin n, ‖WithLp.toLp ∞ u‖ * ‖w i‖ := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (_root_.norm_nonneg _)
            exact PiLp.norm_apply_le (WithLp.toLp ∞ u) i
        _ = ‖WithLp.toLp ∞ u‖ * ‖WithLp.toLp (holderConj ∞) w‖ := by
            rw [← Finset.mul_sum, holderConj_top, PiLp.norm_eq_of_L1]
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
      have hq1 : 1 < holderConj p := one_lt_holderConj_of_ne_top hp1.le hp_top
      have hq_top : holderConj p ≠ ∞ := holderConj_ne_top_of_one_lt hp1
      have hq_pos : 0 < (holderConj p).toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
      have hpq : Real.HolderConjugate p.toReal (holderConj p).toReal :=
        real_holderConjugate_of_one_lt_of_ne_top hp1 hp_top
      have hHolder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
        (f := fun i : Fin n ↦ ‖u i‖) (g := fun i : Fin n ↦ ‖w i‖) hpq
        (fun i _ ↦ _root_.norm_nonneg _) (fun i _ ↦ _root_.norm_nonneg _)
      refine hHolder.trans_eq ?_
      rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hq_pos]

private lemma fromCompletion_norm_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (φ : StrongDual ℂ X) : ‖φ.fromCompletion‖ = ‖φ‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (_root_.norm_nonneg φ) fun z ↦ ?_
    induction z using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_le (continuous_norm.comp φ.fromCompletion.continuous)
        (continuous_const.mul continuous_norm)
    | ih a =>
      rw [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
      exact φ.le_opNorm a
  · refine ContinuousLinearMap.opNorm_le_bound _ (_root_.norm_nonneg φ.fromCompletion) fun a ↦ ?_
    calc ‖φ a‖ = ‖φ.fromCompletion (a : UniformSpace.Completion X)‖ := by
          rw [ContinuousLinearMap.fromCompletion_apply_coe]
      _ ≤ ‖φ.fromCompletion‖ * ‖(a : UniformSpace.Completion X)‖ :=
          φ.fromCompletion.le_opNorm _
      _ = ‖φ.fromCompletion‖ * ‖a‖ := by rw [UniformSpace.Completion.norm_coe]

end HolderHelpers

section ChevetSapharDualityForward

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Pre-completion linear functional $\Lambda_0(f)$ on
$\mathrm{lin}((v\Delta_v)(U)) \otimes_{d_{p^*}^{\mathcal{H}_v}} F$ induced by
$f \in \Pi_p^{\mathcal{H}_v}(U, F^*)$. -/
def chevetSapharDualPreMap {U : Opens E} {v : HolomorphicWeight U} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : WeightedHolomorphicSumming v (StrongDual ℂ F) p) :
    StrongDual ℂ (ChevetSapharSpace v F (holderConj p)) :=
  LinearMap.mkContinuous
    { toFun γ := γ.toMolecule.1 f.toWeightedHolomorphic
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    ‖f‖ fun γ ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, ChevetSapharSpace.norm_def, chevetSapharNorm_def]
      by_cases hf0 : ‖f‖ = 0
      · have hf_zero : f = 0 := norm_eq_zero.1 hf0
        have hto : f.toWeightedHolomorphic = 0 := by rw [hf_zero]; rfl
        rw [hto, map_zero, norm_zero, hf0, zero_mul]
      · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (_root_.norm_nonneg f) (Ne.symm hf0)
        rw [mul_comm ‖f‖, ← div_le_iff₀ hf_pos]
        obtain ⟨n₀, lam₀, x₀, y₀, h₀⟩ := exists_isMoleculeRep γ.toMolecule
        refine le_csInf ⟨_, n₀, lam₀, x₀, y₀, h₀, rfl⟩ ?_
        rintro _ ⟨n, lam, x, y, h, rfl⟩
        rw [div_le_iff₀ hf_pos, mul_comm _ ‖f‖]
        have hholder := sum_norm_mul_norm_le_toLp p
          (fun i : Fin n ↦ (lam i * (v (x i) : ℂ)) • f.toWeightedHolomorphic (x i)) y
        have hs := norm_toLp_le_weightedHolomorphicSummingNorm f.isSumming lam x
        rw [← WeightedHolomorphicSumming.norm_def] at hs
        calc ‖γ.toMolecule.1 f.toWeightedHolomorphic‖
            = ‖∑ i : Fin n, lam i * (v (x i) : ℂ) * f.toWeightedHolomorphic (x i) (y i)‖ := by
              rw [isMoleculeRep_apply h]
          _ ≤ ∑ i : Fin n, ‖lam i * (v (x i) : ℂ) * f.toWeightedHolomorphic (x i) (y i)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ i : Fin n,
                ‖(lam i * (v (x i) : ℂ)) • f.toWeightedHolomorphic (x i)‖ * ‖y i‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hval : lam i * (v (x i) : ℂ) * f.toWeightedHolomorphic (x i) (y i) =
                  ((lam i * (v (x i) : ℂ)) • f.toWeightedHolomorphic (x i)) (y i) := by
                rw [smul_apply, smul_eq_mul, mul_assoc]
              rw [hval]
              exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖WithLp.toLp p (fun i : Fin n ↦
                  (lam i * (v (x i) : ℂ)) • f.toWeightedHolomorphic (x i))‖ *
                ‖WithLp.toLp (holderConj p) y‖ := hholder
          _ ≤ (‖f‖ * weightedWeakSup v p lam x) * ‖WithLp.toLp (holderConj p) y‖ :=
              mul_le_mul_of_nonneg_right hs (_root_.norm_nonneg _)
          _ = ‖f‖ * (weightedWeakSup v (holderConj (holderConj p)) lam x *
                ‖WithLp.toLp (holderConj p) y‖) := by
              rw [weightedWeakSup_eq_of_eq v (holderConj_holderConj Fact.out)]; ring

@[simp]
theorem chevetSapharDualPreMap_apply {U : Opens E} {v : HolomorphicWeight U} (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : WeightedHolomorphicSumming v (StrongDual ℂ F) p)
    (γ : ChevetSapharSpace v F (holderConj p)) :
    chevetSapharDualPreMap p f γ = γ.toMolecule.1 f.toWeightedHolomorphic := by
  simp [chevetSapharDualPreMap]

private def chevetSapharDualLinear {U : Opens E} {v : HolomorphicWeight U} (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    WeightedHolomorphicSumming v (StrongDual ℂ F) p →ₗ[ℂ]
      StrongDual ℂ (UniformSpace.Completion (ChevetSapharSpace v F (holderConj p))) where
  toFun f := (chevetSapharDualPreMap p f).fromCompletion
  map_add' f₁ f₂ := by
    ext z
    induction z using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq ((chevetSapharDualPreMap p (f₁ + f₂)).fromCompletion.continuous)
        (((chevetSapharDualPreMap p f₁).fromCompletion +
          (chevetSapharDualPreMap p f₂).fromCompletion).continuous)
    | ih γ =>
      simp only [ContinuousLinearMap.fromCompletion_apply_coe, add_apply,
        chevetSapharDualPreMap_apply]
      exact map_add γ.toMolecule.1 f₁.toWeightedHolomorphic f₂.toWeightedHolomorphic
  map_smul' c f := by
    ext z
    induction z using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq ((chevetSapharDualPreMap p (c • f)).fromCompletion.continuous)
        ((c • (chevetSapharDualPreMap p f).fromCompletion).continuous)
    | ih γ =>
      simp only [ContinuousLinearMap.fromCompletion_apply_coe, RingHom.id_apply,
        smul_apply, chevetSapharDualPreMap_apply, smul_eq_mul]
      exact map_smul γ.toMolecule.1 c f.toWeightedHolomorphic

private lemma exists_dual_almost_norm_attaining {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] (φ : StrongDual ℂ G) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : G, ‖y‖ ≤ 1 + ε ∧ φ y = (‖φ‖ : ℂ) := by
  by_cases hφ : φ = 0
  · refine ⟨0, by simp; linarith, by simp [hφ]⟩
  · have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.2 hφ
    have hlt : ‖φ‖ / (1 + ε) < ‖φ‖ := div_lt_self hφ_pos (by linarith)
    have hex : ∃ u : G, ‖u‖ ≤ 1 ∧ ‖φ‖ / (1 + ε) < ‖φ u‖ := by
      by_contra! hle
      have hbd : ‖φ‖ ≤ ‖φ‖ / (1 + ε) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hφ_pos.le (by linarith)) fun w ↦ ?_
        by_cases hw : w = 0
        · simp [hw]
        · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
          have hu_norm : ‖(‖w‖⁻¹ : ℂ) • w‖ ≤ 1 := by
            rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
              inv_mul_cancel₀ hw_pos.ne']
          have h1 := hle ((‖w‖⁻¹ : ℂ) • w) hu_norm
          rw [map_smul, norm_smul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hw_pos.le] at h1
          have h2 := mul_le_mul_of_nonneg_right h1 hw_pos.le
          have h3 : ‖w‖⁻¹ * ‖φ w‖ * ‖w‖ = ‖φ w‖ := by
            rw [mul_comm (‖w‖⁻¹), mul_assoc, inv_mul_cancel₀ hw_pos.ne', mul_one]
          linarith [h2, h3]
      linarith
    obtain ⟨u, hu_norm, hu_val⟩ := hex
    have hφu_pos : 0 < ‖φ u‖ := lt_of_le_of_lt (div_nonneg hφ_pos.le (by linarith)) hu_val
    have hφu_ne : φ u ≠ 0 := norm_ne_zero_iff.1 hφu_pos.ne'
    refine ⟨((‖φ‖ : ℂ) / φ u) • u, ?_, ?_⟩
    · rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hφ_pos.le]
      have hdiv : ‖φ‖ / ‖φ u‖ ≤ 1 + ε := by
        rw [div_le_iff₀ hφu_pos]
        exact ((div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + ε)).1 hu_val).le.trans_eq
          (mul_comm _ _)
      calc (‖φ‖ / ‖φ u‖) * ‖u‖ ≤ (1 + ε) * 1 :=
            mul_le_mul hdiv hu_norm (_root_.norm_nonneg _) (by linarith)
        _ = 1 + ε := mul_one _
    · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hφu_ne]

private lemma exists_dual_lp_vector (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (a : Fin n → ℂ) :
    ∃ t : Fin n → ℂ, ‖WithLp.toLp (holderConj p) t‖ ≤ 1 ∧
      ‖∑ i : Fin n, t i * a i‖ = ‖WithLp.toLp p a‖ := by
  rcases eq_or_lt_of_le (Fact.out : 1 ≤ p) with rfl | hp1
  · let t : Fin n → ℂ := fun i ↦ if a i = 0 then 0 else starRingEnd ℂ (a i) / (‖a i‖ : ℂ)
    have ht_le : ∀ i : Fin n, ‖t i‖ ≤ 1 := fun i ↦ by
      by_cases hi : a i = 0
      · simp [t, hi]
      · have hpos : 0 < ‖a i‖ := norm_pos_iff.2 hi
        simp only [t, hi, ↓reduceIte, norm_div, RCLike.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg hpos.le, div_self hpos.ne', le_rfl]
    have hnorm_t : ‖WithLp.toLp (holderConj 1) t‖ ≤ 1 := by
      rw [holderConj_one, PiLp.norm_eq_ciSup]
      exact Real.iSup_le ht_le zero_le_one
    have hsum : ∑ i : Fin n, t i * a i = ∑ i : Fin n, (‖a i‖ : ℂ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : a i = 0
      · simp [t, hi]
      · have hconj : starRingEnd ℂ (a i) * a i = ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
          simpa [Complex.normSq_eq_norm_sq] using Complex.conj_mul' (a i)
        have hne : (‖a i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.2 hi)
        simp only [t, hi, ↓reduceIte, div_mul_eq_mul_div, hconj]
        push_cast; field_simp [hne]
    have hnorm_sum : ‖∑ i : Fin n, t i * a i‖ = ‖WithLp.toLp 1 a‖ := by
      rw [hsum, ← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ _root_.norm_nonneg (a i)),
        PiLp.norm_eq_of_L1]
    exact ⟨t, hnorm_t, hnorm_sum⟩
  · rcases eq_or_ne p ∞ with rfl | hp_top
    · rcases eq_or_ne n 0 with rfl | hn
      · refine ⟨Fin.elim0, ?_, ?_⟩
        · have h0 : WithLp.toLp (holderConj ∞) (Fin.elim0 : Fin 0 → ℂ) = 0 := by
            ext i; exact Fin.elim0 i
          rw [h0, norm_zero]; exact zero_le_one
        · have h0 : WithLp.toLp ∞ (a : Fin 0 → ℂ) = 0 := by ext i; exact Fin.elim0 i
          rw [h0, norm_zero]; simp
      · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hn)
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n ↦ ‖a i‖)
          Finset.univ_nonempty
        let c₀ : ℂ := if a i₀ = 0 then 0 else starRingEnd ℂ (a i₀) / (‖a i₀‖ : ℂ)
        let t : Fin n → ℂ := fun i ↦ if i = i₀ then c₀ else 0
        have hc₀_le : ‖c₀‖ ≤ 1 := by
          by_cases hi : a i₀ = 0
          · simp [c₀, hi]
          · have hpos : 0 < ‖a i₀‖ := norm_pos_iff.2 hi
            simp only [c₀, hi, ↓reduceIte, norm_div, RCLike.norm_conj, Complex.norm_real,
              Real.norm_of_nonneg hpos.le, div_self hpos.ne', le_rfl]
        have hnorm_t : ‖WithLp.toLp (holderConj ∞) t‖ ≤ 1 := by
          rw [holderConj_top, PiLp.norm_eq_of_L1]
          calc ∑ i : Fin n, ‖WithLp.toLp 1 t i‖
              = ∑ i : Fin n, ‖t i‖ := rfl
            _ = ‖c₀‖ := by
                rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [t, hj])
                  (fun h ↦ absurd (Finset.mem_univ i₀) h)]
                simp [t]
            _ ≤ 1 := hc₀_le
        have hprod : c₀ * a i₀ = (‖a i₀‖ : ℂ) := by
          by_cases hi : a i₀ = 0
          · simp [c₀, hi]
          · have hconj : starRingEnd ℂ (a i₀) * a i₀ = ((‖a i₀‖ ^ 2 : ℝ) : ℂ) := by
              simpa [Complex.normSq_eq_norm_sq] using Complex.conj_mul' (a i₀)
            have hne : (‖a i₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.2 hi)
            simp only [c₀, hi, ↓reduceIte, div_mul_eq_mul_div, hconj]
            push_cast; field_simp [hne]
        have hnorm_sum : ‖∑ i : Fin n, t i * a i‖ = ‖WithLp.toLp ∞ a‖ := by
          have hsum : ∑ i : Fin n, t i * a i = (‖a i₀‖ : ℂ) := by
            rw [Finset.sum_eq_single i₀
              (fun j _ hj ↦ by simp [t, hj])
              (fun h ↦ absurd (Finset.mem_univ i₀) h)]
            simpa [t] using hprod
          rw [hsum, Complex.norm_real, Real.norm_of_nonneg (_root_.norm_nonneg _),
            PiLp.norm_eq_ciSup]
          exact le_antisymm
            (by
              simpa using le_ciSup
                (Set.Finite.bddAbove (Set.finite_range fun i : Fin n ↦ ‖a i‖)) i₀)
            (ciSup_le fun i ↦ hi₀ i (Finset.mem_univ i))
        exact ⟨t, hnorm_t, hnorm_sum⟩
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
      have hq1 : 1 < holderConj p := one_lt_holderConj_of_ne_top hp1.le hp_top
      have hq_top : holderConj p ≠ ∞ := holderConj_ne_top_of_one_lt hp1
      have hq_pos : 0 < (holderConj p).toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
      have hpq : Real.HolderConjugate p.toReal (holderConj p).toReal :=
        real_holderConjugate_of_one_lt_of_ne_top hp1 hp_top
      by_cases ha0 : WithLp.toLp p a = 0
      · refine ⟨0, by simp, ?_⟩
        simp [ha0]
      · set S : ℝ := ‖WithLp.toLp p a‖
        have hS_pos : 0 < S := norm_pos_iff.2 ha0
        have hS_pow : S ^ p.toReal = ∑ i : Fin n, ‖a i‖ ^ p.toReal := by
          dsimp only [S]
          rw [PiLp.norm_eq_sum hp_pos, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
            Real.rpow_nonneg (_root_.norm_nonneg _) _), one_div_mul_cancel hp_pos.ne',
            Real.rpow_one]
        let t : Fin n → ℂ := fun i ↦ if a i = 0 then 0 else
          (((‖a i‖ / S) ^ (p.toReal - 1) : ℝ) : ℂ) * (starRingEnd ℂ (a i) / (‖a i‖ : ℂ))
        have ht_norm_pow : ∀ i : Fin n,
            ‖t i‖ ^ (holderConj p).toReal = ‖a i‖ ^ p.toReal / S ^ p.toReal := fun i ↦ by
          by_cases hi : a i = 0
          · simp [t, hi, Real.zero_rpow hq_pos.ne', Real.zero_rpow hp_pos.ne']
          · have hai_pos : 0 < ‖a i‖ := norm_pos_iff.2 hi
            have hnorm_ti : ‖t i‖ = (‖a i‖ / S) ^ (p.toReal - 1) := by
              simp only [t, hi, ↓reduceIte, norm_mul, Complex.norm_real, norm_div,
                RCLike.norm_conj, Real.norm_of_nonneg hai_pos.le,
                Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg hai_pos.le hS_pos.le) _),
                div_self hai_pos.ne', mul_one]
            rw [hnorm_ti, ← Real.rpow_mul (div_nonneg hai_pos.le hS_pos.le),
              hpq.sub_one_mul_conj, Real.div_rpow hai_pos.le hS_pos.le]
        have hnorm_t : ‖WithLp.toLp (holderConj p) t‖ ≤ 1 := by
          rw [PiLp.norm_eq_sum hq_pos]
          have hsum_eq : ∑ i : Fin n, ‖t i‖ ^ (holderConj p).toReal = 1 := by
            simp_rw [ht_norm_pow]
            rw [← Finset.sum_div, ← hS_pow, div_self (Real.rpow_pos_of_pos hS_pos _).ne']
          rw [hsum_eq, Real.one_rpow]
        have hprod : ∀ i : Fin n, t i * a i =
            ((‖a i‖ ^ p.toReal / S ^ (p.toReal - 1) : ℝ) : ℂ) := fun i ↦ by
          by_cases hi : a i = 0
          · simp [t, hi, Real.zero_rpow hp_pos.ne']
          · have hai_pos : 0 < ‖a i‖ := norm_pos_iff.2 hi
            have hconj : starRingEnd ℂ (a i) * a i = ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
              simpa [Complex.normSq_eq_norm_sq] using Complex.conj_mul' (a i)
            have hne : (‖a i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hai_pos.ne'
            have hdiv_step : (starRingEnd ℂ (a i) / (‖a i‖ : ℂ)) * a i = (‖a i‖ : ℂ) := by
              rw [div_mul_eq_mul_div, hconj]; push_cast; field_simp [hne]
            have hrpow_real : (‖a i‖ / S) ^ (p.toReal - 1) * ‖a i‖ =
                ‖a i‖ ^ p.toReal / S ^ (p.toReal - 1) := by
              rw [Real.div_rpow hai_pos.le hS_pos.le, div_mul_eq_mul_div]
              congr 1
              nth_rw 2 [← Real.rpow_one ‖a i‖]
              rw [← Real.rpow_add hai_pos, sub_add_cancel]
            simp only [t, hi, ↓reduceIte, mul_assoc, hdiv_step]
            exact_mod_cast hrpow_real
        have hsum_eq : ∑ i : Fin n, t i * a i = (S : ℂ) := by
          simp_rw [hprod]
          rw [← Complex.ofReal_sum, ← Finset.sum_div, ← hS_pow]
          have hreal : S ^ p.toReal / S ^ (p.toReal - 1) = S := by
            rw [← Real.rpow_sub hS_pos, sub_sub_cancel, Real.rpow_one]
          exact_mod_cast hreal
        have hnorm_sum : ‖∑ i : Fin n, t i * a i‖ = S := by
          rw [hsum_eq, Complex.norm_real, Real.norm_of_nonneg hS_pos.le]
        exact ⟨t, hnorm_t, hnorm_sum⟩

private lemma norm_chevetSapharDualMap_eq {U : Opens E} {v : HolomorphicWeight U} (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : WeightedHolomorphicSumming v (StrongDual ℂ F) p) :
    ‖chevetSapharDualLinear (v := v) (F := F) p f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · rw [show chevetSapharDualLinear (v := v) (F := F) p f =
        (chevetSapharDualPreMap p f).fromCompletion from rfl, fromCompletion_norm_eq]
    exact LinearMap.mkContinuous_norm_le _ (_root_.norm_nonneg f) _
  · rw [WeightedHolomorphicSumming.norm_def]
    refine weightedHolomorphicSummingNorm_le p (_root_.norm_nonneg _) fun n lam x ↦ ?_
    have hstep : ∀ ε : ℝ, 0 < ε →
        ‖WithLp.toLp p (fun i : Fin n ↦
          (lam i * (v (x i) : ℂ)) • f.toWeightedHolomorphic (x i))‖ ≤
          (1 + ε) * (‖chevetSapharDualLinear (v := v) (F := F) p f‖ *
            weightedWeakSup v p lam x) := by
      intro ε hε
      have hex : ∀ i : Fin n, ∃ y : F, ‖y‖ ≤ 1 + ε ∧
          f.toWeightedHolomorphic (x i) y = (‖f.toWeightedHolomorphic (x i)‖ : ℂ) :=
        fun i ↦ exists_dual_almost_norm_attaining (f.toWeightedHolomorphic (x i)) hε
      choose y hy_norm hy_val using hex
      let a : Fin n → ℂ := fun i ↦ lam i * (v (x i) : ℂ) * (‖f.toWeightedHolomorphic (x i)‖ : ℂ)
      obtain ⟨t, ht_norm, ht_sum⟩ := exists_dual_lp_vector p a
      have ha_norm : ‖WithLp.toLp p a‖ = ‖WithLp.toLp p (fun i : Fin n ↦
          (lam i * (v (x i) : ℂ)) • f.toWeightedHolomorphic (x i))‖ := by
        refine le_antisymm (PiLp.norm_mono fun i ↦ ?_) (PiLp.norm_mono fun i ↦ ?_)
        · simp only [a, norm_mul, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (v.pos _).le, Real.norm_of_nonneg (_root_.norm_nonneg _), le_rfl]
        · simp only [a, norm_mul, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (v.pos _).le, Real.norm_of_nonneg (_root_.norm_nonneg _), le_rfl]
      let mol : StrongDual ℂ (WeightedHolomorphic v (StrongDual ℂ F)) :=
        ∑ i : Fin n, lam i • weightedEvalTensor v (x i) (t i • y i)
      have hmol_mem : mol ∈ weightedMoleculeSpace v F :=
        (weightedMoleculeSpace v F).sum_mem fun i _ ↦
          (weightedMoleculeSpace v F).smul_mem _ (weightedEvalTensor_mem v (x i) (t i • y i))
      let γ : ChevetSapharSpace v F (holderConj p) :=
        ChevetSapharSpace.ofMolecule (holderConj p) ⟨mol, hmol_mem⟩
      have hrep : IsMoleculeRep γ.toMolecule lam x (fun i ↦ t i • y i) := by
        rw [isMoleculeRep_iff, ChevetSapharSpace.toMolecule_ofMolecule]
      have hγ_norm : ‖γ‖ ≤ (1 + ε) * weightedWeakSup v p lam x := by
        rw [ChevetSapharSpace.norm_def]
        calc chevetSapharNorm v F (holderConj p) γ.toMolecule
            ≤ weightedWeakSup v (holderConj (holderConj p)) lam x *
                ‖WithLp.toLp (holderConj p) (fun i ↦ t i • y i)‖ := chevetSapharNorm_le hrep
          _ = weightedWeakSup v p lam x *
                ‖WithLp.toLp (holderConj p) (fun i ↦ t i • y i)‖ := by
                rw [weightedWeakSup_eq_of_eq v (holderConj_holderConj Fact.out)]
          _ ≤ weightedWeakSup v p lam x * ((1 + ε) * ‖WithLp.toLp (holderConj p) t‖) := by
                refine mul_le_mul_of_nonneg_left ?_ (weightedWeakSup_nonneg v p lam x)
                have hmono : ‖WithLp.toLp (holderConj p) (fun i ↦ t i • y i)‖ ≤
                    ‖WithLp.toLp (holderConj p) (fun i ↦ (1 + ε) • t i)‖ := by
                  refine PiLp.norm_mono fun i ↦ ?_
                  rw [PiLp.toLp_apply, PiLp.toLp_apply, norm_smul, norm_smul,
                    Real.norm_of_nonneg (by linarith)]
                  exact (mul_le_mul_of_nonneg_left (hy_norm i) (_root_.norm_nonneg _)).trans_eq
                    (mul_comm _ _)
                have hsm : WithLp.toLp (holderConj p) (fun i : Fin n ↦ (1 + ε) • t i) =
                    (1 + ε) • WithLp.toLp (holderConj p) t := rfl
                rw [hsm, norm_smul, Real.norm_of_nonneg (by linarith)] at hmono
                exact hmono
          _ ≤ weightedWeakSup v p lam x * ((1 + ε) * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht_norm (by linarith))
                  (weightedWeakSup_nonneg v p lam x)
          _ = (1 + ε) * weightedWeakSup v p lam x := by ring
      have heval : chevetSapharDualLinear (v := v) (F := F) p f
            (γ : UniformSpace.Completion (ChevetSapharSpace v F (holderConj p))) =
          ∑ i : Fin n, t i * a i := by
        change (chevetSapharDualPreMap p f).fromCompletion (γ : UniformSpace.Completion _) = _
        rw [ContinuousLinearMap.fromCompletion_apply_coe, chevetSapharDualPreMap_apply,
          isMoleculeRep_apply hrep]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [a, map_smul, smul_eq_mul, hy_val i]; ring
      calc ‖WithLp.toLp p (fun i : Fin n ↦
              (lam i * (v (x i) : ℂ)) • f.toWeightedHolomorphic (x i))‖
          = ‖WithLp.toLp p a‖ := ha_norm.symm
        _ = ‖∑ i : Fin n, t i * a i‖ := ht_sum.symm
        _ = ‖chevetSapharDualLinear (v := v) (F := F) p f
              (γ : UniformSpace.Completion (ChevetSapharSpace v F (holderConj p)))‖ :=
            congrArg norm heval.symm
        _ ≤ ‖chevetSapharDualLinear (v := v) (F := F) p f‖ *
              ‖(γ : UniformSpace.Completion (ChevetSapharSpace v F (holderConj p)))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖chevetSapharDualLinear (v := v) (F := F) p f‖ * ‖γ‖ := by
            rw [UniformSpace.Completion.norm_coe]
        _ ≤ ‖chevetSapharDualLinear (v := v) (F := F) p f‖ *
              ((1 + ε) * weightedWeakSup v p lam x) :=
            mul_le_mul_of_nonneg_left hγ_norm (_root_.norm_nonneg _)
        _ = (1 + ε) * (‖chevetSapharDualLinear (v := v) (F := F) p f‖ *
              weightedWeakSup v p lam x) := by ring
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set R : ℝ := ‖chevetSapharDualLinear (v := v) (F := F) p f‖ * weightedWeakSup v p lam x
    have hR : 0 ≤ R := mul_nonneg (_root_.norm_nonneg _) (weightedWeakSup_nonneg v p lam x)
    have h1 := hstep (δ / (R + 1)) (div_pos hδ (by linarith))
    have hdiv : (δ / (R + 1)) * R ≤ δ := by
      calc (δ / (R + 1)) * R = δ * (R / (R + 1)) := by ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 (by linarith)) hδ.le
        _ = δ := mul_one _
    linarith [h1, hdiv]

/-- Forward linear isometry $\Lambda \colon \Pi_p^{\mathcal{H}_v}(U, F^*) \to_{\mathrm{li}}
(\mathrm{lin}((v\Delta_v)(U)) \widehat{\otimes}_{d_{p^*}^{\mathcal{H}_v}} F)^*$
defined on finite molecules by
$\Lambda(f)(\sum_{i=1}^n \lambda_i v(x_i)\delta_{x_i} \otimes y_i) =
\sum_{i=1}^n \lambda_i v(x_i) \langle f(x_i), y_i \rangle$
for every $1 \le p \le \infty$. -/
def chevetSapharDualMap {U : Opens E} {v : HolomorphicWeight U} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    WeightedHolomorphicSumming v (StrongDual ℂ F) p →ₗᵢ[ℂ]
      StrongDual ℂ (UniformSpace.Completion (ChevetSapharSpace v F (holderConj p))) :=
  { chevetSapharDualLinear p with
    norm_map' := norm_chevetSapharDualMap_eq p }

@[simp]
theorem chevetSapharDualMap_apply_coe {U : Opens E} {v : HolomorphicWeight U} (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : WeightedHolomorphicSumming v (StrongDual ℂ F) p)
    (γ : ChevetSapharSpace v F (holderConj p)) :
    chevetSapharDualMap p f (γ : UniformSpace.Completion (ChevetSapharSpace v F (holderConj p))) =
      γ.toMolecule.1 f.toWeightedHolomorphic :=
  ContinuousLinearMap.fromCompletion_apply_coe (chevetSapharDualPreMap p f) γ

theorem chevetSapharDualMap_apply_rep {U : Opens E} {v : HolomorphicWeight U} (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : WeightedHolomorphicSumming v (StrongDual ℂ F) p)
    {γ : ChevetSapharSpace v F (holderConj p)} {n : ℕ} {lam : Fin n → ℂ} {x : Fin n → U}
    {y : Fin n → F} (h : IsMoleculeRep γ.toMolecule lam x y) :
    chevetSapharDualMap p f (γ : UniformSpace.Completion (ChevetSapharSpace v F (holderConj p))) =
      ∑ i : Fin n, lam i * (v (x i) : ℂ) * f.toWeightedHolomorphic (x i) (y i) := by
  rw [chevetSapharDualMap_apply_coe, isMoleculeRep_apply h]

/-- Norm preservation $\|\Lambda(f)\| = \pi_p^{\mathcal{H}_v}(f)$ for all $1 \le p \le \infty$. -/
theorem norm_chevetSapharDualMap {U : Opens E} {v : HolomorphicWeight U} (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : WeightedHolomorphicSumming v (StrongDual ℂ F) p) :
    ‖chevetSapharDualMap (v := v) (F := F) p f‖ = ‖f‖ :=
  (chevetSapharDualMap p).norm_map f

end ChevetSapharDualityForward

section ChevetSapharDualityCounterexample

private def diskSumAtZero {n : ℕ} (lam : Fin n → ℂ) (x : Fin n → diskOpen)
    (y : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, if x i = diskPt0 then lam i * (diskWeight (x i) : ℂ) * y i else 0

private lemma diskSumAtZero_eq_lagrange {γ : weightedMoleculeSpace diskWeight ℂ} {n : ℕ}
    {lam : Fin n → ℂ} {x : Fin n → diskOpen} {y : Fin n → ℂ}
    (h : IsMoleculeRep γ lam x y) {T : Finset ℂ} (hxT : ∀ i : Fin n, (x i).1 ∈ T) :
    diskSumAtZero lam x y =
      γ.1 (smulLeft (diskLagrangeWeighted T 0) (ContinuousLinearMap.id ℂ ℂ)) := by
  rw [isMoleculeRep_apply h, diskSumAtZero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxi : x i = diskPt0
  · rw [hxi]
    simp only [↓reduceIte, smulLeft_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [diskLagrangeWeighted_eq_one T diskPt0_val, one_mul]
  · have hne : (x i).1 ≠ 0 := fun heq ↦ hxi (Subtype.ext (heq.trans diskPt0_val.symm))
    have hzero := diskLagrangeWeighted_of_mem_ne (hxT i) hne
    simp [hxi, smulLeft_apply, hzero]

private lemma diskSumAtZero_well_defined {γ : weightedMoleculeSpace diskWeight ℂ}
    {n₁ : ℕ} {lam₁ : Fin n₁ → ℂ} {x₁ : Fin n₁ → diskOpen} {y₁ : Fin n₁ → ℂ}
    (h₁ : IsMoleculeRep γ lam₁ x₁ y₁)
    {n₂ : ℕ} {lam₂ : Fin n₂ → ℂ} {x₂ : Fin n₂ → diskOpen} {y₂ : Fin n₂ → ℂ}
    (h₂ : IsMoleculeRep γ lam₂ x₂ y₂) :
    diskSumAtZero lam₁ x₁ y₁ = diskSumAtZero lam₂ x₂ y₂ := by
  classical
  let T : Finset ℂ :=
    (Finset.univ.image fun i : Fin n₁ ↦ (x₁ i).1) ∪
      (Finset.univ.image fun i : Fin n₂ ↦ (x₂ i).1)
  have hx₁ : ∀ i : Fin n₁, (x₁ i).1 ∈ T := fun i ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hx₂ : ∀ i : Fin n₂, (x₂ i).1 ∈ T := fun i ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact (diskSumAtZero_eq_lagrange h₁ hx₁).trans (diskSumAtZero_eq_lagrange h₂ hx₂).symm

private def diskEvalZeroScalar (γ : weightedMoleculeSpace diskWeight ℂ) : ℂ :=
  let h := exists_isMoleculeRep γ
  diskSumAtZero h.choose_spec.choose h.choose_spec.choose_spec.choose
    h.choose_spec.choose_spec.choose_spec.choose

private lemma diskEvalZeroScalar_eq_rep {γ : weightedMoleculeSpace diskWeight ℂ} {n : ℕ}
    {lam : Fin n → ℂ} {x : Fin n → diskOpen} {y : Fin n → ℂ}
    (h : IsMoleculeRep γ lam x y) :
    diskEvalZeroScalar γ = diskSumAtZero lam x y := by
  let hex := exists_isMoleculeRep γ
  exact diskSumAtZero_well_defined hex.choose_spec.choose_spec.choose_spec.choose_spec h

private lemma diskEvalZeroScalar_add (γ₁ γ₂ : weightedMoleculeSpace diskWeight ℂ) :
    diskEvalZeroScalar (γ₁ + γ₂) = diskEvalZeroScalar γ₁ + diskEvalZeroScalar γ₂ := by
  obtain ⟨n₁, lam₁, x₁, y₁, h₁⟩ := exists_isMoleculeRep γ₁
  obtain ⟨n₂, lam₂, x₂, y₂, h₂⟩ := exists_isMoleculeRep γ₂
  rw [diskEvalZeroScalar_eq_rep (isMoleculeRep_add h₁ h₂), diskEvalZeroScalar_eq_rep h₁,
    diskEvalZeroScalar_eq_rep h₂, diskSumAtZero, diskSumAtZero, diskSumAtZero, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by simp

private lemma diskEvalZeroScalar_smul (c : ℂ) (γ : weightedMoleculeSpace diskWeight ℂ) :
    diskEvalZeroScalar (c • γ) = c * diskEvalZeroScalar γ := by
  obtain ⟨n, lam, x, y, h⟩ := exists_isMoleculeRep γ
  rw [diskEvalZeroScalar_eq_rep (isMoleculeRep_smul c h), diskEvalZeroScalar_eq_rep h,
    diskSumAtZero, diskSumAtZero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxi : x i = diskPt0 <;> simp [hxi, mul_assoc]

private def diskConstOne : WeightedHolomorphic diskWeight ℂ :=
  WeightedHolomorphic.of diskWeight (fun _ ↦ 1) (differentiableOn_const 1 (s := (diskOpen : Set ℂ)))
    1 fun _ ↦ by simp

private lemma norm_diskConstOne_le : ‖diskConstOne‖ ≤ 1 :=
  (WeightedHolomorphic.norm_le_iff zero_le_one).2 fun z ↦ by
    simp only [diskConstOne, WeightedHolomorphic.of_apply, norm_one, mul_one]
    exact diskWeight_le_one z

private lemma diskEvalZeroScalar_norm_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ : ChevetSapharSpace diskWeight ℂ (holderConj p)) :
    ‖diskEvalZeroScalar γ.toMolecule‖ ≤ 1 * ‖γ‖ := by
  rw [one_mul, ChevetSapharSpace.norm_def, chevetSapharNorm_def]
  obtain ⟨n₀, lam₀, x₀, y₀, h₀⟩ := exists_isMoleculeRep γ.toMolecule
  refine le_csInf ⟨_, n₀, lam₀, x₀, y₀, h₀, rfl⟩ ?_
  rintro _ ⟨n, lam, x, y, h, rfl⟩
  rw [diskEvalZeroScalar_eq_rep h, diskSumAtZero]
  have hterm : ∀ i : Fin n,
      ‖if x i = diskPt0 then lam i * (diskWeight (x i) : ℂ) * y i else 0‖ ≤
        ‖(lam i * (diskWeight (x i) : ℂ)) • diskConstOne (x i)‖ * ‖y i‖ := fun i ↦ by
    have hone : diskConstOne (x i) = 1 := WeightedHolomorphic.of_apply _ _ _ _ _ (x i)
    by_cases hxi : x i = diskPt0
    · simp only [hxi, ↓reduceIte]
      have hone0 : diskConstOne diskPt0 = 1 := WeightedHolomorphic.of_apply _ _ _ _ _ diskPt0
      simp only [hone0, smul_eq_mul, mul_one, norm_mul, le_rfl]
    · simp only [hxi, ↓reduceIte, norm_zero]
      exact mul_nonneg (_root_.norm_nonneg _) (_root_.norm_nonneg _)
  have hholder := sum_norm_mul_norm_le_toLp p
    (fun i : Fin n ↦ (lam i * (diskWeight (x i) : ℂ)) • diskConstOne (x i)) y
  calc ‖∑ i : Fin n, if x i = diskPt0 then lam i * (diskWeight (x i) : ℂ) * y i else 0‖
      ≤ ∑ i : Fin n, ‖if x i = diskPt0 then lam i * (diskWeight (x i) : ℂ) * y i else 0‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin n, ‖(lam i * (diskWeight (x i) : ℂ)) • diskConstOne (x i)‖ * ‖y i‖ :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ ≤ ‖WithLp.toLp p (fun i : Fin n ↦
            (lam i * (diskWeight (x i) : ℂ)) • diskConstOne (x i))‖ *
          ‖WithLp.toLp (holderConj p) y‖ := hholder
    _ ≤ weightedWeakSup diskWeight p lam x * ‖WithLp.toLp (holderConj p) y‖ :=
        mul_le_mul_of_nonneg_right (le_weightedWeakSup diskWeight p lam x norm_diskConstOne_le)
          (_root_.norm_nonneg _)
    _ = weightedWeakSup diskWeight (holderConj (holderConj p)) lam x *
          ‖WithLp.toLp (holderConj p) y‖ := by
        rw [weightedWeakSup_eq_of_eq diskWeight (holderConj_holderConj Fact.out)]

private def diskEvalZeroPre (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StrongDual ℂ (ChevetSapharSpace diskWeight ℂ (holderConj p)) :=
  LinearMap.mkContinuous
    { toFun γ := diskEvalZeroScalar γ.toMolecule
      map_add' γ₁ γ₂ := diskEvalZeroScalar_add γ₁.toMolecule γ₂.toMolecule
      map_smul' c γ := diskEvalZeroScalar_smul c γ.toMolecule }
    1 (diskEvalZeroScalar_norm_le p)

/-- Explicit continuous linear functional
$\varphi_0 \in (\mathrm{lin}((v\Delta_v)(\mathbb{D})) \widehat{\otimes}_{d_{p^*}^{\mathcal{H}_v}}
\mathbb{C})^*$
defined on finite molecules by
$\varphi_0(\sum_{i=1}^n \lambda_i v(x_i)\delta_{x_i} \otimes y_i) =
\sum_{x_i = 0} \lambda_i v(0) y_i$,
which is continuous for $d_{p^*}^{\mathcal{H}_v}$ for every $1 \le p \le \infty$ yet cannot lie in
the range of `chevetSapharDualMap`. -/
def diskEvalZeroFunctional (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StrongDual ℂ (UniformSpace.Completion (ChevetSapharSpace diskWeight ℂ (holderConj p))) :=
  (diskEvalZeroPre p).fromCompletion

theorem diskEvalZeroFunctional_apply_weightedEvalTensor_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    diskEvalZeroFunctional p
        ((ChevetSapharSpace.ofMolecule (holderConj p)
          ⟨weightedEvalTensor diskWeight diskPt0 (1 : ℂ),
            weightedEvalTensor_mem diskWeight diskPt0 (1 : ℂ)⟩ :
          ChevetSapharSpace diskWeight ℂ (holderConj p)) :
          UniformSpace.Completion (ChevetSapharSpace diskWeight ℂ (holderConj p))) = 1 := by
  rw [diskEvalZeroFunctional, ContinuousLinearMap.fromCompletion_apply_coe]
  change diskEvalZeroScalar (ChevetSapharSpace.ofMolecule (holderConj p)
    ⟨weightedEvalTensor diskWeight diskPt0 (1 : ℂ),
      weightedEvalTensor_mem diskWeight diskPt0 (1 : ℂ)⟩).toMolecule = 1
  rw [ChevetSapharSpace.toMolecule_ofMolecule,
    diskEvalZeroScalar_eq_rep (isMoleculeRep_single diskWeight diskPt0 (1 : ℂ)), diskSumAtZero]
  simp [diskPt0_val]

theorem diskEvalZeroFunctional_apply_weightedEvalTensor_of_ne (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {z : diskOpen} (hz : z ≠ diskPt0) :
    diskEvalZeroFunctional p
        ((ChevetSapharSpace.ofMolecule (holderConj p)
          ⟨weightedEvalTensor diskWeight z (1 : ℂ),
            weightedEvalTensor_mem diskWeight z (1 : ℂ)⟩ :
          ChevetSapharSpace diskWeight ℂ (holderConj p)) :
          UniformSpace.Completion (ChevetSapharSpace diskWeight ℂ (holderConj p))) = 0 := by
  rw [diskEvalZeroFunctional, ContinuousLinearMap.fromCompletion_apply_coe]
  change diskEvalZeroScalar (ChevetSapharSpace.ofMolecule (holderConj p)
    ⟨weightedEvalTensor diskWeight z (1 : ℂ),
      weightedEvalTensor_mem diskWeight z (1 : ℂ)⟩).toMolecule = 0
  rw [ChevetSapharSpace.toMolecule_ofMolecule,
    diskEvalZeroScalar_eq_rep (isMoleculeRep_single diskWeight z (1 : ℂ)), diskSumAtZero]
  simp [hz]

/-- Counterexample functional witness: for every $1 \le p \le \infty$, `diskEvalZeroFunctional p` is
not in the range of `chevetSapharDualMap p` on the open unit disk with weight $v(z) = 1 - |z|$. -/
theorem diskEvalZeroFunctional_not_mem_range (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    diskEvalZeroFunctional p ∉
      Set.range (chevetSapharDualMap (v := diskWeight) (F := ℂ) p) := by
  rintro ⟨f, hf⟩
  have hval0 : f.toWeightedHolomorphic diskPt0 1 = 1 := by
    have h1 := congrArg (fun φ : StrongDual ℂ
        (UniformSpace.Completion (ChevetSapharSpace diskWeight ℂ (holderConj p))) ↦
      φ ((ChevetSapharSpace.ofMolecule (holderConj p)
        ⟨weightedEvalTensor diskWeight diskPt0 (1 : ℂ),
          weightedEvalTensor_mem diskWeight diskPt0 (1 : ℂ)⟩ :
        ChevetSapharSpace diskWeight ℂ (holderConj p)) :
        UniformSpace.Completion (ChevetSapharSpace diskWeight ℂ (holderConj p)))) hf
    rw [chevetSapharDualMap_apply_coe, diskEvalZeroFunctional_apply_weightedEvalTensor_zero,
      ChevetSapharSpace.toMolecule_ofMolecule] at h1
    simpa [diskPt0_val] using h1
  have hval_ne : ∀ z : diskOpen, z ≠ diskPt0 → f.toWeightedHolomorphic z 1 = 0 := by
    intro z hz
    have h1 := congrArg (fun φ : StrongDual ℂ
        (UniformSpace.Completion (ChevetSapharSpace diskWeight ℂ (holderConj p))) ↦
      φ ((ChevetSapharSpace.ofMolecule (holderConj p)
        ⟨weightedEvalTensor diskWeight z (1 : ℂ),
          weightedEvalTensor_mem diskWeight z (1 : ℂ)⟩ :
        ChevetSapharSpace diskWeight ℂ (holderConj p)) :
        UniformSpace.Completion (ChevetSapharSpace diskWeight ℂ (holderConj p)))) hf
    rw [chevetSapharDualMap_apply_coe, diskEvalZeroFunctional_apply_weightedEvalTensor_of_ne p hz,
      ChevetSapharSpace.toMolecule_ofMolecule] at h1
    have hw : (diskWeight z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (diskWeight.ne_zero z)
    have hmul : (diskWeight z : ℂ) * f.toWeightedHolomorphic z 1 = 0 := by
      simpa [weightedEvalTensor_apply] using h1
    exact (mul_eq_zero.1 hmul).resolve_left hw
  let g : ℂ → ℂ := fun w ↦ f.toWeightedHolomorphic.extend w 1
  have hg_cont : ContinuousAt g 0 := by
    have hdiff : ContinuousOn g diskOpen :=
      (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).continuous.comp_continuousOn
        f.toWeightedHolomorphic.differentiableOn_extend.continuousOn
    exact hdiff.continuousAt (diskOpen.isOpen.mem_nhds (by simp : (0 : ℂ) ∈ diskOpen))
  have hg0 : g 0 = 1 := by
    rw [show g 0 = f.toWeightedHolomorphic.extend 0 1 from rfl, ← diskPt0_val,
      f.toWeightedHolomorphic.extend_apply diskPt0, hval0]
  let seq : ℕ → ℂ := fun k ↦ ((((k : ℝ) + 2)⁻¹ : ℝ) : ℂ)
  have hseq_mem : ∀ k : ℕ, seq k ∈ diskOpen := fun k ↦ by
    rw [mem_diskOpen_iff, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 2)⁻¹), inv_lt_one_iff₀]
    right; linarith
  have hseq_ne : ∀ k : ℕ, (⟨seq k, hseq_mem k⟩ : diskOpen) ≠ diskPt0 := fun k h ↦ by
    have hval := congrArg Subtype.val h
    dsimp only [seq] at hval
    rw [diskPt0_val] at hval
    have hre := congrArg Complex.re hval
    simp only [Complex.ofReal_re, Complex.zero_re] at hre
    have hpos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
    linarith
  have hg_seq : ∀ k : ℕ, g (seq k) = 0 := fun k ↦ by
    change f.toWeightedHolomorphic.extend (⟨seq k, hseq_mem k⟩ : diskOpen).1 1 = 0
    rw [f.toWeightedHolomorphic.extend_apply, hval_ne _ (hseq_ne k)]
  have htend_seq : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
    have htendR : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      have h1 : (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) = fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
        funext k; push_cast; ring
      rw [h1]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    change Tendsto (Complex.ofReal ∘ fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℂ))
    simpa only [Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp htendR
  have htend_g := hg_cont.tendsto.comp htend_seq
  have htend_zero : Tendsto (fun k : ℕ ↦ g (seq k)) atTop (𝓝 (0 : ℂ)) := by
    simp_rw [hg_seq]; exact tendsto_const_nhds
  have hcontr : (0 : ℂ) = 1 := tendsto_nhds_unique htend_zero (hg0 ▸ htend_g)
  exact zero_ne_one hcontr

/-- Counterexample refutation at fixed $p$: for every $1 \le p \le \infty$,
`chevetSapharDualMap p` fails to be surjective onto
$(\mathrm{lin}((v\Delta_v)(U)) \widehat{\otimes}_{d_{p^*}^{\mathcal{H}_v}} F)^*$
under all standing hypotheses. -/
theorem refute_chevetSapharDualMap_surjective_at (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ (∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      (U : Opens E) (v : HolomorphicWeight U), Nonempty U →
      Function.Surjective (chevetSapharDualMap (v := v) (F := F) p)) := by
  intro h
  have hsurj := h ℂ ℂ diskOpen diskWeight ⟨diskPt0⟩
  obtain ⟨f, hf⟩ := hsurj (diskEvalZeroFunctional p)
  exact diskEvalZeroFunctional_not_mem_range p ⟨f, hf⟩

/-- Surjectivity of `chevetSapharDualMap` onto
$(\mathrm{lin}((v\Delta_v)(U)) \widehat{\otimes}_{d_{p^*}^{\mathcal{H}_v}} F)^*$
fails in general under standard Lean axioms. -/
theorem refute_chevetSapharDualMap_surjective :
    ¬ (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
      [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      (U : Opens E) (v : HolomorphicWeight U), Nonempty U →
      Function.Surjective (chevetSapharDualMap (v := v) (F := F) p)) := by
  intro h
  exact refute_chevetSapharDualMap_surjective_at 1 (h 1)

end ChevetSapharDualityCounterexample

section Corollary39Unconditional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def weightedDualForwardLinear {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    WeightedHolomorphic v (StrongDual ℂ F) →ₗ[ℂ]
      StrongDual ℂ (weightedMoleculeSpace v F).topologicalClosure where
  toFun f :=
    LinearMap.mkContinuous
      { toFun := fun γ : (weightedMoleculeSpace v F).topologicalClosure ↦ γ.1 f
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
      ‖f‖ fun γ ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, mul_comm]
        exact γ.1.le_opNorm f
  map_add' _ _ := by ext γ; simp
  map_smul' _ _ := by ext γ; simp [smul_eq_mul]

private lemma norm_weightedDualForwardLinear {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : WeightedHolomorphic v (StrongDual ℂ F)) :
    ‖weightedDualForwardLinear v F f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · exact ContinuousLinearMap.opNorm_le_bound _ f.norm_nonneg fun γ ↦ by
      change ‖γ.1 f‖ ≤ ‖f‖ * ‖γ‖
      rw [mul_comm]
      exact γ.1.le_opNorm f
  · rw [WeightedHolomorphic.norm_le_iff (_root_.norm_nonneg (weightedDualForwardLinear v F f))]
    intro x
    have hv_pos : 0 < v x := v.pos x
    have hfx_le : ‖f x‖ ≤ ‖weightedDualForwardLinear v F f‖ / v x := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (div_nonneg (_root_.norm_nonneg (weightedDualForwardLinear v F f)) hv_pos.le) fun y ↦ ?_
      let γ : (weightedMoleculeSpace v F).topologicalClosure :=
        ⟨weightedEvalTensor v x y,
          Submodule.le_topologicalClosure _ (weightedEvalTensor_mem v x y)⟩
      have hval : (v x : ℂ) * f x y = weightedDualForwardLinear v F f γ := by
        simp [weightedDualForwardLinear, γ, weightedEvalTensor_apply]
      have hnorm : v x * ‖f x y‖ ≤ ‖weightedDualForwardLinear v F f‖ * ‖y‖ := by
        calc v x * ‖f x y‖
            = ‖(v x : ℂ) * f x y‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
          _ = ‖weightedDualForwardLinear v F f γ‖ := congrArg norm hval
          _ ≤ ‖weightedDualForwardLinear v F f‖ * ‖γ‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖weightedDualForwardLinear v F f‖ * (v x * ‖evalFunctional v x‖ * ‖y‖) := by
              change ‖weightedDualForwardLinear v F f‖ * ‖weightedEvalTensor v x y‖ = _
              rw [norm_weightedEvalTensor]
          _ = ‖weightedDualForwardLinear v F f‖ * ((v x * ‖evalFunctional v x‖) * ‖y‖) := by
              ring
          _ ≤ ‖weightedDualForwardLinear v F f‖ * (1 * ‖y‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (mul_norm_evalFunctional_le v x) (_root_.norm_nonneg y))
                (_root_.norm_nonneg (weightedDualForwardLinear v F f))
          _ = ‖weightedDualForwardLinear v F f‖ * ‖y‖ := by rw [one_mul]
      calc ‖f x y‖ = (v x)⁻¹ * (v x * ‖f x y‖) := by field_simp [hv_pos.ne']
        _ ≤ (v x)⁻¹ * (‖weightedDualForwardLinear v F f‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left hnorm (inv_nonneg.2 hv_pos.le)
        _ = (‖weightedDualForwardLinear v F f‖ / v x) * ‖y‖ := by ring
    calc v x * ‖f x‖ ≤ v x * (‖weightedDualForwardLinear v F f‖ / v x) :=
          mul_le_mul_of_nonneg_left hfx_le hv_pos.le
      _ = ‖weightedDualForwardLinear v F f‖ := by field_simp [hv_pos.ne']

private def weightedDualForwardLI {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    WeightedHolomorphic v (StrongDual ℂ F) →ₗᵢ[ℂ]
      StrongDual ℂ (weightedMoleculeSpace v F).topologicalClosure :=
  { weightedDualForwardLinear v F with
    norm_map' := norm_weightedDualForwardLinear v F }

section EvalTensorHelpers

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

private def evalTensorMapPre {U : Opens E} (v : HolomorphicWeight U) (y : F) :
    (U →₀ ℂ) →ₗ[ℂ] (weightedMoleculeSpace v F).topologicalClosure :=
  Finsupp.linearCombination ℂ fun x : U ↦
    (⟨evalTensor v x y, Submodule.le_topologicalClosure _ (evalTensor_mem v x y)⟩ :
      (weightedMoleculeSpace v F).topologicalClosure)

private lemma finsupp_evalTensor_eval {U : Opens E} (v : HolomorphicWeight U) (y : F)
    (h : WeightedHolomorphic v (StrongDual ℂ F)) (c : U →₀ ℂ) :
    (evalTensorMapPre v y c : StrongDual ℂ (WeightedHolomorphic v (StrongDual ℂ F))) h =
      (Finsupp.linearCombination ℂ (fun x : U ↦ canonicalMap v x) c :
        StrongDual ℂ (WeightedHolomorphic v ℂ))
        (postcomp (ContinuousLinearMap.apply ℂ ℂ y) h) := by
  induction c using Finsupp.induction with
  | zero => simp [evalTensorMapPre]
  | single_add a b c _ _ ih =>
    rw [map_add, Submodule.coe_add, add_apply,
      map_add, Submodule.coe_add, add_apply, ih]
    simp only [evalTensorMapPre, Finsupp.linearCombination_single, Submodule.coe_smul,
      smul_apply, smul_eq_mul, evalTensor_apply,
      canonicalMap_apply_coe, evalFunctional_apply, postcomp_apply,
      ContinuousLinearMap.apply_apply]

private lemma evalTensorMapPre_bound {U : Opens E} (v : HolomorphicWeight U) (y : F)
    (c : U →₀ ℂ) :
    ‖evalTensorMapPre v y c‖ ≤
      ‖y‖ * ‖Finsupp.linearCombination ℂ (fun x : U ↦ canonicalMap v x) c‖ := by
  change ‖(evalTensorMapPre v y c : StrongDual ℂ (WeightedHolomorphic v (StrongDual ℂ F)))‖ ≤ _
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (_root_.norm_nonneg y) (_root_.norm_nonneg _)) fun h ↦ ?_
  have happly_norm : ‖ContinuousLinearMap.apply ℂ ℂ y‖ ≤ ‖y‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (_root_.norm_nonneg y) fun φ ↦
      (φ.le_opNorm y).trans (mul_comm _ _).le
  have hk_norm : ‖postcomp (ContinuousLinearMap.apply ℂ ℂ y) h‖ ≤ ‖y‖ * ‖h‖ :=
    (norm_postcomp_apply_le _ h).trans (mul_le_mul_of_nonneg_right happly_norm h.norm_nonneg)
  calc ‖(evalTensorMapPre v y c : StrongDual ℂ (WeightedHolomorphic v (StrongDual ℂ F))) h‖
      = ‖(Finsupp.linearCombination ℂ (fun x : U ↦ canonicalMap v x) c :
          StrongDual ℂ (WeightedHolomorphic v ℂ))
          (postcomp (ContinuousLinearMap.apply ℂ ℂ y) h)‖ :=
        congrArg norm (finsupp_evalTensor_eval v y h c)
    _ ≤ ‖Finsupp.linearCombination ℂ (fun x : U ↦ canonicalMap v x) c‖ *
          ‖postcomp (ContinuousLinearMap.apply ℂ ℂ y) h‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖Finsupp.linearCombination ℂ (fun x : U ↦ canonicalMap v x) c‖ * (‖y‖ * ‖h‖) :=
        mul_le_mul_of_nonneg_left hk_norm (_root_.norm_nonneg _)
    _ = ‖y‖ * ‖Finsupp.linearCombination ℂ (fun x : U ↦ canonicalMap v x) c‖ * ‖h‖ := by ring

private def evalTensorMap {U : Opens E} (v : HolomorphicWeight U) (y : F) :
    geometricPredual v →L[ℂ] (weightedMoleculeSpace v F).topologicalClosure :=
  (evalTensorMapPre v y).extendOfNorm
    (Finsupp.linearCombination ℂ (fun x : U ↦ canonicalMap v x))

private lemma evalTensorMap_apply_canonicalMap {U : Opens E} (v : HolomorphicWeight U) (y : F)
    (x : U) :
    evalTensorMap v y (canonicalMap v x) =
      (⟨evalTensor v x y, Submodule.le_topologicalClosure _ (evalTensor_mem v x y)⟩ :
        (weightedMoleculeSpace v F).topologicalClosure) := by
  have heq := LinearMap.extendOfNorm_eq (denseRange_linearCombination_canonicalMap v)
    ⟨‖y‖, evalTensorMapPre_bound v y⟩ (Finsupp.single x (1 : ℂ))
  have hL : evalTensorMapPre v y (Finsupp.single x (1 : ℂ)) =
      (⟨evalTensor v x y, Submodule.le_topologicalClosure _ (evalTensor_mem v x y)⟩ :
        (weightedMoleculeSpace v F).topologicalClosure) := by
    simp [evalTensorMapPre]
  have hR : Finsupp.linearCombination ℂ (fun z : U ↦ canonicalMap v z)
      (Finsupp.single x (1 : ℂ)) = canonicalMap v x := by
    simp
  rw [hL, hR] at heq
  exact heq

private lemma norm_evalTensorMap_le {U : Opens E} (v : HolomorphicWeight U) (y : F) :
    ‖evalTensorMap v y‖ ≤ ‖y‖ :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_linearCombination_canonicalMap v)
    (_root_.norm_nonneg y) (evalTensorMapPre_bound v y)

private lemma evalTensorMap_add {U : Opens E} (v : HolomorphicWeight U) (y₁ y₂ : F) :
    evalTensorMap v (y₁ + y₂) = evalTensorMap v y₁ + evalTensorMap v y₂ := by
  refine continuousLinearMap_ext_canonicalMap fun x ↦ ?_
  simp only [add_apply, evalTensorMap_apply_canonicalMap]
  exact Subtype.ext (evalTensor_add v x y₁ y₂)

private lemma evalTensorMap_smul {U : Opens E} (v : HolomorphicWeight U) (c : ℂ) (y : F) :
    evalTensorMap v (c • y) = c • evalTensorMap v y := by
  refine continuousLinearMap_ext_canonicalMap fun x ↦ ?_
  simp only [smul_apply, evalTensorMap_apply_canonicalMap]
  exact Subtype.ext (evalTensor_smul v x c y)

private def predualToDualPt {U : Opens E} (v : HolomorphicWeight U)
    (φ : StrongDual ℂ (weightedMoleculeSpace v F).topologicalClosure)
    (ψ : geometricPredual v) : StrongDual ℂ F :=
  LinearMap.mkContinuous
    { toFun y := φ (evalTensorMap v y ψ)
      map_add' y₁ y₂ := by rw [evalTensorMap_add, add_apply, map_add]
      map_smul' c y := by rw [evalTensorMap_smul, smul_apply, map_smul, smul_eq_mul]; rfl }
    (‖φ‖ * ‖ψ‖) fun y ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : ‖φ (evalTensorMap v y ψ)‖ ≤ ‖φ‖ * ‖evalTensorMap v y ψ‖ := φ.le_opNorm _
      have h2 : ‖evalTensorMap v y ψ‖ ≤ ‖evalTensorMap v y‖ * ‖ψ‖ :=
        (evalTensorMap v y).le_opNorm ψ
      have h3 : ‖evalTensorMap v y‖ ≤ ‖y‖ := norm_evalTensorMap_le v y
      calc ‖φ (evalTensorMap v y ψ)‖
          ≤ ‖φ‖ * ‖evalTensorMap v y ψ‖ := h1
        _ ≤ ‖φ‖ * (‖evalTensorMap v y‖ * ‖ψ‖) :=
            mul_le_mul_of_nonneg_left h2 (_root_.norm_nonneg φ)
        _ ≤ ‖φ‖ * (‖y‖ * ‖ψ‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h3 (_root_.norm_nonneg ψ))
              (_root_.norm_nonneg φ)
        _ = ‖φ‖ * ‖ψ‖ * ‖y‖ := by ring

private lemma predualToDualPt_apply {U : Opens E} (v : HolomorphicWeight U)
    (φ : StrongDual ℂ (weightedMoleculeSpace v F).topologicalClosure)
    (ψ : geometricPredual v) (y : F) :
    predualToDualPt v φ ψ y = φ (evalTensorMap v y ψ) :=
  rfl

private def predualToDual {U : Opens E} (v : HolomorphicWeight U)
    (φ : StrongDual ℂ (weightedMoleculeSpace v F).topologicalClosure) :
    geometricPredual v →L[ℂ] StrongDual ℂ F :=
  LinearMap.mkContinuous
    { toFun := predualToDualPt v φ
      map_add' ψ₁ ψ₂ := by ext y; simp [predualToDualPt_apply]
      map_smul' c ψ := by ext y; simp [predualToDualPt_apply, smul_eq_mul] }
    ‖φ‖ fun ψ ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      exact LinearMap.mkContinuous_norm_le _
        (mul_nonneg (_root_.norm_nonneg φ) (_root_.norm_nonneg ψ)) _

end EvalTensorHelpers

/-- Isometric isomorphism
$(\mathcal{H}_v(U, F^*), \|\cdot\|_v) \simeq_{\mathrm{li}}
(\mathrm{lin}((v\Delta_v)(U)) \widehat{\otimes}_{\|\cdot\|} F)^*$,
proved directly via `WeightedHolomorphicFunctions.linearizationEquiv` using the canonical
operator-norm closure `(weightedMoleculeSpace v F).topologicalClosure` in
$\mathcal{H}_v(U, F^*)^*$. -/
def weightedDualSpaceEquiv {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    WeightedHolomorphic v (StrongDual ℂ F) ≃ₗᵢ[ℂ]
      StrongDual ℂ (weightedMoleculeSpace v F).topologicalClosure :=
  LinearIsometryEquiv.ofSurjective (weightedDualForwardLI v F) fun φ ↦ by
    let T : geometricPredual v →L[ℂ] StrongDual ℂ F := predualToDual v φ
    let f : WeightedHolomorphic v (StrongDual ℂ F) :=
      (linearizationEquiv v (StrongDual ℂ F)).symm T
    refine ⟨f, ?_⟩
    have hf_apply : ∀ (u : U) (w : F),
        f u w = φ ⟨evalTensor v u w,
          Submodule.le_topologicalClosure _ (evalTensor_mem v u w)⟩ := fun u w ↦ by
      simp only [f, linearizationEquiv_symm_apply, postcomp_apply, T, predualToDual,
        LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, predualToDualPt_apply,
        evalTensorMap_apply_canonicalMap]
    have hmol : ∀ γ : weightedMoleculeSpace v F,
        weightedDualForwardLI v F f
            ⟨γ.1, Submodule.le_topologicalClosure _ γ.2⟩ =
          φ ⟨γ.1, Submodule.le_topologicalClosure _ γ.2⟩ := fun γ ↦ by
      obtain ⟨n, lam, x, y, hrep⟩ := exists_isMoleculeRep γ
      have hγ_mol : (⟨γ.1, Submodule.le_topologicalClosure _ γ.2⟩ :
            (weightedMoleculeSpace v F).topologicalClosure) =
          ∑ i : Fin n, (lam i * (v (x i) : ℂ)) •
            (⟨evalTensor v (x i) (y i),
                Submodule.le_topologicalClosure _ (evalTensor_mem v (x i) (y i))⟩ :
              (weightedMoleculeSpace v F).topologicalClosure) := by
        ext h
        rw [isMoleculeRep_apply hrep, Submodule.coe_sum, sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [smul_eq_mul, mul_assoc]
      have hLHS : weightedDualForwardLI v F f
            ⟨γ.1, Submodule.le_topologicalClosure _ γ.2⟩ =
          ∑ i : Fin n, lam i * (v (x i) : ℂ) *
            φ ⟨evalTensor v (x i) (y i),
              Submodule.le_topologicalClosure _ (evalTensor_mem v (x i) (y i))⟩ := by
        change γ.1 f = _
        rw [isMoleculeRep_apply hrep]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hf_apply (x i) (y i)]
      have hRHS : φ ⟨γ.1, Submodule.le_topologicalClosure _ γ.2⟩ =
          ∑ i : Fin n, lam i * (v (x i) : ℂ) *
            φ ⟨evalTensor v (x i) (y i),
              Submodule.le_topologicalClosure _ (evalTensor_mem v (x i) (y i))⟩ := by
        conv_lhs => rw [hγ_mol]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      exact hLHS.trans hRHS.symm
    let K : Set (weightedMoleculeSpace v F).topologicalClosure :=
      {η | weightedDualForwardLI v F f η = φ η}
    have hK_closed : IsClosed K :=
      isClosed_eq (weightedDualForwardLI v F f).continuous φ.continuous
    have hK_img_closed : IsClosed (Subtype.val '' K) :=
      (Submodule.isClosed_topologicalClosure (weightedMoleculeSpace v F))
        |>.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.1 hK_closed
    have hsub : (weightedMoleculeSpace v F :
          Set (StrongDual ℂ (WeightedHolomorphic v (StrongDual ℂ F)))) ⊆
        Subtype.val '' K := fun η hη ↦
      ⟨⟨η, Submodule.le_topologicalClosure _ hη⟩, hmol ⟨η, hη⟩, rfl⟩
    have hcl : ((weightedMoleculeSpace v F).topologicalClosure :
          Set (StrongDual ℂ (WeightedHolomorphic v (StrongDual ℂ F)))) ⊆
        Subtype.val '' K := by
      rw [Submodule.topologicalClosure_coe]
      exact closure_minimal hsub hK_img_closed
    ext γ
    obtain ⟨η, hη, heq⟩ := hcl γ.2
    have hEq : η = γ := Subtype.ext heq
    subst hEq
    exact hη

@[simp]
theorem weightedDualSpaceEquiv_apply {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : WeightedHolomorphic v (StrongDual ℂ F))
    (γ : (weightedMoleculeSpace v F).topologicalClosure) :
    weightedDualSpaceEquiv v F f γ = γ.1 f := by
  simp [weightedDualSpaceEquiv, weightedDualForwardLI, weightedDualForwardLinear]

theorem weightedDualSpaceEquiv_apply_coe {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : WeightedHolomorphic v (StrongDual ℂ F))
    (γ : weightedMoleculeSpace v F) :
    weightedDualSpaceEquiv v F f ⟨γ.1, Submodule.le_topologicalClosure _ γ.2⟩ = γ.1 f := by
  rw [weightedDualSpaceEquiv_apply]

theorem weightedDualSpaceEquiv_apply_rep {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : WeightedHolomorphic v (StrongDual ℂ F))
    {γ : weightedMoleculeSpace v F} {n : ℕ} {lam : Fin n → ℂ} {x : Fin n → U} {y : Fin n → F}
    (h : IsMoleculeRep γ lam x y) :
    weightedDualSpaceEquiv v F f ⟨γ.1, Submodule.le_topologicalClosure _ γ.2⟩ =
      ∑ i : Fin n, lam i * (v (x i) : ℂ) * f (x i) (y i) := by
  rw [weightedDualSpaceEquiv_apply_coe, isMoleculeRep_apply h]

theorem weightedDualSpaceEquiv_apply_weightedEvalTensor {U : Opens E} (v : HolomorphicWeight U)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : WeightedHolomorphic v (StrongDual ℂ F)) (x : U) (y : F) :
    weightedDualSpaceEquiv v F f
        ⟨weightedEvalTensor v x y,
          Submodule.le_topologicalClosure _ (weightedEvalTensor_mem v x y)⟩ =
      (v x : ℂ) * f x y := by
  rw [weightedDualSpaceEquiv_apply, weightedEvalTensor_apply]

/-- Pointwise evaluation formula for the inverse of `weightedDualSpaceEquiv`. -/
theorem weightedDualSpaceEquiv_symm_apply {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (φ : StrongDual ℂ (weightedMoleculeSpace v F).topologicalClosure) (x : U) (y : F) :
    ((weightedDualSpaceEquiv v F).symm φ x) y =
      φ ⟨evalTensor v x y, Submodule.le_topologicalClosure _ (evalTensor_mem v x y)⟩ := by
  have h1 := congrArg
    (fun ψ : StrongDual ℂ (weightedMoleculeSpace v F).topologicalClosure ↦
      ψ ⟨evalTensor v x y, Submodule.le_topologicalClosure _ (evalTensor_mem v x y)⟩)
    ((weightedDualSpaceEquiv v F).apply_symm_apply φ)
  rw [weightedDualSpaceEquiv_apply] at h1
  simpa [evalTensor_apply] using h1

private def moleculeClosureLI {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    weightedMoleculeSpace v F →ₗᵢ[ℂ] (weightedMoleculeSpace v F).topologicalClosure where
  toLinearMap := Submodule.inclusion (Submodule.le_topologicalClosure _)
  norm_map' _ := rfl

private lemma moleculeClosureLI_apply {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (γ : weightedMoleculeSpace v F) :
    moleculeClosureLI v F γ = ⟨γ.1, Submodule.le_topologicalClosure _ γ.2⟩ := rfl

private def moleculeCompletionFwd {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    UniformSpace.Completion (weightedMoleculeSpace v F) →ₗᵢ[ℂ]
      (weightedMoleculeSpace v F).topologicalClosure :=
  have : CompleteSpace (weightedMoleculeSpace v F).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let fwd : UniformSpace.Completion (weightedMoleculeSpace v F) →L[ℂ]
      (weightedMoleculeSpace v F).topologicalClosure :=
    (moleculeClosureLI v F).toContinuousLinearMap.fromCompletion
  { fwd with
    norm_map' := fun z ↦ by
      induction z using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_eq (continuous_norm.comp fwd.continuous) continuous_norm
      | ih γ =>
        have hcoe := ContinuousLinearMap.fromCompletion_apply_coe
          (moleculeClosureLI v F).toContinuousLinearMap γ
        simp [fwd, hcoe] }

private lemma moleculeCompletionFwd_coe {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (γ : weightedMoleculeSpace v F) :
    moleculeCompletionFwd v F (γ : UniformSpace.Completion (weightedMoleculeSpace v F)) =
      ⟨γ.1, Submodule.le_topologicalClosure _ γ.2⟩ := by
  have : CompleteSpace (weightedMoleculeSpace v F).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  change (moleculeClosureLI v F).toContinuousLinearMap.fromCompletion
    (γ : UniformSpace.Completion (weightedMoleculeSpace v F)) = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

private lemma moleculeCompletionFwd_surjective {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    Function.Surjective (moleculeCompletionFwd v F) := fun η ↦ by
  have hcomp : IsComplete (Set.range (moleculeCompletionFwd v F)) :=
    (moleculeCompletionFwd v F).isometry.isUniformInducing.isComplete_range
  have hclosed : IsClosed (Set.range (moleculeCompletionFwd v F)) := hcomp.isClosed
  have himg_closed : IsClosed (Subtype.val '' Set.range (moleculeCompletionFwd v F)) :=
    (Submodule.isClosed_topologicalClosure (weightedMoleculeSpace v F))
      |>.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.1 hclosed
  have hsub : (weightedMoleculeSpace v F :
        Set (StrongDual ℂ (WeightedHolomorphic v (StrongDual ℂ F)))) ⊆
      Subtype.val '' Set.range (moleculeCompletionFwd v F) := by
    intro γ hγ
    refine ⟨moleculeCompletionFwd v F (⟨γ, hγ⟩ : weightedMoleculeSpace v F), ⟨_, rfl⟩, ?_⟩
    rw [moleculeCompletionFwd_coe]
  have hcl : ((weightedMoleculeSpace v F).topologicalClosure :
        Set (StrongDual ℂ (WeightedHolomorphic v (StrongDual ℂ F)))) ⊆
      Subtype.val '' Set.range (moleculeCompletionFwd v F) := by
    rw [Submodule.topologicalClosure_coe]
    exact closure_minimal hsub himg_closed
  obtain ⟨ζ, ⟨z, rfl⟩, heq⟩ := hcl η.2
  exact ⟨z, Subtype.ext heq⟩

/-- Canonical isometric isomorphism between the abstract metric completion
$\mathrm{lin}((v\Delta_v)(U)) \widehat{\otimes}_{\|\cdot\|} F$ and the norm-closure of
`weightedMoleculeSpace v F` inside $\mathcal{H}_v(U, F^*)^*$. -/
def moleculeCompletionEquiv {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    UniformSpace.Completion (weightedMoleculeSpace v F) ≃ₗᵢ[ℂ]
      (weightedMoleculeSpace v F).topologicalClosure :=
  LinearIsometryEquiv.ofSurjective (moleculeCompletionFwd v F)
    (moleculeCompletionFwd_surjective v F)

@[simp]
theorem moleculeCompletionEquiv_coe {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (γ : weightedMoleculeSpace v F) :
    moleculeCompletionEquiv v F
        (γ : UniformSpace.Completion (weightedMoleculeSpace v F)) =
      ⟨γ.1, Submodule.le_topologicalClosure _ γ.2⟩ := by
  have h := congrFun
    (LinearIsometryEquiv.coe_ofSurjective (moleculeCompletionFwd v F)
      (moleculeCompletionFwd_surjective v F))
    (γ : UniformSpace.Completion (weightedMoleculeSpace v F))
  exact h.trans (moleculeCompletionFwd_coe v F γ)

private def dualCongrLI {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃ₗᵢ[ℂ] Y) :
    StrongDual ℂ Y ≃ₗᵢ[ℂ] StrongDual ℂ X where
  toFun φ := φ.comp e.toLinearIsometry.toContinuousLinearMap
  invFun ψ := ψ.comp e.symm.toLinearIsometry.toContinuousLinearMap
  left_inv φ := by ext η; simp
  right_inv ψ := by ext z; simp
  map_add' _ _ := by ext z; simp
  map_smul' _ _ := by ext z; simp
  norm_map' φ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (_root_.norm_nonneg φ) fun z ↦ ?_
      change ‖φ (e z)‖ ≤ ‖φ‖ * ‖z‖
      calc ‖φ (e z)‖ ≤ ‖φ‖ * ‖e z‖ := φ.le_opNorm _
        _ = ‖φ‖ * ‖z‖ := by rw [LinearIsometryEquiv.norm_map]
    · refine ContinuousLinearMap.opNorm_le_bound _
          (_root_.norm_nonneg (φ.comp e.toLinearIsometry.toContinuousLinearMap)) fun η ↦ ?_
      have heq : φ η = (φ.comp e.toLinearIsometry.toContinuousLinearMap) (e.symm η) := by simp
      rw [heq]
      calc ‖(φ.comp e.toLinearIsometry.toContinuousLinearMap) (e.symm η)‖
          ≤ ‖φ.comp e.toLinearIsometry.toContinuousLinearMap‖ * ‖e.symm η‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖φ.comp e.toLinearIsometry.toContinuousLinearMap‖ * ‖η‖ := by
            rw [LinearIsometryEquiv.norm_map]

@[simp]
private lemma dualCongrLI_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃ₗᵢ[ℂ] Y)
    (φ : StrongDual ℂ Y) (z : X) :
    dualCongrLI e φ z = φ (e z) := rfl

/-- Isometric isomorphism
$(\mathcal{H}_v(U, F^*), \|\cdot\|_v) \simeq_{\mathrm{li}}
(\mathrm{lin}((v\Delta_v)(U)) \widehat{\otimes}_{\|\cdot\|} F)^*$
stated directly on `UniformSpace.Completion (weightedMoleculeSpace v F)`. -/
def weightedDualCompletionEquiv {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    WeightedHolomorphic v (StrongDual ℂ F) ≃ₗᵢ[ℂ]
      StrongDual ℂ (UniformSpace.Completion (weightedMoleculeSpace v F)) :=
  (weightedDualSpaceEquiv v F).trans (dualCongrLI (moleculeCompletionEquiv v F))

@[simp]
theorem weightedDualCompletionEquiv_apply_coe {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : WeightedHolomorphic v (StrongDual ℂ F))
    (γ : weightedMoleculeSpace v F) :
    weightedDualCompletionEquiv v F f
        (γ : UniformSpace.Completion (weightedMoleculeSpace v F)) = γ.1 f := by
  simp [weightedDualCompletionEquiv, dualCongrLI_apply, weightedDualSpaceEquiv_apply]

/-- Pointwise evaluation formula for the inverse of `weightedDualCompletionEquiv`. -/
theorem weightedDualCompletionEquiv_symm_apply {U : Opens E} (v : HolomorphicWeight U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (ψ : StrongDual ℂ (UniformSpace.Completion (weightedMoleculeSpace v F)))
    (x : U) (y : F) :
    ((weightedDualCompletionEquiv v F).symm ψ x) y =
      ψ ((⟨evalTensor v x y, evalTensor_mem v x y⟩ : weightedMoleculeSpace v F) :
        UniformSpace.Completion (weightedMoleculeSpace v F)) := by
  have h1 := congrArg
    (fun χ : StrongDual ℂ (UniformSpace.Completion (weightedMoleculeSpace v F)) ↦
      χ ((⟨evalTensor v x y, evalTensor_mem v x y⟩ : weightedMoleculeSpace v F) :
        UniformSpace.Completion (weightedMoleculeSpace v F)))
    ((weightedDualCompletionEquiv v F).apply_symm_apply ψ)
  rw [weightedDualCompletionEquiv_apply_coe] at h1
  simpa [evalTensor_apply] using h1

end Corollary39Unconditional

end Papers.arxiv_2501_15863

end
