module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Paul Lerch, Martin Wahl, Petr
   Zamolodtchikov, "On empirical Hodge Laplacians under the manifold hypothesis",
   arXiv:2504.03427 (v2), https://arxiv.org/abs/2504.03427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.Hypercontractivity
public import PaperLib.Statistics.Asymptotic.UStatistic

import PaperLib.Statistics.Asymptotic.UStatisticMoment
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Rademacher Symmetrization and Bonami Chaos Inequality for Degenerate U-Statistics

This module establishes $L^p$ Rademacher symmetrization for degenerate $U$-statistics ($p \ge 1$)
and the Bonami hypercontractive chaos inequality for homogeneous degree-$d$ Rademacher $U$-chaos
($p \ge 2$).

## Main declarations

- `symmetrization_degenerate_uStat`: $L^p$ Rademacher symmetrization for degenerate $U$-statistics.
- `bonami_rademacher_chaos`: Bonami hypercontractive moment bound for homogeneous Rademacher chaos.

## Source correspondence

Formalizes the Rademacher symmetrization and Bonami inequality steps in the proof of Proposition
`\ref{Prop:conc:U:statistic}` in Section `\label{section:variance}` of `arXiv:2504.03427v1`.

-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2504_03427

/-! ### 2. Rademacher Symmetrization for Degenerate $U$-Statistics -/

section Symmetrization

variable {α : Type*} [MeasurableSpace α]

private def switchSample {n : ℕ} (ξ : Fin n → Bool) (p : (Fin n → α) × (Fin n → α)) :
    Fin n → α :=
  fun i ↦ if ξ i then p.2 i else p.1 i

private lemma measurable_switchSample {n : ℕ} (ξ : Fin n → Bool) :
    Measurable (switchSample (α := α) ξ) :=
  measurable_pi_iff.mpr fun i ↦ by
    dsimp only [switchSample]
    split_ifs
    · exact (measurable_pi_apply i).comp measurable_snd
    · exact (measurable_pi_apply i).comp measurable_fst

private lemma measurePreserving_switchSample {n : ℕ} {μ : Measure α} [IsProbabilityMeasure μ]
    (ξ : Fin n → Bool) :
    MeasurePreserving (switchSample (α := α) ξ)
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ))
      (Measure.pi fun _ : Fin n ↦ μ) := by
  let P : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  refine ⟨measurable_switchSample ξ, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_switchSample ξ) (MeasurableSet.univ_pi hs)]
  let s₁ : Fin n → Set α := fun i ↦ if ξ i then Set.univ else s i
  let s₂ : Fin n → Set α := fun i ↦ if ξ i then s i else Set.univ
  have hs₁ : ∀ i, MeasurableSet (s₁ i) := fun i ↦ by
    dsimp only [s₁]; split_ifs <;> [exact MeasurableSet.univ; exact hs i]
  have hs₂ : ∀ i, MeasurableSet (s₂ i) := fun i ↦ by
    dsimp only [s₂]; split_ifs <;> [exact hs i; exact MeasurableSet.univ]
  have hpre : switchSample (α := α) ξ ⁻¹' Set.univ.pi s =
      (Set.univ.pi s₁) ×ˢ (Set.univ.pi s₂) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
      switchSample, s₁, s₂]
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨hx, hy⟩ i ↦ ?_⟩
    · have hi := h i; cases hξ : ξ i <;> simp_all
    · have hi := h i; cases hξ : ξ i <;> simp_all
    · have hxi := hx i; have hyi := hy i; cases hξ : ξ i <;> simp_all
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [s₁, s₂]
  cases ξ i <;> simp [measure_univ]

private lemma integral_comp_mp {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ν₁ : Measure Ω₁} {ν₂ : Measure Ω₂} {f : Ω₁ → Ω₂} (hf : MeasurePreserving f ν₁ ν₂)
    {G : Ω₂ → ℝ} (hG : Measurable G) :
    ∫ x, G (f x) ∂ν₁ = ∫ y, G y ∂ν₂ := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable
    (by rw [hf.map_eq]; exact hG.aestronglyMeasurable)]

private lemma cubeExpect_fin {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    BooleanFunction.cubeExpect f = (∑ x : Fin n → Bool, f x) / (2 : ℝ) ^ n := by
  rw [BooleanFunction.cubeExpect_def, Fintype.card_fin]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp [@Finset.mem_univ _ BooleanFunction.instFintypeBoolCube, @Finset.mem_univ _ Pi.instFintype]

private lemma cubeExpect_prod_boolSign_comp {d n : ℕ} (e : Fin d ↪o Fin n)
    (F : (Fin d → Bool) → ℝ) :
    BooleanFunction.cubeExpect (fun ξ : Fin n → Bool ↦
      (∏ r : Fin d, CommunicationComplexity.boolSign (ξ (e r))) * F (ξ ∘ e)) =
      BooleanFunction.cubeExpect (fun b : Fin d → Bool ↦
        (∏ r : Fin d, CommunicationComplexity.boolSign (b r)) * F b) := by
  classical
  let S : Finset (Fin n) := Finset.univ.image e
  have hS : S.card = d := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  let eS : Fin d ≃ S := (S.orderIsoOfFin hS).toEquiv
  have heS_val : ∀ r : Fin d, (eS r).1 = e r := fun r ↦ by
    have hu : e = S.orderEmbOfFin hS := Finset.orderEmbOfFin_unique' hS fun i ↦
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact congrArg (fun f : Fin d ↪o Fin n ↦ f r) hu.symm
  let Φ : (Fin n → Bool) ≃ (Fin d → Bool) × ({i : Fin n // i ∉ S} → Bool) :=
    (Equiv.arrowCongr (Equiv.sumCompl (· ∈ S)) (Equiv.refl Bool)).symm.trans
      ((Equiv.sumArrowEquivProdArrow S {i : Fin n // i ∉ S} Bool).trans
        (Equiv.prodCongr (Equiv.arrowCongr eS.symm (Equiv.refl Bool)) (Equiv.refl _)))
  have hΦ_fst : ∀ ξ : Fin n → Bool, (Φ ξ).1 = ξ ∘ e := fun ξ ↦ funext fun r ↦ by
    simp only [Φ, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst,
      Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.refl_apply,
      Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.arrowCongr_symm,
      Function.comp_apply, Equiv.sumCompl_apply_inl]
    exact congrArg ξ (heS_val r)
  let G : (Fin d → Bool) → ℝ := fun b ↦
    (∏ r : Fin d, CommunicationComplexity.boolSign (b r)) * F b
  have hcard_compl : Fintype.card ({i : Fin n // i ∉ S} → Bool) = 2 ^ (n - d) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe, hS]
  have hd_le : d ≤ n := by
    have := Fintype.card_le_of_injective e e.injective
    simpa using this
  rw [cubeExpect_fin, cubeExpect_fin]
  have hsum : (∑ ξ : Fin n → Bool, G (ξ ∘ e)) =
      ((2 : ℝ) ^ (n - d)) * ∑ b : Fin d → Bool, G b := by
    have h1 : (∑ ξ : Fin n → Bool, G (ξ ∘ e)) =
        ∑ p : (Fin d → Bool) × ({i : Fin n // i ∉ S} → Bool), G p.1 :=
      Fintype.sum_equiv Φ (fun ξ ↦ G (ξ ∘ e)) (fun p ↦ G p.1) (fun ξ ↦ by rw [hΦ_fst])
    rw [h1, Fintype.sum_prod_type_right]
    simp [Finset.sum_const, hcard_compl]
  change (∑ ξ : Fin n → Bool, G (ξ ∘ e)) / (2 : ℝ) ^ n = (∑ b : Fin d → Bool, G b) / (2 : ℝ) ^ d
  rw [hsum, show (2 : ℝ) ^ n = (2 : ℝ) ^ (n - d) * (2 : ℝ) ^ d by
    rw [← pow_add, Nat.sub_add_cancel hd_le]]
  exact mul_div_mul_left _ _ (by positivity)

private lemma integral_degenerate_mixed_eq_zero {d : ℕ} {μ : Measure α} [IsProbabilityMeasure μ]
    {g : (Fin d → α) → ℝ} (hg_meas : Measurable g) (hbdd : ∃ M, ∀ z, |g z| ≤ M)
    (hdeg : ∀ (r : Fin d) (z : Fin d → α), ∫ u, g (Function.update z r u) ∂μ = 0)
    (x : Fin d → α) {b : Fin d → Bool} (hb : b ≠ fun _ ↦ false) :
    ∫ y : Fin d → α, g (fun r ↦ if b r then y r else x r) ∂(Measure.pi fun _ ↦ μ) = 0 := by
  obtain ⟨M, hM⟩ := hbdd
  have hr_ex : ∃ r : Fin d, b r = true := by
    by_contra h
    push Not at h
    exact hb (funext fun r ↦ Bool.eq_false_iff.mpr (h r))
  obtain ⟨r₀, hr₀⟩ := hr_ex
  let P : Measure (Fin d → α) := Measure.pi fun _ ↦ μ
  let F : (Fin d → α) → ℝ := fun y ↦ g (fun r ↦ if b r then y r else x r)
  have hF_meas : Measurable F := hg_meas.comp <| measurable_pi_iff.mpr fun r ↦ by
    split_ifs <;> [exact measurable_pi_apply r; exact measurable_const]
  have hF_int : Integrable F P := Integrable.of_bound hF_meas.aestronglyMeasurable M
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hM _)
  rw [← TauCeti.integral_integral_update_pi (fun _ : Fin d ↦ μ) r₀ hF_int]
  have hzero : ∀ y : Fin d → α, ∫ u, F (Function.update y r₀ u) ∂μ = 0 := fun y ↦ by
    have hEq : ∀ u : α, F (Function.update y r₀ u) =
        g (Function.update (fun r ↦ if b r then y r else x r) r₀ u) := fun u ↦ by
      dsimp only [F]
      congr 1; funext r
      by_cases hrr : r = r₀
      · subst hrr; simp [hr₀]
      · simp [Function.update_of_ne hrr]
    simp_rw [hEq]
    exact hdeg r₀ _
  simp_rw [hzero, integral_zero]

/-- **Rademacher Symmetrization for Degenerate $U$-Statistics**: for a bounded measurable
degenerate kernel $g : (\mathrm{Fin}\,d \to \alpha) \to \mathbb{R}$ and exponent $p \ge 1$, the
$L^p(\mu^{\otimes n})$ norm of
$\sum_{e : \mathrm{Fin}\,d \hookrightarrow_o \mathrm{Fin}\,n} g(x \circ e)$ is at most $2^d$ times
the $L^p$ norm of the Rademacher-symmetrized chaos sum. -/
theorem symmetrization_degenerate_uStat {d n : ℕ}
    {μ : Measure α} [IsProbabilityMeasure μ] {g : (Fin d → α) → ℝ}
    (hg_meas : Measurable g) (hbdd : ∃ M, ∀ z, |g z| ≤ M)
    (hdeg : ∀ (r : Fin d) (z : Fin d → α), ∫ u, g (Function.update z r u) ∂μ = 0)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫ x : Fin n → α, |∑ e : Fin d ↪o Fin n, g (x ∘ e)| ^ p ∂(Measure.pi fun _ ↦ μ)) ^ (1 / p) ≤
      (2 : ℝ) ^ d *
        (∫ x : Fin n → α,
          (BooleanFunction.cubeExpect fun ε : Fin n → Bool ↦
            |∑ e : Fin d ↪o Fin n,
              (∏ r : Fin d, CommunicationComplexity.boolSign (ε (e r))) * g (x ∘ e)| ^ p)
          ∂(Measure.pi fun _ ↦ μ)) ^ (1 / p) := by
  classical
  obtain ⟨M, hM⟩ := hbdd
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let Pn : Measure (Fin n → α) := Measure.pi fun _ ↦ μ
  let K : ℝ := (n.choose d : ℝ) * M
  let S_orig : (Fin n → α) → ℝ := fun x ↦ ∑ e : Fin d ↪o Fin n, g (x ∘ e)
  let S_rad : (Fin n → Bool) → (Fin n → α) → ℝ := fun ξ z ↦
    ∑ e : Fin d ↪o Fin n,
      (∏ r : Fin d, CommunicationComplexity.boolSign (ξ (e r))) * g (z ∘ e)
  have hS_orig_meas : Measurable S_orig := Finset.measurable_sum _ fun e _ ↦
    hg_meas.comp (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (e r))
  have hS_rad_meas : ∀ ξ, Measurable (S_rad ξ) := fun ξ ↦
    Finset.measurable_sum _ fun e _ ↦ measurable_const.mul
      (hg_meas.comp (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (e r)))
  have hS_orig_le : ∀ x, |S_orig x| ≤ K := fun x ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ M) fun e _ ↦ hM _).trans_eq ?_
    simp [K, Finset.sum_const]
  have hS_rad_le : ∀ ξ z, |S_rad ξ z| ≤ K := fun ξ z ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ M) fun e _ ↦ ?_).trans_eq ?_
    · rw [abs_mul, Finset.abs_prod]
      simp only [CommunicationComplexity.abs_boolSign, Finset.prod_const_one, one_mul]
      exact hM _
    · simp [K, Finset.sum_const]
  -- Step 1: Pointwise representation of `S_orig x`
  have hrep : ∀ x : Fin n → α,
      S_orig x = ∫ x' : Fin n → α,
        BooleanFunction.cubeExpect (fun ξ : Fin n → Bool ↦
          (2 : ℝ) ^ d * S_rad ξ (switchSample ξ (x, x'))) ∂Pn := fun x ↦ by
    have h1 : ∀ x' : Fin n → α,
        BooleanFunction.cubeExpect (fun ξ : Fin n → Bool ↦
          (2 : ℝ) ^ d * S_rad ξ (switchSample ξ (x, x'))) =
        ∑ e : Fin d ↪o Fin n, (2 : ℝ) ^ d *
          BooleanFunction.cubeExpect (fun b : Fin d → Bool ↦
            (∏ r : Fin d, CommunicationComplexity.boolSign (b r)) *
              g (fun r ↦ if b r then x' (e r) else x (e r))) := fun x' ↦ by
      simp_rw [S_rad, Finset.mul_sum]
      rw [BooleanFunction.cubeExpect_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [BooleanFunction.cubeExpect_smul]
      congr 1
      exact cubeExpect_prod_boolSign_comp e (fun b ↦ g (fun r ↦ if b r then x' (e r) else x (e r)))
    simp_rw [h1]
    have hint_e : ∀ e : Fin d ↪o Fin n,
        Integrable (fun x' : Fin n → α ↦ (2 : ℝ) ^ d *
          BooleanFunction.cubeExpect (fun b : Fin d → Bool ↦
            (∏ r : Fin d, CommunicationComplexity.boolSign (b r)) *
              g (fun r ↦ if b r then x' (e r) else x (e r)))) Pn := fun e ↦ by
      have hm : Measurable (fun x' : Fin n → α ↦ (2 : ℝ) ^ d *
          BooleanFunction.cubeExpect (fun b : Fin d → Bool ↦
            (∏ r : Fin d, CommunicationComplexity.boolSign (b r)) *
              g (fun r ↦ if b r then x' (e r) else x (e r)))) := by
        simp_rw [cubeExpect_fin]
        refine measurable_const.mul ((Finset.measurable_sum _ fun b _ ↦
          measurable_const.mul ?_).div_const _)
        exact hg_meas.comp <| measurable_pi_iff.mpr fun r ↦ by
          split_ifs <;> [exact measurable_pi_apply (e r); exact measurable_const]
      refine Integrable.of_bound hm.aestronglyMeasurable ((2 : ℝ) ^ d * M) (ae_of_all _ fun x' ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ((BooleanFunction.abs_cubeExpect_le _).trans ?_)
        (by positivity)
      refine (BooleanFunction.cubeExpect_mono (g := fun _ ↦ M) fun b ↦ ?_).trans_eq
        (BooleanFunction.cubeExpect_const M)
      rw [abs_mul, Finset.abs_prod]
      simp only [CommunicationComplexity.abs_boolSign, Finset.prod_const_one, one_mul]
      exact hM _
    rw [integral_finsetSum _ fun e _ ↦ hint_e e]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp_rw [cubeExpect_fin]
    rw [integral_const_mul, integral_div]
    have hint_b : ∀ b : Fin d → Bool,
        Integrable (fun x' : Fin n → α ↦
          (∏ r : Fin d, CommunicationComplexity.boolSign (b r)) *
            g (fun r ↦ if b r then x' (e r) else x (e r))) Pn := fun b ↦ by
      have hm : Measurable (fun x' : Fin n → α ↦
          (∏ r : Fin d, CommunicationComplexity.boolSign (b r)) *
            g (fun r ↦ if b r then x' (e r) else x (e r))) :=
        measurable_const.mul <| hg_meas.comp <| measurable_pi_iff.mpr fun r ↦ by
          split_ifs <;> [exact measurable_pi_apply (e r); exact measurable_const]
      refine Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ fun x' ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
      simp only [CommunicationComplexity.abs_boolSign, Finset.prod_const_one, one_mul]
      exact hM _
    rw [integral_finsetSum _ fun b _ ↦ hint_b b]
    have heval_b : ∀ b : Fin d → Bool,
        ∫ x' : Fin n → α, (∏ r : Fin d, CommunicationComplexity.boolSign (b r)) *
          g (fun r ↦ if b r then x' (e r) else x (e r)) ∂Pn =
        if b = fun _ ↦ false then g (x ∘ e) else 0 := fun b ↦ by
      by_cases hb : b = fun _ ↦ false
      · subst hb
        simp only [↓reduceIte, CommunicationComplexity.boolSign_false, Finset.prod_const_one,
          one_mul, Bool.false_eq_true]
        rw [integral_const, probReal_univ, one_smul]; rfl
      · simp only [hb, ↓reduceIte]
        rw [integral_const_mul]
        have hmp_e := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e.toEmbedding
        have hG_meas : Measurable (fun y : Fin d → α ↦ g (fun r ↦ if b r then y r else x (e r))) :=
          hg_meas.comp <| measurable_pi_iff.mpr fun r ↦ by
            split_ifs <;> [exact measurable_pi_apply r; exact measurable_const]
        have hint_emb := integral_comp_mp hmp_e hG_meas
        simp only [RelEmbedding.coe_toEmbedding] at hint_emb
        have hzero_int := integral_degenerate_mixed_eq_zero hg_meas ⟨M, hM⟩ hdeg (x ∘ e) hb
        dsimp only [Function.comp_apply] at hzero_int
        rw [hint_emb, hzero_int, mul_zero]
    simp_rw [heval_b]
    have hsum_false : (∑ b : Fin d → Bool, if b = fun _ ↦ false then g (x ∘ e) else 0) =
        g (x ∘ e) := by
      rw [Finset.sum_eq_single (fun _ : Fin d ↦ false)
        (fun b _ hb ↦ by simp [hb]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp
    rw [hsum_false]
    field_simp
  -- Step 2: Pointwise `L^p` bound via Jensen's inequality
  have hpt : ∀ x : Fin n → α,
      |S_orig x| ^ p ≤ ((2 : ℝ) ^ d) ^ p *
        ∫ x' : Fin n → α,
          BooleanFunction.cubeExpect (fun ξ : Fin n → Bool ↦
            |S_rad ξ (switchSample ξ (x, x'))| ^ p) ∂Pn := fun x ↦ by
    let ψ : (Fin n → α) → ℝ := fun x' ↦
      BooleanFunction.cubeExpect (fun ξ : Fin n → Bool ↦
        (2 : ℝ) ^ d * |S_rad ξ (switchSample ξ (x, x'))|)
    have hψ_nn : ∀ x', 0 ≤ ψ x' := fun x' ↦
      BooleanFunction.cubeExpect_nonneg fun ξ ↦ mul_nonneg (by positivity) (abs_nonneg _)
    have hψ_meas : Measurable ψ := by
      have hψ_eq : ψ = fun x' ↦
          (∑ ξ : Fin n → Bool, (2 : ℝ) ^ d * |S_rad ξ (switchSample ξ (x, x'))|) / (2 : ℝ) ^ n :=
        funext fun _ ↦ cubeExpect_fin _
      rw [hψ_eq]
      exact (Finset.measurable_sum _ fun ξ _ ↦ measurable_const.mul <|
        continuous_abs.measurable.comp <| (hS_rad_meas ξ).comp <|
          (measurable_switchSample ξ).comp (measurable_prodMk_left (x := x))).div_const _
    have hψ_le : ∀ x', ψ x' ≤ (2 : ℝ) ^ d * K := fun x' ↦
      (BooleanFunction.cubeExpect_mono fun ξ ↦
        mul_le_mul_of_nonneg_left (hS_rad_le ξ _) (by positivity)).trans_eq
          (BooleanFunction.cubeExpect_const _)
    have hψ_int : Integrable ψ Pn := Integrable.of_bound hψ_meas.aestronglyMeasurable
      ((2 : ℝ) ^ d * K)
      (ae_of_all _ fun x' ↦ by rw [Real.norm_of_nonneg (hψ_nn x')]; exact hψ_le x')
    have hψp_int : Integrable (fun x' ↦ (ψ x') ^ p) Pn := Integrable.of_bound
      (hψ_meas.pow_const p).aestronglyMeasurable (((2 : ℝ) ^ d * K) ^ p) (ae_of_all _ fun x' ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hψ_nn x') p)]
        exact Real.rpow_le_rpow (hψ_nn x') (hψ_le x') hp0.le)
    have habs_le : |S_orig x| ≤ ∫ x', ψ x' ∂Pn := by
      rw [hrep x]
      have hf_meas : Measurable (fun x' : Fin n → α ↦
          BooleanFunction.cubeExpect (fun ξ : Fin n → Bool ↦
            (2 : ℝ) ^ d * S_rad ξ (switchSample ξ (x, x')))) := by
        simp_rw [cubeExpect_fin]
        exact (Finset.measurable_sum _ fun ξ _ ↦ measurable_const.mul <|
          (hS_rad_meas ξ).comp <|
            (measurable_switchSample ξ).comp (measurable_prodMk_left (x := x))).div_const _
      have hf_abs_int : Integrable (fun x' : Fin n → α ↦
          |BooleanFunction.cubeExpect (fun ξ : Fin n → Bool ↦
            (2 : ℝ) ^ d * S_rad ξ (switchSample ξ (x, x')))|) Pn :=
        hψ_int.mono' (continuous_abs.measurable.comp hf_meas).aestronglyMeasurable
          (ae_of_all _ fun x' ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            refine (BooleanFunction.abs_cubeExpect_le _).trans_eq ?_
            congr 1; funext ξ; rw [abs_mul, abs_of_pos (by positivity)])
      refine abs_integral_le_integral_abs.trans (integral_mono hf_abs_int hψ_int fun x' ↦ ?_)
      refine (BooleanFunction.abs_cubeExpect_le _).trans_eq ?_
      congr 1; funext ξ; rw [abs_mul, abs_of_pos (by positivity)]
    have hjen1 : (∫ x', ψ x' ∂Pn) ^ p ≤ ∫ x', (ψ x') ^ p ∂Pn :=
      (convexOn_rpow hp).map_integral_le (Real.continuous_rpow_const hp0.le).continuousOn
        isClosed_Ici (ae_of_all _ hψ_nn) hψ_int hψp_int
    have hjen2 : ∀ x' : Fin n → α, (ψ x') ^ p ≤
        ((2 : ℝ) ^ d) ^ p * BooleanFunction.cubeExpect (fun ξ : Fin n → Bool ↦
          |S_rad ξ (switchSample ξ (x, x'))| ^ p) := fun x' ↦ by
      have hw : ∑ _ : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ = 1 := by simp [Fintype.card_bool]
      have hj := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
        (fun _ : Fin n → Bool ↦ ((2 : ℝ) ^ n)⁻¹)
        (fun ξ : Fin n → Bool ↦ (2 : ℝ) ^ d * |S_rad ξ (switchSample ξ (x, x'))|)
        (fun _ _ ↦ by positivity) hw
        (fun _ _ ↦ mul_nonneg (by positivity) (abs_nonneg _)) hp
      have hL : ψ x' = ∑ ξ : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ *
          ((2 : ℝ) ^ d * |S_rad ξ (switchSample ξ (x, x'))|) := by
        dsimp only [ψ]
        rw [cubeExpect_fin, div_eq_inv_mul, Finset.mul_sum]
      have hR : (∑ ξ : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ *
          ((2 : ℝ) ^ d * |S_rad ξ (switchSample ξ (x, x'))|) ^ p) =
          ((2 : ℝ) ^ d) ^ p * BooleanFunction.cubeExpect (fun ξ : Fin n → Bool ↦
            |S_rad ξ (switchSample ξ (x, x'))| ^ p) := by
        simp_rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d) (abs_nonneg _)]
        rw [cubeExpect_fin, div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ ↦ by ring
      rwa [← hL, hR] at hj
    have hR_meas : Measurable (fun x' : Fin n → α ↦
        BooleanFunction.cubeExpect (fun ξ : Fin n → Bool ↦
          |S_rad ξ (switchSample ξ (x, x'))| ^ p)) := by
      simp_rw [cubeExpect_fin]
      exact (Finset.measurable_sum _ fun ξ _ ↦
        ((continuous_abs.measurable.comp <| (hS_rad_meas ξ).comp <|
          (measurable_switchSample ξ).comp (measurable_prodMk_left (x := x))).pow_const p)
        ).div_const _
    have hR_int : Integrable (fun x' : Fin n → α ↦
        BooleanFunction.cubeExpect (fun ξ : Fin n → Bool ↦
          |S_rad ξ (switchSample ξ (x, x'))| ^ p)) Pn := Integrable.of_bound
      hR_meas.aestronglyMeasurable (K ^ p) (ae_of_all _ fun x' ↦ by
        rw [Real.norm_of_nonneg (BooleanFunction.cubeExpect_nonneg fun _ ↦
          Real.rpow_nonneg (abs_nonneg _) p)]
        exact (BooleanFunction.cubeExpect_mono fun ξ ↦
          Real.rpow_le_rpow (abs_nonneg _) (hS_rad_le ξ _) hp0.le).trans_eq
            (BooleanFunction.cubeExpect_const _))
    calc |S_orig x| ^ p ≤ (∫ x', ψ x' ∂Pn) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) habs_le hp0.le
      _ ≤ ∫ x', (ψ x') ^ p ∂Pn := hjen1
      _ ≤ ∫ x', ((2 : ℝ) ^ d) ^ p *
            BooleanFunction.cubeExpect (fun ξ : Fin n → Bool ↦
              |S_rad ξ (switchSample ξ (x, x'))| ^ p) ∂Pn :=
          integral_mono hψp_int (hR_int.const_mul _) hjen2
      _ = ((2 : ℝ) ^ d) ^ p * ∫ x',
            BooleanFunction.cubeExpect (fun ξ : Fin n → Bool ↦
              |S_rad ξ (switchSample ξ (x, x'))| ^ p) ∂Pn := integral_const_mul _ _
  -- Step 3: Integrate over `x` and use measure-preservation of `switchSample ξ`
  have hLHS_int : Integrable (fun x ↦ |S_orig x| ^ p) Pn := Integrable.of_bound
    ((continuous_abs.measurable.comp hS_orig_meas).pow_const p).aestronglyMeasurable (K ^ p)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hS_orig_le x) hp0.le)
  have hprod_ξ : ∀ ξ : Fin n → Bool,
      Integrable (fun q : (Fin n → α) × (Fin n → α) ↦
        |S_rad ξ (switchSample ξ q)| ^ p) (Pn.prod Pn) := fun ξ ↦
    Integrable.of_bound
      (((continuous_abs.measurable.comp (hS_rad_meas ξ)).comp (measurable_switchSample ξ)
        ).pow_const p).aestronglyMeasurable (K ^ p) (ae_of_all _ fun q ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
          exact Real.rpow_le_rpow (abs_nonneg _) (hS_rad_le ξ _) hp0.le)
  have hprod_expect : Integrable (fun q : (Fin n → α) × (Fin n → α) ↦
      BooleanFunction.cubeExpect (fun ξ : Fin n → Bool ↦
        |S_rad ξ (switchSample ξ q)| ^ p)) (Pn.prod Pn) := by
    simp_rw [cubeExpect_fin]
    exact (integrable_finsetSum Finset.univ fun ξ _ ↦ hprod_ξ ξ).div_const _
  have hint_le : ∫ x, |S_orig x| ^ p ∂Pn ≤
      ((2 : ℝ) ^ d) ^ p *
        ∫ x, BooleanFunction.cubeExpect (fun ξ : Fin n → Bool ↦ |S_rad ξ x| ^ p) ∂Pn := by
    calc ∫ x, |S_orig x| ^ p ∂Pn
        ≤ ∫ x, ((2 : ℝ) ^ d) ^ p *
            ∫ x', BooleanFunction.cubeExpect (fun ξ : Fin n → Bool ↦
              |S_rad ξ (switchSample ξ (x, x'))| ^ p) ∂Pn ∂Pn :=
          integral_mono hLHS_int (hprod_expect.integral_prod_left.const_mul _) hpt
      _ = ((2 : ℝ) ^ d) ^ p *
            ∫ q : (Fin n → α) × (Fin n → α),
              BooleanFunction.cubeExpect (fun ξ : Fin n → Bool ↦
                |S_rad ξ (switchSample ξ q)| ^ p) ∂(Pn.prod Pn) := by
          rw [integral_const_mul, integral_prod _ hprod_expect]
      _ = ((2 : ℝ) ^ d) ^ p *
            ((∑ ξ : Fin n → Bool,
              ∫ q : (Fin n → α) × (Fin n → α), |S_rad ξ (switchSample ξ q)| ^ p ∂(Pn.prod Pn)) /
                (2 : ℝ) ^ n) := by
          congr 1
          simp_rw [cubeExpect_fin]
          rw [integral_div, integral_finsetSum Finset.univ fun ξ _ ↦ hprod_ξ ξ]
      _ = ((2 : ℝ) ^ d) ^ p *
            ((∑ ξ : Fin n → Bool, ∫ z : Fin n → α, |S_rad ξ z| ^ p ∂Pn) / (2 : ℝ) ^ n) := by
          congr 2; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          exact integral_comp_mp (measurePreserving_switchSample ξ)
            ((continuous_abs.measurable.comp (hS_rad_meas ξ)).pow_const p)
      _ = ((2 : ℝ) ^ d) ^ p *
            ∫ z : Fin n → α,
              BooleanFunction.cubeExpect (fun ξ : Fin n → Bool ↦ |S_rad ξ z| ^ p) ∂Pn := by
          congr 1
          have hz_int : ∀ ξ : Fin n → Bool, Integrable (fun z ↦ |S_rad ξ z| ^ p) Pn := fun ξ ↦
            Integrable.of_bound
              ((continuous_abs.measurable.comp (hS_rad_meas ξ)).pow_const p).aestronglyMeasurable
              (K ^ p) (ae_of_all _ fun z ↦ by
                rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
                exact Real.rpow_le_rpow (abs_nonneg _) (hS_rad_le ξ z) hp0.le)
          simp_rw [cubeExpect_fin]
          rw [integral_div, integral_finsetSum Finset.univ fun ξ _ ↦ hz_int ξ]
  -- Step 4: Take `(1 / p)`-th power
  have hLHS_nn : 0 ≤ ∫ x, |S_orig x| ^ p ∂Pn :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hRHS_nn : 0 ≤ ∫ z, BooleanFunction.cubeExpect (fun ξ : Fin n → Bool ↦ |S_rad ξ z| ^ p) ∂Pn :=
    integral_nonneg fun _ ↦ BooleanFunction.cubeExpect_nonneg fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) p
  have hrpow := Real.rpow_le_rpow hLHS_nn hint_le (by positivity : 0 ≤ 1 / p)
  rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) p) hRHS_nn,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d), mul_one_div_cancel hp0.ne',
    Real.rpow_one] at hrpow
  exact hrpow

end Symmetrization

/-! ### 3. Bonami Inequality for Homogeneous Rademacher $U$-Chaos -/

section BonamiChaos

private lemma orderEmb_image_injective {d n : ℕ} {e₁ e₂ : Fin d ↪o Fin n}
    (hEq : Finset.univ.image e₁ = Finset.univ.image e₂) : e₁ = e₂ := by
  have h1 : (Finset.univ.image e₁).card = d := by
    rw [Finset.card_image_of_injective _ e₁.injective, Finset.card_univ, Fintype.card_fin]
  have he1 := Finset.orderEmbOfFin_unique' h1 fun r ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ r)
  have he2 := Finset.orderEmbOfFin_unique' (hEq ▸ h1) fun r ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ r)
  calc e₁ = (Finset.univ.image e₁).orderEmbOfFin h1 := he1
    _ = (Finset.univ.image e₂).orderEmbOfFin (hEq ▸ h1) := by congr 1
    _ = e₂ := he2.symm

/-- **Bonami Inequality for Rademacher $U$-Chaos**: for any degree $d \in \mathbb{N}$, dimension
$n \in \mathbb{N}$, real coefficients $a : (\mathrm{Fin}\,d \hookrightarrow_o \mathrm{Fin}\,n) \to
\mathbb{R}$, and exponent $p \ge 2$, the uniform Boolean-hypercube $L^p$ norm of the multilinear
Rademacher chaos $\sum_e (\prod_r \sigma(\varepsilon_{e(r)}))\,a_e$ is bounded by
$(p - 1)^{d / 2} \sqrt{\sum_e a_e^2}$. -/
theorem bonami_rademacher_chaos {d n : ℕ} (a : (Fin d ↪o Fin n) → ℝ) {p : ℝ} (hp : 2 ≤ p) :
    BooleanFunction.cubeLpNorm p
        (fun ε : Fin n → Bool ↦
          ∑ e : Fin d ↪o Fin n,
            (∏ r : Fin d, CommunicationComplexity.boolSign (ε (e r))) * a e) ≤
      (p - 1) ^ ((d : ℝ) / 2) * Real.sqrt (∑ e : Fin d ↪o Fin n, (a e) ^ 2) := by
  classical
  open scoped BooleanFunction in
  let f : (Fin n → Bool) → ℝ := fun ε ↦
    ∑ e : Fin d ↪o Fin n, a e * BooleanFunction.walshChar (Finset.univ.image e) ε
  have hf_eq : (fun ε : Fin n → Bool ↦
      ∑ e : Fin d ↪o Fin n,
        (∏ r : Fin d, CommunicationComplexity.boolSign (ε (e r))) * a e) = f := by
    funext ε
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [BooleanFunction.walshChar_def, Finset.prod_image (fun _ _ _ _ hEq ↦ e.injective hEq),
      mul_comm]
  rw [hf_eq]
  have hcard_e : ∀ e : Fin d ↪o Fin n, (Finset.univ.image e).card = d := fun e ↦ by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  have hdeg : BooleanFunction.HasFourierDegreeLE d f := by
    intro S hS
    change BooleanFunction.fourierCoeff
      (fun ε ↦ ∑ e : Fin d ↪o Fin n, a e * BooleanFunction.walshChar (Finset.univ.image e) ε) S = 0
    rw [BooleanFunction.fourierCoeff_sum]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [BooleanFunction.fourierCoeff_smul, BooleanFunction.fourierCoeff_walshChar]
    have hne : Finset.univ.image e ≠ S := fun hEq ↦ by
      rw [← hEq, hcard_e e] at hS; exact lt_irrefl d hS
    simp [hne]
  have h2_sq : BooleanFunction.cubeLpNorm 2 f ^ 2 = ∑ e : Fin d ↪o Fin n, (a e) ^ 2 := by
    rw [BooleanFunction.cubeLpNorm_two_sq, show BooleanFunction.cubeExpect (fun x ↦ f x ^ 2) =
        BooleanFunction.cubeInner f f by simp [BooleanFunction.cubeInner_def, sq]]
    change BooleanFunction.cubeInner
      (fun ε ↦ ∑ e₁ : Fin d ↪o Fin n, a e₁ * BooleanFunction.walshChar (Finset.univ.image e₁) ε)
      (fun ε ↦ ∑ e₂ : Fin d ↪o Fin n, a e₂ * BooleanFunction.walshChar (Finset.univ.image e₂) ε) = _
    rw [BooleanFunction.cubeInner_sum_left]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    rw [BooleanFunction.cubeInner_sum_right]
    have hterm : ∀ e₂ : Fin d ↪o Fin n,
        BooleanFunction.cubeInner
          (fun ε ↦ a e₁ * BooleanFunction.walshChar (Finset.univ.image e₁) ε)
          (fun ε ↦ a e₂ * BooleanFunction.walshChar (Finset.univ.image e₂) ε) =
        if e₁ = e₂ then (a e₁) ^ 2 else 0 := fun e₂ ↦ by
      rw [BooleanFunction.cubeInner_smul_left, BooleanFunction.cubeInner_smul_right,
        BooleanFunction.cubeInner_walshChar]
      by_cases hEq : e₁ = e₂
      · subst hEq; simp [sq]
      · have hne_img : Finset.univ.image e₁ ≠ Finset.univ.image e₂ :=
          fun himg ↦ hEq (orderEmb_image_injective himg)
        simp [hEq, hne_img]
    simp_rw [hterm]
    simp
  have h2_eq : BooleanFunction.cubeLpNorm 2 f = Real.sqrt (∑ e : Fin d ↪o Fin n, (a e) ^ 2) := by
    rw [← h2_sq, Real.sqrt_sq (BooleanFunction.cubeLpNorm_nonneg 2 f)]
  exact (hdeg.cubeLpNorm_le_two hp).trans_eq (by rw [h2_eq])

end BonamiChaos


end Papers.arxiv_2504_03427
