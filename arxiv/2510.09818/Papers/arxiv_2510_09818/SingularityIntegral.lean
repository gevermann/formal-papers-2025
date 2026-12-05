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
public import Papers.arxiv_2510_09818.VarianceDerivatives

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Singularity Integral Estimates for the Fractional Brownian Graph Moment

This module establishes the combinatorial and analytic estimates for the singularity integral
`uIntegral` (`arXiv:2510.09818v1`, `fourier-dim-4.tex`, Lemma `lem:I:UB` and Example `ex:I:bd`) in
the rough regime `0 < H < 1 / 2`:

1. Cardinality bounds `card_twoPartitions_le` and `card_thetaSet_le`.
2. Explicit one-dimensional singularity and exponential integral bounds over `Set.Ioo a T`
   (`lintegral_one_Ioo_le`, `exp_neg_rpow_le_one`, `lintegral_Ioo_sub_rpow_le`,
   `lintegral_Ioo_sub_rpow_two_le`, `lintegral_Ioo_sub_rpow_mul_exp_le`,
   `lintegral_Ioo_exp_sub_rpow_le`).
3. Disintegration lemmas for `lintegral` over `simplexDelta`.
4. The uniform singularity integral upper bound `uIntegral_le` (`\eqref{U:UB}`) via inductive
   coordinate peeling on `simplexDelta` for both `0 < T ≤ 1` and `1 ≤ T`.
5. Concrete verification of Example `ex:I:bd` (`\eqref{I<U+U+U}`, `\eqref{U:ex}`).
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2510_09818

/-! ### 1. Combinatorial Cardinality Bounds -/

section CombinatorialBounds

private def twoPartitionRel {I : ℕ} (S : Finset (Fin I)) (P : Finset (Finset (Fin I))) :
    Finset (Fin I × Fin I) :=
  (S ×ˢ S).filter fun p ↦ ∃ B ∈ P, p.1 ∈ B ∧ p.2 ∈ B

private lemma twoPartitionRel_inj {I : ℕ} (S : Finset (Fin I)) :
    Set.InjOn (twoPartitionRel S) (twoPartitions S : Set (Finset (Finset (Fin I)))) := by
  intro P₁ hP₁ P₂ hP₂ heq
  obtain ⟨hc₁, hd₁, hu₁⟩ := mem_twoPartitions_iff.mp (Finset.mem_coe.mp hP₁)
  obtain ⟨hc₂, hd₂, hu₂⟩ := mem_twoPartitions_iff.mp (Finset.mem_coe.mp hP₂)
  have hsub : ∀ {P₁ P₂ : Finset (Finset (Fin I))},
      (∀ B ∈ P₁, B.card = 1 ∨ B.card = 2) →
      (∀ B₁ ∈ P₁, ∀ B₂ ∈ P₁, B₁ ≠ B₂ → Disjoint B₁ B₂) → P₁.biUnion id = S →
      (∀ B ∈ P₂, B.card = 1 ∨ B.card = 2) →
      (∀ B₁ ∈ P₂, ∀ B₂ ∈ P₂, B₁ ≠ B₂ → Disjoint B₁ B₂) → P₂.biUnion id = S →
      twoPartitionRel S P₁ = twoPartitionRel S P₂ → P₁ ⊆ P₂ := by
    intro Q₁ Q₂ hqc₁ hqd₁ hqu₁ _ hqd₂ hqu₂ hrel B hB
    have hBne : B.Nonempty := by
      rw [← Finset.card_pos]; rcases hqc₁ B hB with h | h <;> omega
    obtain ⟨x, hxB⟩ := hBne
    have hxS : x ∈ S := hqu₁ ▸ Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩
    obtain ⟨B', hB', hxB'⟩ := Finset.mem_biUnion.mp (hqu₂ ▸ hxS)
    have hBB' : B = B' := by
      ext y
      refine ⟨fun hyB ↦ ?_, fun hyB' ↦ ?_⟩
      · have hyS : y ∈ S := hqu₁ ▸ Finset.mem_biUnion.mpr ⟨B, hB, hyB⟩
        have hxy : (x, y) ∈ twoPartitionRel S Q₁ :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxS, hyS⟩, B, hB, hxB, hyB⟩
        rw [hrel] at hxy
        obtain ⟨B'', hB'', hxB'', hyB''⟩ := (Finset.mem_filter.mp hxy).2
        have heqB : B'' = B' := by
          by_contra hne
          exact Finset.disjoint_left.mp (hqd₂ B'' hB'' B' hB' hne) hxB'' hxB'
        exact heqB ▸ hyB''
      · have hyS : y ∈ S := hqu₂ ▸ Finset.mem_biUnion.mpr ⟨B', hB', hyB'⟩
        have hxy : (x, y) ∈ twoPartitionRel S Q₂ :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxS, hyS⟩, B', hB', hxB', hyB'⟩
        rw [← hrel] at hxy
        obtain ⟨B'', hB'', hxB'', hyB''⟩ := (Finset.mem_filter.mp hxy).2
        have heqB : B'' = B := by
          by_contra hne
          exact Finset.disjoint_left.mp (hqd₁ B'' hB'' B hB hne) hxB'' hxB
        exact heqB ▸ hyB''
    exact hBB' ▸ hB'
  exact Finset.Subset.antisymm (hsub hc₁ hd₁ hu₁ hc₂ hd₂ hu₂ heq)
    (hsub hc₂ hd₂ hu₂ hc₁ hd₁ hu₁ heq.symm)

/-- Cardinality bound on `2`-partitions: `(twoPartitions S).card ≤ 2 ^ (S.card ^ 2)`. -/
theorem card_twoPartitions_le {I : ℕ} (S : Finset (Fin I)) :
    (twoPartitions S).card ≤ 2 ^ (S.card ^ 2) := by
  have hmaps : ∀ P ∈ twoPartitions S, twoPartitionRel S P ∈ (S ×ˢ S).powerset := fun P _ ↦
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  calc (twoPartitions S).card
      ≤ (S ×ˢ S).powerset.card :=
        Finset.card_le_card_of_injOn (twoPartitionRel S) hmaps (twoPartitionRel_inj S)
    _ = 2 ^ (S.card ^ 2) := by
        rw [Finset.card_powerset, Finset.card_product, sq]

/-- Cardinality bound on `2`-partitions when `S.card ≤ q`. -/
theorem card_twoPartitions_le_of_card_le {I q : ℕ} {S : Finset (Fin I)} (hS : S.card ≤ q) :
    (twoPartitions S).card ≤ 2 ^ (q ^ 2) :=
  (card_twoPartitions_le S).trans (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left hS 2))

/-- Cardinality bound on shift tuples: `(thetaSet P).card ≤ 3 ^ I`. -/
theorem card_thetaSet_le {I : ℕ} (P : Finset (Finset (Fin I))) : (thetaSet P).card ≤ 3 ^ I := by
  calc (thetaSet P).card
      ≤ (Fintype.piFinset fun _ : Fin I ↦ ({-1, 0, 1} : Finset ℤ)).card := by
        refine Finset.card_le_card fun θ hθ ↦ ?_
        have h := (mem_thetaSet_iff.mp hθ).1
        simp only [Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
        exact fun i ↦ h i
    _ = 3 ^ I := by simp

end CombinatorialBounds

/-! ### 2. One-Dimensional Singularity Integral Bounds -/

section OneDimIntegrals

/-- Integrability of `(x - a) ^ (2 * H - 1)` on `Set.Ioo a T` for `a ≤ T` and `0 < H`. -/
theorem integrableOn_Ioo_sub_rpow {a T H : ℝ} (haT : a ≤ T) (hH0 : 0 < H) :
    IntegrableOn (fun x : ℝ ↦ (x - a) ^ (2 * H - 1)) (Set.Ioo a T) := by
  have hi : IntervalIntegrable (fun x : ℝ ↦ (x - a) ^ (2 * H - 1)) volume a T := by
    have h0 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T - a)
      (r := 2 * H - 1) (by linarith)
    simpa [sub_self] using h0.comp_sub_right a
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le haT).mp hi |>.mono_set
    Set.Ioo_subset_Ioc_self

/-- One-dimensional integral bound `∫ x in Ioo a T, (x - a) ^ (2 * H - 1) ≤ (2 * H)⁻¹ * T ^ (2 * H)`
for `0 ≤ a ≤ T` and `0 < H`. -/
theorem integral_Ioo_sub_rpow_le {a T H : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) (hH0 : 0 < H) :
    ∫ x in Set.Ioo a T, (x - a) ^ (2 * H - 1) ≤ (2 * H)⁻¹ * T ^ (2 * H) := by
  have h1 : (∫ x in Set.Ioo a T, (x - a) ^ (2 * H - 1)) =
      ∫ x in a..T, (x - a) ^ (2 * H - 1) := by
    rw [intervalIntegral.integral_of_le haT, MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
  rw [h1, intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ (2 * H - 1)) a, sub_self,
    integral_rpow (Or.inl (by linarith))]
  have h2H : 2 * H ≠ 0 := by linarith
  rw [sub_add_cancel, Real.zero_rpow h2H, sub_zero, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr haT) (by linarith)
    (by linarith)) (inv_nonneg.mpr (by linarith))

/-- Integrability of `(x - b) ^ (2 * H - 2)` on `Set.Ioo a T` for `b < a ≤ T`. -/
theorem integrableOn_Ioo_sub_rpow_two {b a T H : ℝ} (hba : b < a) (_haT : a ≤ T) :
    IntegrableOn (fun x : ℝ ↦ (x - b) ^ (2 * H - 2)) (Set.Ioo a T) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (x - b) ^ (2 * H - 2)) (Set.Icc a T) := by
    refine ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const) fun x hx ↦ Or.inl ?_
    linarith [hx.1]
  exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

/-- One-dimensional integral bound
`∫ x in Ioo a T, (x - b) ^ (2 * H - 2) ≤ (1 - 2 * H)⁻¹ * (a - b) ^ (2 * H - 1)`
for `b < a ≤ T` and `H < 1 / 2`. -/
theorem integral_Ioo_sub_rpow_two_le {b a T H : ℝ} (hba : b < a) (haT : a ≤ T) (hH1 : H < 1 / 2) :
    ∫ x in Set.Ioo a T, (x - b) ^ (2 * H - 2) ≤ (1 - 2 * H)⁻¹ * (a - b) ^ (2 * H - 1) := by
  have h1 : (∫ x in Set.Ioo a T, (x - b) ^ (2 * H - 2)) =
      ∫ x in a..T, (x - b) ^ (2 * H - 2) := by
    rw [intervalIntegral.integral_of_le haT, MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
  have h0 : (0 : ℝ) ∉ Set.uIcc (a - b) (T - b) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro hx
    linarith [hx.1]
  rw [h1, intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ (2 * H - 2)) b,
    integral_rpow (Or.inr ⟨by linarith, h0⟩)]
  have hT_nonneg : 0 ≤ (T - b) ^ (2 * H - 1) := Real.rpow_nonneg (by linarith) _
  have heq : ((T - b) ^ (2 * H - 2 + 1) - (a - b) ^ (2 * H - 2 + 1)) / (2 * H - 2 + 1) =
      (1 - 2 * H)⁻¹ * ((a - b) ^ (2 * H - 1) - (T - b) ^ (2 * H - 1)) := by
    have hne : 1 - 2 * H ≠ 0 := by linarith
    have hne' : 2 * H - 2 + 1 = -(1 - 2 * H) := by ring
    rw [show 2 * H - 2 + 1 = 2 * H - 1 by ring]
    rw [show (2 * H - 1 : ℝ) = -(1 - 2 * H) by ring]
    field_simp [hne]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hT_nonneg) (inv_nonneg.mpr (by linarith))

/-- Integrability of `(x - a) ^ (2 * H - 1) * Real.exp (-c * (x - a) ^ (2 * H))` on `Set.Ioo a T`.
-/
theorem integrableOn_Ioo_sub_rpow_mul_exp {a T H c : ℝ} (_haT : a ≤ T) (hH0 : 0 < H)
    (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ (x - a) ^ (2 * H - 1) * Real.exp (-c * (x - a) ^ (2 * H)))
      (Set.Ioo a T) := by
  have hint : IntegrableOn (fun y : ℝ ↦ y ^ (2 * H - 1) * Real.exp (-c * y ^ (2 * H)))
      (Set.Ioi (0 : ℝ)) := by
    simpa [neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2 * H) (s := 2 * H - 1)
      (b := c) (by linarith) (by linarith) hc
  have hsub : IntegrableOn (fun y : ℝ ↦ y ^ (2 * H - 1) * Real.exp (-c * y ^ (2 * H)))
      (Set.Ioo (0 : ℝ) (T - a)) :=
    hint.mono_set fun _ hy ↦ hy.1
  have hcomp := (measurePreserving_add_right (volume : Measure ℝ) a).integrableOn_comp_preimage
    (Homeomorph.addRight a).measurableEmbedding
    (f := fun x : ℝ ↦ (x - a) ^ (2 * H - 1) * Real.exp (-c * (x - a) ^ (2 * H)))
    (s := Set.Ioo a T)
  have hpre : (fun x : ℝ ↦ x + a) ⁻¹' Set.Ioo a T = Set.Ioo (0 : ℝ) (T - a) := by
    ext y; simp [Set.mem_Ioo, lt_sub_iff_add_lt]
  rw [hpre] at hcomp
  exact hcomp.mp (hsub.congr_fun (fun y _ ↦ by simp) measurableSet_Ioo)

/-- Exact evaluation on `(0, ∞)` of `y ^ (2 * H - 1) * Real.exp (-c * y ^ (2 * H))`. -/
private lemma integral_Ioi_rpow_mul_exp_eq {H c : ℝ} (hH0 : 0 < H) (hc : 0 < c) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ (2 * H - 1) * Real.exp (-c * y ^ (2 * H)) = (2 * H * c)⁻¹ := by
  have h2H : 0 < 2 * H := by linarith
  have hchg := MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ ↦ Real.exp (-c * u)) h2H
  have hexp : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-c * u) = c⁻¹ := by
    rw [integral_exp_mul_Ioi (by linarith : -c < 0) 0]
    simp [div_eq_inv_mul]
  rw [hexp] at hchg
  have hpull : (∫ y in Set.Ioi (0 : ℝ),
      (2 * H * y ^ (2 * H - 1)) • Real.exp (-c * y ^ (2 * H))) =
      (2 * H) * ∫ y in Set.Ioi (0 : ℝ), y ^ (2 * H - 1) * Real.exp (-c * y ^ (2 * H)) := by
    simp_rw [smul_eq_mul, show ∀ y : ℝ, (2 * H * y ^ (2 * H - 1)) * Real.exp (-c * y ^ (2 * H)) =
        (2 * H) * (y ^ (2 * H - 1) * Real.exp (-c * y ^ (2 * H))) from fun _ ↦ by ring]
    exact integral_const_mul (2 * H) _
  rw [hpull] at hchg
  have h2Hne : 2 * H ≠ 0 := h2H.ne'
  calc ∫ y in Set.Ioi (0 : ℝ), y ^ (2 * H - 1) * Real.exp (-c * y ^ (2 * H))
      = (2 * H)⁻¹ * ((2 * H) * ∫ y in Set.Ioi (0 : ℝ),
          y ^ (2 * H - 1) * Real.exp (-c * y ^ (2 * H))) := by
        rw [← mul_assoc, inv_mul_cancel₀ h2Hne, one_mul]
    _ = (2 * H)⁻¹ * c⁻¹ := by rw [hchg]
    _ = (2 * H * c)⁻¹ := by rw [← mul_inv]

/-- Exponential-power 1D integral bound:
`∫ x in Ioo a T, (x - a) ^ (2 * H - 1) * exp (-c * (x - a) ^ (2 * H)) ≤ (2 * H * c)⁻¹`. -/
theorem integral_Ioo_sub_rpow_mul_exp_le {a T H c : ℝ} (_haT : a ≤ T) (hH0 : 0 < H) (hc : 0 < c) :
    ∫ x in Set.Ioo a T, (x - a) ^ (2 * H - 1) * Real.exp (-c * (x - a) ^ (2 * H)) ≤
      (2 * H * c)⁻¹ := by
  let f : ℝ → ℝ := fun y ↦ y ^ (2 * H - 1) * Real.exp (-c * y ^ (2 * H))
  have hint : IntegrableOn f (Set.Ioi (0 : ℝ)) := by
    simpa [f, neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2 * H) (s := 2 * H - 1)
      (b := c) (by linarith) (by linarith) hc
  have hshift : (∫ x in Set.Ioo a T, f (x - a)) = ∫ y in Set.Ioo (0 : ℝ) (T - a), f y := by
    have hmp := (measurePreserving_add_right (volume : Measure ℝ) a)
    have himg := hmp.setIntegral_preimage_emb (Homeomorph.addRight a).measurableEmbedding
      (fun x ↦ f (x - a)) (Set.Ioo a T)
    have hpre : (fun x : ℝ ↦ x + a) ⁻¹' Set.Ioo a T = Set.Ioo (0 : ℝ) (T - a) := by
      ext y; simp [Set.mem_Ioo]
    rw [hpre] at himg
    simpa [add_sub_cancel_right] using himg.symm
  rw [show (fun x : ℝ ↦ (x - a) ^ (2 * H - 1) * Real.exp (-c * (x - a) ^ (2 * H))) =
    fun x ↦ f (x - a) from rfl, hshift]
  have hmono := setIntegral_mono_set hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
      mul_nonneg (Real.rpow_nonneg (le_of_lt hy) _) (Real.exp_pos _).le)
    (Filter.Eventually.of_forall fun y (hy : y ∈ Set.Ioo (0 : ℝ) (T - a)) ↦ hy.1)
  exact hmono.trans_eq (integral_Ioi_rpow_mul_exp_eq hH0 hc)

/-- Pure-exponential 1D normalizing constant `∫ u in Ioi 0, exp (-u ^ (2 * H))`. -/
noncomputable def expIntegralConst (H : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ (2 * H))

theorem expIntegralConst_def (H : ℝ) :
    expIntegralConst H = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ (2 * H)) := by rfl

theorem integrableOn_exp_neg_rpow_Ioi {H : ℝ} (hH0 : 0 < H) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ (2 * H))) (Set.Ioi (0 : ℝ)) := by
  simpa [Real.rpow_zero] using
    integrableOn_rpow_mul_exp_neg_rpow (p := 2 * H) (s := 0) (by norm_num) (by linarith)

theorem expIntegralConst_pos {H : ℝ} (hH0 : 0 < H) : 0 < expIntegralConst H := by
  have hint := integrableOn_exp_neg_rpow_Ioi hH0
  have hc_le : Real.exp (-1) ≤ ∫ u in Set.Ioo (0 : ℝ) 1, Real.exp (-u ^ (2 * H)) := by
    calc Real.exp (-1)
        = ∫ _ in Set.Ioo (0 : ℝ) 1, Real.exp (-1) := by simp
      _ ≤ ∫ u in Set.Ioo (0 : ℝ) 1, Real.exp (-u ^ (2 * H)) :=
          setIntegral_mono_on (integrableOn_const (by simp))
            (hint.mono_set fun _ h ↦ h.1) measurableSet_Ioo fun u hu ↦ by
              rw [Real.exp_le_exp]
              have hu1 : u ^ (2 * H) ≤ 1 := Real.rpow_le_one hu.1.le hu.2.le (by linarith)
              linarith
  have hmono : (∫ u in Set.Ioo (0 : ℝ) 1, Real.exp (-u ^ (2 * H))) ≤
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ (2 * H)) :=
    setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun _ (h : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ h.1)
  exact lt_of_lt_of_le (lt_of_lt_of_le (Real.exp_pos _) hc_le) hmono

/-- Integrability of `Real.exp (-c * (x - a) ^ (2 * H))` on `Set.Ioo a T`. -/
theorem integrableOn_Ioo_exp_sub_rpow {a T H c : ℝ} (_haT : a ≤ T) (hH0 : 0 < H) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-c * (x - a) ^ (2 * H))) (Set.Ioo a T) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.exp (-c * (x - a) ^ (2 * H))) (Set.Icc a T) :=
    Continuous.continuousOn <| Real.continuous_exp.comp <| continuous_const.mul <|
      Real.continuous_rpow_const (by linarith) |>.comp (continuous_id.sub continuous_const)
  exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

/-- Pure-exponential 1D integral bound:
`∫ x in Ioo a T, exp (-c * (x - a) ^ (2 * H)) ≤ expIntegralConst H * c ^ (-(1 / (2 * H)))`. -/
theorem integral_Ioo_exp_sub_rpow_le {a T H c : ℝ} (_haT : a ≤ T) (hH0 : 0 < H) (hc : 0 < c) :
    ∫ x in Set.Ioo a T, Real.exp (-c * (x - a) ^ (2 * H)) ≤
      expIntegralConst H * c ^ (-(1 / (2 * H))) := by
  have h2H : 0 < 2 * H := by linarith
  let α : ℝ := c ^ (-(1 / (2 * H)))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hc _
  have hint : IntegrableOn (fun y : ℝ ↦ Real.exp (-c * y ^ (2 * H))) (Set.Ioi (0 : ℝ)) := by
    simpa [Real.rpow_zero, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2 * H) (s := 0) (b := c)
        (by norm_num) h2H hc
  have hscale : (∫ y in Set.Ioi (0 : ℝ), Real.exp (-c * y ^ (2 * H))) =
      expIntegralConst H * α := by
    have hchg := MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ Real.exp (-c * y ^ (2 * H))) 0 hα_pos
    rw [mul_zero, smul_eq_mul] at hchg
    have heq : Set.EqOn (fun u : ℝ ↦ Real.exp (-c * (α * u) ^ (2 * H)))
        (fun u : ℝ ↦ Real.exp (-u ^ (2 * H))) (Set.Ioi (0 : ℝ)) := fun u hu ↦ by
      dsimp only
      rw [neg_mul, Real.mul_rpow hα_pos.le hu.le, ← mul_assoc,
        show c * α ^ (2 * H) = 1 by
          dsimp only [α]
          rw [← Real.rpow_mul hc.le, neg_mul, one_div, inv_mul_cancel₀ h2H.ne', Real.rpow_neg_one,
            mul_inv_cancel₀ hc.ne'],
        one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi heq] at hchg
    rw [← expIntegralConst_def] at hchg
    have hα_ne : α ≠ 0 := hα_pos.ne'
    calc ∫ y in Set.Ioi (0 : ℝ), Real.exp (-c * y ^ (2 * H))
        = α * (α⁻¹ * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-c * y ^ (2 * H))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul]
      _ = expIntegralConst H * α := by rw [← hchg]; ring
  have hshift : (∫ x in Set.Ioo a T, Real.exp (-c * (x - a) ^ (2 * H))) =
      ∫ y in Set.Ioo (0 : ℝ) (T - a), Real.exp (-c * y ^ (2 * H)) := by
    have hmp := (measurePreserving_add_right (volume : Measure ℝ) a)
    have himg := hmp.setIntegral_preimage_emb (Homeomorph.addRight a).measurableEmbedding
      (fun x ↦ Real.exp (-c * (x - a) ^ (2 * H))) (Set.Ioo a T)
    have hpre : (fun x : ℝ ↦ x + a) ⁻¹' Set.Ioo a T = Set.Ioo (0 : ℝ) (T - a) := by
      ext y; simp [Set.mem_Ioo]
    rw [hpre] at himg
    simpa [add_sub_cancel_right] using himg.symm
  rw [hshift]
  have hmono := setIntegral_mono_set hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le)
    (Filter.Eventually.of_forall fun y (hy : y ∈ Set.Ioo (0 : ℝ) (T - a)) ↦ hy.1)
  exact hmono.trans_eq hscale

end OneDimIntegrals

/-! ### 3. Simplex Disintegration for `lintegral` -/

section SimplexDisintegration

/-- Membership equivalence for `Fin.snoc w t ∈ simplexDelta (n + 1) T`. -/
theorem mem_simplexDelta_snoc_iff {n : ℕ} {T : ℝ} {w : Fin n → ℝ} {t : ℝ} :
    Fin.snoc w t ∈ simplexDelta (n + 1) T ↔
      w ∈ simplexDelta n T ∧
        t ∈ Set.Ioo (if hn : 0 < n then w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ else 0) T := by
  rw [mem_simplexDelta_iff, mem_simplexDelta_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨h0, hT, hm⟩
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩, ?_, ?_⟩
    · simpa [Fin.snoc] using h0 i.castSucc
    · simpa [Fin.snoc] using hT i.castSucc
    · simpa [Fin.snoc] using hm (Fin.castSucc_lt_castSucc_iff.mpr hij)
    · split_ifs with hn
      · have hlt : (⟨n - 1, by omega⟩ : Fin (n + 1)) < Fin.last n :=
          Fin.mk_lt_mk.mpr (by omega)
        have hsn := hm hlt
        simpa [Fin.snoc, show n - 1 < n by omega] using hsn
      · simpa [Fin.snoc] using h0 (Fin.last n)
    · simpa [Fin.snoc] using hT (Fin.last n)
  · rintro ⟨⟨hw0, hwT, hwm⟩, ht_lo, ht_hi⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]
        split_ifs at ht_lo with hn
        · exact lt_trans (hw0 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ht_lo
        · exact ht_lo
      · rw [Fin.snoc_castSucc]; exact hw0 j
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]; exact ht_hi
      · rw [Fin.snoc_castSucc]; exact hwT j
    · revert hij
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · intro hij'
        rw [Fin.snoc_last]
        have hi_lt : i.1 < n := by
          have := Fin.lt_def.mp hij'
          simpa using this
        have hi_eq : i = (⟨i.1, hi_lt⟩ : Fin n).castSucc := by ext; rfl
        rw [hi_eq, Fin.snoc_castSucc]
        have hn : 0 < n := by omega
        simp only [hn, ↓reduceDIte] at ht_lo
        exact lt_of_le_of_lt (hwm.monotone (Fin.mk_le_mk.mpr (by omega))) ht_lo
      · intro hij'
        have hi_lt : i.1 < n := lt_trans (Fin.lt_def.mp hij') j'.2
        have hi_eq : i = (⟨i.1, hi_lt⟩ : Fin n).castSucc := by ext; rfl
        rw [hi_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hwm (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hij'))

/-- Peel the last coordinate `t ∈ (s_{n-1}, T)` in `lintegral` over `simplexDelta (n + 1) T`. -/
theorem lintegral_simplexDelta_succ {n : ℕ} (T : ℝ) (f : (Fin (n + 1) → ℝ) → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ s in simplexDelta (n + 1) T, f s =
      ∫⁻ w in simplexDelta n T,
        ∫⁻ t in Set.Ioo (if hn : 0 < n then w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ else 0) T,
          f (Fin.snoc w t) := by
  let e : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm)
  have he_eq : ∀ p : ℝ × (Fin n → ℝ), e p = Fin.snoc p.2 p.1 := fun p ↦ by
    ext i
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc]
  have hS_pre : e ⁻¹' simplexDelta (n + 1) T =
      {p : ℝ × (Fin n → ℝ) |
        p.2 ∈ simplexDelta n T ∧
          p.1 ∈ Set.Ioo (if hn : 0 < n then p.2 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ else 0) T} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, he_eq, mem_simplexDelta_snoc_iff]
  let D : Set (ℝ × (Fin n → ℝ)) := e ⁻¹' simplexDelta (n + 1) T
  have hD_meas : MeasurableSet D :=
    (measurableSet_simplexDelta (n + 1) T).preimage e.measurable
  rw [← hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding f (simplexDelta (n + 1) T)]
  change ∫⁻ p in D, f (e p) = _
  rw [← lintegral_indicator hD_meas]
  have hmeas_ind : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ D.indicator (fun p ↦ f (e p)) p) :=
    (hf.comp e.measurable).indicator hD_meas
  have heq_f : ∀ p : ℝ × (Fin n → ℝ),
      D.indicator (fun p ↦ f (e p)) p =
        (simplexDelta n T).indicator
          (fun w ↦
            (Set.Ioo (if hn : 0 < n then w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ else 0) T).indicator
              (fun t ↦ f (Fin.snoc w t)) p.1)
          p.2 := fun p ↦ by
    by_cases hpD : p ∈ D
    · have hp : p.2 ∈ simplexDelta n T ∧
          p.1 ∈ Set.Ioo (if hn : 0 < n then p.2 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ else 0) T := by
        simpa [D, hS_pre] using hpD
      simp [Set.indicator_of_mem hpD, Set.indicator_of_mem hp.1, Set.indicator_of_mem hp.2,
        he_eq p]
    · have hp : ¬ (p.2 ∈ simplexDelta n T ∧
          p.1 ∈ Set.Ioo (if hn : 0 < n then p.2 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ else 0) T) := by
        simpa [D, hS_pre] using hpD
      rw [Set.indicator_of_notMem hpD]
      by_cases hw : p.2 ∈ simplexDelta n T
      · have hnot :
            p.1 ∉ Set.Ioo (if hn : 0 < n then p.2 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ else 0) T :=
          fun h ↦ hp ⟨hw, h⟩
        simp [Set.indicator_of_mem hw, Set.indicator_of_notMem hnot]
      · simp [Set.indicator_of_notMem hw]
  simp_rw [heq_f]
  have hmeas_prod : Measurable (fun p : ℝ × (Fin n → ℝ) ↦
      (simplexDelta n T).indicator
        (fun w ↦
          (Set.Ioo (if hn : 0 < n then w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ else 0) T).indicator
            (fun t ↦ f (Fin.snoc w t)) p.1)
        p.2) := by
    simp_rw [← heq_f]; exact hmeas_ind
  change ∫⁻ p : ℝ × (Fin n → ℝ), _ ∂(volume.prod volume) = _
  rw [MeasureTheory.lintegral_prod_symm _ hmeas_prod.aemeasurable]
  have hrewrite : (fun w : Fin n → ℝ ↦ ∫⁻ t : ℝ,
      (simplexDelta n T).indicator
        (fun w ↦
          (Set.Ioo (if hn : 0 < n then w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ else 0) T).indicator
            (fun t ↦ f (Fin.snoc w t)) t) w) =
      (simplexDelta n T).indicator (fun w ↦
        ∫⁻ t in Set.Ioo (if hn : 0 < n then w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ else 0) T,
          f (Fin.snoc w t)) := by
    ext w
    by_cases hw : w ∈ simplexDelta n T
    · simp [Set.indicator_of_mem hw, lintegral_indicator measurableSet_Ioo]
    · simp [Set.indicator_of_notMem hw]
  rw [hrewrite, lintegral_indicator (measurableSet_simplexDelta n T)]

/-- Peel the top two coordinates `(s₁, s₂)` in `lintegral` over `simplexDelta (n + 2) T`. -/
theorem lintegral_simplexDelta_add_two {n : ℕ} (T : ℝ) (f : (Fin (n + 2) → ℝ) → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ s in simplexDelta (n + 2) T, f s =
      ∫⁻ w in simplexDelta n T,
        ∫⁻ s₁ in Set.Ioo (if hn : 0 < n then w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ else 0) T,
          ∫⁻ s₂ in Set.Ioo s₁ T, f (Fin.snoc (Fin.snoc w s₁) s₂) := by
  rw [lintegral_simplexDelta_succ T f hf]
  have hinner : Measurable (fun u : Fin (n + 1) → ℝ ↦
      ∫⁻ s₂ in Set.Ioo (if hn : 0 < n + 1 then u ⟨n + 1 - 1, Nat.sub_lt hn zero_lt_one⟩ else 0) T,
        f (Fin.snoc u s₂)) := by
    let g : (Fin (n + 1) → ℝ) × ℝ → ℝ≥0∞ :=
      Set.indicator {p : (Fin (n + 1) → ℝ) × ℝ | p.1 ⟨n, Nat.lt_succ_self n⟩ < p.2 ∧ p.2 < T}
        (fun p ↦ f (Fin.snoc p.1 p.2))
    have hsnoc_meas :
        Measurable (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ (Fin.snoc p.1 p.2 : Fin (n + 2) → ℝ)) := by
      refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]; exact measurable_snd
      · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst
    have hset_meas : MeasurableSet
        {p : (Fin (n + 1) → ℝ) × ℝ | p.1 ⟨n, Nat.lt_succ_self n⟩ < p.2 ∧ p.2 < T} :=
      (measurableSet_lt ((measurable_pi_apply _).comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const)
    have hg_meas : Measurable g := (hf.comp hsnoc_meas).indicator hset_meas
    have hmeq : (fun u : Fin (n + 1) → ℝ ↦
        ∫⁻ s₂ in Set.Ioo
          (if hn : 0 < n + 1 then u ⟨n + 1 - 1, Nat.sub_lt hn zero_lt_one⟩ else 0) T,
          f (Fin.snoc u s₂)) = fun u ↦ ∫⁻ s₂, g (u, s₂) := by
      ext u
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s₂ ↦ ?_
      simp [g, Set.indicator_apply, Set.mem_Ioo]
    rw [hmeq]
    exact hg_meas.lintegral_prod_right'
  rw [lintegral_simplexDelta_succ T _ hinner]
  refine setLIntegral_congr_fun (measurableSet_simplexDelta n T) fun w _ ↦ ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun s₁ _ ↦ ?_
  have hn1 : 0 < n + 1 := Nat.zero_lt_succ n
  simp only [hn1, ↓reduceDIte, Nat.add_sub_cancel,
    show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, Fin.snoc_last]

/-- Evaluate `lintegral` over the `0`-dimensional simplex `simplexDelta 0 T`. -/
theorem lintegral_simplexDelta_zero (T : ℝ) (f : (Fin 0 → ℝ) → ℝ≥0∞) :
    ∫⁻ s in simplexDelta 0 T, f s = f ![] := by
  have huniv : simplexDelta 0 T = Set.univ := by
    ext s; simp [mem_simplexDelta_iff, StrictMono]
  rw [huniv, Measure.restrict_univ]
  have hf_eq : f = fun _ ↦ f ![] := funext fun s ↦ by
    have : s = ![] := Subsingleton.elim s ![]
    rw [this]
  rw [hf_eq, lintegral_const, volume_pi, Measure.pi_univ]
  simp

end SimplexDisintegration

/-! ### 4. Singularity Integral Upper Bound (`uIntegral_le`, `\eqref{U:UB}`) -/

section SingularityUpperBound

/-- Lower integration endpoint `w_{n-1}` (or `0` when `n = 0`) for peeling `simplexDelta n T`. -/
noncomputable def simplexLower (n : ℕ) (w : Fin n → ℝ) : ℝ :=
  if hn : 0 < n then w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ else 0

theorem simplexLower_def (n : ℕ) (w : Fin n → ℝ) :
    simplexLower n w = if hn : 0 < n then w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ else 0 := by rfl

theorem simplexLower_nonneg {n : ℕ} {T : ℝ} {w : Fin n → ℝ} (hw : w ∈ simplexDelta n T) :
    0 ≤ simplexLower n w := by
  dsimp only [simplexLower]; split_ifs with hn
  exacts [((mem_simplexDelta_iff.mp hw).1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).le, le_rfl]

theorem simplexLower_le_T {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {w : Fin n → ℝ}
    (hw : w ∈ simplexDelta n T) : simplexLower n w ≤ T := by
  dsimp only [simplexLower]; split_ifs with hn
  exacts [((mem_simplexDelta_iff.mp hw).2.1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).le, hT]

theorem coord_le_simplexLower {n : ℕ} {T : ℝ} {w : Fin n → ℝ} (hw : w ∈ simplexDelta n T)
    (j : Fin n) : w j ≤ simplexLower n w := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 j
  dsimp only [simplexLower]; simp only [hn, ↓reduceDIte]
  exact (mem_simplexDelta_iff.mp hw).2.2.monotone (Fin.mk_le_mk.mpr (by omega))

theorem measurable_prevCoord {n : ℕ} (i : Fin n) :
    Measurable (fun s : Fin n → ℝ ↦ prevCoord s i) := by
  simp_rw [prevCoord_def]; split_ifs <;> [exact measurable_pi_apply _; exact measurable_const]

theorem measurable_shiftCoord {n : ℕ} (i : Fin n) (d : ℤ) :
    Measurable (fun s : Fin n → ℝ ↦ shiftCoord s i d) := by
  simp_rw [shiftCoord_def]
  split_ifs <;> [exact measurable_pi_apply _; exact measurable_const; exact measurable_const]

/-- `ENNReal` Lebesgue integral version of `uIntegral` on `simplexDelta n T` (`n ≤ I`). -/
noncomputable def uLIntegral (H K : ℝ) (q I : ℕ) (T : ℝ)
    (P : Finset (Finset (Fin I))) (Jstar : Finset (Fin I))
    (n : ℕ) (hn : n ≤ I) (θ : Fin n → ℤ) : ℝ≥0∞ :=
  ∫⁻ s in simplexDelta n T, ENNReal.ofReal (
    Real.exp (- K ^ q * ∑ i ∈ Finset.univ.filter
        (fun i : Fin n ↦ (⟨i.1, lt_of_lt_of_le i.2 hn⟩ : Fin I) ∈ Jstar),
      (s i - prevCoord s i) ^ (2 * H)) *
    (∏ B ∈ P.filter (fun B ↦ B.card = 2 ∧ ∀ x ∈ B, x.1 < n),
      if hB : B.Nonempty then if hmax : (B.max' hB).1 < n then if hmin : (B.min' hB).1 < n then
        (s ⟨(B.max' hB).1, hmax⟩ - s ⟨(B.min' hB).1, hmin⟩) ^ (2 * H - 2) else 1 else 1 else 1) *
    (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ θ i ≠ 0),
      |s i - shiftCoord s i (θ i)| ^ (2 * H - 1)))

theorem uLIntegral_def (H K : ℝ) (q I : ℕ) (T : ℝ)
    (P : Finset (Finset (Fin I))) (Jstar : Finset (Fin I))
    (n : ℕ) (hn : n ≤ I) (θ : Fin n → ℤ) :
    uLIntegral H K q I T P Jstar n hn θ =
      ∫⁻ s in simplexDelta n T, ENNReal.ofReal (
        Real.exp (- K ^ q * ∑ i ∈ Finset.univ.filter
            (fun i : Fin n ↦ (⟨i.1, lt_of_lt_of_le i.2 hn⟩ : Fin I) ∈ Jstar),
          (s i - prevCoord s i) ^ (2 * H)) *
        (∏ B ∈ P.filter (fun B ↦ B.card = 2 ∧ ∀ x ∈ B, x.1 < n),
          if hB : B.Nonempty then if hmax : (B.max' hB).1 < n then
            if hmin : (B.min' hB).1 < n then
              (s ⟨(B.max' hB).1, hmax⟩ - s ⟨(B.min' hB).1, hmin⟩) ^ (2 * H - 2)
            else 1 else 1 else 1) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ θ i ≠ 0),
          |s i - shiftCoord s i (θ i)| ^ (2 * H - 1))) := by rfl

/-- Exponential strong-local-nondeterminism damping factor on the `n`-dimensional prefix. -/
noncomputable def uExpFactor (H K : ℝ) (q I : ℕ) (Jstar : Finset (Fin I))
    (n : ℕ) (hn : n ≤ I) (s : Fin n → ℝ) : ℝ :=
  Real.exp (- K ^ q * ∑ i ∈ Finset.univ.filter
    (fun i : Fin n ↦ (⟨i.1, lt_of_lt_of_le i.2 hn⟩ : Fin I) ∈ Jstar),
    (s i - prevCoord s i) ^ (2 * H))

theorem uExpFactor_def (H K : ℝ) (q I : ℕ) (Jstar : Finset (Fin I))
    (n : ℕ) (hn : n ≤ I) (s : Fin n → ℝ) :
    uExpFactor H K q I Jstar n hn s =
      Real.exp (- K ^ q * ∑ i ∈ Finset.univ.filter
        (fun i : Fin n ↦ (⟨i.1, lt_of_lt_of_le i.2 hn⟩ : Fin I) ∈ Jstar),
        (s i - prevCoord s i) ^ (2 * H)) := by rfl

/-- Pairwise `2`-block factor `(s_{max} - s_{min})^(2H - 2)` on the `n`-dimensional prefix. -/
noncomputable def twoTerm (H : ℝ) {I : ℕ} (n : ℕ) (s : Fin n → ℝ)
    (B : Finset (Fin I)) : ℝ :=
  if hB : B.Nonempty then if hmax : (B.max' hB).1 < n then if hmin : (B.min' hB).1 < n then
    (s ⟨(B.max' hB).1, hmax⟩ - s ⟨(B.min' hB).1, hmin⟩) ^ (2 * H - 2) else 1 else 1 else 1

theorem twoTerm_def (H : ℝ) {I : ℕ} (n : ℕ) (s : Fin n → ℝ) (B : Finset (Fin I)) :
    twoTerm H n s B =
      if hB : B.Nonempty then if hmax : (B.max' hB).1 < n then if hmin : (B.min' hB).1 < n then
        (s ⟨(B.max' hB).1, hmax⟩ - s ⟨(B.min' hB).1, hmin⟩) ^ (2 * H - 2)
      else 1 else 1 else 1 := by rfl

/-- Product of `2`-block factors from `P` supported inside `{0, ..., n - 1}`. -/
noncomputable def uTwoFactor (H : ℝ) {I : ℕ} (P : Finset (Finset (Fin I)))
    (n : ℕ) (s : Fin n → ℝ) : ℝ :=
  ∏ B ∈ P.filter (fun B ↦ B.card = 2 ∧ ∀ x ∈ B, x.1 < n), twoTerm H n s B

theorem uTwoFactor_def (H : ℝ) {I : ℕ} (P : Finset (Finset (Fin I))) (n : ℕ) (s : Fin n → ℝ) :
    uTwoFactor H P n s =
      ∏ B ∈ P.filter (fun B ↦ B.card = 2 ∧ ∀ x ∈ B, x.1 < n), twoTerm H n s B := by rfl

/-- Product of `1`-block / residual singularity factors `|s_i - s_{i+θ_i}|^(2H - 1)`. -/
noncomputable def uOneFactor (H : ℝ) (n : ℕ) (θ : Fin n → ℤ) (s : Fin n → ℝ) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ θ i ≠ 0), |s i - shiftCoord s i (θ i)| ^ (2 * H - 1)

theorem uOneFactor_def (H : ℝ) (n : ℕ) (θ : Fin n → ℤ) (s : Fin n → ℝ) :
    uOneFactor H n θ s =
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ θ i ≠ 0),
        |s i - shiftCoord s i (θ i)| ^ (2 * H - 1) := by rfl

/-- Full nonnegative integrand of `uLIntegral` at stage `n ≤ I`. -/
noncomputable def uIntegrand (H K : ℝ) (q I : ℕ) (P : Finset (Finset (Fin I)))
    (Jstar : Finset (Fin I)) (n : ℕ) (hn : n ≤ I) (θ : Fin n → ℤ) (s : Fin n → ℝ) : ℝ :=
  uExpFactor H K q I Jstar n hn s * uTwoFactor H P n s * uOneFactor H n θ s

theorem uIntegrand_def (H K : ℝ) (q I : ℕ) (P : Finset (Finset (Fin I)))
    (Jstar : Finset (Fin I)) (n : ℕ) (hn : n ≤ I) (θ : Fin n → ℤ) (s : Fin n → ℝ) :
    uIntegrand H K q I P Jstar n hn θ s =
      uExpFactor H K q I Jstar n hn s * uTwoFactor H P n s * uOneFactor H n θ s := by rfl

theorem uLIntegral_eq_uIntegrand (H K : ℝ) (q I : ℕ) (T : ℝ)
    (P : Finset (Finset (Fin I))) (Jstar : Finset (Fin I)) (n : ℕ) (hn : n ≤ I)
    (θ : Fin n → ℤ) : uLIntegral H K q I T P Jstar n hn θ =
      ∫⁻ s in simplexDelta n T, ENNReal.ofReal (uIntegrand H K q I P Jstar n hn θ s) := by rfl

theorem measurable_uIntegrand (H K : ℝ) (q I : ℕ) (P : Finset (Finset (Fin I)))
    (Jstar : Finset (Fin I)) (n : ℕ) (hn : n ≤ I) (θ : Fin n → ℤ) :
    Measurable (uIntegrand H K q I P Jstar n hn θ) := by
  refine ((Real.continuous_exp.measurable.comp (measurable_const.mul (Finset.measurable_sum _
    fun i _ ↦ ((measurable_pi_apply i).sub (measurable_prevCoord i)).pow_const _))).mul
    (Finset.measurable_prod _ fun B _ ↦ ?_)).mul (Finset.measurable_prod _ fun i _ ↦
      (continuous_abs.measurable.comp
        ((measurable_pi_apply i).sub (measurable_shiftCoord i (θ i)))).pow_const _)
  dsimp only [twoTerm]; split_ifs with hB hmax hmin
  · exact ((measurable_pi_apply (⟨(B.max' hB).1, hmax⟩ : Fin n)).sub
      (measurable_pi_apply (⟨(B.min' hB).1, hmin⟩ : Fin n))).pow_const _
  all_goals exact measurable_const

theorem uExpFactor_nonneg (H K : ℝ) (q I : ℕ) (Jstar : Finset (Fin I))
    (n : ℕ) (hn : n ≤ I) (s : Fin n → ℝ) : 0 ≤ uExpFactor H K q I Jstar n hn s :=
  (Real.exp_pos _).le

theorem uTwoFactor_nonneg (H : ℝ) {I : ℕ} (P : Finset (Finset (Fin I)))
    (n : ℕ) {T : ℝ} {s : Fin n → ℝ} (hs : s ∈ simplexDelta n T) : 0 ≤ uTwoFactor H P n s := by
  refine Finset.prod_nonneg fun B _ ↦ ?_; dsimp only [twoTerm]; split_ifs with hB hmax hmin
  · exact Real.rpow_nonneg (sub_nonneg.mpr ((mem_simplexDelta_iff.mp hs).2.2.monotone
      (Fin.mk_le_mk.mpr (Fin.le_def.mp (Finset.min'_le B _ (Finset.max'_mem B hB)))))) _
  all_goals exact zero_le_one

theorem uOneFactor_nonneg (H : ℝ) (n : ℕ) (θ : Fin n → ℤ) (s : Fin n → ℝ) :
    0 ≤ uOneFactor H n θ s := Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

theorem uIntegrand_nonneg (H K : ℝ) (q I : ℕ) (P : Finset (Finset (Fin I)))
    (Jstar : Finset (Fin I)) (n : ℕ) (hn : n ≤ I) (θ : Fin n → ℤ) {T : ℝ} {s : Fin n → ℝ}
    (hs : s ∈ simplexDelta n T) : 0 ≤ uIntegrand H K q I P Jstar n hn θ s :=
  mul_nonneg (mul_nonneg (uExpFactor_nonneg _ _ _ _ _ _ _ _) (uTwoFactor_nonneg H P n hs))
    (uOneFactor_nonneg H n θ s)

/-- Bridge between `uIntegral` and `uLIntegral`:
`uIntegral H K q I T P Jstar θ ≤ (uLIntegral H K q I T P Jstar I le_rfl θ).toReal`. -/
theorem uIntegral_le_uLIntegral_toReal (H K : ℝ) (q I : ℕ) (T : ℝ)
    (P : Finset (Finset (Fin I))) (Jstar : Finset (Fin I)) (θ : Fin I → ℤ) :
    uIntegral H K q I T P Jstar θ ≤ (uLIntegral H K q I T P Jstar I le_rfl θ).toReal := by
  rw [uIntegral_def, uLIntegral_eq_uIntegrand]
  have heq : (fun s : Fin I → ℝ ↦
      Real.exp (- K ^ q * ∑ i ∈ Jstar, (s i - prevCoord s i) ^ (2 * H)) *
        (∏ B ∈ P.filter (·.card = 2),
          if hB : B.Nonempty then (s (B.max' hB) - s (B.min' hB)) ^ (2 * H - 2) else 1) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin I ↦ θ i ≠ 0),
          |s i - shiftCoord s i (θ i)| ^ (2 * H - 1))) = uIntegrand H K q I P Jstar I le_rfl θ := by
    ext s; dsimp only [uIntegrand, uExpFactor, uTwoFactor, uOneFactor]
    have hJ : Finset.univ.filter (fun i : Fin I ↦ (⟨i.1, i.2⟩ : Fin I) ∈ Jstar) = Jstar := by
      ext i; simp
    have hP : P.filter (fun B ↦ B.card = 2 ∧ ∀ x ∈ B, x.1 < I) = P.filter (·.card = 2) := by
      ext B; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun x _ ↦ x.2⟩⟩
    rw [hJ, hP]; congr 2; refine Finset.prod_congr rfl fun B _ ↦ ?_
    by_cases hB : B.Nonempty <;> simp [twoTerm, hB, (B.max' _).2, (B.min' _).2]
  rw [heq, integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem
    (measurableSet_simplexDelta I T) fun s hs ↦ uIntegrand_nonneg H K q I P Jstar I le_rfl θ hs)
    (measurable_uIntegrand H K q I P Jstar I le_rfl θ).aestronglyMeasurable]

theorem lintegral_ofReal_Ioo_le {a T M : ℝ} {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioo a T)) (hf_nn : ∀ x ∈ Set.Ioo a T, 0 ≤ f x)
    (hf_le : (∫ x in Set.Ioo a T, f x) ≤ M) :
    ∫⁻ x in Set.Ioo a T, ENNReal.ofReal (f x) ≤ ENNReal.ofReal M := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int
    (ae_restrict_of_forall_mem measurableSet_Ioo hf_nn)]
  exact ENNReal.ofReal_le_ofReal hf_le

theorem lintegral_one_Ioo_le {a T : ℝ} (ha : 0 ≤ a) :
    ∫⁻ _ in Set.Ioo a T, (1 : ℝ≥0∞) ≤ ENNReal.ofReal T := by
  rw [setLIntegral_one, Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by linarith)

theorem lintegral_Ioo_sub_rpow_le {a T H : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) (hH0 : 0 < H) :
    ∫⁻ x in Set.Ioo a T, ENNReal.ofReal ((x - a) ^ (2 * H - 1)) ≤
      ENNReal.ofReal ((2 * H)⁻¹ * T ^ (2 * H)) :=
  lintegral_ofReal_Ioo_le (integrableOn_Ioo_sub_rpow haT hH0)
    (fun _ hx ↦ Real.rpow_nonneg (sub_nonneg.mpr hx.1.le) _) (integral_Ioo_sub_rpow_le ha haT hH0)

theorem lintegral_Ioo_sub_rpow_two_le {b a T H : ℝ} (hba : b < a) (haT : a ≤ T)
    (hH1 : H < 1 / 2) :
    ∫⁻ x in Set.Ioo a T, ENNReal.ofReal ((x - b) ^ (2 * H - 2)) ≤
      ENNReal.ofReal ((1 - 2 * H)⁻¹ * (a - b) ^ (2 * H - 1)) :=
  lintegral_ofReal_Ioo_le (integrableOn_Ioo_sub_rpow_two hba haT)
    (fun _ hx ↦ Real.rpow_nonneg (by linarith [hx.1]) _) (integral_Ioo_sub_rpow_two_le hba haT hH1)

theorem lintegral_Ioo_sub_rpow_mul_exp_le {a T H c : ℝ} (haT : a ≤ T) (hH0 : 0 < H)
    (hc : 0 < c) : ∫⁻ x in Set.Ioo a T, ENNReal.ofReal
      ((x - a) ^ (2 * H - 1) * Real.exp (-c * (x - a) ^ (2 * H))) ≤
      ENNReal.ofReal ((2 * H * c)⁻¹) :=
  lintegral_ofReal_Ioo_le (integrableOn_Ioo_sub_rpow_mul_exp haT hH0 hc)
    (fun _ hx ↦ mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.1.le) _) (Real.exp_pos _).le)
    (integral_Ioo_sub_rpow_mul_exp_le haT hH0 hc)

theorem lintegral_Ioo_exp_sub_rpow_le {a T H c : ℝ} (haT : a ≤ T) (hH0 : 0 < H)
    (hc : 0 < c) : ∫⁻ x in Set.Ioo a T, ENNReal.ofReal (Real.exp (-c * (x - a) ^ (2 * H))) ≤
      ENNReal.ofReal (expIntegralConst H * c ^ (-(1 / (2 * H)))) :=
  lintegral_ofReal_Ioo_le (integrableOn_Ioo_exp_sub_rpow haT hH0)
    (fun _ _ ↦ (Real.exp_pos _).le) (integral_Ioo_exp_sub_rpow_le haT hH0 hc)

theorem exp_neg_rpow_le_one {K : ℝ} (hK0 : 0 < K) (q : ℕ) {a t H : ℝ} (hat : a ≤ t) :
    Real.exp (-K ^ q * (t - a) ^ (2 * H)) ≤ 1 :=
  Real.exp_le_one_iff.mpr <| mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg hK0.le q))
    (Real.rpow_nonneg (sub_nonneg.mpr hat) _)

theorem uExpFactor_snoc (H K : ℝ) (q I : ℕ) (Jstar : Finset (Fin I))
    {n : ℕ} (hn1 : n + 1 ≤ I) (w : Fin n → ℝ) (t : ℝ) :
    uExpFactor H K q I Jstar (n + 1) hn1 (Fin.snoc w t) =
      uExpFactor H K q I Jstar n (Nat.le_of_succ_le hn1) w *
        (if (⟨n, hn1⟩ : Fin I) ∈ Jstar then
          Real.exp (-K ^ q * (t - simplexLower n w) ^ (2 * H)) else 1) := by
  unfold uExpFactor; simp only [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.val_last,
    Fin.snoc_castSucc, Fin.snoc_last]
  have hcast : ∀ j : Fin n, prevCoord (Fin.snoc w t) j.castSucc = prevCoord w j := fun j ↦ by
    rw [prevCoord_def, prevCoord_def]; simp only [Fin.val_castSucc]; split_ifs with hj
    · rw [show (⟨j.1 - 1, by omega⟩ : Fin (n + 1)) =
        (⟨j.1 - 1, by omega⟩ : Fin n).castSucc from rfl, Fin.snoc_castSucc]
    · rfl
  have hlast : prevCoord (Fin.snoc w t) (Fin.last n) = simplexLower n w := by
    rw [prevCoord_def, simplexLower]; simp only [Fin.val_last]; split_ifs with hn0 <;> [skip; rfl]
    rw [show (⟨n - 1, by omega⟩ : Fin (n + 1)) =
      (⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩ : Fin n).castSucc from rfl, Fin.snoc_castSucc]
  simp only [Fin.val_castSucc, hcast, hlast]; split_ifs <;> [rw [mul_add, Real.exp_add]; simp]

theorem twoTerm_snoc_of_lt {H : ℝ} {I n : ℕ} (w : Fin n → ℝ) (t : ℝ)
    {B : Finset (Fin I)} (hBlt : ∀ x ∈ B, x.1 < n) :
    twoTerm H (n + 1) (Fin.snoc w t) B = twoTerm H n w B := by
  dsimp only [twoTerm]; by_cases hne : B.Nonempty
  · have hmax := hBlt _ (Finset.max'_mem B hne); have hmin := hBlt _ (Finset.min'_mem B hne)
    simp only [hne, ↓reduceDIte, Nat.lt_succ_of_lt hmax, Nat.lt_succ_of_lt hmin, hmax, hmin]
    rw [show (⟨(B.max' hne).1, Nat.lt_succ_of_lt hmax⟩ : Fin (n + 1)) =
        (⟨(B.max' hne).1, hmax⟩ : Fin n).castSucc from rfl,
      show (⟨(B.min' hne).1, Nat.lt_succ_of_lt hmin⟩ : Fin (n + 1)) =
        (⟨(B.min' hne).1, hmin⟩ : Fin n).castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · simp [hne]

theorem uTwoFactor_snoc_eq {H : ℝ} {I : ℕ} {P : Finset (Finset (Fin I))} {n : ℕ}
    (w : Fin n → ℝ) (t : ℝ)
    (hnone : ∀ B ∈ P, B.card = 2 → (∀ x ∈ B, x.1 < n + 1) → ∀ x ∈ B, x.1 < n) :
    uTwoFactor H P (n + 1) (Fin.snoc w t) = uTwoFactor H P n w := by
  unfold uTwoFactor
  have hP : P.filter (fun B ↦ B.card = 2 ∧ ∀ x ∈ B, x.1 < n + 1) =
      P.filter (fun B ↦ B.card = 2 ∧ ∀ x ∈ B, x.1 < n) := by
    ext B; simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hnone B h1 h2 h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun x hx ↦ Nat.lt_succ_of_lt (h3 x hx)⟩⟩
  rw [hP]
  exact Finset.prod_congr rfl fun B hB ↦ twoTerm_snoc_of_lt w t (Finset.mem_filter.mp hB).2.2

theorem block_eq_of_mem {I : ℕ} {S : Finset (Fin I)} {P : Finset (Finset (Fin I))}
    (hP : P ∈ twoPartitions S) {B₁ B₂ : Finset (Fin I)} (hB₁ : B₁ ∈ P) (hB₂ : B₂ ∈ P)
    {x : Fin I} (hx₁ : x ∈ B₁) (hx₂ : x ∈ B₂) : B₁ = B₂ :=
  by_contra fun hne ↦ Finset.disjoint_left.mp
    ((mem_twoPartitions_iff.mp hP).2.1 B₁ hB₁ B₂ hB₂ hne) hx₁ hx₂

theorem mem_S_of_mem_block {I : ℕ} {S : Finset (Fin I)} {P : Finset (Finset (Fin I))}
    (hP : P ∈ twoPartitions S) {B : Finset (Fin I)} (hB : B ∈ P) {x : Fin I} (hx : x ∈ B) :
    x ∈ S := (mem_twoPartitions_iff.mp hP).2.2 ▸ Finset.mem_biUnion.mpr ⟨B, hB, hx⟩

theorem uTwoFactor_snoc_insert {H : ℝ} {I : ℕ} {S : Finset (Fin I)}
    {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S) {n : ℕ} (hn1 : n + 1 ≤ I)
    (B₀ : Finset (Fin I)) (hB₀ : B₀ ∈ P) (hB₀c : B₀.card = 2) (j : Fin I) (hjne : j < ⟨n, hn1⟩)
    (hB₀_eq : B₀ = {j, ⟨n, hn1⟩}) (w : Fin n → ℝ) (t : ℝ) :
    uTwoFactor H P (n + 1) (Fin.snoc w t) =
      uTwoFactor H P n w * (t - w ⟨j.1, Fin.lt_def.mp hjne⟩) ^ (2 * H - 2) := by
  have hP_eq : P.filter (fun B ↦ B.card = 2 ∧ ∀ x ∈ B, x.1 < n + 1) =
      insert B₀ (P.filter (fun B ↦ B.card = 2 ∧ ∀ x ∈ B, x.1 < n)) := by
    ext B; simp only [Finset.mem_insert, Finset.mem_filter]; constructor
    · rintro ⟨hB, hBc, hBlt⟩; by_cases hBn : ∀ x ∈ B, x.1 < n
      · exact Or.inr ⟨hB, hBc, hBn⟩
      · left; push Not at hBn; obtain ⟨x, hxB, _⟩ := hBn
        have hx_eq : x = (⟨n, hn1⟩ : Fin I) := Fin.ext (by have := hBlt x hxB; dsimp; omega)
        exact block_eq_of_mem hP hB hB₀ (hx_eq ▸ hxB) (by rw [hB₀_eq]; simp)
    · rintro (rfl | ⟨hB, hBc, hBn⟩)
      · refine ⟨hB₀, hB₀c, fun x hx ↦ ?_⟩
        rw [hB₀_eq, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> [exact Nat.lt_succ_of_lt hjne; exact Nat.lt_succ_self n]
      · exact ⟨hB, hBc, fun x hx ↦ Nat.lt_succ_of_lt (hBn x hx)⟩
  have hne : B₀.Nonempty := ⟨j, by rw [hB₀_eq]; simp⟩
  have hmax : B₀.max' hne = ⟨n, hn1⟩ := (Finset.max'_eq_iff _ _ _).mpr ⟨by simp [hB₀_eq],
    fun x hx ↦ by
      rw [hB₀_eq, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hjne.le; exact le_rfl]⟩
  have hmin : B₀.min' hne = j := (Finset.min'_eq_iff _ _ _).mpr ⟨by simp [hB₀_eq],
    fun x hx ↦ by
      rw [hB₀_eq, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact le_rfl; exact hjne.le]⟩
  have hB₀_term : twoTerm H (n + 1) (Fin.snoc w t) B₀ =
      (t - w ⟨j.1, Fin.lt_def.mp hjne⟩) ^ (2 * H - 2) := by
    have hmax_lt : (B₀.max' hne).1 < n + 1 := by rw [hmax]; exact Nat.lt_succ_self n
    have hmin_lt : (B₀.min' hne).1 < n + 1 := by rw [hmin]; exact Nat.lt_succ_of_lt hjne
    simp only [twoTerm, hne, ↓reduceDIte, hmax_lt, hmin_lt]
    rw [show (⟨(B₀.max' hne).1, hmax_lt⟩ : Fin (n + 1)) = Fin.last n from Fin.ext (by simp [hmax]),
      show (⟨(B₀.min' hne).1, hmin_lt⟩ : Fin (n + 1)) =
        (⟨j.1, Fin.lt_def.mp hjne⟩ : Fin n).castSucc from Fin.ext (by simp [hmin]),
      Fin.snoc_last, Fin.snoc_castSucc]
  rw [uTwoFactor, hP_eq, Finset.prod_insert (fun h ↦ lt_irrefl n
      ((Finset.mem_filter.mp h).2.2 ⟨n, hn1⟩ (by rw [hB₀_eq]; simp))), hB₀_term, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun B hB ↦ twoTerm_snoc_of_lt w t (Finset.mem_filter.mp hB).2.2

/-- Restrict `θ : Fin (n + 1) → ℤ` to `Fin n → ℤ`, clearing `θ (n - 1) = 1` to `0`. -/
def thetaDropLast (n : ℕ) (θ : Fin (n + 1) → ℤ) : Fin n → ℤ :=
  fun j ↦ if j.1 + 1 = n ∧ θ j.castSucc = 1 then 0 else θ j.castSucc

theorem thetaDropLast_def (n : ℕ) (θ : Fin (n + 1) → ℤ) :
    thetaDropLast n θ = fun j ↦
      if j.1 + 1 = n ∧ θ j.castSucc = 1 then 0 else θ j.castSucc := by rfl

theorem shiftCoord_snoc_castSucc {n : ℕ} (w : Fin n → ℝ) (t : ℝ) (j : Fin n) {d : ℤ}
    (hd : d = -1 ∨ d = 1) (hlo : d = -1 → 0 < j.1) (hhi : d = 1 → j.1 + 1 < n) :
    shiftCoord (Fin.snoc w t) j.castSucc d = shiftCoord w j d := by
  rcases hd with rfl | rfl
  · rw [shiftCoord_neg_one (Fin.snoc w t) (hlo rfl), shiftCoord_neg_one w (hlo rfl),
      show (⟨j.castSucc.1 - 1, by omega⟩ : Fin (n + 1)) =
        (⟨j.1 - 1, by omega⟩ : Fin n).castSucc from Fin.ext (by simp), Fin.snoc_castSucc]
  · rw [shiftCoord_one (Fin.snoc w t) (Nat.lt_succ_of_lt (hhi rfl)), shiftCoord_one w (hhi rfl),
      show (⟨j.castSucc.1 + 1, Nat.lt_succ_of_lt (hhi rfl)⟩ : Fin (n + 1)) =
        (⟨j.1 + 1, hhi rfl⟩ : Fin n).castSucc from Fin.ext (by simp), Fin.snoc_castSucc]

/-- Predicate that coordinate `n` appears in a `1`-block factor `(s_n - s_{n-1})^(2H - 1)`. -/
def hasPendingLast (n : ℕ) (θ : Fin (n + 1) → ℤ) : Prop :=
  θ (Fin.last n) = -1 ∨
    ∃ hn0 : 0 < n, θ (⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩ : Fin n).castSucc = 1

theorem hasPendingLast_def (n : ℕ) (θ : Fin (n + 1) → ℤ) :
    hasPendingLast n θ ↔ θ (Fin.last n) = -1 ∨
      ∃ hn0 : 0 < n, θ (⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩ : Fin n).castSucc = 1 := by rfl

/-- Decidability instance for `hasPendingLast n θ` (scoped to `Papers.arxiv_2510_09818`). -/
scoped instance instDecidableHasPendingLast (n : ℕ) (θ : Fin (n + 1) → ℤ) :
    Decidable (hasPendingLast n θ) := by
  by_cases h : θ (Fin.last n) = -1
  · exact isTrue ((hasPendingLast_def n θ).mpr (Or.inl h))
  · by_cases hn0 : 0 < n
    · by_cases hp : θ (⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩ : Fin n).castSucc = 1
      · exact isTrue ((hasPendingLast_def n θ).mpr (Or.inr ⟨hn0, hp⟩))
      · exact isFalse fun hc ↦ ((hasPendingLast_def n θ).mp hc).elim h fun ⟨_, h1⟩ ↦ hp h1
    · exact isFalse fun hc ↦ ((hasPendingLast_def n θ).mp hc).elim h fun ⟨h0, _⟩ ↦ hn0 h0

open scoped Papers.arxiv_2510_09818

theorem uOneFactor_snoc {H : ℝ} {n : ℕ} {θ : Fin (n + 1) → ℤ}
    (hvals : ∀ i : Fin (n + 1), θ i = -1 ∨ θ i = 0 ∨ θ i = 1)
    (hnot1 : θ (Fin.last n) ≠ 1) (hneg : ∀ i : Fin (n + 1), θ i = -1 → 0 < i.1)
    (hmutex : ¬ (θ (Fin.last n) = -1 ∧ ∃ hn0 : 0 < n,
      θ (⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩ : Fin n).castSucc = 1))
    (w : Fin n → ℝ) {t : ℝ} (ht : simplexLower n w < t) :
    uOneFactor H (n + 1) θ (Fin.snoc w t) =
      uOneFactor H n (thetaDropLast n θ) w *
        (if hasPendingLast n θ then (t - simplexLower n w) ^ (2 * H - 1) else 1) := by
  let θ' := thetaDropLast n θ
  let g : Fin (n + 1) → ℝ := fun i ↦ if θ i ≠ 0 then
    |(Fin.snoc w t : Fin (n + 1) → ℝ) i - shiftCoord (Fin.snoc w t) i (θ i)| ^ (2 * H - 1) else 1
  let g' : Fin n → ℝ := fun j ↦
    if θ' j ≠ 0 then |w j - shiftCoord w j (θ' j)| ^ (2 * H - 1) else 1
  have hcast : ∀ j : Fin n, ¬ (j.1 + 1 = n ∧ θ j.castSucc = 1) → g j.castSucc = g' j := fun j h ↦ by
    dsimp only [g, g']; rw [show θ' j = θ j.castSucc by simp [θ', thetaDropLast, h]]
    by_cases hnz : θ j.castSucc = 0
    · simp [hnz]
    · have hd := (hvals j.castSucc).elim Or.inl fun h ↦ Or.inr (h.resolve_left hnz)
      simp only [hnz, ne_eq, not_false_eq_true, ↓reduceIte, Fin.snoc_castSucc]
      rw [shiftCoord_snoc_castSucc w t j hd (hneg j.castSucc)
        (fun h1 ↦ by by_contra; exact h ⟨by omega, h1⟩)]
  rw [uOneFactor, uOneFactor, Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_castSucc]
  change (∏ j : Fin n, g j.castSucc) * g (Fin.last n) = (∏ j : Fin n, g' j) * _
  by_cases hn0 : 0 < n
  · let j₀ : Fin n := ⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩
    have herase : (∏ j ∈ Finset.univ.erase j₀, g j.castSucc) = ∏ j ∈ Finset.univ.erase j₀, g' j :=
      Finset.prod_congr rfl fun j hj ↦ hcast j
        fun ⟨hj1, _⟩ ↦ (Finset.mem_erase.mp hj).1 (Fin.ext (by dsimp [j₀]; omega))
    rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin n ↦ g j.castSucc) (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ g' (Finset.mem_univ j₀), herase]
    suffices hpair : g j₀.castSucc * g (Fin.last n) =
        g' j₀ * (if hasPendingLast n θ then (t - simplexLower n w) ^ (2 * H - 1) else 1) by
      rw [mul_assoc, mul_comm (∏ j ∈ Finset.univ.erase j₀, g' j), ← mul_assoc, hpair]; ring
    rcases hvals (Fin.last n) with hln | hl0 | h1
    · have hglast : g (Fin.last n) = (t - simplexLower n w) ^ (2 * H - 1) := by
        dsimp only [g]; rw [ite_eq_left_iff.mpr (by simp [hln]), Fin.snoc_last, hln,
          shiftCoord_neg_one (Fin.snoc w t) (by simp [hn0]),
          show (⟨(Fin.last n).1 - 1, by simp⟩ : Fin (n + 1)) = j₀.castSucc from
            Fin.ext (by simp [j₀]), Fin.snoc_castSucc]
        simp only [simplexLower, hn0, ↓reduceDIte] at ht ⊢; rw [abs_of_pos (sub_pos.mpr ht)]
      rw [hcast j₀ (fun h ↦ hmutex ⟨hln, hn0, h.2⟩), hglast,
        ite_eq_left_iff.mpr (fun (h : ¬ hasPendingLast n θ) ↦ absurd (Or.inl hln) h)]
    · rw [show g (Fin.last n) = 1 by simp [g, hl0], mul_one]
      by_cases hp1 : θ j₀.castSucc = 1
      · have hθ'0 : θ' j₀ = 0 := by
          simp [θ', thetaDropLast, show j₀.1 + 1 = n by dsimp [j₀]; omega, hp1]
        have hgj₀ : g j₀.castSucc = (t - simplexLower n w) ^ (2 * H - 1) := by
          dsimp only [g]; rw [ite_eq_left_iff.mpr (by simp [hp1]), Fin.snoc_castSucc, hp1,
            shiftCoord_one (Fin.snoc w t) (by simp [j₀]; omega),
            show (⟨j₀.castSucc.1 + 1, by simp [j₀]; omega⟩ : Fin (n + 1)) = Fin.last n from
              Fin.ext (by simp [j₀]; omega), Fin.snoc_last]
          simp only [simplexLower, hn0, ↓reduceDIte] at ht ⊢
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht)]
        rw [hgj₀, show g' j₀ = 1 by simp [g', hθ'0], one_mul,
          ite_eq_left_iff.mpr (fun (h : ¬ hasPendingLast n θ) ↦ absurd (Or.inr ⟨hn0, hp1⟩) h)]
      · rw [hcast j₀ (fun h ↦ hp1 h.2), ite_eq_right_iff.mpr (fun (hc : hasPendingLast n θ) ↦
          False.elim (hc.elim (fun h ↦ by simp [hl0] at h) (fun ⟨_, h⟩ ↦ hp1 h))), mul_one]
    · exact absurd h1 hnot1
  · obtain rfl : n = 0 := by omega
    have hlast0 : θ (Fin.last 0) = 0 := (hvals (Fin.last 0)).elim
      (fun h ↦ absurd (hneg (Fin.last 0) h) (by simp)) (fun h ↦ h.elim id (fun h ↦ absurd h hnot1))
    have hfalse : ¬ hasPendingLast 0 θ := by rintro (h | ⟨h, _⟩) <;> [linarith; omega]
    rw [Fin.prod_univ_zero, Fin.prod_univ_zero, one_mul, one_mul,
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc hfalse)]
    dsimp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd hlast0 h)]

theorem uOneFactor_mul_set_one {H : ℝ} {n : ℕ} (θ : Fin n → ℤ) (j : Fin n)
    (hj0 : θ j = 0) (hj1 : j.1 + 1 < n) {T : ℝ} {w : Fin n → ℝ} (hw : w ∈ simplexDelta n T) :
    uOneFactor H n θ w * (w ⟨j.1 + 1, hj1⟩ - w j) ^ (2 * H - 1) =
      uOneFactor H n (Function.update θ j 1) w := by
  let θ' := Function.update θ j 1
  have hjnot : j ∉ Finset.univ.filter (fun i : Fin n ↦ θ i ≠ 0) := by simp [hj0]
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ θ' i ≠ 0) =
      insert j (Finset.univ.filter (fun i : Fin n ↦ θ i ≠ 0)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and, θ']
    by_cases hij : i = j <;> simp [hij, hj0]
  have hrest : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ θ i ≠ 0),
      |w i - shiftCoord w i (θ' i)| ^ (2 * H - 1)) = uOneFactor H n θ w :=
    Finset.prod_congr rfl fun i hi ↦ by
      have hne : i ≠ j := fun h ↦ hjnot (h ▸ hi)
      simp [θ', Function.update_of_ne hne]
  have hjterm : |w j - shiftCoord w j (θ' j)| ^ (2 * H - 1) =
      (w ⟨j.1 + 1, hj1⟩ - w j) ^ (2 * H - 1) := by
    rw [show θ' j = 1 from Function.update_self j 1 θ, shiftCoord_one _ hj1, abs_sub_comm,
      abs_of_pos (sub_pos.mpr ((mem_simplexDelta_iff.mp hw).2.2 (Fin.mk_lt_mk.mpr (by omega))))]
  symm; rw [uOneFactor, hfilt, Finset.prod_insert hjnot, hjterm, hrest, mul_comm]

/-- Updated `θ^(k)` state (`Fin n → ℤ`) at prefix dimension `n ≤ I`, encoding both resolved
`1`-blocks and newly introduced `(s_{j+1} - s_j)^(2H - 1)` factors from resolved `2`-blocks. -/
def peelTheta {I : ℕ} (P : Finset (Finset (Fin I))) (θ_init : Fin I → ℤ)
    (n : ℕ) (hn : n ≤ I) : Fin n → ℤ := fun i ↦
  let iI : Fin I := ⟨i.1, lt_of_lt_of_le i.2 hn⟩
  if ({iI} : Finset (Fin I)) ∈ P ∧ θ_init iI = -1 then -1
  else if i.1 + 1 < n ∧ (({iI} ∈ P ∧ θ_init iI = 1) ∨
      ∃ B ∈ P, B.card = 2 ∧ ∃ p ∈ B, n ≤ p.1 ∧ B = {iI, p}) then 1
  else 0

theorem peelTheta_def {I : ℕ} (P : Finset (Finset (Fin I))) (θ_init : Fin I → ℤ)
    (n : ℕ) (hn : n ≤ I) :
    peelTheta P θ_init n hn = fun i ↦
      let iI : Fin I := ⟨i.1, lt_of_lt_of_le i.2 hn⟩
      if ({iI} : Finset (Fin I)) ∈ P ∧ θ_init iI = -1 then -1
      else if i.1 + 1 < n ∧ (({iI} ∈ P ∧ θ_init iI = 1) ∨
          ∃ B ∈ P, B.card = 2 ∧ ∃ p ∈ B, n ≤ p.1 ∧ B = {iI, p}) then 1
      else 0 := by rfl

theorem peelTheta_eq_neg_one_iff {I : ℕ} {P : Finset (Finset (Fin I))}
    {θ_init : Fin I → ℤ} {n : ℕ} {hn : n ≤ I} {i : Fin n} :
    peelTheta P θ_init n hn i = -1 ↔
      ({(⟨i.1, lt_of_lt_of_le i.2 hn⟩ : Fin I)} : Finset (Fin I)) ∈ P ∧
        θ_init ⟨i.1, lt_of_lt_of_le i.2 hn⟩ = -1 := by
  dsimp only [peelTheta]; split_ifs <;> simp_all

theorem peelTheta_eq_one_iff {I : ℕ} {P : Finset (Finset (Fin I))}
    {θ_init : Fin I → ℤ} {n : ℕ} {hn : n ≤ I} {i : Fin n} :
    peelTheta P θ_init n hn i = 1 ↔
      ¬ (({(⟨i.1, lt_of_lt_of_le i.2 hn⟩ : Fin I)} : Finset (Fin I)) ∈ P ∧
          θ_init ⟨i.1, lt_of_lt_of_le i.2 hn⟩ = -1) ∧ i.1 + 1 < n ∧
        (({(⟨i.1, lt_of_lt_of_le i.2 hn⟩ : Fin I)} ∈ P ∧ θ_init ⟨i.1, lt_of_lt_of_le i.2 hn⟩ = 1) ∨
          ∃ B ∈ P, B.card = 2 ∧ ∃ p ∈ B, n ≤ p.1 ∧
            B = {⟨i.1, lt_of_lt_of_le i.2 hn⟩, p}) := by
  dsimp only [peelTheta]; split_ifs <;> simp_all

theorem mem_S_of_peelTheta_ne_zero {I : ℕ} {S : Finset (Fin I)}
    {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S) {θ_init : Fin I → ℤ}
    {n : ℕ} {hn : n ≤ I} {i : Fin n} (hi : peelTheta P θ_init n hn i ≠ 0) :
    (⟨i.1, lt_of_lt_of_le i.2 hn⟩ : Fin I) ∈ S := by
  dsimp only [peelTheta] at hi; split_ifs at hi with h1 h2
  · exact mem_S_of_mem_block hP h1.1 (Finset.mem_singleton_self _)
  · rcases h2.2 with ⟨hs, _⟩ | ⟨B, hB, _, _, _, _, hBeq⟩
    exacts [mem_S_of_mem_block hP hs (Finset.mem_singleton_self _),
      mem_S_of_mem_block hP hB (by rw [hBeq]; simp)]
  · exact absurd rfl hi

theorem peelTheta_top {I : ℕ} {S : Finset (Fin I)} {P : Finset (Finset (Fin I))}
    (hP : P ∈ twoPartitions S) {θ_init : Fin I → ℤ} (hθ : θ_init ∈ thetaSet P)
    (hlast : ∀ i ∈ S, i.1 + 1 < I) : peelTheta P θ_init I le_rfl = θ_init := by
  ext i; dsimp only [peelTheta]; have hmem := mem_thetaSet_ne_zero_iff hθ i
  by_cases hs : ({i} : Finset (Fin I)) ∈ P
  · have hi_lt := hlast i (mem_S_of_mem_block hP hs (Finset.mem_singleton_self i))
    by_cases hneg : θ_init i = -1
    · simp [hs, hneg]
    · have h1 : θ_init i = 1 := ((mem_thetaSet_iff.mp hθ).1 i).elim (fun h ↦ absurd h hneg)
        (fun h ↦ h.resolve_left (hmem.mpr hs))
      simp [hs, hi_lt, h1]
  · have h0 : θ_init i = 0 := by_contra fun h ↦ hs (hmem.mp h)
    have hno2 : ¬ ∃ B ∈ P, B.card = 2 ∧ ∃ p ∈ B, I ≤ p.1 ∧ B = {i, p} :=
      fun ⟨_, _, _, p, _, hp, _⟩ ↦ absurd hp (not_le.mpr p.2)
    simp [hs, h0]

theorem peelTheta_vals {I : ℕ} (P : Finset (Finset (Fin I))) (θ_init : Fin I → ℤ)
    (n : ℕ) (hn : n ≤ I) (i : Fin n) :
    peelTheta P θ_init n hn i = -1 ∨ peelTheta P θ_init n hn i = 0 ∨
      peelTheta P θ_init n hn i = 1 := by dsimp only [peelTheta]; split_ifs <;> simp

theorem peelTheta_last_ne_one {I : ℕ} (P : Finset (Finset (Fin I))) (θ_init : Fin I → ℤ)
    {n : ℕ} (hn1 : n + 1 ≤ I) : peelTheta P θ_init (n + 1) hn1 (Fin.last n) ≠ 1 := by
  rw [ne_eq, peelTheta_eq_one_iff]; simp

theorem peelTheta_neg {I : ℕ} (P : Finset (Finset (Fin I))) {θ_init : Fin I → ℤ}
    (hθ : θ_init ∈ thetaSet P) {n : ℕ} (hn : n ≤ I) (i : Fin n)
    (hi : peelTheta P θ_init n hn i = -1) : 0 < i.1 := by
  rw [peelTheta_eq_neg_one_iff] at hi; by_contra h0
  linarith [((mem_thetaSet_iff.mp hθ).2 ⟨i.1, lt_of_lt_of_le i.2 hn⟩).2.1 hi.1 (by dsimp; omega),
    hi.2]

theorem peelTheta_mutex {I : ℕ} {S : Finset (Fin I)} {P : Finset (Finset (Fin I))}
    (hP : P ∈ twoPartitions S) (θ_init : Fin I → ℤ)
    (hsep : ∀ i j : Fin I, i ∈ S → j ∈ S → i < j → i.1 + 1 < j.1) {n : ℕ} (hn1 : n + 1 ≤ I) :
    ¬ (peelTheta P θ_init (n + 1) hn1 (Fin.last n) = -1 ∧ ∃ hn0 : 0 < n,
      peelTheta P θ_init (n + 1) hn1
        (⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩ : Fin n).castSucc = 1) := by
  rintro ⟨hln, hn0, hp1⟩
  have := hsep _ _ (mem_S_of_peelTheta_ne_zero hP (by rw [hp1]; decide))
    (mem_S_of_peelTheta_ne_zero hP (by rw [hln]; decide)) (Fin.mk_lt_mk.mpr (by dsimp; omega))
  dsimp at this; omega

theorem peelTheta_drop_coord {I : ℕ} {P : Finset (Finset (Fin I))} {θ_init : Fin I → ℤ}
    {n : ℕ} (hn1 : n + 1 ≤ I) {j : Fin n}
    (hequiv : (∃ B ∈ P, B.card = 2 ∧ ∃ p ∈ B, n + 1 ≤ p.1 ∧ B = {(⟨j.1, by omega⟩ : Fin I), p}) ↔
      (∃ B ∈ P, B.card = 2 ∧ ∃ p ∈ B, n ≤ p.1 ∧ B = {(⟨j.1, by omega⟩ : Fin I), p})) :
    thetaDropLast n (peelTheta P θ_init (n + 1) hn1) j =
      peelTheta P θ_init n (Nat.le_of_succ_le hn1) j := by
  let jI : Fin I := ⟨j.1, by omega⟩
  by_cases hjneg : ({jI} : Finset (Fin I)) ∈ P ∧ θ_init jI = -1
  · simp [thetaDropLast, peelTheta, jI, hjneg]
  · by_cases hjlast : j.1 + 1 = n
    · rw [show peelTheta P θ_init n (Nat.le_of_succ_le hn1) j = 0 by
        simp [peelTheta, jI, hjneg, hjlast], thetaDropLast]; simp only [hjlast, true_and]
      have hne : peelTheta P θ_init (n + 1) hn1 j.castSucc ≠ -1 := by
        rw [ne_eq, peelTheta_eq_neg_one_iff]; exact hjneg
      rcases peelTheta_vals P θ_init (n + 1) hn1 j.castSucc with h | h | h <;>
        [exact absurd h hne; simp [h]; simp [h]]
    · have hlt0 : j.1 + 1 < n := by omega
      have hlt1 : j.1 + 1 < n + 1 := by omega
      rw [thetaDropLast, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hjlast)]
      dsimp only [peelTheta]; simp only [Fin.val_castSucc]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjneg),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hjneg)]
      exact ite_congr (propext ⟨fun ⟨_, h⟩ ↦ ⟨hlt0, h.elim Or.inl (Or.inr ∘ hequiv.mp)⟩,
        fun ⟨_, h⟩ ↦ ⟨hlt1, h.elim Or.inl (Or.inr ∘ hequiv.mpr)⟩⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem peelTheta_drop_eq {I : ℕ} {P : Finset (Finset (Fin I))} {θ_init : Fin I → ℤ}
    {n : ℕ} (hn1 : n + 1 ≤ I)
    (hnone : ∀ B ∈ P, B.card = 2 → (∀ x ∈ B, x.1 < n + 1) → ∀ x ∈ B, x.1 < n) :
    thetaDropLast n (peelTheta P θ_init (n + 1) hn1) =
      peelTheta P θ_init n (Nat.le_of_succ_le hn1) := by
  ext j; refine peelTheta_drop_coord hn1 ⟨fun ⟨B, hB, hc, p, hp, _, hEq⟩ ↦
    ⟨B, hB, hc, p, hp, by omega, hEq⟩, fun ⟨B, hB, hc, p, hp, _, hEq⟩ ↦
      ⟨B, hB, hc, p, hp, by_contra fun hlt ↦ absurd (hnone B hB hc (fun x hx ↦ by
        rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> [exact Nat.lt_succ_of_lt j.2; omega]) p hp) (by omega), hEq⟩⟩

theorem peelTheta_drop_insert {I : ℕ} {S : Finset (Fin I)} {P : Finset (Finset (Fin I))}
    (hP : P ∈ twoPartitions S) (θ_init : Fin I → ℤ)
    (hsep : ∀ i j : Fin I, i ∈ S → j ∈ S → i < j → i.1 + 1 < j.1)
    {n : ℕ} (hn1 : n + 1 ≤ I) (B₀ : Finset (Fin I)) (hB₀ : B₀ ∈ P) (hB₀c : B₀.card = 2)
    (j : Fin I) (hjne : j < ⟨n, hn1⟩) (hB₀_eq : B₀ = {j, ⟨n, hn1⟩}) :
    let jn : Fin n := ⟨j.1, Fin.lt_def.mp hjne⟩
    thetaDropLast n (peelTheta P θ_init (n + 1) hn1) jn = 0 ∧
      Function.update (thetaDropLast n (peelTheta P θ_init (n + 1) hn1)) jn 1 =
        peelTheta P θ_init n (Nat.le_of_succ_le hn1) := by
  have hj1 : j.1 + 1 < n := hsep j ⟨n, hn1⟩ (mem_S_of_mem_block hP hB₀ (by rw [hB₀_eq]; simp))
    (mem_S_of_mem_block hP hB₀ (by rw [hB₀_eq]; simp)) hjne
  let jn : Fin n := ⟨j.1, Fin.lt_def.mp hjne⟩
  have hjnot1 : ({j} : Finset (Fin I)) ∉ P := fun hs ↦ by
    have := congrArg Finset.card (block_eq_of_mem hP hs hB₀ (Finset.mem_singleton_self j)
      (by rw [hB₀_eq]; simp)); simp [hB₀c] at this
  have hjno_gt : ¬ ∃ B ∈ P, B.card = 2 ∧ ∃ p ∈ B, n + 1 ≤ p.1 ∧ B = {j, p} := by
    rintro ⟨B, hB, _, p, hp, hpn, hEq⟩
    have hBeq := block_eq_of_mem hP hB hB₀ (x := j) (by rw [hEq]; simp) (by rw [hB₀_eq]; simp)
    subst hBeq; rw [hB₀_eq, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> [exact absurd hjne (by simp [Fin.lt_def]; omega);
      (dsimp at hpn; omega)]
  refine ⟨?_, ?_⟩
  · dsimp only [thetaDropLast, peelTheta, jn]
    simp only [Fin.val_castSucc, show ¬ j.1 + 1 = n by omega, false_and, ↓reduceIte]
    split_ifs with h1 h2
    · exact absurd h1.1 hjnot1
    · rcases h2.2 with ⟨hs, _⟩ | hgt <;> [exact absurd hs hjnot1; exact absurd hgt hjno_gt]
    · rfl
  · ext i; by_cases hij : i = jn
    · subst hij; rw [Function.update_self]; dsimp only [peelTheta, jn]
      have h1 : ∃ B ∈ P, B.card = 2 ∧ ∃ p ∈ B, n ≤ p.1 ∧ B = {j, p} :=
        ⟨B₀, hB₀, hB₀c, ⟨n, hn1⟩, by rw [hB₀_eq]; simp, le_rfl, hB₀_eq⟩
      simp only [hjnot1, false_and, ↓reduceIte, hj1, true_and]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr h1) h)]
    · rw [Function.update_of_ne hij]
      have hi_ne_j : (⟨i.1, by omega⟩ : Fin I) ≠ j :=
        fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
      refine peelTheta_drop_coord hn1 ⟨fun ⟨B, hB, hc, p, hp, _, hEq⟩ ↦
        ⟨B, hB, hc, p, hp, by omega, hEq⟩, fun ⟨B, hB, hc, p, hp, _, hEq⟩ ↦
          ⟨B, hB, hc, p, hp, by_contra fun hlt ↦ ?_, hEq⟩⟩
      have hp_eq : p = (⟨n, hn1⟩ : Fin I) := Fin.ext (by dsimp; omega)
      have hBeq := block_eq_of_mem hP hB hB₀ (hp_eq ▸ hp) (by rw [hB₀_eq]; simp)
      have hi_mem : (⟨i.1, by omega⟩ : Fin I) ∈ B₀ := hBeq ▸ (by rw [hEq]; simp)
      rw [hB₀_eq, Finset.mem_insert, Finset.mem_singleton] at hi_mem
      rcases hi_mem with h1 | h2 <;> [exact hi_ne_j h1; exact absurd (congrArg Fin.val h2)
        (by dsimp; omega)]

theorem twoBlock_at_cases {I : ℕ} (P : Finset (Finset (Fin I))) {n : ℕ} (hn1 : n + 1 ≤ I) :
    (∀ B ∈ P, B.card = 2 → (∀ x ∈ B, x.1 < n + 1) → ∀ x ∈ B, x.1 < n) ∨
      (∃ B₀ ∈ P, B₀.card = 2 ∧ ∃ j : Fin I, j < ⟨n, hn1⟩ ∧ B₀ = {j, ⟨n, hn1⟩}) := by
  by_cases h : ∀ B ∈ P, B.card = 2 → (∀ x ∈ B, x.1 < n + 1) → ∀ x ∈ B, x.1 < n
  · exact Or.inl h
  · right; push Not at h; obtain ⟨B₀, hB₀, hB₀c, hBlt, x, hxB₀, _⟩ := h
    obtain rfl : x = ⟨n, hn1⟩ := Fin.ext (by have := hBlt x hxB₀; dsimp; omega)
    obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp hB₀c
    rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hxB₀
    rcases hxB₀ with rfl | rfl
    · exact ⟨B₀, hB₀, hB₀c, b, Fin.mk_lt_mk.mpr (by
        have := hBlt b (by rw [hEq]; simp); have hne : b.1 ≠ n := fun h1 ↦ hab.symm (Fin.ext h1)
        omega), by rw [hEq, Finset.pair_comm]⟩
    · exact ⟨B₀, hB₀, hB₀c, a, Fin.mk_lt_mk.mpr (by
        have := hBlt a (by rw [hEq]; simp); have hne : a.1 ≠ n := fun h1 ↦ hab (Fin.ext h1)
        omega), hEq⟩

theorem uIntegrand_snoc_noTwoBlock {H K : ℝ} (q I : ℕ)
    {S : Finset (Fin I)} {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S)
    (Jstar : Finset (Fin I)) {θ_init : Fin I → ℤ} (hθ : θ_init ∈ thetaSet P)
    (hsep : ∀ i j : Fin I, i ∈ S → j ∈ S → i < j → i.1 + 1 < j.1)
    {n : ℕ} (hn1 : n + 1 ≤ I)
    (hnone : ∀ B ∈ P, B.card = 2 → (∀ x ∈ B, x.1 < n + 1) → ∀ x ∈ B, x.1 < n)
    (w : Fin n → ℝ) {t : ℝ} (ht : simplexLower n w < t) :
    let θ1 := peelTheta P θ_init (n + 1) hn1
    let θ0 := peelTheta P θ_init n (Nat.le_of_succ_le hn1)
    uIntegrand H K q I P Jstar (n + 1) hn1 θ1 (Fin.snoc w t) =
      uIntegrand H K q I P Jstar n (Nat.le_of_succ_le hn1) θ0 w *
        (if (⟨n, hn1⟩ : Fin I) ∈ Jstar then
          Real.exp (-K ^ q * (t - simplexLower n w) ^ (2 * H)) else 1) *
        (if hasPendingLast n θ1 then (t - simplexLower n w) ^ (2 * H - 1) else 1) := by
  have hone := uOneFactor_snoc (H := H) (peelTheta_vals P θ_init (n + 1) hn1)
    (peelTheta_last_ne_one P θ_init hn1) (peelTheta_neg P hθ hn1)
    (peelTheta_mutex hP θ_init hsep hn1) w ht
  rw [peelTheta_drop_eq hn1 hnone] at hone; dsimp only [uIntegrand]
  rw [uExpFactor_snoc H K q I Jstar hn1 w t, uTwoFactor_snoc_eq (H := H) w t hnone, hone]; ring

theorem uLIntegral_snoc_mono {H K : ℝ} (q I : ℕ) (T C : ℝ) (hC : 0 ≤ C)
    (P : Finset (Finset (Fin I))) (Jstar : Finset (Fin I)) (n : ℕ) (hn1 : n + 1 ≤ I)
    (θ1 : Fin (n + 1) → ℤ) (θ0 : Fin n → ℤ)
    (hw_bound : ∀ w ∈ simplexDelta n T,
      ∫⁻ t in Set.Ioo (simplexLower n w) T,
        ENNReal.ofReal (uIntegrand H K q I P Jstar (n + 1) hn1 θ1 (Fin.snoc w t)) ≤
        ENNReal.ofReal (C * uIntegrand H K q I P Jstar n (Nat.le_of_succ_le hn1) θ0 w)) :
    uLIntegral H K q I T P Jstar (n + 1) hn1 θ1 ≤
      ENNReal.ofReal C * uLIntegral H K q I T P Jstar n (Nat.le_of_succ_le hn1) θ0 := by
  rw [uLIntegral_eq_uIntegrand, uLIntegral_eq_uIntegrand, lintegral_simplexDelta_succ T _
    ((measurable_uIntegrand H K q I P Jstar (n + 1) hn1 θ1).ennreal_ofReal),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' (measurableSet_simplexDelta n T) fun w hw ↦
    (hw_bound w hw).trans_eq (ENNReal.ofReal_mul hC)

theorem uLIntegral_peel_succ_twoBlock {H K : ℝ} (hH1 : H < 1 / 2)
    (hK0 : 0 < K) (q I : ℕ) {T : ℝ} (hT : 0 < T)
    {S : Finset (Fin I)} {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S)
    (Jstar : Finset (Fin I)) {θ_init : Fin I → ℤ} (hθ : θ_init ∈ thetaSet P)
    (hsep : ∀ i j : Fin I, i ∈ S → j ∈ S → i < j → i.1 + 1 < j.1)
    {n : ℕ} (hn1 : n + 1 ≤ I) (B₀ : Finset (Fin I)) (hB₀ : B₀ ∈ P) (hB₀c : B₀.card = 2)
    (j : Fin I) (hjne : j < ⟨n, hn1⟩) (hB₀_eq : B₀ = {j, ⟨n, hn1⟩}) :
    uLIntegral H K q I T P Jstar (n + 1) hn1 (peelTheta P θ_init (n + 1) hn1) ≤
      ENNReal.ofReal ((1 - 2 * H)⁻¹) *
        uLIntegral H K q I T P Jstar n (Nat.le_of_succ_le hn1)
          (peelTheta P θ_init n (Nat.le_of_succ_le hn1)) := by
  have hn : n ≤ I := Nat.le_of_succ_le hn1
  have hnS := mem_S_of_mem_block hP hB₀ (x := ⟨n, hn1⟩) (by rw [hB₀_eq]; simp)
  have hj1 : j.1 + 1 < n := hsep j ⟨n, hn1⟩
    (mem_S_of_mem_block hP hB₀ (x := j) (by rw [hB₀_eq]; simp)) hnS hjne
  have hn0 : 0 < n := by omega
  have hj_lt : j.1 < n := by omega
  let θ1 := peelTheta P θ_init (n + 1) hn1; let θ0 := peelTheta P θ_init n hn
  have hdrop := peelTheta_drop_insert hP θ_init hsep hn1 B₀ hB₀ hB₀c j hjne hB₀_eq
  have hnot_pending : ¬ hasPendingLast n θ1 := by
    rintro (hneg | ⟨_, hp1⟩)
    · rw [peelTheta_eq_neg_one_iff] at hneg
      have hc := congrArg Finset.card (block_eq_of_mem hP hneg.1 hB₀
        (Finset.mem_singleton_self _) (by rw [hB₀_eq]; simp)); simp [hB₀c] at hc
    · have := hsep _ _ (mem_S_of_peelTheta_ne_zero hP (by dsimp [θ1] at hp1; rw [hp1]; decide))
        hnS (Fin.mk_lt_mk.mpr (by dsimp; omega)); dsimp at this; omega
  refine uLIntegral_snoc_mono q I T (1 - 2 * H)⁻¹ (inv_nonneg.mpr (by linarith))
    P Jstar n hn1 θ1 θ0 fun w hw ↦ ?_
  let a := simplexLower n w
  let Cw := uExpFactor H K q I Jstar n hn w * uTwoFactor H P n w *
    uOneFactor H n (thetaDropLast n θ1) w
  have hCw_nn : 0 ≤ Cw := mul_nonneg (mul_nonneg (uExpFactor_nonneg _ _ _ _ _ _ _ _)
    (uTwoFactor_nonneg _ _ _ hw)) (uOneFactor_nonneg _ _ _ _)
  have hstep : ∫⁻ t in Set.Ioo a T,
      ENNReal.ofReal (uIntegrand H K q I P Jstar (n + 1) hn1 θ1 (Fin.snoc w t)) ≤
      ENNReal.ofReal Cw *
        ∫⁻ t in Set.Ioo a T, ENNReal.ofReal ((t - w ⟨j.1, hj_lt⟩) ^ (2 * H - 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    rw [← ENNReal.ofReal_mul hCw_nn]; refine ENNReal.ofReal_le_ofReal ?_
    have hone := uOneFactor_snoc (H := H) (peelTheta_vals P θ_init (n + 1) hn1)
      (peelTheta_last_ne_one P θ_init hn1) (peelTheta_neg P hθ hn1)
      (peelTheta_mutex hP θ_init hsep hn1) w ht.1
    rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot_pending), mul_one] at hone
    dsimp only [uIntegrand]; rw [uTwoFactor_snoc_insert hP hn1 B₀ hB₀ hB₀c j hjne hB₀_eq w t,
      hone, uExpFactor_snoc]
    have hexp : (if (⟨n, hn1⟩ : Fin I) ∈ Jstar then
        Real.exp (-K ^ q * (t - a) ^ (2 * H)) else 1) ≤ 1 := by
      split_ifs <;> [exact exp_neg_rpow_le_one hK0 q ht.1.le; exact le_rfl]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (uExpFactor_nonneg _ _ _ _ _ _ _ _) hexp)
      (mul_nonneg (uTwoFactor_nonneg _ _ _ hw) (Real.rpow_nonneg
        (sub_nonneg.mpr (by linarith [coord_le_simplexLower hw ⟨j.1, hj_lt⟩, ht.1])) _)))
      (uOneFactor_nonneg _ _ _ _)).trans_eq (by dsimp only [Cw]; ring)
  have hwja : w ⟨j.1, hj_lt⟩ < a := by
    simp only [a, simplexLower, hn0, ↓reduceDIte]
    exact (mem_simplexDelta_iff.mp hw).2.2 (Fin.mk_lt_mk.mpr (by omega))
  have hwj1a : w ⟨j.1 + 1, hj1⟩ ≤ a := by
    simp only [a, simplexLower, hn0, ↓reduceDIte]
    exact (mem_simplexDelta_iff.mp hw).2.2.monotone (Fin.mk_le_mk.mpr (by omega))
  have hrpow : (a - w ⟨j.1, hj_lt⟩) ^ (2 * H - 1) ≤
      (w ⟨j.1 + 1, hj1⟩ - w ⟨j.1, hj_lt⟩) ^ (2 * H - 1) :=
    Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ((mem_simplexDelta_iff.mp hw).2.2
      (Fin.mk_lt_mk.mpr (by omega)))) (by linarith) (by linarith)
  have hone_eq := uOneFactor_mul_set_one (H := H) (thetaDropLast n θ1) ⟨j.1, hj_lt⟩ hdrop.1 hj1 hw
  rw [hdrop.2] at hone_eq
  exact hstep.trans ((mul_le_mul' le_rfl ((lintegral_Ioo_sub_rpow_two_le hwja
    (simplexLower_le_T hT.le hw) hH1).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hrpow (inv_nonneg.mpr (by linarith)))))).trans_eq (by
      rw [← ENNReal.ofReal_mul hCw_nn]; congr 1; dsimp only [Cw, uIntegrand]; rw [← hone_eq]; ring))

theorem uLIntegral_peel_succ_noTwoBlock_of {H K : ℝ} (q I : ℕ) {T : ℝ} (hT : 0 < T)
    {C : ℝ} (hC : 0 ≤ C) {S : Finset (Fin I)} {P : Finset (Finset (Fin I))}
    (hP : P ∈ twoPartitions S) (Jstar : Finset (Fin I)) {θ_init : Fin I → ℤ}
    (hθ : θ_init ∈ thetaSet P) (hsep : ∀ i j : Fin I, i ∈ S → j ∈ S → i < j → i.1 + 1 < j.1)
    {n : ℕ} (hn1 : n + 1 ≤ I)
    (hnone : ∀ B ∈ P, B.card = 2 → (∀ x ∈ B, x.1 < n + 1) → ∀ x ∈ B, x.1 < n)
    (h1d : ∀ a : ℝ, 0 ≤ a → a ≤ T →
      ∫⁻ t in Set.Ioo a T, ENNReal.ofReal
        ((if (⟨n, hn1⟩ : Fin I) ∈ Jstar then Real.exp (-K ^ q * (t - a) ^ (2 * H)) else 1) *
         (if hasPendingLast n (peelTheta P θ_init (n + 1) hn1) then
            (t - a) ^ (2 * H - 1) else 1)) ≤ ENNReal.ofReal C) :
    uLIntegral H K q I T P Jstar (n + 1) hn1 (peelTheta P θ_init (n + 1) hn1) ≤
      ENNReal.ofReal C * uLIntegral H K q I T P Jstar n (Nat.le_of_succ_le hn1)
        (peelTheta P θ_init n (Nat.le_of_succ_le hn1)) := by
  have hn : n ≤ I := Nat.le_of_succ_le hn1
  let θ1 := peelTheta P θ_init (n + 1) hn1; let θ0 := peelTheta P θ_init n hn
  refine uLIntegral_snoc_mono q I T C hC P Jstar n hn1 θ1 θ0 fun w hw ↦ ?_
  let a := simplexLower n w; have hCw_nn := uIntegrand_nonneg H K q I P Jstar n hn θ0 hw
  have hstep : ∫⁻ t in Set.Ioo a T,
      ENNReal.ofReal (uIntegrand H K q I P Jstar (n + 1) hn1 θ1 (Fin.snoc w t)) ≤
      ENNReal.ofReal (uIntegrand H K q I P Jstar n hn θ0 w) * ∫⁻ t in Set.Ioo a T, ENNReal.ofReal
        ((if (⟨n, hn1⟩ : Fin I) ∈ Jstar then Real.exp (-K ^ q * (t - a) ^ (2 * H)) else 1) *
         (if hasPendingLast n θ1 then (t - a) ^ (2 * H - 1) else 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    rw [← ENNReal.ofReal_mul hCw_nn,
      uIntegrand_snoc_noTwoBlock q I hP Jstar hθ hsep hn1 hnone w ht.1, mul_assoc]
  exact hstep.trans ((mul_le_mul' le_rfl (h1d a (simplexLower_nonneg hw)
    (simplexLower_le_T hT.le hw))).trans_eq (by rw [← ENNReal.ofReal_mul hCw_nn, mul_comm]))

theorem uLIntegral_peel_succ_noTwoBlock {H K : ℝ} (hH0 : 0 < H) (hK0 : 0 < K)
    (q I : ℕ) {T : ℝ} (hT : 0 < T)
    {S : Finset (Fin I)} {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S)
    (Jstar : Finset (Fin I)) {θ_init : Fin I → ℤ} (hθ : θ_init ∈ thetaSet P)
    (hsep : ∀ i j : Fin I, i ∈ S → j ∈ S → i < j → i.1 + 1 < j.1)
    {n : ℕ} (hn1 : n + 1 ≤ I)
    (hnone : ∀ B ∈ P, B.card = 2 → (∀ x ∈ B, x.1 < n + 1) → ∀ x ∈ B, x.1 < n) :
    uLIntegral H K q I T P Jstar (n + 1) hn1 (peelTheta P θ_init (n + 1) hn1) ≤
      ENNReal.ofReal (if hasPendingLast n (peelTheta P θ_init (n + 1) hn1) then
        (2 * H)⁻¹ * T ^ (2 * H) else T) *
      uLIntegral H K q I T P Jstar n (Nat.le_of_succ_le hn1)
        (peelTheta P θ_init n (Nat.le_of_succ_le hn1)) := by
  refine uLIntegral_peel_succ_noTwoBlock_of q I hT (by
    split_ifs; exacts [mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg hT.le _), hT.le])
    hP Jstar hθ hsep hn1 hnone fun a ha haT ↦ ?_
  have hexp_le : ∀ t, a < t → (if (⟨n, hn1⟩ : Fin I) ∈ Jstar then
      Real.exp (-K ^ q * (t - a) ^ (2 * H)) else 1) ≤ 1 := fun t ht ↦ by
    split_ifs <;> [exact exp_neg_rpow_le_one hK0 q ht.le; exact le_rfl]
  by_cases hp : hasPendingLast n (peelTheta P θ_init (n + 1) hn1)
  · simp only [hp, ↓reduceIte]
    exact (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_left (Real.rpow_nonneg (sub_nonneg.mpr ht.1.le) _)
        (hexp_le t ht.1))).trans (lintegral_Ioo_sub_rpow_le ha haT hH0)
  · simp only [hp, ↓reduceIte, mul_one]
    exact (setLIntegral_mono' measurableSet_Ioo fun t ht ↦
      ENNReal.ofReal_le_ofReal (hexp_le t ht.1)).trans (by simpa using lintegral_one_Ioo_le ha)

theorem uLIntegral_zero {H K : ℝ} (q I : ℕ) (T : ℝ) (P : Finset (Finset (Fin I)))
    (Jstar : Finset (Fin I)) (θ : Fin 0 → ℤ) :
    uLIntegral H K q I T P Jstar 0 (Nat.zero_le I) θ = 1 := by
  rw [uLIntegral_eq_uIntegrand, lintegral_simplexDelta_zero]
  have htwo0 : uTwoFactor H P 0 ![] = 1 := Finset.prod_eq_one fun B hB ↦ by
    simp [twoTerm, show ¬ B.Nonempty from
      fun ⟨x, hxB⟩ ↦ absurd ((Finset.mem_filter.mp hB).2.2 x hxB) (by simp)]
  simp [uIntegrand, uExpFactor, htwo0, uOneFactor]

/-! #### 4c. Small `T` Case (`0 < T ≤ 1`) -/

/-- Constant `(2 * H)⁻¹ ∨ (1 - 2 * H)⁻¹` arising in the small-`T` singularity peel. -/
noncomputable def smallTC1 (H : ℝ) : ℝ := max (2 * H)⁻¹ (1 - 2 * H)⁻¹

theorem smallTC1_def (H : ℝ) : smallTC1 H = max (2 * H)⁻¹ (1 - 2 * H)⁻¹ := by rfl

theorem one_le_smallTC1 {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) : 1 ≤ smallTC1 H :=
  le_max_of_le_left ((one_le_inv₀ (by linarith)).mpr (by linarith))

/-- Coordinates reserved for singularity powers during the small-`T` peeling pass. -/
def smallTReserved {I : ℕ} (S : Finset (Fin I)) (P : Finset (Finset (Fin I)))
    (hlast : ∀ i ∈ S, i.1 + 1 < I) (θ_init : Fin I → ℤ) : Finset (Fin I) :=
  S.attach.image fun s ↦
    if ({s.1} ∈ P ∧ θ_init s.1 = -1) ∨
        (∃ B ∈ P, B.card = 2 ∧ ∃ j ∈ B, j < s.1 ∧ B = {j, s.1}) then s.1
    else ⟨s.1.1 + 1, hlast s.1 s.2⟩

theorem smallTReserved_def {I : ℕ} (S : Finset (Fin I)) (P : Finset (Finset (Fin I)))
    (hlast : ∀ i ∈ S, i.1 + 1 < I) (θ_init : Fin I → ℤ) :
    smallTReserved S P hlast θ_init = S.attach.image fun s ↦
      if ({s.1} ∈ P ∧ θ_init s.1 = -1) ∨
          (∃ B ∈ P, B.card = 2 ∧ ∃ j ∈ B, j < s.1 ∧ B = {j, s.1}) then s.1
      else ⟨s.1.1 + 1, hlast s.1 s.2⟩ := by rfl

theorem card_smallTReserved_le {I : ℕ} (S : Finset (Fin I)) (P : Finset (Finset (Fin I)))
    (hlast : ∀ i ∈ S, i.1 + 1 < I) (θ_init : Fin I → ℤ) :
    (smallTReserved S P hlast θ_init).card ≤ S.card :=
  Finset.card_image_le.trans_eq Finset.card_attach

/-- Small-`T` (`0 < T ≤ 1`) singularity upper bound by inductive peeling of `uLIntegral`. -/
theorem uLIntegral_le_smallT {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (hK0 : 0 < K)
    (q I : ℕ) {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    {S : Finset (Fin I)} {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S)
    (Jstar : Finset (Fin I)) {θ_init : Fin I → ℤ} (hθ : θ_init ∈ thetaSet P)
    (hsep : ∀ i j : Fin I, i ∈ S → j ∈ S → i < j → i.1 + 1 < j.1)
    (hlast : ∀ i ∈ S, i.1 + 1 < I) :
    ∀ (n : ℕ) (hn : n ≤ I),
      uLIntegral H K q I T P Jstar n hn (peelTheta P θ_init n hn) ≤
        ENNReal.ofReal (smallTC1 H ^ ((smallTReserved S P hlast θ_init).filter (·.1 < n)).card *
          T ^ (n - ((smallTReserved S P hlast θ_init).filter (·.1 < n)).card)) := by
  let R := smallTReserved S P hlast θ_init; have hC1 := one_le_smallTC1 hH0 hH1
  intro n; induction n with
  | zero =>
    intro hn
    rw [show R.filter (·.1 < 0) = ∅ by ext x; simp, Finset.card_empty, pow_zero, Nat.sub_zero,
      pow_zero, mul_one, ENNReal.ofReal_one, uLIntegral_zero]
  | succ n ih =>
    intro hn1; have hn : n ≤ I := Nat.le_of_succ_le hn1; let nIdx : Fin I := ⟨n, hn1⟩
    let Rn := R.filter (·.1 < n); let Rn1 := R.filter (·.1 < n + 1)
    have hRn_le : Rn.card ≤ n := (Finset.card_le_card_of_injOn Fin.val
      (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
      fun _ _ _ _ ↦ Fin.ext).trans_eq (Finset.card_range n)
    have hstep_pow : nIdx ∈ R → smallTC1 H * (smallTC1 H ^ Rn.card * T ^ (n - Rn.card)) =
        smallTC1 H ^ Rn1.card * T ^ (n + 1 - Rn1.card) := fun hnR ↦ by
      have hRn1_eq : Rn1 = insert nIdx Rn := by
        ext x; simp only [Rn1, Rn, Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hR, hl⟩ ↦ if hx : x.1 = n then Or.inl (Fin.ext hx) else Or.inr ⟨hR, by omega⟩,
          fun h ↦ h.elim (· ▸ ⟨hnR, Nat.lt_succ_self n⟩) fun ⟨hR, hl⟩ ↦ ⟨hR, Nat.lt_succ_of_lt hl⟩⟩
      rw [hRn1_eq, Finset.card_insert_of_notMem (by simp [Rn, nIdx]), Nat.succ_sub_succ, pow_succ]
      ring
    have hstep_T : nIdx ∉ R → T * (smallTC1 H ^ Rn.card * T ^ (n - Rn.card)) =
        smallTC1 H ^ Rn1.card * T ^ (n + 1 - Rn1.card) := fun hnR ↦ by
      have hRn1_eq : Rn1 = Rn := by
        ext x; simp only [Rn1, Rn, Finset.mem_filter]
        exact ⟨fun ⟨hR, hl⟩ ↦ ⟨hR, by_contra fun hg ↦
          hnR ((Fin.ext (by dsimp [nIdx]; omega) : x = nIdx) ▸ hR)⟩,
          fun ⟨hR, hl⟩ ↦ ⟨hR, Nat.lt_succ_of_lt hl⟩⟩
      rw [hRn1_eq, Nat.sub_add_comm hRn_le, pow_succ]; ring
    rcases twoBlock_at_cases P hn1 with hnone | ⟨B₀, hB₀, hB₀c, j, hjne, hB₀_eq⟩
    · have hnR_if : hasPendingLast n (peelTheta P θ_init (n + 1) hn1) → nIdx ∈ R := by
        rintro (hlast_neg | ⟨_, hprev_one⟩)
        · rw [peelTheta_eq_neg_one_iff] at hlast_neg
          exact Finset.mem_image.mpr ⟨⟨nIdx, mem_S_of_mem_block hP hlast_neg.1
            (Finset.mem_singleton_self _)⟩, Finset.mem_attach _ _,
            ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hlast_neg) h⟩
        · rw [peelTheta_eq_one_iff] at hprev_one; simp only [Fin.val_castSucc] at hprev_one
          rcases hprev_one with ⟨hnotneg, _, h2⟩; let jI : Fin I := ⟨n - 1, by omega⟩
          suffices h : jI ∈ S ∧ ¬ ∃ B' ∈ P, B'.card = 2 ∧ ∃ j' ∈ B', j' < jI ∧ B' = {j', jI} from
            Finset.mem_image.mpr ⟨⟨jI, h.1⟩, Finset.mem_attach _ _, by
              rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (h'.elim hnotneg h.2))]
              exact Fin.ext (by dsimp [jI, nIdx]; omega)⟩
          rcases h2 with ⟨hs, _⟩ | ⟨B, hB, _, p, hp, hpn, hBeq⟩
          · change ({jI} : Finset (Fin I)) ∈ P at hs
            refine ⟨mem_S_of_mem_block hP hs (Finset.mem_singleton_self _), ?_⟩
            rintro ⟨B, hB, hc, j', _, _, hBeq⟩
            have hc' := congrArg Finset.card (block_eq_of_mem hP hs hB
              (Finset.mem_singleton_self _) (by rw [hBeq]; simp)); simp [hc] at hc'
          · change B = {jI, p} at hBeq
            refine ⟨mem_S_of_mem_block hP hB (x := jI) (by rw [hBeq]; simp), ?_⟩
            rintro ⟨B', hB', _, j', hj'B, hj'lt, hB'eq⟩
            have hj'm : j' ∈ B := (block_eq_of_mem hP hB' hB (x := jI)
              (by rw [hB'eq]; simp) (by rw [hBeq]; simp)) ▸ hj'B
            rw [hBeq, Finset.mem_insert, Finset.mem_singleton] at hj'm
            rcases hj'm with rfl | rfl <;> [exact lt_irrefl _ hj'lt; exact absurd hpn (by
              have := Fin.lt_def.mp hj'lt; dsimp [jI] at this; omega)]
      have hpeel := uLIntegral_peel_succ_noTwoBlock hH0 hK0 q I hT hP Jstar hθ hsep hn1 hnone
      by_cases hcond : hasPendingLast n (peelTheta P θ_init (n + 1) hn1)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)] at hpeel
        have hM_le : (2 * H)⁻¹ * T ^ (2 * H) ≤ smallTC1 H :=
          (mul_le_of_le_one_right (inv_nonneg.mpr (by linarith))
            (Real.rpow_le_one hT.le hT1 (by linarith))).trans (le_max_left _ _)
        exact hpeel.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal hM_le) (ih hn)).trans_eq
          (by rw [← ENNReal.ofReal_mul (by linarith), hstep_pow (hnR_if hcond)]))
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)] at hpeel
        by_cases hnR : nIdx ∈ R
        · exact hpeel.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal (hT1.trans hC1))
            (ih hn)).trans_eq (by rw [← ENNReal.ofReal_mul (by linarith), hstep_pow hnR]))
        · exact hpeel.trans ((mul_le_mul' le_rfl (ih hn)).trans_eq
            (by rw [← ENNReal.ofReal_mul hT.le, hstep_T hnR]))
    · have hnR : nIdx ∈ R := Finset.mem_image.mpr ⟨⟨nIdx, mem_S_of_mem_block hP hB₀ (x := nIdx)
          (by dsimp [nIdx]; rw [hB₀_eq]; simp)⟩, Finset.mem_attach _ _, ite_eq_left_iff.mpr fun h ↦
          absurd (Or.inr ⟨B₀, hB₀, hB₀c, j, by rw [hB₀_eq]; simp, hjne, hB₀_eq⟩) h⟩
      refine (uLIntegral_peel_succ_twoBlock hH1 hK0 q I hT hP Jstar hθ hsep hn1 B₀ hB₀
        hB₀c j hjne hB₀_eq).trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal
          (show (1 - 2 * H)⁻¹ ≤ smallTC1 H from le_max_right _ _)) (ih hn)).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (zero_le_one.trans hC1), hstep_pow hnR]

end SingularityUpperBound

end Papers.arxiv_2510_09818
