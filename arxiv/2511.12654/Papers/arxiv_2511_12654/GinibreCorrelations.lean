module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Offer Kopelevitch, "The Ginibre Ensemble
   Conditioned on an Overcrowding Event", arXiv:2511.12654, https://arxiv.org/abs/2511.12654.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12654.GinibreEnsemble

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Determinantal Correlation Kernel and Overcrowding Event for the Ginibre Ensemble

This module proves the $k$-point determinantal correlation formula `ginibre_correlation_eq_det`
for the complex Ginibre ensemble $\mathcal{G}_N$ (Section 2, Equation 2.1 of Offer Kopelevitch,
*The Ginibre Ensemble Conditioned on an Overcrowding Event*, `arXiv:2511.12654`), defines the
overcrowding event `outerCountEvent`, and records an explicit boundary witness ($N = 2, m = 1,
R = 1/\sqrt{2}$) for the variance-scaling mismatch in Theorem 1.1 and Equation (3.3).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open MeasureTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2511_12654

public section

/-! ### 5. Determinantal Correlations and Overcrowding Event -/

private lemma integral_emb_mul_compl_prod {N k : ℕ} (ι : Fin k ↪ Fin N)
    (f : (Fin k → ℂ) → ℂ) (h : Fin N → ℂ → ℂ) :
    (∫ lam : Fin N → ℂ, f (lam ∘ ι) * ∏ j ∈ (Finset.univ.image ι)ᶜ, h j (lam j)) =
      (∫ x : Fin k → ℂ, f x) * ∏ j ∈ (Finset.univ.image ι)ᶜ, ∫ z : ℂ, h j z := by
  classical
  let eIdx : Fin k ⊕ {j : Fin N // j ∉ Set.range ι} ≃ Fin N :=
    ((Function.Embedding.toEquivRange ι).sumCongr (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range ι))
  let eSpace : (Fin N → ℂ) ≃ᵐ (Fin k → ℂ) × ({j : Fin N // j ∉ Set.range ι} → ℂ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℂ) eIdx).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : Fin k ⊕ {j : Fin N // j ∉ Set.range ι} ↦ ℂ))
  have hmp1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℂ) eIdx).symm volume volume :=
    (measurePreserving_piCongrLeft (fun _ : Fin N ↦ (volume : Measure ℂ)) eIdx).symm
  have hmp2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : Fin k ⊕ {j : Fin N // j ∉ Set.range ι} ↦ ℂ))
      volume (volume.prod volume) :=
    measurePreserving_sumPiEquivProdPi
      (fun _ : Fin k ⊕ {j : Fin N // j ∉ Set.range ι} ↦ (volume : Measure ℂ))
  have hmp : MeasurePreserving eSpace volume (volume.prod volume) := hmp2.comp hmp1
  rw [← hmp.symm.integral_comp']
  have hcongr :
      (fun p : (Fin k → ℂ) × ({j : Fin N // j ∉ Set.range ι} → ℂ) ↦
        f ((eSpace.symm p) ∘ ι) *
          ∏ j ∈ (Finset.univ.image ι)ᶜ, h j ((eSpace.symm p) j)) =
      fun p : (Fin k → ℂ) × ({j : Fin N // j ∉ Set.range ι} → ℂ) ↦
        f p.1 * ∏ j : {j : Fin N // j ∉ Set.range ι}, h j.1 (p.2 j) := by
    ext ⟨x, y⟩
    have hcomp : ((eSpace.symm (x, y)) ∘ ι) = x := by
      ext a
      change (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℂ) eIdx
        ((MeasurableEquiv.sumPiEquivProdPi
          (fun _ : Fin k ⊕ {j : Fin N // j ∉ Set.range ι} ↦ ℂ)).symm (x, y)))
        (eIdx (Sum.inl a)) = x a
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
    rw [hcomp]
    congr 1
    rw [← Finset.prod_coe_sort]
    let eCompl : {j // j ∈ (Finset.univ.image ι)ᶜ} ≃ {j : Fin N // j ∉ Set.range ι} :=
      Equiv.subtypeEquivRight fun j ↦ by
        simp [Finset.mem_compl, Finset.mem_image, Set.mem_range]
    refine Fintype.prod_bijective eCompl eCompl.bijective _ _ fun j ↦ ?_
    change h j.1 ((MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℂ) eIdx
      ((MeasurableEquiv.sumPiEquivProdPi
        (fun _ : Fin k ⊕ {j : Fin N // j ∉ Set.range ι} ↦ ℂ)).symm (x, y)))
      (eIdx (Sum.inr (eCompl j)))) = h (eCompl j).1 (y (eCompl j))
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  have hprod_int := integral_prod_mul
    (μ := (volume : Measure (Fin k → ℂ)))
    (ν := (volume : Measure ({j : Fin N // j ∉ Set.range ι} → ℂ)))
    f (fun y : {j : Fin N // j ∉ Set.range ι} → ℂ ↦
      ∏ j : {j : Fin N // j ∉ Set.range ι}, h j.1 (y j))
  rw [hcongr, hprod_int, integral_fintype_prod_volume_eq_prod
    (fun (j : {j : Fin N // j ∉ Set.range ι}) (z : ℂ) ↦ h j.1 z)]
  congr 1
  rw [← Finset.prod_coe_sort (s := (Finset.univ.image ι)ᶜ)]
  let eCompl : {j // j ∈ (Finset.univ.image ι)ᶜ} ≃ {j : Fin N // j ∉ Set.range ι} :=
    Equiv.subtypeEquivRight fun j ↦ by
      simp [Finset.mem_compl, Finset.mem_image, Set.mem_range]
  exact (Fintype.prod_bijective eCompl eCompl.bijective _ _ fun _ ↦ rfl).symm

private lemma integrable_f_mul_prod_ginibreBasis {N k : ℕ} (hN : 0 < N)
    {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f) (hf_bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    (u v : Fin k → Fin N) :
    Integrable (fun x : Fin k → ℂ ↦
      f x * ∏ a : Fin k, ginibreBasis N (u a).1 (x a) *
        starRingEnd ℂ (ginibreBasis N (v a).1 (x a))) := by
  obtain ⟨C, hC⟩ := hf_bound
  have hprod : Integrable (fun x : Fin k → ℂ ↦
      ∏ a : Fin k, ginibreBasis N (u a).1 (x a) *
        starRingEnd ℂ (ginibreBasis N (v a).1 (x a))) :=
    MeasureTheory.Integrable.fintype_prod (𝕜 := ℂ)
      (μ := fun _ : Fin k ↦ (volume : Measure ℂ)) fun a ↦
      integrable_ginibreBasis_mul_conj hN (u a).1 (v a).1
  exact hprod.bdd_mul hf_meas.aestronglyMeasurable (Filter.Eventually.of_forall hC)

/-- Andréief–Cauchy–Binet identity integrating a `k`-tuple observable `f` together with a
diagonal-orthogonal weight `H` on the remaining `N - k` coordinates against `ginibreDensity N`. -/
theorem integral_emb_prod_compl_ginibreDensity {N k : ℕ} (hN : 0 < N)
    (ι : Fin k ↪ Fin N) {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f)
    (hf_bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) (H : ℂ → ℂ) (hH_meas : Measurable H)
    (hH_bound : ∃ C : ℝ, ∀ z, ‖H z‖ ≤ C) (G : Fin N → Fin N → ℂ)
    (hG_eq : ∀ m₁ m₂ : Fin N,
      ∫ z : ℂ, H z * ginibreBasis N m₁.1 z * starRingEnd ℂ (ginibreBasis N m₂.1 z) = G m₁ m₂)
    (hG_diag : ∀ m₁ m₂ : Fin N, G m₁ m₂ = if m₁ = m₂ then G m₁ m₁ else 0) :
    (∫ lam : Fin N → ℂ,
      f (lam ∘ ι) * (∏ j ∈ (Finset.univ.image ι)ᶜ, H (lam j)) * (ginibreDensity N lam : ℂ)) =
    (((N.factorial : ℝ)⁻¹ * ((N - k).factorial : ℝ) : ℝ) : ℂ) *
      ∑ S : SubsetOfCard N k,
        (∏ j ∈ Finset.univ \ S.1, G j j) *
          ∫ x : Fin k → ℂ, f x *
            (Matrix.of fun a b : Fin k ↦
              ∑ j ∈ S.1, ginibreBasis N j.1 (x a) *
                starRingEnd ℂ (ginibreBasis N j.1 (x b))).det := by
  classical
  obtain ⟨Cf, hCf⟩ := hf_bound
  obtain ⟨CH, hCH⟩ := hH_bound
  have hint_term : ∀ σ τ : Equiv.Perm (Fin N),
      Integrable (fun lam : Fin N → ℂ ↦
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          (f (lam ∘ ι) *
            ∏ a : Fin k, ginibreBasis N (σ (ι a)).1 (lam (ι a)) *
              starRingEnd ℂ (ginibreBasis N (τ (ι a)).1 (lam (ι a)))) *
          ∏ j ∈ (Finset.univ.image ι)ᶜ,
            H (lam j) * ginibreBasis N (σ j).1 (lam j) *
              starRingEnd ℂ (ginibreBasis N (τ j).1 (lam j))) := by
    intro σ τ
    have hrew_mul :
        (fun lam : Fin N → ℂ ↦
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (f (lam ∘ ι) *
              ∏ a : Fin k, ginibreBasis N (σ (ι a)).1 (lam (ι a)) *
                starRingEnd ℂ (ginibreBasis N (τ (ι a)).1 (lam (ι a)))) *
            ∏ j ∈ (Finset.univ.image ι)ᶜ,
              H (lam j) * ginibreBasis N (σ j).1 (lam j) *
                starRingEnd ℂ (ginibreBasis N (τ j).1 (lam j))) =
        fun lam : Fin N → ℂ ↦
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
            ((f (lam ∘ ι) *
              ∏ a : Fin k, ginibreBasis N (σ (ι a)).1 (lam (ι a)) *
                starRingEnd ℂ (ginibreBasis N (τ (ι a)).1 (lam (ι a)))) *
              ∏ j ∈ (Finset.univ.image ι)ᶜ,
                H (lam j) * ginibreBasis N (σ j).1 (lam j) *
                  starRingEnd ℂ (ginibreBasis N (τ j).1 (lam j))) := by
      ext lam; ring
    rw [hrew_mul]
    refine Integrable.const_mul ?_ _
    let w : Fin N → ℂ → ℂ := fun i z ↦ if i ∈ Finset.univ.image ι then 1 else H z
    have hw_meas : ∀ i, Measurable (w i) := fun i ↦ by
      dsimp [w]; split_ifs
      · exact measurable_const
      · exact hH_meas
    have hw_bound : ∃ C : ℝ, ∀ i z, ‖w i z‖ ≤ C := ⟨max 1 CH, fun i z ↦ by
      dsimp [w]; split_ifs
      · simp
      · exact le_max_of_le_right (hCH z)⟩
    have hbase' : Integrable (fun lam : Fin N → ℂ ↦
        (∏ a : Fin k, ginibreBasis N (σ (ι a)).1 (lam (ι a)) *
          starRingEnd ℂ (ginibreBasis N (τ (ι a)).1 (lam (ι a)))) *
        ∏ j ∈ (Finset.univ.image ι)ᶜ,
          H (lam j) * ginibreBasis N (σ j).1 (lam j) *
            starRingEnd ℂ (ginibreBasis N (τ j).1 (lam j))) := by
      have hint2 : Integrable (fun lam : Fin N → ℂ ↦
          ∏ i : Fin N, w i (lam i) * ginibreBasis N (σ i).1 (lam i) *
            starRingEnd ℂ (ginibreBasis N (τ i).1 (lam i))) := by
        rw [MeasureTheory.volume_pi]
        exact MeasureTheory.Integrable.fintype_prod (𝕜 := ℂ)
          (μ := fun _ : Fin N ↦ (volume : Measure ℂ))
          (f := fun (i : Fin N) (z : ℂ) ↦ w i z * ginibreBasis N (σ i).1 z *
            starRingEnd ℂ (ginibreBasis N (τ i).1 z)) fun i ↦ by
            have h0 := (integrable_ginibreBasis_mul_conj hN (σ i).1 (τ i).1).bdd_mul
              (hw_meas i).aestronglyMeasurable
              (Filter.Eventually.of_forall (hw_bound.choose_spec i))
            exact h0.congr (Filter.Eventually.of_forall fun z ↦ by dsimp [w]; ring)
      refine hint2.congr (Filter.Eventually.of_forall fun lam ↦ ?_)
      dsimp only
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ Finset.univ.image ι)]
      have hf1 :
          (Finset.univ.filter (fun i : Fin N ↦ i ∈ Finset.univ.image ι)) =
            Finset.univ.image ι := by ext i; simp
      have hf2 :
          (Finset.univ.filter (fun i : Fin N ↦ i ∉ Finset.univ.image ι)) =
            (Finset.univ.image ι)ᶜ := by ext i; simp
      rw [hf1, hf2]
      congr 1
      · rw [Finset.prod_image (fun _ _ _ _ h ↦ ι.injective h)]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        have ha : ι a ∈ Finset.univ.image ι := Finset.mem_image_of_mem _ (Finset.mem_univ a)
        dsimp [w]; rw [ite_eq_left_iff.mpr fun hc ↦ absurd ha hc, one_mul]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        dsimp [w]; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (Finset.mem_compl.mp hj)]
    have hf_comp_meas : Measurable (fun lam : Fin N → ℂ ↦ f (lam ∘ ι)) :=
      hf_meas.comp (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (ι a))
    exact (hbase'.bdd_mul hf_comp_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun lam ↦ hCf _)).congr
      (Filter.Eventually.of_forall fun lam ↦ by dsimp; ring)
  have hcongr :
      (fun lam : Fin N → ℂ ↦
        f (lam ∘ ι) * (∏ j ∈ (Finset.univ.image ι)ᶜ, H (lam j)) * (ginibreDensity N lam : ℂ)) =
      fun lam : Fin N → ℂ ↦ (((N.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (f (lam ∘ ι) *
              ∏ a : Fin k, ginibreBasis N (σ (ι a)).1 (lam (ι a)) *
                starRingEnd ℂ (ginibreBasis N (τ (ι a)).1 (lam (ι a)))) *
            ∏ j ∈ (Finset.univ.image ι)ᶜ,
              H (lam j) * ginibreBasis N (σ j).1 (lam j) *
                starRingEnd ℂ (ginibreBasis N (τ j).1 (lam j)) := by
    ext lam
    rw [ginibreDensity_complex_eq_leibniz, mul_left_comm (f (lam ∘ ι) * _), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ Finset.univ.image ι)]
    have hf1 :
        (Finset.univ.filter (fun i : Fin N ↦ i ∈ Finset.univ.image ι)) =
          Finset.univ.image ι := by ext i; simp
    have hf2 :
        (Finset.univ.filter (fun i : Fin N ↦ i ∉ Finset.univ.image ι)) =
          (Finset.univ.image ι)ᶜ := by ext i; simp
    rw [hf1, hf2, Finset.prod_image (fun _ _ _ _ h ↦ ι.injective h)]
    have hcompl_prod :
        (∏ j ∈ (Finset.univ.image ι)ᶜ, H (lam j)) *
          (∏ j ∈ (Finset.univ.image ι)ᶜ,
            ginibreBasis N (σ j).1 (lam j) * starRingEnd ℂ (ginibreBasis N (τ j).1 (lam j))) =
        ∏ j ∈ (Finset.univ.image ι)ᶜ,
          H (lam j) * ginibreBasis N (σ j).1 (lam j) *
            starRingEnd ℂ (ginibreBasis N (τ j).1 (lam j)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ by ring
    calc
      f (lam ∘ ι) * (∏ j ∈ (Finset.univ.image ι)ᶜ, H (lam j)) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ((∏ a : Fin k, ginibreBasis N (σ (ι a)).1 (lam (ι a)) *
                starRingEnd ℂ (ginibreBasis N (τ (ι a)).1 (lam (ι a)))) *
              ∏ j ∈ (Finset.univ.image ι)ᶜ,
                ginibreBasis N (σ j).1 (lam j) *
                  starRingEnd ℂ (ginibreBasis N (τ j).1 (lam j))))
        = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (f (lam ∘ ι) *
              ∏ a : Fin k, ginibreBasis N (σ (ι a)).1 (lam (ι a)) *
                starRingEnd ℂ (ginibreBasis N (τ (ι a)).1 (lam (ι a)))) *
            ((∏ j ∈ (Finset.univ.image ι)ᶜ, H (lam j)) *
              ∏ j ∈ (Finset.univ.image ι)ᶜ,
                ginibreBasis N (σ j).1 (lam j) *
                  starRingEnd ℂ (ginibreBasis N (τ j).1 (lam j))) := by ring
      _ = _ := by rw [hcompl_prod]
  rw [hcongr, integral_const_mul,
    integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ hint_term σ τ]
  have hsplit :
      (∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
        ∫ lam : Fin N → ℂ,
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (f (lam ∘ ι) *
              ∏ a : Fin k, ginibreBasis N (σ (ι a)).1 (lam (ι a)) *
                starRingEnd ℂ (ginibreBasis N (τ (ι a)).1 (lam (ι a)))) *
            ∏ j ∈ (Finset.univ.image ι)ᶜ,
              H (lam j) * ginibreBasis N (σ j).1 (lam j) *
                starRingEnd ℂ (ginibreBasis N (τ j).1 (lam j))) =
      (((N - k).factorial : ℕ) : ℂ) *
        ∑ S : SubsetOfCard N k,
          (∏ j ∈ Finset.univ \ S.1, G j j) *
            ∫ x : Fin k → ℂ, f x *
              (Matrix.of fun a b : Fin k ↦
                ∑ j ∈ S.1, ginibreBasis N j.1 (x a) *
                  starRingEnd ℂ (ginibreBasis N j.1 (x b))).det := by
    have hterm_eq :
        (∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          ∫ lam : Fin N → ℂ,
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
              (f (lam ∘ ι) *
                ∏ a : Fin k, ginibreBasis N (σ (ι a)).1 (lam (ι a)) *
                  starRingEnd ℂ (ginibreBasis N (τ (ι a)).1 (lam (ι a)))) *
              ∏ j ∈ (Finset.univ.image ι)ᶜ,
                H (lam j) * ginibreBasis N (σ j).1 (lam j) *
                  starRingEnd ℂ (ginibreBasis N (τ j).1 (lam j))) =
        ∫ x : Fin k → ℂ, f x *
          ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
              (∏ a : Fin k, ginibreBasis N (σ (ι a)).1 (x a) *
                starRingEnd ℂ (ginibreBasis N (τ (ι a)).1 (x a))) *
              ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ j) (τ j) := by
      have h1 :
          (∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
            ∫ lam : Fin N → ℂ,
              ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
                (f (lam ∘ ι) *
                  ∏ a : Fin k, ginibreBasis N (σ (ι a)).1 (lam (ι a)) *
                    starRingEnd ℂ (ginibreBasis N (τ (ι a)).1 (lam (ι a)))) *
                ∏ j ∈ (Finset.univ.image ι)ᶜ,
                  H (lam j) * ginibreBasis N (σ j).1 (lam j) *
                    starRingEnd ℂ (ginibreBasis N (τ j).1 (lam j))) =
          ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
            ∫ x : Fin k → ℂ,
              ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
                (f x *
                  ∏ a : Fin k, ginibreBasis N (σ (ι a)).1 (x a) *
                    starRingEnd ℂ (ginibreBasis N (τ (ι a)).1 (x a))) *
                ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ j) (τ j) := by
        refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
        have hrew :
            (fun lam : Fin N → ℂ ↦
              ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
                (f (lam ∘ ι) *
                  ∏ a : Fin k, ginibreBasis N (σ (ι a)).1 (lam (ι a)) *
                    starRingEnd ℂ (ginibreBasis N (τ (ι a)).1 (lam (ι a)))) *
                ∏ j ∈ (Finset.univ.image ι)ᶜ,
                  H (lam j) * ginibreBasis N (σ j).1 (lam j) *
                    starRingEnd ℂ (ginibreBasis N (τ j).1 (lam j))) =
            fun lam : Fin N → ℂ ↦
              (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
                ((f (lam ∘ ι) *
                  ∏ a : Fin k, ginibreBasis N (σ (ι a)).1 ((lam ∘ ι) a) *
                    starRingEnd ℂ (ginibreBasis N (τ (ι a)).1 ((lam ∘ ι) a))) *
                ∏ j ∈ (Finset.univ.image ι)ᶜ,
                  H (lam j) * ginibreBasis N (σ j).1 (lam j) *
                    starRingEnd ℂ (ginibreBasis N (τ j).1 (lam j))) := by
          ext lam; simp only [Function.comp_apply]; ring
        rw [hrew, integral_const_mul,
          integral_emb_mul_compl_prod ι
            (fun x : Fin k → ℂ ↦ f x *
              ∏ a : Fin k, ginibreBasis N (σ (ι a)).1 (x a) *
                starRingEnd ℂ (ginibreBasis N (τ (ι a)).1 (x a)))
            (fun j z ↦ H z * ginibreBasis N (σ j).1 z *
              starRingEnd ℂ (ginibreBasis N (τ j).1 z))]
        simp_rw [hG_eq]
        rw [← integral_mul_const, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
      rw [h1]
      have hcomm1 :
          (∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
            ∫ x : Fin k → ℂ,
              ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
                (f x *
                  ∏ a : Fin k, ginibreBasis N (σ (ι a)).1 (x a) *
                    starRingEnd ℂ (ginibreBasis N (τ (ι a)).1 (x a))) *
                ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ j) (τ j)) =
          ∑ σ : Equiv.Perm (Fin N),
            ∫ x : Fin k → ℂ, ∑ τ : Equiv.Perm (Fin N),
              ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
                (f x *
                  ∏ a : Fin k, ginibreBasis N (σ (ι a)).1 (x a) *
                    starRingEnd ℂ (ginibreBasis N (τ (ι a)).1 (x a))) *
                ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ j) (τ j) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        exact (integral_finsetSum _ fun τ _ ↦
          ((integrable_f_mul_prod_ginibreBasis hN hf_meas ⟨Cf, hCf⟩
            (fun a ↦ σ (ι a)) (fun a ↦ τ (ι a))).const_mul _).mul_const _).symm
      rw [hcomm1, ← integral_finsetSum _ fun σ _ ↦
        integrable_finsetSum _ fun τ _ ↦
          ((integrable_f_mul_prod_ginibreBasis hN hf_meas ⟨Cf, hCf⟩
            (fun a ↦ σ (ι a)) (fun a ↦ τ (ι a))).const_mul _).mul_const _]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      ring
    rw [hterm_eq]
    have hortho : ∀ x : Fin k → ℂ,
        (∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (∏ a : Fin k, ginibreBasis N (σ (ι a)).1 (x a) *
              starRingEnd ℂ (ginibreBasis N (τ (ι a)).1 (x a))) *
            ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ j) (τ j)) =
        (((N - k).factorial : ℕ) : ℂ) *
          ∑ S : SubsetOfCard N k,
            (∏ j ∈ Finset.univ \ S.1, G j j) *
              (Matrix.of fun a b : Fin k ↦
                ∑ j ∈ S.1, ginibreBasis N j.1 (x a) *
                  starRingEnd ℂ (ginibreBasis N j.1 (x b))).det := by
      intro x
      have h := sum_perm_factor_emb_ortho ι G hG_diag
        (fun a m ↦ ginibreBasis N m.1 (x a))
        (fun a m ↦ starRingEnd ℂ (ginibreBasis N m.1 (x a)))
        Finset.univ
      simpa using h
    simp_rw [hortho]
    have hdet_int : ∀ S : SubsetOfCard N k,
        Integrable (fun x : Fin k → ℂ ↦ f x *
          (Matrix.of fun a b : Fin k ↦
            ∑ j ∈ S.1, ginibreBasis N j.1 (x a) *
              starRingEnd ℂ (ginibreBasis N j.1 (x b))).det) := by
      intro S
      have hdet_eq : (fun x : Fin k → ℂ ↦ f x *
          (Matrix.of fun a b : Fin k ↦
            ∑ j ∈ S.1, ginibreBasis N j.1 (x a) *
              starRingEnd ℂ (ginibreBasis N j.1 (x b))).det) =
          fun x : Fin k → ℂ ↦ ∑ ρ : Equiv.Perm (Fin k),
            ∑ u : Fin k → S.1, ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
              (f x * ∏ a : Fin k, ginibreBasis N (u a).1 (x (ρ a)) *
                starRingEnd ℂ (ginibreBasis N (u a).1 (x a))) := by
        ext x
        rw [Matrix.det_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
        have hcoe : (∏ i : Fin k, ∑ j ∈ S.1,
            ginibreBasis N j.1 (x (ρ i)) * starRingEnd ℂ (ginibreBasis N j.1 (x i))) =
            ∏ i : Fin k, ∑ j : S.1,
              ginibreBasis N j.1.1 (x (ρ i)) * starRingEnd ℂ (ginibreBasis N j.1.1 (x i)) :=
          Finset.prod_congr rfl fun i _ ↦ (Finset.sum_coe_sort S.1 _).symm
        rw [hcoe, Fintype.prod_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
      rw [hdet_eq]
      refine integrable_finsetSum _ fun ρ _ ↦ integrable_finsetSum _ fun u _ ↦ ?_
      refine Integrable.const_mul ?_ _
      have hint_u := integrable_f_mul_prod_ginibreBasis hN hf_meas ⟨Cf, hCf⟩
        (fun a ↦ (u (ρ⁻¹ a)).1) (fun a ↦ (u a).1)
      refine hint_u.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      have hprod_re :
          (∏ a : Fin k, ginibreBasis N (u a).1 (x (ρ a))) =
            ∏ a : Fin k, ginibreBasis N (u (ρ⁻¹ a)).1 (x a) := by
        have h0 := (Equiv.prod_comp ρ
          (fun a : Fin k ↦ ginibreBasis N (u (ρ⁻¹ a)).1 (x a))).symm
        rw [h0]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        simp [Equiv.Perm.inv_def]
      simp_rw [Finset.prod_mul_distrib]
      rw [hprod_re]
    have hcongr_rhs :
        (fun x : Fin k → ℂ ↦ f x *
          ((((N - k).factorial : ℕ) : ℂ) *
            ∑ S : SubsetOfCard N k,
              (∏ j ∈ Finset.univ \ S.1, G j j) *
                (Matrix.of fun a b : Fin k ↦
                  ∑ j ∈ S.1, ginibreBasis N j.1 (x a) *
                    starRingEnd ℂ (ginibreBasis N j.1 (x b))).det)) =
        fun x : Fin k → ℂ ↦ (((N - k).factorial : ℕ) : ℂ) *
          ∑ S : SubsetOfCard N k,
            (∏ j ∈ Finset.univ \ S.1, G j j) *
              (f x * (Matrix.of fun a b : Fin k ↦
                ∑ j ∈ S.1, ginibreBasis N j.1 (x a) *
                  starRingEnd ℂ (ginibreBasis N j.1 (x b))).det) := by
      ext x; rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun S _ ↦ by ring
    rw [hcongr_rhs, integral_const_mul,
      integral_finsetSum _ fun S _ ↦ (hdet_int S).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun S _ ↦ integral_const_mul _ _
  simp_rw [integral_finsetSum _ fun τ _ ↦ hint_term _ τ]
  rw [hsplit, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

/-- Cauchy–Binet expansion of the `k × k` Gram determinant over `J` into `k`-element subsets
`S ⊆ J`. -/
theorem sum_det_subset_eq_det {k N : ℕ} (hk : k ≤ N)
    (A B : Fin k → Fin N → ℂ) (J : Finset (Fin N)) :
    (∑ S : SubsetOfCard N k,
      if S.1 ⊆ J then (Matrix.of fun a b : Fin k ↦ ∑ j ∈ S.1, A a j * B b j).det else 0) =
    (Matrix.of fun a b : Fin k ↦ ∑ j ∈ J, A a j * B b j).det := by
  classical
  have hJ_raw := sum_fun_rankOneSumColDet_eq_det (fun _ : Fin N ↦ (1 : ℂ)) A B J
  simp only [one_mul] at hJ_raw
  rw [← hJ_raw]
  have h1 :
      (∑ u : Fin k → Fin N,
        (∏ a : Fin k, if u a ∈ J then (1 : ℂ) else 0) * rankOneSumColDet A B u) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin k → Fin N ↦ Function.Injective u),
        (∏ a : Fin k, if u a ∈ J then (1 : ℂ) else 0) * rankOneSumColDet A B u := by
    symm
    refine Finset.sum_subset
      (Finset.filter_subset (fun u : Fin k → Fin N ↦ Function.Injective u) _)
      fun u _ hu ↦ ?_
    have hu' : ¬Function.Injective u := by simpa [Finset.mem_filter] using hu
    rw [rankOneSumColDet_eq_zero_of_not_injective A B hu', mul_zero]
  rw [h1]
  let S₀ : SubsetOfCard N k :=
    ⟨Finset.univ.image (Fin.castLEEmb hk),
      (Finset.card_image_of_injective _ (Fin.castLEEmb hk).injective).trans (Finset.card_fin k)⟩
  let toSub : (Fin k → Fin N) → SubsetOfCard N k := fun u ↦
    if hu : Function.Injective u then
      ⟨Finset.univ.image u, (Finset.card_image_of_injective _ hu).trans (Finset.card_fin k)⟩
    else S₀
  have hpart := Finset.sum_fiberwise_eq_sum_filter
    (Finset.univ.filter (fun u : Fin k → Fin N ↦ Function.Injective u))
    (Finset.univ : Finset (SubsetOfCard N k))
    toSub
    (fun u : Fin k → Fin N ↦
      (∏ a : Fin k, if u a ∈ J then (1 : ℂ) else 0) * rankOneSumColDet A B u)
  have hpart' :
      (∑ u ∈ (Finset.univ.filter (fun u : Fin k → Fin N ↦ Function.Injective u)).filter
          (fun u : Fin k → Fin N ↦ toSub u ∈ (Finset.univ : Finset (SubsetOfCard N k))),
        (∏ a : Fin k, if u a ∈ J then (1 : ℂ) else 0) * rankOneSumColDet A B u) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin k → Fin N ↦ Function.Injective u),
        (∏ a : Fin k, if u a ∈ J then (1 : ℂ) else 0) * rankOneSumColDet A B u :=
    Finset.sum_congr (by ext u; simp [Finset.mem_filter]) (fun _ _ ↦ rfl)
  rw [← hpart', ← hpart]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hSJ : S.1 ⊆ J
  · have hS_raw := sum_fun_rankOneSumColDet_eq_det (fun _ : Fin N ↦ (1 : ℂ)) A B S.1
    simp only [one_mul] at hS_raw
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hSJ hc, ← hS_raw]
    symm
    have hS_eq :
        (∑ u ∈ (Finset.univ.filter (fun u : Fin k → Fin N ↦ Function.Injective u)).filter
            (fun u : Fin k → Fin N ↦ toSub u = S),
          (∏ a : Fin k, if u a ∈ J then (1 : ℂ) else 0) * rankOneSumColDet A B u) =
        ∑ u ∈ (Finset.univ.filter (fun u : Fin k → Fin N ↦ Function.Injective u)).filter
            (fun u : Fin k → Fin N ↦ toSub u = S),
          (∏ a : Fin k, if u a ∈ S.1 then (1 : ℂ) else 0) * rankOneSumColDet A B u := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have him : Finset.univ.image u = S.1 := by
        have hval := congrArg Subtype.val hu.2
        dsimp [toSub] at hval; simp only [hu.1, ↓reduceDIte] at hval; exact hval
      congr 1; refine Finset.prod_congr rfl fun a _ ↦ ?_
      have haS : u a ∈ S.1 := by rw [← him]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
      simp [haS, hSJ haS]
    rw [hS_eq]
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    by_cases hinj : Function.Injective u
    · have hne : Finset.univ.image u ≠ S.1 := by
        intro heq; apply hu; refine ⟨hinj, ?_⟩
        dsimp [toSub]; simp only [hinj, ↓reduceDIte]; exact Subtype.ext heq
      have hex : ∃ a : Fin k, u a ∉ S.1 := by
        by_contra hall; push Not at hall
        have hsub : Finset.univ.image u ⊆ S.1 := fun x hx ↦ by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact hall a
        have hcard : (Finset.univ.image u).card = S.1.card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, S.2]
        exact hne (Finset.eq_of_subset_of_card_le hsub hcard.ge)
      obtain ⟨a₀, ha₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀]), zero_mul]
    · rw [rankOneSumColDet_eq_zero_of_not_injective A B hinj, mul_zero]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hSJ]
    symm
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have him : Finset.univ.image u = S.1 := by
      have hval := congrArg Subtype.val hu.2
      dsimp [toSub] at hval
      simp only [hu.1, ↓reduceDIte] at hval
      exact hval
    have hex : ∃ a : Fin k, u a ∉ J := by
      by_contra hall; push Not at hall
      apply hSJ; intro x hx; rw [← him] at hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact hall a
    obtain ⟨a₀, ha₀⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀]), zero_mul]

/-- The $k$-point correlation identity for the size-`N` complex Ginibre ensemble $\mathcal{G}_N$:
for $k \le N$ and any bounded measurable $f : (\mathrm{Fin}\,k \to \mathbb{C}) \to \mathbb{C}$,
$$\mathbb{E}_{\mathcal{G}_N}\!\left[\sum_{\iota : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,N}
  f(\lambda \circ \iota)\right]
  = \int_{\mathbb{C}^k} f(x) \det_{a,b < k} K_N(x_a, x_b) \, dx.$$ -/
theorem ginibre_correlation_eq_det {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f) (hf_bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    (∫ lam : Fin N → ℂ, (∑ ι : Fin k ↪ Fin N, f (lam ∘ ι)) ∂(ginibreMeasure N)) =
      ∫ x : Fin k → ℂ, f x *
        (Matrix.of fun a b : Fin k ↦ ginibreKernel N (x a) (x b)).det := by
  classical
  rw [integral_ginibreMeasure_eq]
  have hsmul :
      (fun lam : Fin N → ℂ ↦
        ginibreDensity N lam • ∑ ι : Fin k ↪ Fin N, f (lam ∘ ι)) =
      fun lam : Fin N → ℂ ↦
        (∑ ι : Fin k ↪ Fin N, f (lam ∘ ι)) * (ginibreDensity N lam : ℂ) := by
    ext lam; rw [Complex.real_smul, mul_comm]
  rw [hsmul]
  obtain ⟨h1, _⟩ := integrable_embed_mul_ginibreDensity hN hf_meas hf_bound
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun ι _ ↦ h1 ι]
  have hterm : ∀ ι : Fin k ↪ Fin N,
      (∫ lam : Fin N → ℂ, f (lam ∘ ι) * (ginibreDensity N lam : ℂ)) =
      (((N.factorial : ℝ)⁻¹ * ((N - k).factorial : ℝ) : ℝ) : ℂ) *
        ∫ x : Fin k → ℂ, f x *
          (Matrix.of fun a b : Fin k ↦ ginibreKernel N (x a) (x b)).det := by
    intro ι
    have h0 := integral_emb_prod_compl_ginibreDensity hN ι hf_meas hf_bound
      (fun _ ↦ (1 : ℂ)) measurable_const ⟨1, fun _ ↦ by simp⟩
      (fun m₁ m₂ : Fin N ↦ if m₁ = m₂ then (1 : ℂ) else 0)
      (fun m₁ m₂ ↦ by
        simp only [one_mul]
        rw [integral_ginibreBasis_mul_conj hN]
        simp [Fin.ext_iff])
      (fun m₁ m₂ ↦ by by_cases h : m₁ = m₂ <;> simp [h])
    simp only [ite_true, Finset.prod_const_one, one_mul, mul_one] at h0
    rw [h0]
    congr 1
    have hsum_det :
        (fun x : Fin k → ℂ ↦ ∑ S : SubsetOfCard N k,
          f x * (Matrix.of fun a b : Fin k ↦
            ∑ j ∈ S.1, ginibreBasis N j.1 (x a) *
              starRingEnd ℂ (ginibreBasis N j.1 (x b))).det) =
        fun x : Fin k → ℂ ↦ f x *
          (Matrix.of fun a b : Fin k ↦ ginibreKernel N (x a) (x b)).det := by
      ext x
      rw [← Finset.mul_sum]
      congr 1
      have hcb := sum_det_subset_eq_det hk
        (fun a (j : Fin N) ↦ ginibreBasis N j.1 (x a))
        (fun b (j : Fin N) ↦ starRingEnd ℂ (ginibreBasis N j.1 (x b)))
        Finset.univ
      have hsub_all : ∀ S : SubsetOfCard N k, S.1 ⊆ Finset.univ := fun _ _ _ ↦ Finset.mem_univ _
      simp_rw [hsub_all, ite_true] at hcb
      rw [hcb]
      congr 1; ext a b
      simp only [Matrix.of_apply, ginibreKernel_def]
      exact Fin.sum_univ_eq_sum_range
        (fun j : ℕ ↦ ginibreBasis N j (x a) * starRingEnd ℂ (ginibreBasis N j (x b))) N
    rw [← integral_finsetSum _ fun S _ ↦ ?_, hsum_det]
    · obtain ⟨Cf, hCf⟩ := hf_bound
      have hdet_eq : (fun x : Fin k → ℂ ↦ f x *
          (Matrix.of fun a b : Fin k ↦
            ∑ j ∈ S.1, ginibreBasis N j.1 (x a) *
              starRingEnd ℂ (ginibreBasis N j.1 (x b))).det) =
          fun x : Fin k → ℂ ↦ ∑ ρ : Equiv.Perm (Fin k),
            ∑ u : Fin k → S.1, ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
              (f x * ∏ a : Fin k, ginibreBasis N (u a).1 (x (ρ a)) *
                starRingEnd ℂ (ginibreBasis N (u a).1 (x a))) := by
        ext x
        rw [Matrix.det_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
        have hcoe : (∏ i : Fin k, ∑ j ∈ S.1,
            ginibreBasis N j.1 (x (ρ i)) * starRingEnd ℂ (ginibreBasis N j.1 (x i))) =
            ∏ i : Fin k, ∑ j : S.1,
              ginibreBasis N j.1.1 (x (ρ i)) * starRingEnd ℂ (ginibreBasis N j.1.1 (x i)) :=
          Finset.prod_congr rfl fun i _ ↦ (Finset.sum_coe_sort S.1 _).symm
        rw [hcoe, Fintype.prod_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
      rw [hdet_eq]
      refine integrable_finsetSum _ fun ρ _ ↦ integrable_finsetSum _ fun u _ ↦ ?_
      refine Integrable.const_mul ?_ _
      have hint_u := integrable_f_mul_prod_ginibreBasis hN hf_meas ⟨Cf, hCf⟩
        (fun a ↦ (u (ρ⁻¹ a)).1) (fun a ↦ (u a).1)
      refine hint_u.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      have hprod_re :
          (∏ a : Fin k, ginibreBasis N (u a).1 (x (ρ a))) =
            ∏ a : Fin k, ginibreBasis N (u (ρ⁻¹ a)).1 (x a) := by
        have h0 := (Equiv.prod_comp ρ
          (fun a : Fin k ↦ ginibreBasis N (u (ρ⁻¹ a)).1 (x a))).symm
        rw [h0]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        simp [Equiv.Perm.inv_def]
      simp_rw [Finset.prod_mul_distrib]
      rw [hprod_re]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have hemb_mul : Fintype.card (Fin k ↪ Fin N) * (N - k).factorial = N.factorial := by
    let ι₀ : Fin k ↪ Fin N := Fin.castLEEmb hk
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun σ : Equiv.Perm (Fin N) ↦
        (⟨fun a ↦ σ (ι₀ a), fun a b h ↦ ι₀.injective (σ.injective h)⟩ : Fin k ↪ Fin N))
      (s := (Finset.univ : Finset (Equiv.Perm (Fin N))))
      (t := (Finset.univ : Finset (Fin k ↪ Fin N)))
      (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hfib
    have hconst : ∀ u ∈ (Finset.univ : Finset (Fin k ↪ Fin N)),
        ((Finset.univ : Finset (Equiv.Perm (Fin N))).filter
          (fun σ : Equiv.Perm (Fin N) ↦
            (⟨fun a ↦ σ (ι₀ a), fun a b h ↦ ι₀.injective (σ.injective h)⟩ :
              Fin k ↪ Fin N) = u)).card =
        (N - k).factorial := by
      intro u _
      have heq_f :
          ((Finset.univ : Finset (Equiv.Perm (Fin N))).filter
            (fun σ : Equiv.Perm (Fin N) ↦
              (⟨fun a ↦ σ (ι₀ a), fun a b h ↦ ι₀.injective (σ.injective h)⟩ : Fin k ↪ Fin N) = u)) =
          ((Finset.univ : Finset (Equiv.Perm (Fin N))).filter
            (fun σ : Equiv.Perm (Fin N) ↦ ∀ a : Fin k, σ (ι₀ a) = u a)) := by
        ext σ; simp [Finset.mem_filter, DFunLike.ext_iff]; rfl
      have hsub_c : Fintype.card {σ : Equiv.Perm (Fin N) // ∀ a : Fin k, σ (ι₀ a) = u a} =
          ((Finset.univ : Finset (Equiv.Perm (Fin N))).filter
            (fun σ : Equiv.Perm (Fin N) ↦ ∀ a : Fin k, σ (ι₀ a) = u a)).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun σ ↦ by simp [Finset.mem_filter])
      rw [heq_f, ← hsub_c, card_perm_extending_emb ι₀ u u.injective]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hfib
    exact hfib.symm
  have hcard :
      ((Fintype.card (Fin k ↪ Fin N) : ℕ) : ℂ) *
        (((N.factorial : ℝ)⁻¹ * ((N - k).factorial : ℝ) : ℝ) : ℂ) = 1 := by
    have hfac_ne : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_natCast]
    have hcast : ((Fintype.card (Fin k ↪ Fin N) : ℕ) : ℂ) * (((N - k).factorial : ℕ) : ℂ) =
        ((N.factorial : ℕ) : ℂ) := by exact_mod_cast hemb_mul
    calc
      ((Fintype.card (Fin k ↪ Fin N) : ℕ) : ℂ) *
          (((N.factorial : ℂ))⁻¹ * ((N - k).factorial : ℂ))
        = ((N.factorial : ℂ))⁻¹ *
            (((Fintype.card (Fin k ↪ Fin N) : ℕ) : ℂ) * ((N - k).factorial : ℂ)) := by ring
      _ = ((N.factorial : ℂ))⁻¹ * ((N.factorial : ℕ) : ℂ) := by rw [hcast]
      _ = 1 := inv_mul_cancel₀ hfac_ne
  rw [hcard, one_mul]

/-- The overcrowding event $\{\lambda \in \mathbb{C}^N : \#\{i : |\lambda_i| > R\} = m\}$. -/
def outerCountEvent (N : ℕ) (R : ℝ) (m : ℕ) : Set (Fin N → ℂ) :=
  {lam | (Finset.univ.filter (fun i : Fin N ↦ R < ‖lam i‖)).card = m}

/-- Unfolding lemma for `outerCountEvent`. -/
theorem outerCountEvent_def (N : ℕ) (R : ℝ) (m : ℕ) :
    outerCountEvent N R m =
      {lam | (Finset.univ.filter (fun i : Fin N ↦ R < ‖lam i‖)).card = m} := by
  dsimp only [outerCountEvent]

/-- Explicit counterexample witness at $N = 2, m = 1, R = 1/\sqrt{2}$ showing that
$\mathbb{P}_{\mathcal{G}_1}(\forall \lambda : |\lambda| > R) = e^{-1/2} \ne 2e^{-1} =
\prod_{j=N-m+1}^{N} Q(j, NR^2)$ (documenting the variance-scaling mismatch in
`GinibreOvercrowdingRMTA2.tex` Theorem 1.1 and Equation (3.3)). -/
theorem overcrowding_hole_factor_counterexample :
    let R : ℝ := 1 / Real.sqrt 2
    Real.regularizedUpperGamma 1 (1 * R ^ 2) = Real.exp (-(1 / 2)) ∧
    (∏ j ∈ Finset.Icc (2 : ℕ) 2, Real.regularizedUpperGamma j (2 * R ^ 2)) = 2 * Real.exp (-1) ∧
    Real.regularizedUpperGamma 1 (1 * R ^ 2) ≠
      ∏ j ∈ Finset.Icc (2 : ℕ) 2, Real.regularizedUpperGamma j (2 * R ^ 2) := by
  intro R
  have hR2 : R ^ 2 = 1 / 2 := by
    dsimp [R]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : Real.regularizedUpperGamma 1 (1 * R ^ 2) = Real.exp (-(1 / 2)) := by
    rw [hR2, one_mul, Real.regularizedUpperGamma_one_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h2 : (∏ j ∈ Finset.Icc (2 : ℕ) 2, Real.regularizedUpperGamma j (2 * R ^ 2)) =
      2 * Real.exp (-1) := by
    have hreg1 := Real.regularizedUpperGamma_one_left (by norm_num : (0 : ℝ) ≤ 1)
    rw [Finset.Icc_self, Finset.prod_singleton, hR2,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      show ((2 : ℕ) : ℝ) = (1 : ℝ) + 1 by norm_num,
      Real.regularizedUpperGamma_add_one (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (0 : ℝ) ≤ 1),
      hreg1]
    have hG2 : Real.Gamma (1 + 1) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    rw [hG2]
    ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro heq
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq
  rw [← Real.exp_nat_mul, mul_pow, ← Real.exp_nat_mul] at hsq
  have h1' : (2 : ℕ) * (-(1 / 2 : ℝ)) = -1 := by norm_num
  have h2' : (2 : ℕ) * (-1 : ℝ) = -2 := by norm_num
  rw [h1', h2', Real.exp_neg, Real.exp_neg,
    show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul] at hsq
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h4 : Real.exp 1 = 4 := by
    have hmul := congrArg (fun x : ℝ ↦ x * (Real.exp 1) ^ 2) hsq
    have hne : Real.exp 1 ≠ 0 := hexp_pos.ne'
    field_simp [hne] at hmul
    norm_num at hmul
    linarith
  have hlt := Real.exp_one_lt_d9
  linarith

end

end Papers.arxiv_2511_12654
