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

public import Papers.arxiv_2511_12654.GeneratingMixtures

/-!
# Conditioned Determinantal Mixture Decompositions Inside and Outside the Disk

This module proves Propositions 2.2 and 2.3 (Equations (2.5)–(2.7)) of Offer Kopelevitch, *The
Ginibre Ensemble Conditioned on an Overcrowding Event* (`arXiv:2511.12654`): conditioned on the
overcrowding event $\#\{\lambda : |\lambda| > R\} = m$, the eigenvalue point processes restricted
to $\{|z| > R\}$ and $\{|z| < R\}$ are mixtures over $S \subseteq \{0,\dots,N-1\}$ with $\#S = m$
of determinantal point processes with kernels `ginibreOuterSubsetKernel N R S` and
`ginibreInnerSubsetKernel N R S`, weighted by the conditioned subset probabilities
`condSubsetWeight N m R S`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open MeasureTheory Set
open scoped BigOperators ENNReal Pointwise Real Topology

namespace Papers.arxiv_2511_12654

public section

private lemma unified_poly_generating_identity {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    {R : ℝ} (hR : 0 < R) (isOuter : Bool) {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f)
    (hf_bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) (t : ℂ) :
    (∑ m ∈ Finset.range (N + 1),
      t ^ m * ∫ lam in outerCountEvent N R m,
        (∑ ι : Fin k ↪ Fin N,
          (∏ a : Fin k,
            if (if isOuter then R < ‖lam (ι a)‖ else ‖lam (ι a)‖ < R) then (1 : ℂ) else 0) *
          f (lam ∘ ι))
        ∂(ginibreMeasure N)) =
    ∑ m ∈ Finset.range (N + 1),
      t ^ m * ∑ U : SubsetOfCard N m,
        Complex.ofReal (subsetWeight N R U.1) *
          detSumExpectation MeasureTheory.volume
            (if isOuter then ginibreOuterSubsetKernel N R U.1
              else ginibreInnerSubsetKernel N R U.1) f := by
  classical
  obtain ⟨Cf, hCf⟩ := hf_bound
  let reg : ℂ → Prop := fun z ↦ if isOuter then R < ‖z‖ else ‖z‖ < R
  have hreg_meas : MeasurableSet {z : ℂ | reg z} := by
    cases isOuter
    · exact measurableSet_lt continuous_norm.measurable measurable_const
    · exact measurableSet_lt measurable_const continuous_norm.measurable
  let F : (Fin N → ℂ) → ℂ := fun lam ↦
    ∑ ι : Fin k ↪ Fin N,
      (∏ a : Fin k, if reg (lam (ι a)) then (1 : ℂ) else 0) * f (lam ∘ ι)
  have hF_meas : Measurable F := by
    refine Finset.measurable_sum _ fun ι _ ↦ ?_
    refine (Finset.measurable_prod _ fun a _ ↦ ?_).mul
      (hf_meas.comp (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (ι a)))
    exact Measurable.ite (hreg_meas.preimage (measurable_pi_apply (ι a)))
      measurable_const measurable_const
  have hF_bound : ∃ C : ℝ, ∀ lam, ‖F lam‖ ≤ C := by
    refine ⟨(Fintype.card (Fin k ↪ Fin N) : ℝ) * max 0 Cf, fun lam ↦ ?_⟩
    calc ‖F lam‖ ≤ ∑ ι : Fin k ↪ Fin N,
          ‖(∏ a : Fin k, if reg (lam (ι a)) then (1 : ℂ) else 0) * f (lam ∘ ι)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ : Fin k ↪ Fin N, max 0 Cf := by
          refine Finset.sum_le_sum fun ι _ ↦ ?_
          rw [norm_mul, norm_prod]
          have hp : (∏ a : Fin k, ‖if reg (lam (ι a)) then (1 : ℂ) else 0‖) ≤ 1 := by
            calc (∏ a : Fin k, ‖if reg (lam (ι a)) then (1 : ℂ) else 0‖)
                ≤ ∏ _ : Fin k, (1 : ℝ) := by
                  gcongr with a
                  split_ifs <;> simp
              _ = 1 := Finset.prod_const_one
          exact (mul_le_mul hp ((hCf (lam ∘ ι)).trans (le_max_right 0 Cf))
            (norm_nonneg (f (lam ∘ ι))) zero_le_one).trans_eq (one_mul _)
      _ = (Fintype.card (Fin k ↪ Fin N) : ℝ) * max 0 Cf := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_lhs_eq :
      (∑ m ∈ Finset.range (N + 1),
        t ^ m * ∫ lam in outerCountEvent N R m,
          (∑ ι : Fin k ↪ Fin N,
            (∏ a : Fin k,
              if (if isOuter then R < ‖lam (ι a)‖ else ‖lam (ι a)‖ < R) then (1 : ℂ) else 0) *
            f (lam ∘ ι))
          ∂(ginibreMeasure N)) =
      ∫ lam : Fin N → ℂ,
        (∏ i : Fin N, if R < ‖lam i‖ then t else if ‖lam i‖ < R then (1 : ℂ) else 0) * F lam
        ∂(ginibreMeasure N) :=
    (integral_circleWeight_mul_obs_eq_sum_outerCountEvent hN R t F hF_meas hF_bound).symm
  rw [h_lhs_eq]
  let H : ℂ → ℂ := fun z ↦ if R < ‖z‖ then t else if ‖z‖ < R then (1 : ℂ) else 0
  have hH_meas : Measurable H :=
    Measurable.ite (measurableSet_lt measurable_const continuous_norm.measurable)
      measurable_const
      (Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
        measurable_const measurable_const)
  have hH_bound : ∃ C : ℝ, ∀ z, ‖H z‖ ≤ C :=
    ⟨max ‖t‖ 1, fun z ↦ by dsimp [H]; split_ifs <;> simp⟩
  let q : Fin N → ℂ := fun j ↦
    Complex.ofReal (Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2))
  let r : Fin N → ℂ := fun j ↦
    Complex.ofReal (1 - Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2))
  let G : Fin N → Fin N → ℂ := fun m₁ m₂ ↦ if m₁ = m₂ then t * q m₁ + r m₁ else 0
  have hG_eq : ∀ m₁ m₂ : Fin N,
      ∫ z : ℂ, H z * ginibreBasis N m₁.1 z * starRingEnd ℂ (ginibreBasis N m₂.1 z) = G m₁ m₂ := by
    intro m₁ m₂
    have hsplit :
        (fun z : ℂ ↦ H z * ginibreBasis N m₁.1 z * starRingEnd ℂ (ginibreBasis N m₂.1 z)) =
        fun z : ℂ ↦
          t * ({z : ℂ | R < ‖z‖}.indicator
            (fun w ↦ ginibreBasis N m₁.1 w * starRingEnd ℂ (ginibreBasis N m₂.1 w)) z) +
          {z : ℂ | ‖z‖ < R}.indicator
            (fun w ↦ ginibreBasis N m₁.1 w * starRingEnd ℂ (ginibreBasis N m₂.1 w)) z := by
      ext z
      dsimp [H]
      by_cases h1 : R < ‖z‖
      · have h2 : ¬(‖z‖ < R) := not_lt.mpr h1.le
        simp [h1, h2]
        ring
      · by_cases h2 : ‖z‖ < R <;> simp [h1, h2]
    have hint1 : Integrable (fun z : ℂ ↦
        t * ({z : ℂ | R < ‖z‖}.indicator
          (fun w ↦ ginibreBasis N m₁.1 w * starRingEnd ℂ (ginibreBasis N m₂.1 w)) z)) :=
      ((integrable_ginibreBasis_mul_conj hN m₁.1 m₂.1).indicator
        (measurableSet_lt measurable_const continuous_norm.measurable)).const_mul t
    have hint2 : Integrable (fun z : ℂ ↦
        {z : ℂ | ‖z‖ < R}.indicator
          (fun w ↦ ginibreBasis N m₁.1 w * starRingEnd ℂ (ginibreBasis N m₂.1 w)) z) :=
      (integrable_ginibreBasis_mul_conj hN m₁.1 m₂.1).indicator
        (measurableSet_lt continuous_norm.measurable measurable_const)
    rw [hsplit, integral_add hint1 hint2, integral_const_mul,
      integral_indicator (measurableSet_lt measurable_const continuous_norm.measurable),
      integral_indicator (measurableSet_lt continuous_norm.measurable measurable_const),
      integral_ginibreBasis_outer_mul_conj hN m₁.1 m₂.1 hR.le,
      integral_ginibreBasis_inner_mul_conj hN m₁.1 m₂.1 hR]
    by_cases hm : m₁ = m₂
    · subst hm; simp [G, q, r]
    · have hne : m₁.1 ≠ m₂.1 := Fin.val_ne_of_ne hm
      simp [G, hm, hne]
  let t1 : ℂ := if isOuter then t else 1
  let g_reg : (Fin k → ℂ) → ℂ := fun x ↦
    (∏ a : Fin k, if reg (x a) then t1 else 0) * f x
  have hg_meas : Measurable g_reg := by
    refine (Finset.measurable_prod _ fun a _ ↦ ?_).mul hf_meas
    exact Measurable.ite (hreg_meas.preimage (measurable_pi_apply a))
      measurable_const measurable_const
  have hg_bound : ∃ C : ℝ, ∀ x, ‖g_reg x‖ ≤ C := by
    refine ⟨‖t1‖ ^ k * max 0 Cf, fun x ↦ ?_⟩
    dsimp [g_reg]
    rw [norm_mul, norm_prod]
    have hp : (∏ a : Fin k, ‖if reg (x a) then t1 else 0‖) ≤ ‖t1‖ ^ k := by
      calc (∏ a : Fin k, ‖if reg (x a) then t1 else 0‖)
          ≤ ∏ _ : Fin k, ‖t1‖ := by
            gcongr with a
            split_ifs <;> simp
        _ = ‖t1‖ ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul hp ((hCf x).trans (le_max_right 0 Cf)) (norm_nonneg _)
      (pow_nonneg (norm_nonneg t1) k)
  have h_sum_ι :
      (∫ lam : Fin N → ℂ, (∏ i : Fin N, H (lam i)) * F lam ∂(ginibreMeasure N)) =
      ∑ ι : Fin k ↪ Fin N,
        ∫ lam : Fin N → ℂ,
          g_reg (lam ∘ ι) * (∏ j ∈ (Finset.univ.image ι)ᶜ, H (lam j)) *
            (ginibreDensity N lam : ℂ) := by
    rw [integral_ginibreMeasure_eq]
    have hcongr : (fun lam : Fin N → ℂ ↦
        ginibreDensity N lam • ((∏ i : Fin N, H (lam i)) * F lam)) =
        fun lam : Fin N → ℂ ↦
          ∑ ι : Fin k ↪ Fin N,
            g_reg (lam ∘ ι) * (∏ j ∈ (Finset.univ.image ι)ᶜ, H (lam j)) *
              (ginibreDensity N lam : ℂ) := by
      ext lam
      rw [Complex.real_smul]
      dsimp [F, g_reg]
      rw [mul_left_comm (ginibreDensity N lam : ℂ), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ι _ ↦ ?_
      have hsplit_i : (∏ i : Fin N, H (lam i)) =
          (∏ i ∈ Finset.univ.image ι, H (lam i)) *
            ∏ j ∈ (Finset.univ.image ι)ᶜ, H (lam j) :=
        (Finset.prod_mul_prod_compl (Finset.univ.image ι) fun i ↦ H (lam i)).symm
      have him_ι : (∏ i ∈ Finset.univ.image ι, H (lam i)) = ∏ a : Fin k, H (lam (ι a)) :=
        Finset.prod_image fun _ _ _ _ h ↦ ι.injective h
      rw [hsplit_i, him_ι]
      have hprod_a : (∏ a : Fin k, H (lam (ι a))) *
          (∏ a : Fin k, if reg (lam (ι a)) then (1 : ℂ) else 0) =
          ∏ a : Fin k, if reg (lam (ι a)) then t1 else 0 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        cases isOuter
        · dsimp [H, reg, t1]
          by_cases h1 : R < ‖lam (ι a)‖
          · have h2 : ¬(‖lam (ι a)‖ < R) := not_lt.mpr h1.le
            simp [h1, h2]
          · by_cases h2 : ‖lam (ι a)‖ < R <;> simp [h1, h2]
        · dsimp [H, reg, t1]
          by_cases h1 : R < ‖lam (ι a)‖
          · simp [h1]
          · by_cases h2 : ‖lam (ι a)‖ < R <;> simp [h1, h2]
      calc ((∏ a : Fin k, H (lam (ι a))) * ∏ j ∈ (Finset.univ.image ι)ᶜ, H (lam j)) *
            ((ginibreDensity N lam : ℂ) *
              ((∏ a : Fin k, if reg (lam (ι a)) then (1 : ℂ) else 0) * f (lam ∘ ι)))
          = (((∏ a : Fin k, H (lam (ι a))) *
              (∏ a : Fin k, if reg (lam (ι a)) then (1 : ℂ) else 0)) * f (lam ∘ ι)) *
              (∏ j ∈ (Finset.univ.image ι)ᶜ, H (lam j)) * (ginibreDensity N lam : ℂ) := by ring
        _ = ((∏ a : Fin k, if reg (lam (ι a)) then t1 else 0) * f (lam ∘ ι)) *
              (∏ j ∈ (Finset.univ.image ι)ᶜ, H (lam j)) * (ginibreDensity N lam : ℂ) := by
            rw [hprod_a]
    have hint_ι : ∀ ι : Fin k ↪ Fin N,
        Integrable (fun lam : Fin N → ℂ ↦
          g_reg (lam ∘ ι) * (∏ j ∈ (Finset.univ.image ι)ᶜ, H (lam j)) *
            (ginibreDensity N lam : ℂ)) := by
      intro ι
      obtain ⟨Cg, hCg⟩ := hg_bound
      have hm1 : Measurable (fun lam : Fin N → ℂ ↦ g_reg (lam ∘ ι)) :=
        hg_meas.comp (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (ι a))
      have hm2 : Measurable (fun lam : Fin N → ℂ ↦ ∏ j ∈ (Finset.univ.image ι)ᶜ, H (lam j)) :=
        Finset.measurable_prod _ fun j _ ↦ hH_meas.comp (measurable_pi_apply j)
      have hb : ∀ lam : Fin N → ℂ,
          ‖g_reg (lam ∘ ι) * ∏ j ∈ (Finset.univ.image ι)ᶜ, H (lam j)‖ ≤
            max 0 Cg * (max ‖t‖ 1) ^ N := fun lam ↦ by
        rw [norm_mul, norm_prod]
        have hp : (∏ j ∈ (Finset.univ.image ι)ᶜ, ‖H (lam j)‖) ≤ (max ‖t‖ 1) ^ N := by
          calc (∏ j ∈ (Finset.univ.image ι)ᶜ, ‖H (lam j)‖)
              ≤ ∏ _ ∈ (Finset.univ.image ι)ᶜ, max ‖t‖ 1 := by
                gcongr with j
                dsimp [H]
                split_ifs
                · exact le_max_left _ _
                · exact (norm_one (α := ℂ)).le.trans (le_max_right _ _)
                · simp
            _ = (max ‖t‖ 1) ^ (Finset.univ.image ι)ᶜ.card := Finset.prod_const _
            _ ≤ (max ‖t‖ 1) ^ N :=
                pow_le_pow_right₀ (le_max_right ‖t‖ 1)
                  ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
        exact mul_le_mul ((hCg _).trans (le_max_right 0 Cg)) hp
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (le_max_left 0 Cg)
      exact ((integrable_ginibreDensity hN).ofReal).bdd_mul (hm1.mul hm2).aestronglyMeasurable
        (Filter.Eventually.of_forall hb)
    rw [hcongr, integral_finsetSum _ fun ι _ ↦ hint_ι ι]
  let w_mode : Fin N → ℂ := fun j ↦ if isOuter then q j else r j
  let mode : ℕ → ℂ → ℂ := fun j z ↦
    if isOuter then ginibreOuterMode N j R z else ginibreInnerMode N j R z
  have hterm_ι : ∀ ι : Fin k ↪ Fin N,
      (∫ lam : Fin N → ℂ,
        g_reg (lam ∘ ι) * (∏ j ∈ (Finset.univ.image ι)ᶜ, H (lam j)) *
          (ginibreDensity N lam : ℂ)) =
      (((N.factorial : ℝ)⁻¹ * ((N - k).factorial : ℝ) : ℝ) : ℂ) *
        ∑ S : SubsetOfCard N k,
          (∏ j ∈ Finset.univ \ S.1, (t * q j + r j)) *
            (t1 ^ k * (∏ j ∈ S.1, w_mode j) *
              detSumExpectation MeasureTheory.volume (subsetRegionKernel N R isOuter S.1) f) := by
    intro ι
    rw [integral_emb_prod_compl_ginibreDensity hN ι hg_meas hg_bound H hH_meas hH_bound G hG_eq
      (fun m₁ m₂ ↦ by simp [G])]
    congr 1
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hGdiag : (∏ j ∈ Finset.univ \ S.1, G j j) = ∏ j ∈ Finset.univ \ S.1, (t * q j + r j) :=
      Finset.prod_congr rfl fun j _ ↦ by simp [G]
    rw [hGdiag]
    congr 1
    rw [detSumExpectation_def, MeasureTheory.volume_pi]
    have hdet_int : ∀ x : Fin k → ℂ,
        g_reg x *
          (Matrix.of fun a b : Fin k ↦
            ∑ j ∈ S.1, ginibreBasis N j.1 (x a) *
              starRingEnd ℂ (ginibreBasis N j.1 (x b))).det =
        t1 ^ k * (∏ j ∈ S.1, w_mode j) *
          (f x * detCorrelation (subsetRegionKernel N R isOuter S.1) x) := by
      intro x
      by_cases hx : ∀ a : Fin k, reg (x a)
      · have hp_t : (∏ a : Fin k, if reg (x a) then t1 else 0) = t1 ^ k := by
          have hc : (∏ a : Fin k, if reg (x a) then t1 else 0) = ∏ _ : Fin k, t1 :=
            Finset.prod_congr rfl fun a _ ↦ by simp [hx a]
          rw [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hsub_mat :
            (Matrix.of fun a b : Fin k ↦
              ∑ j ∈ S.1, ginibreBasis N j.1 (x a) *
                starRingEnd ℂ (ginibreBasis N j.1 (x b))) =
            Matrix.of fun a b : Fin k ↦
              ∑ j ∈ S.1, w_mode j * mode j.1 (x a) * starRingEnd ℂ (mode j.1 (x b)) := by
          ext a b
          simp only [Matrix.of_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          cases isOuter
          · have h1Q_pos : 0 < 1 - Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2) :=
              sub_pos.mpr (Real.regularizedUpperGamma_lt_one (by positivity) (by positivity))
            dsimp [w_mode, mode, r]
            rw [ginibreInnerMode_eq_smul_ginibreBasis hN j.1 hR,
              ginibreInnerMode_eq_smul_ginibreBasis hN j.1 hR, map_mul, Complex.conj_ofReal]
            have hsq :
                Complex.ofReal (1 - Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2)) *
                  (Complex.ofReal
                    (Real.sqrt (1 - Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2)))⁻¹ *
                    ginibreBasis N j.1 (x a)) *
                  (Complex.ofReal
                    (Real.sqrt (1 - Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2)))⁻¹ *
                    starRingEnd ℂ (ginibreBasis N j.1 (x b))) =
                Complex.ofReal
                  ((1 - Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2)) *
                    ((Real.sqrt (1 - Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2)))⁻¹ *
                      (Real.sqrt (1 - Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2)))⁻¹)) *
                  (ginibreBasis N j.1 (x a) * starRingEnd ℂ (ginibreBasis N j.1 (x b))) := by
              rw [Complex.ofReal_mul, Complex.ofReal_mul]; ring
            rw [hsq, ← mul_inv, Real.mul_self_sqrt h1Q_pos.le, mul_inv_cancel₀ h1Q_pos.ne',
              Complex.ofReal_one, one_mul]
          · have hQ_pos : 0 < Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2) :=
              Real.regularizedUpperGamma_pos (by positivity) _
            dsimp [w_mode, mode, q]
            rw [ginibreOuterMode_eq_smul_ginibreBasis hN j.1 hR,
              ginibreOuterMode_eq_smul_ginibreBasis hN j.1 hR, map_mul, Complex.conj_ofReal]
            have hsq :
                Complex.ofReal (Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2)) *
                  (Complex.ofReal
                    (Real.sqrt (Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2)))⁻¹ *
                    ginibreBasis N j.1 (x a)) *
                  (Complex.ofReal
                    (Real.sqrt (Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2)))⁻¹ *
                    starRingEnd ℂ (ginibreBasis N j.1 (x b))) =
                Complex.ofReal
                  (Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2) *
                    ((Real.sqrt (Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2)))⁻¹ *
                      (Real.sqrt (Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2)))⁻¹)) *
                  (ginibreBasis N j.1 (x a) * starRingEnd ℂ (ginibreBasis N j.1 (x b))) := by
              rw [Complex.ofReal_mul, Complex.ofReal_mul]; ring
            rw [hsq, ← mul_inv, Real.mul_self_sqrt hQ_pos.le, mul_inv_cancel₀ hQ_pos.ne',
              Complex.ofReal_one, one_mul]
        have hker_mat :
            (Matrix.of fun a b : Fin k ↦ subsetRegionKernel N R isOuter S.1 (x a) (x b)) =
            Matrix.of fun a b : Fin k ↦
              ∑ j ∈ S.1, mode j.1 (x a) * starRingEnd ℂ (mode j.1 (x b)) := by
          ext a b
          have hxa : reg (x a) := hx a
          have hxb : reg (x b) := hx b
          dsimp [reg] at hxa hxb
          cases isOuter <;> simp at hxa hxb <;>
            simp [subsetRegionKernel_eq, mode, hxa, hxb]
        have hmat :
            (Matrix.of fun a b : Fin k ↦
              ∑ j ∈ S.1, ginibreBasis N j.1 (x a) *
                starRingEnd ℂ (ginibreBasis N j.1 (x b))).det =
            (∏ j ∈ S.1, w_mode j) * detCorrelation (subsetRegionKernel N R isOuter S.1) x := by
          rw [detCorrelation_def, detKernelMatrix_def, hsub_mat, hker_mat]
          exact det_weighted_rankOne_card_eq S w_mode
            (fun a j ↦ mode j.1 (x a)) (fun b j ↦ starRingEnd ℂ (mode j.1 (x b)))
        dsimp [g_reg]
        rw [hp_t, hmat]; ring
      · push Not at hx
        obtain ⟨a₀, ha₀⟩ := hx
        have hp0 : (∏ a : Fin k, if reg (x a) then t1 else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀])
        have hdet0 : detCorrelation (subsetRegionKernel N R isOuter S.1) x = 0 := by
          rw [detCorrelation_def, detKernelMatrix_def]
          refine Matrix.det_eq_zero_of_row_eq_zero a₀ fun b ↦ ?_
          dsimp [reg] at ha₀
          cases isOuter <;> simp at ha₀ <;>
            simp [subsetRegionKernel_eq, ha₀]
        dsimp [g_reg]
        rw [hp0, zero_mul, zero_mul, hdet0, mul_zero, mul_zero]
    simp_rw [hdet_int, integral_const_mul]
  rw [h_sum_ι]
  simp_rw [hterm_ι]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_comm (Fintype.card (Fin k ↪ Fin N) : ℂ), choose_mul_factorial_cancel hk, one_mul]
  have h_finset_sum :
      (∑ S : SubsetOfCard N k,
        (∏ j ∈ Finset.univ \ S.1, (t * q j + r j)) *
          (t1 ^ k * (∏ j ∈ S.1, w_mode j) *
            detSumExpectation MeasureTheory.volume (subsetRegionKernel N R isOuter S.1) f)) =
      ∑ U : Finset (Fin N),
        t ^ U.card * (Complex.ofReal (subsetWeight N R U) *
          ∑ S : SubsetOfCard N k,
            if S.1 ⊆ (if isOuter then U else Finset.univ \ U) then
              detSumExpectation MeasureTheory.volume (subsetRegionKernel N R isOuter S.1) f
            else 0) := by
    cases isOuter
    · have h_exp :
          (∑ S : SubsetOfCard N k,
            (∏ j ∈ Finset.univ \ S.1, (t * q j + r j)) *
              (t1 ^ k * (∏ j ∈ S.1, w_mode j) *
                detSumExpectation MeasureTheory.volume (subsetRegionKernel N R false S.1) f)) =
          ∑ S : SubsetOfCard N k,
            ∑ T ∈ (Finset.univ \ S.1).powerset,
              t ^ T.card * (Complex.ofReal (subsetWeight N R T) *
                detSumExpectation MeasureTheory.volume (subsetRegionKernel N R false S.1) f) := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.prod_add, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hT_sub : T ⊆ Finset.univ \ S.1 := Finset.mem_powerset.mp hT
        have hdisj : Disjoint S.1 T := (Finset.subset_sdiff.mp hT_sub).2.symm
        have hcomp_eq : Finset.univ \ T = S.1 ∪ ((Finset.univ \ S.1) \ T) := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
          by_cases hjS : j ∈ S.1
          · have hjT : j ∉ T := Finset.disjoint_left.mp hdisj hjS
            simp [hjS, hjT]
          · simp [hjS]
        have hprod_t : (∏ j ∈ T, t * q j) = t ^ T.card * ∏ j ∈ T, q j := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
        have hprod_r :
            (∏ j ∈ S.1, r j) * (∏ j ∈ (Finset.univ \ S.1) \ T, r j) =
            ∏ j ∈ Finset.univ \ T, r j := by
          have hdisj_sr : Disjoint S.1 ((Finset.univ \ S.1) \ T) :=
            Finset.disjoint_left.mpr fun j hjS hjT ↦
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hjT).1).2 hjS
          rw [← Finset.prod_union hdisj_sr, ← hcomp_eq]
        have hw_eq :
            Complex.ofReal (subsetWeight N R T) =
              (∏ j ∈ T, q j) * ∏ j ∈ Finset.univ \ T, r j := by
          rw [subsetWeight_def, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]
        dsimp [t1, w_mode]
        rw [one_pow, one_mul, hprod_t, hw_eq, ← hprod_r]
        ring
      have h_exp_univ :
          (∑ S : SubsetOfCard N k,
            (∏ j ∈ Finset.univ \ S.1, (t * q j + r j)) *
              (t1 ^ k * (∏ j ∈ S.1, w_mode j) *
                detSumExpectation MeasureTheory.volume (subsetRegionKernel N R false S.1) f)) =
          ∑ S : SubsetOfCard N k,
            ∑ T : Finset (Fin N),
              if T ⊆ Finset.univ \ S.1 then
                t ^ T.card * (Complex.ofReal (subsetWeight N R T) *
                  detSumExpectation MeasureTheory.volume (subsetRegionKernel N R false S.1) f)
              else 0 := by
        rw [h_exp]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext T
        simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [h_exp_univ, Finset.sum_comm]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hSU : S.1 ⊆ Finset.univ \ U
      · have hTU : U ⊆ Finset.univ \ S.1 := by
          intro j hj
          exact Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ j, fun hjS ↦ (Finset.mem_sdiff.mp (hSU hjS)).2 hj⟩
        simp only [Bool.false_eq_true, ↓reduceIte, hSU, hTU]
      · have hTU : ¬(U ⊆ Finset.univ \ S.1) := by
          intro hUS
          exact hSU (fun j hj ↦ Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ j, fun hjU ↦ (Finset.mem_sdiff.mp (hUS hjU)).2 hj⟩)
        simp only [Bool.false_eq_true, ↓reduceIte, hSU, hTU, mul_zero]
    · have h_exp :
          (∑ S : SubsetOfCard N k,
            (∏ j ∈ Finset.univ \ S.1, (t * q j + r j)) *
              (t1 ^ k * (∏ j ∈ S.1, w_mode j) *
                detSumExpectation MeasureTheory.volume (subsetRegionKernel N R true S.1) f)) =
          ∑ S : SubsetOfCard N k,
            ∑ T ∈ (Finset.univ \ S.1).powerset,
              t ^ (S.1 ∪ T).card * (Complex.ofReal (subsetWeight N R (S.1 ∪ T)) *
                detSumExpectation MeasureTheory.volume (subsetRegionKernel N R true S.1) f) := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.prod_add, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hT_sub : T ⊆ Finset.univ \ S.1 := Finset.mem_powerset.mp hT
        have hdisj : Disjoint S.1 T := (Finset.subset_sdiff.mp hT_sub).2.symm
        have hcard_u : (S.1 ∪ T).card = k + T.card := by
          rw [Finset.card_union_of_disjoint hdisj, S.2]
        have hcomp_eq : Finset.univ \ (S.1 ∪ T) = (Finset.univ \ S.1) \ T := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
          tauto
        have hprod_t : (∏ j ∈ T, t * q j) = t ^ T.card * ∏ j ∈ T, q j := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
        have hprod_q :
            (∏ j ∈ S.1, q j) * (∏ j ∈ T, q j) = ∏ j ∈ S.1 ∪ T, q j :=
          (Finset.prod_union hdisj).symm
        have hw_eq :
            Complex.ofReal (subsetWeight N R (S.1 ∪ T)) =
              (∏ j ∈ S.1 ∪ T, q j) * ∏ j ∈ Finset.univ \ (S.1 ∪ T), r j := by
          rw [subsetWeight_def, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]
        dsimp [t1, w_mode]
        rw [hcard_u, pow_add, hprod_t, hw_eq, ← hprod_q, hcomp_eq]
        ring
      rw [h_exp]
      have h_swap :
          (∑ U : Finset (Fin N),
            t ^ U.card * (Complex.ofReal (subsetWeight N R U) *
              ∑ S : SubsetOfCard N k,
                if S.1 ⊆ (if true = true then U else Finset.univ \ U) then
                  detSumExpectation MeasureTheory.volume (subsetRegionKernel N R true S.1) f
                else 0)) =
          ∑ S : SubsetOfCard N k,
            ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin N) ↦ S.1 ⊆ U),
              t ^ U.card * (Complex.ofReal (subsetWeight N R U) *
                detSumExpectation MeasureTheory.volume (subsetRegionKernel N R true S.1) f) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        by_cases hSU : S.1 ⊆ U
        · simp only [↓reduceIte, hSU]
        · simp only [↓reduceIte, hSU, mul_zero]
      rw [h_swap]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      refine Finset.sum_nbij'
        (fun T : Finset (Fin N) ↦ S.1 ∪ T)
        (fun U : Finset (Fin N) ↦ U \ S.1)
        (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩)
        (fun U _ ↦ Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)))
        (fun T hT ↦ by
          have hdisj : Disjoint S.1 T :=
            (Finset.subset_sdiff.mp (Finset.mem_powerset.mp hT)).2.symm
          exact Finset.union_sdiff_cancel_left hdisj)
        (fun U hU ↦ Finset.union_sdiff_of_subset (Finset.mem_filter.mp hU).2)
        (fun _ _ ↦ rfl)
  rw [h_finset_sum, sum_finset_eq_sum_range_subsetOfCard]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hUcard : ∀ U : SubsetOfCard N m, t ^ U.1.card = t ^ m := fun U ↦ by rw [U.2]
  simp_rw [hUcard, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  congr 1
  cases isOuter
  · simpa [subsetRegionKernel_false_compl] using
      sum_subset_detSumExpectation_eq hN hk hR false (Finset.univ \ U.1) hf_meas ⟨Cf, hCf⟩
  · simpa [subsetRegionKernel_true] using
      sum_subset_detSumExpectation_eq hN hk hR true U.1 hf_meas ⟨Cf, hCf⟩

/-- Proposition 2.2 (`conditioned mixture`, Equations 2.5–2.6 of `arXiv:2511.12654`):
for $0 < N$, $m \le N$, $k \le m$, $R > 0$, and any bounded measurable
$f : (\mathrm{Fin}\,k \to \mathbb{C}) \to \mathbb{C}$, the `k`-tuple outer expectation
conditioned on $\#\{\lambda : |\lambda| > R\} = m$ is the mixture over $S \subseteq \{0,\dots,N-1\}$
with $\#S = m$ of determinantal point processes with kernel `ginibreOuterSubsetKernel N R S` and
weights $P_S = \mathrm{condSubsetWeight}\,N\,m\,R\,S$. -/
theorem ginibre_outer_conditioned_mixture {N m k : ℕ} (hN : 0 < N) (hm : m ≤ N) (hk : k ≤ m)
    {R : ℝ} (hR : 0 < R) {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f)
    (hf_bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    condGinibreOuterSumExp N m k R f =
      ∑ S : SubsetOfCard N m,
        Complex.ofReal (condSubsetWeight N m R S) *
          detSumExpectation MeasureTheory.volume (ginibreOuterSubsetKernel N R S.1) f := by
  have hkN : k ≤ N := hk.trans hm
  have hcoeff := polynomial_coeff_eq_of_eval_eq
    (fun r ↦ ∫ lam in outerCountEvent N R r,
      (∑ ι : Fin k ↪ Fin N,
        (∏ a : Fin k, if R < ‖lam (ι a)‖ then (1 : ℂ) else 0) * f (lam ∘ ι))
      ∂(ginibreMeasure N))
    (fun r ↦ ∑ U : SubsetOfCard N r,
      Complex.ofReal (subsetWeight N R U.1) *
        detSumExpectation MeasureTheory.volume (ginibreOuterSubsetKernel N R U.1) f)
    (fun t ↦ by
      simpa using unified_poly_generating_identity hN hkN hR true hf_meas hf_bound t) hm
  rw [condGinibreOuterSumExp_def, hcoeff, Finset.mul_sum]
  have hprob_eq : ginibreProbOuterCount N R m =
      ∑ U : SubsetOfCard N m, subsetWeight N R U.1 :=
    prob_outerCountEvent_eq_sum_subsetWeight hN hR m
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← mul_assoc, ← Complex.ofReal_mul, condSubsetWeight_def, hprob_eq, div_eq_inv_mul]

/-- Normalized `k`-subset version of Proposition 2.2. -/
theorem ginibre_outer_conditioned_subset_mixture {N m k : ℕ} (hN : 0 < N) (hm : m ≤ N) (hk : k ≤ m)
    {R : ℝ} (hR : 0 < R) {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f)
    (hf_bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    condGinibreOuterSubsetExp N m k R f =
      ∑ S : SubsetOfCard N m,
        Complex.ofReal (condSubsetWeight N m R S) *
          detSubsetExpectation MeasureTheory.volume (ginibreOuterSubsetKernel N R S.1) m f := by
  rw [condGinibreOuterSubsetExp_def,
    ginibre_outer_conditioned_mixture hN hm hk hR hf_meas hf_bound, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [detSubsetExpectation_def]
  ring

/-- Proposition 2.3 (`conditioned mixture inner`, Equations 2.7–2.8 of `arXiv:2511.12654`):
for $0 < N$, $m \le N$, $k \le N - m$, $R > 0$, and any bounded measurable
$f : (\mathrm{Fin}\,k \to \mathbb{C}) \to \mathbb{C}$, the `k`-tuple inner expectation
conditioned on $\#\{\lambda : |\lambda| > R\} = m$ is the mixture over $S \subseteq \{0,\dots,N-1\}$
with $\#S = m$ of determinantal point processes with kernel `ginibreInnerSubsetKernel N R S` and
weights $P_S = \mathrm{condSubsetWeight}\,N\,m\,R\,S$. -/
theorem ginibre_inner_conditioned_mixture {N m k : ℕ} (hN : 0 < N) (hm : m ≤ N)
    (hk : k ≤ N - m) {R : ℝ} (hR : 0 < R) {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f)
    (hf_bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    condGinibreInnerSumExp N m k R f =
      ∑ S : SubsetOfCard N m,
        Complex.ofReal (condSubsetWeight N m R S) *
          detSumExpectation MeasureTheory.volume (ginibreInnerSubsetKernel N R S.1) f := by
  have hkN : k ≤ N := hk.trans (Nat.sub_le N m)
  have hcoeff := polynomial_coeff_eq_of_eval_eq
    (fun r ↦ ∫ lam in outerCountEvent N R r,
      (∑ ι : Fin k ↪ Fin N,
        (∏ a : Fin k, if ‖lam (ι a)‖ < R then (1 : ℂ) else 0) * f (lam ∘ ι))
      ∂(ginibreMeasure N))
    (fun r ↦ ∑ U : SubsetOfCard N r,
      Complex.ofReal (subsetWeight N R U.1) *
        detSumExpectation MeasureTheory.volume (ginibreInnerSubsetKernel N R U.1) f)
    (fun t ↦ by
      simpa using unified_poly_generating_identity hN hkN hR false hf_meas hf_bound t) hm
  rw [condGinibreInnerSumExp_def, hcoeff, Finset.mul_sum]
  have hprob_eq : ginibreProbOuterCount N R m =
      ∑ U : SubsetOfCard N m, subsetWeight N R U.1 :=
    prob_outerCountEvent_eq_sum_subsetWeight hN hR m
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← mul_assoc, ← Complex.ofReal_mul, condSubsetWeight_def, hprob_eq, div_eq_inv_mul]

/-- Normalized `k`-subset version of Proposition 2.3. -/
theorem ginibre_inner_conditioned_subset_mixture {N m k : ℕ} (hN : 0 < N) (hm : m ≤ N)
    (hk : k ≤ N - m) {R : ℝ} (hR : 0 < R) {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f)
    (hf_bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    condGinibreInnerSubsetExp N m k R f =
      ∑ S : SubsetOfCard N m,
        Complex.ofReal (condSubsetWeight N m R S) *
          detSubsetExpectation MeasureTheory.volume (ginibreInnerSubsetKernel N R S.1)
            (N - m) f := by
  rw [condGinibreInnerSubsetExp_def,
    ginibre_inner_conditioned_mixture hN hm hk hR hf_meas hf_bound, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [detSubsetExpectation_def]
  ring

end

end Papers.arxiv_2511_12654
