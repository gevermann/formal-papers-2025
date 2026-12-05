module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, Pauliina Ilmonen, Lauri
   Viitasaari, "Characterization of continuous stationary fields as generalized
   Ornstein-Uhlenbeck fields via multi-parameter Langevin equation and multiple
   Riemann-Stieltjes integration", arXiv:2511.11110, https://arxiv.org/abs/2511.11110. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11110.LangevinGTheta

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverse Transformation `𝓜_Θ⁻¹` (`Lemma 4.1`)

This module proves `Lemma 4.1` of `versio6.tex` under standard Lean axioms:
for `Θ ∈ (0, ∞)^N` and any `G ∈ 𝓖_Θ` on a finite measure space, the improper exponential
Riemann-Stieltjes integral `Y = 𝓜_Θ⁻¹ G` is unconditionally `Θ`-self-similar
(`mThetaInv_isSelfSimilar`), satisfies the multiple Riemann-Stieltjes differential identity
`dY(e^t) = exp(Θ · t) dG(t)` whenever a continuous-path integral exists
(`mThetaInv_ae_rsIntegral_eq`), and unconditionally admits such a continuous modification in
dimension `N = 1` (`MemGTheta.hasContImproperExpRSIntegral_dimOne`,
`mThetaInv_hasAEContinuousPosPaths_dimOne`, `mThetaInv_ae_rsIntegral_eq_dimOne`).

## Main declarations

* `Papers.arxiv_2511_11110.IsImproperExpRSIntegral.isSelfSimilar` and
  `Papers.arxiv_2511_11110.mThetaInv_isSelfSimilar`: `Lemma 4.1(a)` — unconditional
  `Θ`-self-similarity of the improper exponential RS integral `𝓜_Θ⁻¹ G`.
* `Papers.arxiv_2511_11110.continuous_rsIntegral_exp_linear_right` and
  `Papers.arxiv_2511_11110.rsIntegral_expRSApprox_det`: deterministic continuity and
  Riemann-Stieltjes differential identity for `x ↦ ∫_a^x exp(Θ · r) dG(r)`.
* `Papers.arxiv_2511_11110.IsImproperExpRSIntegral.ae_rsIntegral_eq` and
  `Papers.arxiv_2511_11110.mThetaInv_ae_rsIntegral_eq`: `Lemma 4.1(b)` — pathwise global
  multiple RS differential identity `dY(e^t) = exp(Θ · t) dG(t)` under a.e. path continuity.
* `Papers.arxiv_2511_11110.MemGTheta.hasContImproperExpRSIntegral_dimOne`,
  `Papers.arxiv_2511_11110.mThetaInv_hasAEContinuousPosPaths_dimOne`, and
  `Papers.arxiv_2511_11110.mThetaInv_ae_rsIntegral_eq_dimOne`: unconditional `N = 1` continuous
  modification and pathwise RS differential identity for `G ∈ 𝓖_Θ`.

## Source correspondence

* Lemma 4.1 (`\label{lemma:Y}`, `versio6.tex`, lines 1040–1110):
  `IsImproperExpRSIntegral.isSelfSimilar`, `mThetaInv_isSelfSimilar`,
  `IsImproperExpRSIntegral.ae_rsIntegral_eq`, `mThetaInv_ae_rsIntegral_eq`,
  `MemGTheta.hasContImproperExpRSIntegral_dimOne`, `mThetaInv_hasAEContinuousPosPaths_dimOne`,
  `mThetaInv_ae_rsIntegral_eq_dimOne`.

## Formalization notes

* **Path continuity of the improper exponential integral (`Lemma 4.1(b)`,
  `versio6.tex:1040–1110`)**: `Definition 2.26` (`IsImproperExpRSIntegral`) defines `𝓜_Θ⁻¹ G` as
  a limit in `P`-measure, which determines marginal laws and hence gives Lemma 4.1(a)
  (`IsImproperExpRSIntegral.isSelfSimilar`, `mThetaInv_isSelfSimilar`) unconditionally. Pathwise
  Riemann-Stieltjes integration against `t ↦ Y (expPos t) ω` in Lemma 4.1(b) requires sample-path
  continuity of `Y`; `IsImproperExpRSIntegral.ae_rsIntegral_eq` therefore takes explicit
  `HasAEContinuousPosPaths Y P`, and `mThetaInv_ae_rsIntegral_eq` takes
  `HasContImproperExpRSIntegral Θ G P`. In dimension `N = 1`, a continuous modification always
  exists (`MemGTheta.hasContImproperExpRSIntegral_dimOne`), yielding
  `mThetaInv_hasAEContinuousPosPaths_dimOne` and `mThetaInv_ae_rsIntegral_eq_dimOne`
  unconditionally; see `Papers/arxiv_2511_11110/README.md` (`## Formalization Notes`).
* **Lower-order mixed partial regularity (`Lemma 4.1(b)`, `versio6.tex:1046`)**: The source
  assumes only continuity of `g_t` for `∫ g(r) dY(e^r) = ∫ g(r) exp(Θ · r) dG(r)`
  (`IsImproperExpRSIntegral.ae_rsIntegral_eq`, `mThetaInv_ae_rsIntegral_eq`, and
  `rsIntegral_expRSApprox_det`). Lean strengthens this to `HasContMixedPartialsOn Finset.univ g`;
  see `not_exists_hasOrientedRSIntegral_expRSApprox_det_oscillatory` in
  `MixedRegularityErrata.lean` and `Papers/arxiv_2511_11110/README.md` (`## Formalization Notes`).
-/

open MeasureTheory Set Filter
open scoped Topology

public section

namespace Papers.arxiv_2511_11110

section MThetaInverse

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem continuous_finset_sum_aux {ι X : Type*} [TopologicalSpace X] (I : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ I, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ I, f i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a I ha ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a I, f i x) = fun x ↦ f a x + ∑ i ∈ I, f i x :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a I)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem map_rsIntegral_exp_linear_shift [NeZero N] [IsFiniteMeasure P]
    {k : ℕ} (Θ : Fin N → ℝ) {G : (Fin N → ℝ) → Ω → ℝ}
    (hstat : HasStationaryIncrements G P) (hGcont : HasAEContinuousPaths G P)
    (a b : Fin k → Fin N → ℝ) (h : Fin N → ℝ) :
    P.map (fun ω j ↦
        rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) (a j + h) (b j + h)) =
      P.map (fun ω j ↦
        Real.exp (∑ i, Θ i * h i) *
          rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) (a j) (b j)) := by
  let c : ℝ := Real.exp (∑ i, Θ i * h i)
  let U : ℕ → Ω → Fin k → ℝ := fun K ω j ↦
    c * uniformOrientedRSSum (fun r ↦ Real.exp (∑ i, Θ i * r i))
      (fun r ↦ G (r + h) ω) (a j) (b j) K
  let V : ℕ → Ω → Fin k → ℝ := fun K ω j ↦
    c * uniformOrientedRSSum (fun r ↦ Real.exp (∑ i, Θ i * r i))
      (fun r ↦ G r ω) (a j) (b j) K
  have hUV_map : ∀ K : ℕ, P.map (U K) = P.map (V K) := fun K ↦ by
    classical
    let Pj : ∀ j : Fin k, SubGridPartition Finset.univ (a j ⊓ b j) (a j ⊔ b j) :=
      fun j ↦ (uniformGridPartition (a j ⊓ b j) (a j ⊔ b j) (fun _ ↦ inf_le_sup) K).restrict
        Finset.univ
    let cells := Σ j : Fin k, (Pj j).Idx
    let eCell : Fin (Fintype.card cells) ≃ cells := (Fintype.equivFin cells).symm
    let lowVec : Fin (Fintype.card cells) → Fin N → ℝ :=
      fun idx ↦ (Pj (eCell idx).1).cellLower (eCell idx).2 (b (eCell idx).1)
    let upVec : Fin (Fintype.card cells) → Fin N → ℝ :=
      fun idx ↦ (Pj (eCell idx).1).cellUpper (eCell idx).2 (b (eCell idx).1)
    let Φ : (Fin (Fintype.card cells) → ℝ) → (Fin k → ℝ) := fun vec j ↦
      c * (orientationSign Finset.univ (a j) (b j) *
        ∑ cell : (Pj j).Idx,
          Real.exp (∑ i, Θ i * prodTagPoint (Pj j) (b j)
            (fun m q ↦ (Pj j m).lower q) cell i) * vec (eCell.symm ⟨j, cell⟩))
    have hΦ : Measurable Φ := .of_eval fun j ↦
      measurable_const.mul <| measurable_const.mul <|
        Finset.measurable_sum Finset.univ fun _ _ ↦
          measurable_const.mul (measurable_pi_apply _)
    have hstat_K := hstat.map_fin_eq (Fintype.card cells) h lowVec upVec
    have hmeas1 : AEMeasurable
        (fun ω idx ↦ fieldRectIncrement G (lowVec idx + h) (upVec idx + h) ω) P :=
      .of_eval fun idx ↦ aemeasurable_fieldRectIncrement hstat.aemeasurable _ _
    have hmeas2 : AEMeasurable
        (fun ω idx ↦ fieldRectIncrement G (lowVec idx) (upVec idx) ω) P :=
      .of_eval fun idx ↦ aemeasurable_fieldRectIncrement hstat.aemeasurable _ _
    have h1 : U K = Φ ∘ fun ω idx ↦ fieldRectIncrement G (lowVec idx + h) (upVec idx + h) ω := by
      ext ω j
      simp only [U, Φ, Function.comp_apply, uniformOrientedRSSum_def, subProdRSSum_def,
        subRSSum_def]
      congr 2
      refine Finset.sum_congr rfl fun cell _ ↦ ?_
      congr 1
      have hcel : eCell (eCell.symm ⟨j, cell⟩) = ⟨j, cell⟩ := eCell.apply_symm_apply ⟨j, cell⟩
      dsimp only [lowVec, upVec]
      rw [hcel, fieldRectIncrement_apply, subRectIncrement_univ, ← rectIncrement_add_right]
    have h2 : V K = Φ ∘ fun ω idx ↦ fieldRectIncrement G (lowVec idx) (upVec idx) ω := by
      ext ω j
      simp only [V, Φ, Function.comp_apply, uniformOrientedRSSum_def, subProdRSSum_def,
        subRSSum_def]
      congr 2
      refine Finset.sum_congr rfl fun cell _ ↦ ?_
      congr 1
      have hcel : eCell (eCell.symm ⟨j, cell⟩) = ⟨j, cell⟩ := eCell.apply_symm_apply ⟨j, cell⟩
      dsimp only [lowVec, upVec]
      rw [hcel, fieldRectIncrement_apply, subRectIncrement_univ]
    rw [h1, h2, ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hmeas1,
      ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hmeas2, hstat_K]
  have hU_meas : ∀ K, AEMeasurable (U K) P := fun K ↦
    .of_eval fun j ↦ AEMeasurable.const_mul (by
      simp_rw [uniformOrientedRSSum_def, subProdRSSum_def, subRSSum_def]
      refine AEMeasurable.const_mul ?_ _
      refine Finset.aemeasurable_fun_sum Finset.univ fun _ _ ↦ AEMeasurable.const_mul ?_ _
      simp_rw [subRectIncrement_def]
      exact Finset.aemeasurable_fun_sum _ fun _ _ ↦ (hstat.aemeasurable _).const_mul _) c
  have hV_meas : ∀ K, AEMeasurable (V K) P := fun K ↦
    .of_eval fun j ↦ AEMeasurable.const_mul (by
      simp_rw [uniformOrientedRSSum_def, subProdRSSum_def, subRSSum_def]
      refine AEMeasurable.const_mul ?_ _
      refine Finset.aemeasurable_fun_sum Finset.univ fun _ _ ↦ AEMeasurable.const_mul ?_ _
      simp_rw [subRectIncrement_def]
      exact Finset.aemeasurable_fun_sum _ fun _ _ ↦ (hstat.aemeasurable _).const_mul _) c
  have hU_ae : ∀ᵐ ω ∂P, Tendsto (fun K ↦ U K ω) atTop
      (nhds (fun j ↦ rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i))
        (fun r ↦ G r ω) (a j + h) (b j + h))) := by
    filter_upwards [hGcont.ae_continuous] with ω hω
    rw [tendsto_pi_nhds]
    intro j
    obtain ⟨I0, hI0⟩ := exists_hasOrientedRSIntegral_exp_linear Θ
      (hω.comp (continuous_id.add continuous_const)) (a j) (b j)
    have hIc : HasOrientedRSIntegral (fun r ↦ Real.exp (∑ i, Θ i * (r i + h i)))
        (fun r ↦ G (r + h) ω) (a j) (b j) (c * I0) := by
      have hfun : (fun r : Fin N → ℝ ↦ Real.exp (∑ i, Θ i * (r i + h i))) =
          fun r ↦ c * Real.exp (∑ i, Θ i * r i) := by
        ext r; simp only [c, mul_add, Finset.sum_add_distrib, Real.exp_add]; ring
      rw [hfun]; exact hI0.const_mul_left c
    have htr := (hasOrientedRSIntegral_translate_iff
      (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) (a j) (b j) h (c * I0)).mp hIc
    rw [htr.rsIntegral_eq]
    exact (tendsto_uniformOrientedRSSum hI0).const_mul c
  have hV_ae : ∀ᵐ ω ∂P, Tendsto (fun K ↦ V K ω) atTop
      (nhds (fun j ↦ c * rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i))
        (fun r ↦ G r ω) (a j) (b j))) := by
    filter_upwards [hGcont.ae_continuous] with ω hω
    rw [tendsto_pi_nhds]
    intro j
    obtain ⟨I0, hI0⟩ := exists_hasOrientedRSIntegral_exp_linear Θ hω (a j) (b j)
    rw [hI0.rsIntegral_eq]
    exact (tendsto_uniformOrientedRSSum hI0).const_mul c
  exact map_eq_of_ae_tendsto hU_meas hV_meas hU_ae hV_ae hUV_map

private theorem rsIntegral_eq_zero_of_coord_eq [NeZero N] (g f : (Fin N → ℝ) → ℝ)
    {s t : Fin N → ℝ} (h : ∃ j : Fin N, s j = t j) : rsIntegral g f s t = 0 := by
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, NeZero.pos N⟩, Finset.mem_univ _⟩
  obtain ⟨j, hj⟩ := h
  have hdeg : ∃ m ∈ (Finset.univ : Finset (Fin N)), (s ⊓ t) m = (s ⊔ t) m :=
    ⟨j, Finset.mem_univ j, by simp [hj]⟩
  have hzero : HasOrientedRSIntegral g f s t 0 := by
    rw [hasOrientedRSIntegral_def, hasOrientedSubRSIntegral_of_nonempty_iff huniv, mul_zero]
    exact (hasSubRestrictedRSIntegral_of_eq_iff huniv (fun _ _ ↦ inf_le_sup) hdeg).mpr rfl
  exact hzero.rsIntegral_eq

/-! ### Lemma 4.1(a): Self-similarity of `𝓜_Θ⁻¹ G` -/

/-- For `Θ ∈ (0, ∞)^N` and `G ∈ 𝓖_Θ` on a finite measure space, any improper exponential
Riemann-Stieltjes integral `Y` of `G` is `Θ`-self-similar. -/
theorem IsImproperExpRSIntegral.isSelfSimilar [IsFiniteMeasure P] {Θ : Fin N → ℝ}
    (hΘ : IsPosParam Θ) {G : (Fin N → ℝ) → Ω → ℝ} {Y : PosOrthant N → Ω → ℝ}
    (hstat : HasStationaryIncrements G P) (hGcont : HasAEContinuousPaths G P)
    (hY : IsImproperExpRSIntegral Θ G Y P) :
    IsSelfSimilarField Θ Y P := by
  have hY_meas : ∀ y, AEMeasurable (Y y) P := hY.aemeasurable
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [isSelfSimilarField_def]
    refine ⟨hY_meas, fun s I ↦ ?_⟩
    have hs0 : s = 0 := Subsingleton.elim _ _
    subst hs0; congr 1; ext ω t
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.exp_zero, one_mul, add_zero]
  have : NeZero N := ⟨hN.ne'⟩
  have hshift_lim : ∀ (s t : Fin N → ℝ),
      TendstoInMeasure P
        (fun u ω ↦ rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω)
          (fun i ↦ -u - s i) t) atTop (Y (expPos t)) := by
    intro s t
    let M : ℝ := (Finset.univ.image fun i : Fin N ↦ |s i|).max'
      (Finset.image_nonempty.mpr ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
    have hM_ge : ∀ i : Fin N, |s i| ≤ M := fun i ↦
      Finset.le_max' (Finset.univ.image fun j : Fin N ↦ |s j|) |s i|
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    let U₀ : ℝ := (Finset.univ.image fun i : Fin N ↦ |t i|).max'
      (Finset.image_nonempty.mpr ⟨⟨0, hN⟩, Finset.mem_univ _⟩) + M + 1
    have hU₀_le : ∀ (u : ℝ), U₀ ≤ u → ∀ i : Fin N, -(u + M) ≤ -u - s i ∧ -u - s i ≤ t i :=
      fun u hu i ↦ by
        have ht_le : |t i| ≤ (Finset.univ.image fun j : Fin N ↦ |t j|).max'
            (Finset.image_nonempty.mpr ⟨⟨0, hN⟩, Finset.mem_univ _⟩) :=
          Finset.le_max' (Finset.univ.image fun j : Fin N ↦ |t j|) |t i|
            (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        have hs_abs := abs_le.mp (hM_ge i)
        have ht_abs := abs_le.mp ht_le
        dsimp only [U₀] at hu
        exact ⟨by linarith, by linarith⟩
    have hcorner_zero : ∀ v : Finset (Fin N), v.Nonempty →
        TendstoInMeasure P
          (fun u ω ↦ expRSApprox Θ G (u + M) (coordSplice v (fun i ↦ -u - s i) t) ω)
          atTop 0 := by
      intro v hv
      let h_vec : ℝ → Fin N → ℝ := fun u ↦ coordSplice v (fun _ ↦ -u) 0
      let a' : ℝ → Fin N → ℝ := fun u ↦ coordSplice v (fun _ ↦ -M) (fun _ ↦ -(u + M))
      let b' : Fin N → ℝ := coordSplice v (-s) t
      let c_fac : ℝ → ℝ := fun u ↦ Real.exp (-(∑ i ∈ v, Θ i) * u)
      have hc_eq : ∀ u : ℝ, Real.exp (∑ i, Θ i * h_vec u i) = c_fac u := fun u ↦ by
        congr 1
        have hterm : ∀ i : Fin N, Θ i * h_vec u i = if i ∈ v then -(Θ i * u) else 0 := fun i ↦ by
          by_cases hi : i ∈ v <;> simp [h_vec, hi]
        simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_neg_distrib,
          ← Finset.sum_mul, neg_mul]
      have ha'_add : ∀ u : ℝ, a' u + h_vec u = fun _ ↦ -(u + M) := fun u ↦ by
        ext i; by_cases hi : i ∈ v <;> simp [a', h_vec, hi]
      have hb'_add : ∀ u : ℝ, b' + h_vec u = coordSplice v (fun i ↦ -u - s i) t := fun u ↦ by
        ext i
        by_cases hi : i ∈ v
        · simp [b', h_vec, hi]; ring
        · simp [b', h_vec, hi]
      have hlaw : ∀ u : ℝ,
          P.map (fun ω ↦ expRSApprox Θ G (u + M) (coordSplice v (fun i ↦ -u - s i) t) ω) =
            P.map (fun ω ↦ c_fac u *
              rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) (a' u) b') := by
        intro u
        have hvec := map_rsIntegral_exp_linear_shift (k := 1) Θ hstat hGcont
          (fun _ ↦ a' u) (fun _ ↦ b') (h_vec u)
        have h1 : P.map (fun ω ↦ rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i))
              (fun r ↦ G r ω) (a' u + h_vec u) (b' + h_vec u)) =
            P.map (fun ω ↦ Real.exp (∑ i, Θ i * h_vec u i) *
              rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) (a' u) b') := by
          let π : (Fin 1 → ℝ) → ℝ := fun f ↦ f 0
          have hπ : Measurable π := measurable_pi_apply 0
          have hm1 : AEMeasurable (fun ω (_ : Fin 1) ↦
              rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω)
                (a' u + h_vec u) (b' + h_vec u)) P :=
            .of_eval fun _ ↦ aemeasurable_rsIntegral_exp_linear Θ hGcont _ _
          have hm2 : AEMeasurable (fun ω (_ : Fin 1) ↦
              Real.exp (∑ i, Θ i * h_vec u i) *
                rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) (a' u) b') P :=
            .of_eval fun _ ↦ (aemeasurable_rsIntegral_exp_linear Θ hGcont _ _).const_mul _
          have hcomp := congrArg (Measure.map π) hvec
          rwa [AEMeasurable.map_map_of_aemeasurable hπ.aemeasurable hm1,
            AEMeasurable.map_map_of_aemeasurable hπ.aemeasurable hm2] at hcomp
        simpa only [expRSApprox_def, ha'_add u, hb'_add u, hc_eq u] using h1
      let Z_lim : Ω → ℝ := fun ω ↦
        ∑ w ∈ v.powerset, (-1 : ℝ) ^ w.card * Y (expPos (coordSplice w (fun _ ↦ -M) b')) ω
      have hZ_meas : AEMeasurable Z_lim P :=
        Finset.aemeasurable_fun_sum v.powerset fun w _ ↦ (hY_meas _).const_mul _
      have hmid_lim : TendstoInMeasure P
          (fun u ω ↦ rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) (a' u) b')
          atTop Z_lim := by
        have hsum_lim : TendstoInMeasure P
            (fun u ω ↦ ∑ w ∈ v.powerset,
              (-1 : ℝ) ^ w.card * expRSApprox Θ G (u + M) (coordSplice w (fun _ ↦ -M) b') ω)
            atTop Z_lim := by
          refine tendstoInMeasure_finset_sum v.powerset fun w _ ↦
            tendstoInMeasure_const_mul ((-1 : ℝ) ^ w.card) ?_
          have hbase := hY.tendstoInMeasure (coordSplice w (fun _ ↦ -M) b')
          rw [tendstoInMeasure_iff_norm] at hbase ⊢
          intro ε hε
          exact (hbase ε hε).comp (tendsto_atTop_add_const_right atTop M tendsto_id)
        let U₁ : ℝ := max 0 ((Finset.univ.image fun i : Fin N ↦ |b' i|).max'
          (Finset.image_nonempty.mpr ⟨⟨0, hN⟩, Finset.mem_univ _⟩) + M + 1)
        have hae_eq : ∀ u ≥ U₁,
            (fun ω ↦ rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) (a' u) b')
              =ᵐ[P]
            fun ω ↦ ∑ w ∈ v.powerset,
              (-1 : ℝ) ^ w.card * expRSApprox Θ G (u + M) (coordSplice w (fun _ ↦ -M) b') ω := by
          intro u hu
          have hu0 : 0 ≤ u := (le_max_left _ _).trans hu
          have hu_b : ∀ i : Fin N, -(u + M) ≤ a' u i ∧ a' u i ≤ b' i := fun i ↦ by
            have hb_le : |b' i| ≤ (Finset.univ.image fun j : Fin N ↦ |b' j|).max'
                (Finset.image_nonempty.mpr ⟨⟨0, hN⟩, Finset.mem_univ _⟩) :=
              Finset.le_max' (Finset.univ.image fun j : Fin N ↦ |b' j|) |b' i|
                (Finset.mem_image_of_mem _ (Finset.mem_univ i))
            have hb_abs := abs_le.mp hb_le
            have hu2 : (Finset.univ.image fun j : Fin N ↦ |b' j|).max'
                (Finset.image_nonempty.mpr ⟨⟨0, hN⟩, Finset.mem_univ _⟩) + M + 1 ≤ u :=
              (le_max_right _ _).trans hu
            have hM_nonneg : 0 ≤ M := (abs_nonneg (s ⟨0, hN⟩)).trans (hM_ge ⟨0, hN⟩)
            by_cases hi : i ∈ v
            · have hs_abs := abs_le.mp (hM_ge i)
              simp only [a', b', coordSplice_of_mem _ _ hi, Pi.neg_apply]
              exact ⟨by linarith, by linarith⟩
            · simp only [a', coordSplice_of_notMem _ _ hi]
              exact ⟨le_rfl, by linarith⟩
          filter_upwards [hGcont.ae_continuous] with ω hω
          have htel := rectIncrement_rsIntegral_of_le (g := fun r ↦ Real.exp (∑ i, Θ i * r i))
            (f := fun r ↦ G r ω) (a := fun _ ↦ -(u + M)) (fun i ↦ (hu_b i).1) (fun i ↦ (hu_b i).2)
            fun s' t' _ _ _ ↦ exists_hasOrientedRSIntegral_exp_linear Θ hω s' t'
          rw [← htel, rectIncrement_def]
          have hsub_eq : (∑ w ∈ v.powerset, (-1 : ℝ) ^ w.card *
                expRSApprox Θ G (u + M) (coordSplice w (fun _ ↦ -M) b') ω) =
              ∑ w ∈ v.powerset, (-1 : ℝ) ^ w.card *
                rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω)
                  (fun _ ↦ -(u + M)) (coordSplice w (a' u) b') := by
            refine Finset.sum_congr rfl fun w hw ↦ ?_
            have hwv : w ⊆ v := Finset.mem_powerset.mp hw
            have hsp : coordSplice w (fun _ ↦ -M) b' = coordSplice w (a' u) b' := by
              ext i; by_cases hiw : i ∈ w
              · simp [a', hiw, hwv hiw]
              · simp [hiw]
            rw [expRSApprox_def, hsp]
          rw [hsub_eq]
          symm
          refine Finset.sum_subset (Finset.subset_univ v.powerset) fun w _ hw_not ↦ ?_
          have hnot_sub : ¬ w ⊆ v := fun hsub ↦ hw_not (Finset.mem_powerset.mpr hsub)
          obtain ⟨j, hjw, hjv⟩ := Finset.not_subset.mp hnot_sub
          have hdeg : ∃ j : Fin N, -(u + M) = coordSplice w (a' u) b' j :=
            ⟨j, by simp [a', hjw, hjv]⟩
          rw [rsIntegral_eq_zero_of_coord_eq _ _ hdeg, mul_zero]
        rw [tendstoInMeasure_iff_norm] at hsum_lim ⊢
        intro ε hε
        refine (hsum_lim ε hε).congr' ?_
        filter_upwards [eventually_ge_atTop U₁] with u hu
        refine measure_congr ?_
        filter_upwards [hae_eq u hu] with ω hω
        simp [hω]
      have hc_zero : Tendsto c_fac atTop (nhds 0) := by
        have hpos : 0 < ∑ i ∈ v, Θ i := Finset.sum_pos (fun i _ ↦ hΘ.pos i) hv
        exact Real.tendsto_exp_atBot.comp
          ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hpos)).mpr tendsto_id)
      have hprod_zero := tendstoInMeasure_mul_zero_of_tendsto_zero hc_zero hZ_meas hmid_lim
      rw [tendstoInMeasure_iff_norm] at hprod_zero ⊢
      intro ε hε
      refine (hprod_zero ε hε).congr fun u ↦ ?_
      let S : Set ℝ := {x : ℝ | ε ≤ ‖x‖}
      have hS : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
      have hm1 : AEMeasurable
          (fun ω ↦ expRSApprox Θ G (u + M) (coordSplice v (fun i ↦ -u - s i) t) ω) P :=
        aemeasurable_expRSApprox Θ hGcont (u + M) _
      have hm2 : AEMeasurable (fun ω ↦ c_fac u *
          rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) (a' u) b') P :=
        (aemeasurable_rsIntegral_exp_linear Θ hGcont (a' u) b').const_mul _
      have heqS : P ((fun ω ↦ expRSApprox Θ G (u + M)
            (coordSplice v (fun i ↦ -u - s i) t) ω) ⁻¹' S) =
          P ((fun ω ↦ c_fac u *
            rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) (a' u) b') ⁻¹' S) := by
        rw [← Measure.map_apply_of_aemeasurable hm1 hS,
          ← Measure.map_apply_of_aemeasurable hm2 hS, hlaw u]
      simpa [S, Pi.zero_apply, sub_zero] using heqS.symm
    have hsum_all : TendstoInMeasure P
        (fun u ω ↦ ∑ v : Finset (Fin N), (-1 : ℝ) ^ v.card *
          expRSApprox Θ G (u + M) (coordSplice v (fun i ↦ -u - s i) t) ω)
        atTop (Y (expPos t)) := by
      have h0 : TendstoInMeasure P
          (fun u ω ↦ expRSApprox Θ G (u + M) t ω) atTop (Y (expPos t)) := by
        have hbase := hY.tendstoInMeasure t
        rw [tendstoInMeasure_iff_norm] at hbase ⊢
        intro ε hε
        exact (hbase ε hε).comp (tendsto_atTop_add_const_right atTop M tendsto_id)
      have her : TendstoInMeasure P
          (fun u ω ↦ ∑ v ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅,
            (-1 : ℝ) ^ v.card * expRSApprox Θ G (u + M) (coordSplice v (fun i ↦ -u - s i) t) ω)
          atTop (fun _ ↦ 0) := by
        have h := tendstoInMeasure_finset_sum ((Finset.univ : Finset (Finset (Fin N))).erase ∅)
          (F := fun v u ω ↦ (-1 : ℝ) ^ v.card *
            expRSApprox Θ G (u + M) (coordSplice v (fun i ↦ -u - s i) t) ω)
          (Z := fun _ _ ↦ 0)
          fun v hv ↦ by
            have hv_ne := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hv).1
            simpa using tendstoInMeasure_const_mul ((-1 : ℝ) ^ v.card) (hcorner_zero v hv_ne)
        simpa only [Finset.sum_const_zero] using h
      rw [tendstoInMeasure_iff_norm] at h0 her ⊢
      intro ε hε
      have hhalf : 0 < ε / 2 := half_pos hε
      have hadd : Tendsto (fun u : ℝ ↦
          P {ω | ε / 2 ≤ ‖expRSApprox Θ G (u + M) t ω - Y (expPos t) ω‖} +
            P {ω | ε / 2 ≤ ‖(∑ v ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅,
              (-1 : ℝ) ^ v.card *
                expRSApprox Θ G (u + M) (coordSplice v (fun i ↦ -u - s i) t) ω) - 0‖})
          atTop (nhds 0) := by
        simpa using (h0 (ε / 2) hhalf).add (her (ε / 2) hhalf)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
        (fun _ ↦ zero_le) fun u ↦ le_trans (measure_mono fun ω hω ↦ ?_) (measure_union_le _ _)
      simp only [mem_ofPred_eq, mem_union, sub_zero] at hω ⊢
      have hsplit : (∑ v : Finset (Fin N), (-1 : ℝ) ^ v.card *
            expRSApprox Θ G (u + M) (coordSplice v (fun i ↦ -u - s i) t) ω) - Y (expPos t) ω =
          (expRSApprox Θ G (u + M) t ω - Y (expPos t) ω) +
            ∑ v ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅, (-1 : ℝ) ^ v.card *
              expRSApprox Θ G (u + M) (coordSplice v (fun i ↦ -u - s i) t) ω := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin N)))]
        simp only [Finset.card_empty, pow_zero, one_mul, coordSplice_empty]
        ring
      rw [hsplit] at hω
      by_contra! hlt
      linarith [norm_add_le (expRSApprox Θ G (u + M) t ω - Y (expPos t) ω)
        (∑ v ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅, (-1 : ℝ) ^ v.card *
          expRSApprox Θ G (u + M) (coordSplice v (fun i ↦ -u - s i) t) ω), hlt.1, hlt.2]
    rw [tendstoInMeasure_iff_norm] at hsum_all ⊢
    intro ε hε
    refine (hsum_all ε hε).congr' ?_
    filter_upwards [eventually_ge_atTop U₀] with u hu
    refine measure_congr ?_
    filter_upwards [hGcont.ae_continuous] with ω hω
    have htel := rectIncrement_rsIntegral_of_le (g := fun r ↦ Real.exp (∑ i, Θ i * r i))
      (f := fun r ↦ G r ω) (a := fun _ ↦ -(u + M))
      (fun i ↦ (hU₀_le u hu i).1) (fun i ↦ (hU₀_le u hu i).2)
      fun s' t' _ _ _ ↦ exists_hasOrientedRSIntegral_exp_linear Θ hω s' t'
    simp only [rectIncrement_def, expRSApprox_def] at htel ⊢
    rw [htel]
  rw [isSelfSimilarField_iff_fin_fdd]
  refine ⟨hY_meas, fun k s ts ↦ ?_⟩
  let c : ℝ := Real.exp (∑ j, Θ j * s j)
  let A : ℝ → Ω → Fin k → ℝ := fun u ω j ↦ expRSApprox Θ G u (ts j + s) ω
  let B : ℝ → Ω → Fin k → ℝ := fun u ω j ↦
    c * rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) (fun i ↦ -u - s i) (ts j)
  have hA_meas : ∀ u, AEMeasurable (A u) P :=
    fun u ↦ .of_eval fun j ↦ aemeasurable_expRSApprox Θ hGcont u (ts j + s)
  have hB_meas : ∀ u, AEMeasurable (B u) P :=
    fun u ↦ .of_eval fun j ↦ (aemeasurable_rsIntegral_exp_linear Θ hGcont _ _).const_mul c
  have hA_lim : TendstoInMeasure P A atTop (fun ω j ↦ Y (expPos (ts j + s)) ω) :=
    tendstoInMeasure_pi_of_eval fun j ↦ hY.tendstoInMeasure (ts j + s)
  have hB_lim : TendstoInMeasure P B atTop (fun ω j ↦ c * Y (expPos (ts j)) ω) :=
    tendstoInMeasure_pi_of_eval fun j ↦ tendstoInMeasure_const_mul c (hshift_lim s (ts j))
  refine map_eq_of_tendstoInMeasure hA_meas hB_meas
    (.of_eval fun j ↦ hY_meas (expPos (ts j + s)))
    (.of_eval fun j ↦ (hY_meas (expPos (ts j))).const_mul c) hA_lim hB_lim fun u ↦ ?_
  have hmap_u := map_rsIntegral_exp_linear_shift Θ hstat hGcont
    (fun _ ↦ fun i ↦ -u - s i) ts s
  have hadd : (fun i ↦ -u - s i) + s = fun _ ↦ -u := by ext i; simp
  simpa only [A, B, expRSApprox_def, hadd] using hmap_u

/-- `Θ`-self-similarity specialized to the chosen canonical representative `mThetaInv Θ G P`. -/
theorem mThetaInv_isSelfSimilar [IsFiniteMeasure P] {Θ : Fin N → ℝ} (hΘ : IsPosParam Θ)
    {G : (Fin N → ℝ) → Ω → ℝ} (hG : MemGTheta Θ G P) :
    IsSelfSimilarField Θ (mThetaInv Θ G P) P :=
  (mThetaInv_isImproperExpRSIntegral hG).isSelfSimilar hΘ hG.hasStationaryIncrements
    hG.hasAEContinuousPaths

/-! ### Lemma 4.1(b): Multiple Riemann-Stieltjes differential of `𝓜_Θ⁻¹ G` -/

private theorem rsIntegral_exp_linear_ibp_subBox (Θ : Fin N → ℝ) {G : (Fin N → ℝ) → ℝ}
    (hG : Continuous G) (a x : Fin N → ℝ) :
    rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) G a x =
      rectIncrement (fun r ↦ G r * Real.exp (∑ i, Θ i * r i)) a x +
        ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅, (-1 : ℝ) ^ v.card *
          (∏ j ∈ v, Θ j) *
            orientedSubBoxIntegral v
              (fun r ↦ subRectIncrement vᶜ (fun y ↦ G y * Real.exp (∑ i, Θ i * y i)) a x r)
              a x x := by
  let fExp : (Fin N → ℝ) → ℝ := fun r ↦ Real.exp (∑ i, Θ i * r i)
  have hfExp_smooth : HasContMixedPartialsOn Finset.univ fExp Set.univ :=
    hasContMixedPartialsOn_exp_linear Finset.univ Θ Set.univ
  have hfExp_cont : Continuous fExp := by
    simpa [mixedPartial_empty] using continuousOn_univ.mp
      (hfExp_smooth.continuousOn_mixedPartial (Finset.empty_subset _))
  rw [rsIntegral_def, subRSIntegral_of_cont_smooth hG.continuousOn
    (hfExp_smooth.mono_set (Set.subset_univ _)) (right_mem_hyperrect_inf_sup a x)]
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin N)).powerset _
    (Finset.empty_mem_powerset _)]
  congr 1
  · simp only [Finset.card_empty, pow_zero, one_mul, Finset.sdiff_empty,
      orientedSubBoxIntegral_empty, mixedPartial_empty, subRectIncrement_univ]
    rfl
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hcomp : Finset.univ \ v = vᶜ := rfl
    rw [hcomp]
    have hmp : ∀ y : Fin N → ℝ, G y * mixedPartial v fExp y = (∏ j ∈ v, Θ j) * (G y * fExp y) :=
      fun y ↦ by rw [mixedPartial_exp_linear v Θ y]; ring
    have h1 : subRectIncrement vᶜ
          (fun r ↦ orientedSubBoxIntegral v (fun y ↦ G y * mixedPartial v fExp y) a x r) a x x =
        (∏ j ∈ v, Θ j) *
          subRectIncrement vᶜ
            (fun r ↦ orientedSubBoxIntegral v (fun y ↦ G y * fExp y) a x r) a x x := by
      have hf1 : (fun r ↦ orientedSubBoxIntegral v (fun y ↦ G y * mixedPartial v fExp y) a x r) =
          fun r ↦ (∏ j ∈ v, Θ j) * orientedSubBoxIntegral v (fun y ↦ G y * fExp y) a x r := by
        ext r
        simp_rw [hmp]
        rw [orientedSubBoxIntegral_def, orientedSubBoxIntegral_def, subBoxSetIntegral_def,
          subBoxSetIntegral_def, integral_const_mul]
        ring
      rw [hf1, subRectIncrement_const_mul]
    have hcomm : subRectIncrement vᶜ
          (fun r ↦ orientedSubBoxIntegral v (fun y ↦ G y * fExp y) a x r) a x x =
        orientedSubBoxIntegral v
          (fun r ↦ subRectIncrement vᶜ (fun y ↦ G y * fExp y) a x r) a x x := by
      rw [orientedSubBoxIntegral_def, subBoxSetIntegral_def]
      have hexp_s : ∀ r, subRectIncrement vᶜ (fun y ↦ G y * fExp y) a x r =
          ∑ w ∈ vᶜ.powerset, (-1 : ℝ) ^ w.card *
            (G (coordSplice vᶜ (coordSplice w a x) r) *
              fExp (coordSplice vᶜ (coordSplice w a x) r)) :=
        fun r ↦ subRectIncrement_def vᶜ (fun y ↦ G y * fExp y) a x r
      simp_rw [hexp_s]
      have hint_w : ∀ w ∈ vᶜ.powerset, IntegrableOn
          (fun p : v → ℝ ↦ (-1 : ℝ) ^ w.card *
            (G (coordSplice vᶜ (coordSplice w a x) (subBoxSplice v x p)) *
              fExp (coordSplice vᶜ (coordSplice w a x) (subBoxSplice v x p))))
          (subBoxIcc v (a ⊓ x) (a ⊔ x)) := fun w _ ↦ by
        have hcont_p : Continuous fun p : v → ℝ ↦
            coordSplice vᶜ (coordSplice w a x) (subBoxSplice v x p) := by
          refine continuous_pi fun i ↦ ?_
          by_cases hivc : i ∈ vᶜ
          · have hconst : (fun p : v → ℝ ↦
                coordSplice vᶜ (coordSplice w a x) (subBoxSplice v x p) i) =
                fun _ ↦ coordSplice w a x i := funext fun _ ↦ by simp [hivc]
            rw [hconst]; exact continuous_const
          · have hiv : i ∈ v := Finset.notMem_compl.mp hivc
            have hpr : (fun p : v → ℝ ↦
                coordSplice vᶜ (coordSplice w a x) (subBoxSplice v x p) i) =
                fun p ↦ p ⟨i, hiv⟩ := funext fun p ↦ by
              rw [coordSplice_of_notMem _ _ hivc, subBoxSplice_def]; simp [hiv]
            rw [hpr]; exact continuous_apply (⟨i, hiv⟩ : v)
        exact (continuous_const.mul ((hG.comp hcont_p).mul
          (hfExp_cont.comp hcont_p))).continuousOn.integrableOn_compact
          (isCompact_subBoxIcc v (a ⊓ x) (a ⊔ x))
      rw [integral_finsetSum _ hint_w, Finset.mul_sum, subRectIncrement_def]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [integral_const_mul, orientedSubBoxIntegral_def, subBoxSetIntegral_def]
      have hsp_eq : ∀ p : v → ℝ,
          coordSplice vᶜ (coordSplice w a x) (subBoxSplice v x p) =
            subBoxSplice v (coordSplice vᶜ (coordSplice w a x) x) p := fun p ↦ by
        ext i; by_cases hiv : i ∈ v
        · have hivc : i ∉ vᶜ := Finset.notMem_compl.mpr hiv
          rw [coordSplice_of_notMem _ _ hivc, subBoxSplice_def, subBoxSplice_def]
          simp [hiv]
        · have hivc : i ∈ vᶜ := Finset.mem_compl.mpr hiv
          rw [coordSplice_of_mem _ _ hivc, subBoxSplice_def]
          simp [hiv, hivc]
      simp_rw [hsp_eq]; ring
    rw [h1, hcomm]; ring

omit [MeasurableSpace Ω] in
/-- Continuity of `x ↦ rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) G a x` for continuous `G`.
-/
theorem continuous_rsIntegral_exp_linear_right (Θ : Fin N → ℝ) {G : (Fin N → ℝ) → ℝ}
    (hG : Continuous G) (a : Fin N → ℝ) :
    Continuous fun x ↦ rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) G a x := by
  let fExp : (Fin N → ℝ) → ℝ := fun r ↦ Real.exp (∑ i, Θ i * r i)
  have hfExp_cont : Continuous fExp := Real.continuous_exp.comp
    (continuous_finset_sum_aux Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i))
  have hGf : Continuous fun r ↦ G r * fExp r := hG.mul hfExp_cont
  have heq : (fun x ↦ rsIntegral fExp G a x) = fun x ↦
      rectIncrement (fun r ↦ G r * fExp r) a x +
        ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅, (-1 : ℝ) ^ v.card *
          (∏ j ∈ v, Θ j) * ∑ w ∈ vᶜ.powerset, (-1 : ℝ) ^ w.card *
            orientedSubBoxIntegral v
              (fun r ↦ G (coordSplice (vᶜ ∩ w) a r) * fExp (coordSplice (vᶜ ∩ w) a r)) a x x := by
    ext x
    rw [rsIntegral_exp_linear_ibp_subBox Θ hG a x]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ congrArg _ ?_
    rw [orientedSubBoxIntegral_def, subBoxSetIntegral_def]
    have hin : ∀ p ∈ subBoxIcc v (a ⊓ x) (a ⊔ x),
        subRectIncrement vᶜ (fun y ↦ G y * fExp y) a x (subBoxSplice v x p) =
          ∑ w ∈ vᶜ.powerset, (-1 : ℝ) ^ w.card *
            (G (coordSplice (vᶜ ∩ w) a (subBoxSplice v x p)) *
              fExp (coordSplice (vᶜ ∩ w) a (subBoxSplice v x p))) := fun p _ ↦ by
      rw [subRectIncrement_def]
      refine Finset.sum_congr rfl fun w _ ↦ congrArg ((-1 : ℝ) ^ w.card * ·) ?_
      have hsp : coordSplice vᶜ (coordSplice w a x) (subBoxSplice v x p) =
          coordSplice (vᶜ ∩ w) a (subBoxSplice v x p) := by
        ext i; by_cases hiv : i ∈ v
        · have hivc : i ∉ vᶜ := Finset.notMem_compl.mpr hiv
          have hi_in : i ∉ vᶜ ∩ w := fun h ↦ hivc (Finset.mem_inter.mp h).1
          rw [coordSplice_of_notMem _ _ hivc, coordSplice_of_notMem _ _ hi_in]
        · have hivc : i ∈ vᶜ := Finset.mem_compl.mpr hiv
          rw [coordSplice_of_mem _ _ hivc]
          by_cases hiw : i ∈ w
          · have hi_in : i ∈ vᶜ ∩ w := Finset.mem_inter.mpr ⟨hivc, hiw⟩
            simp [hiw, hi_in]
          · have hi_in : i ∉ vᶜ ∩ w := fun h ↦ hiw (Finset.mem_inter.mp h).2
            rw [coordSplice_of_notMem _ _ hiw, coordSplice_of_notMem _ _ hi_in, subBoxSplice_def]
            simp [hiv]
      rw [hsp]
    have hmeas : MeasurableSet (subBoxIcc v (a ⊓ x) (a ⊔ x)) := by
      rw [subBoxIcc_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    rw [setIntegral_congr_fun hmeas hin]
    have hint_w : ∀ w ∈ vᶜ.powerset, IntegrableOn
        (fun p : v → ℝ ↦ (-1 : ℝ) ^ w.card *
          (G (coordSplice (vᶜ ∩ w) a (subBoxSplice v x p)) *
            fExp (coordSplice (vᶜ ∩ w) a (subBoxSplice v x p))))
        (subBoxIcc v (a ⊓ x) (a ⊔ x)) := fun w _ ↦ by
      have hcont_p : Continuous fun p : v → ℝ ↦
          coordSplice (vᶜ ∩ w) a (subBoxSplice v x p) := by
        refine continuous_pi fun i ↦ ?_
        by_cases hiw : i ∈ vᶜ ∩ w
        · have h0 : (fun p : v → ℝ ↦ coordSplice (vᶜ ∩ w) a (subBoxSplice v x p) i) =
              fun _ ↦ a i := funext fun _ ↦ by simp [hiw]
          rw [h0]; exact continuous_const
        · by_cases hiv : i ∈ v
          · have hpr : (fun p : v → ℝ ↦ coordSplice (vᶜ ∩ w) a (subBoxSplice v x p) i) =
                fun p ↦ p ⟨i, hiv⟩ := funext fun p ↦ by
              rw [coordSplice_of_notMem _ _ hiw, subBoxSplice_def]; simp [hiv]
            rw [hpr]; exact continuous_apply (⟨i, hiv⟩ : v)
          · have hct : (fun p : v → ℝ ↦ coordSplice (vᶜ ∩ w) a (subBoxSplice v x p) i) =
                fun _ ↦ x i := funext fun _ ↦ by
              rw [coordSplice_of_notMem _ _ hiw, subBoxSplice_def]; simp [hiv]
            rw [hct]; exact continuous_const
      exact (continuous_const.mul (hGf.comp hcont_p)).continuousOn.integrableOn_compact
        (isCompact_subBoxIcc v (a ⊓ x) (a ⊔ x))
    rw [integral_finsetSum _ hint_w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [integral_const_mul, orientedSubBoxIntegral_def, subBoxSetIntegral_def]
    ring
  rw [heq]
  have h1 : Continuous fun x ↦ rectIncrement (fun r ↦ G r * fExp r) a x := by
    simp_rw [rectIncrement_def]
    exact continuous_finset_sum_aux Finset.univ fun v _ ↦
      continuous_const.mul (hGf.comp (continuous_coordSplice v continuous_const continuous_id))
  refine h1.add (continuous_finset_sum_aux _ fun v _ ↦ continuous_const.mul ?_)
  exact continuous_finset_sum_aux vᶜ.powerset fun w _ ↦ continuous_const.mul
    (continuous_orientedSubBoxIntegral_right v _
      (hGf.comp (continuous_coordSplice (vᶜ ∩ w) continuous_const continuous_id)) a)

omit [MeasurableSpace Ω] in
/-- Deterministic Riemann-Stieltjes identity: for any continuous `G`, smooth integrand `g` on
`[s ⊓ t, s ⊔ t]`, and basepoint `a : Fin N → ℝ`, integrating `g` against
`x ↦ ∫_a^x exp(Θ · r) dG(r)` over `[s, t]` equals `∫_s^t g(r) exp(Θ · r) dG(r)`. -/
theorem rsIntegral_expRSApprox_det [NeZero N] (Θ : Fin N → ℝ) {G g : (Fin N → ℝ) → ℝ}
    {s t : Fin N → ℝ} (hG : Continuous G)
    (hg : HasContMixedPartialsOn Finset.univ g (hyperrect (s ⊓ t) (s ⊔ t)))
    (a : Fin N → ℝ) :
    rsIntegral g (fun x ↦ rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) G a x) s t =
      rsIntegral (fun r ↦ g r * Real.exp (∑ i, Θ i * r i)) G s t := by
  let fExp : (Fin N → ℝ) → ℝ := fun r ↦ Real.exp (∑ i, Θ i * r i)
  have hfExp_smooth : HasContMixedPartialsOn Finset.univ fExp Set.univ :=
    hasContMixedPartialsOn_exp_linear Finset.univ Θ Set.univ
  have hfExp_cont : Continuous fExp := by
    simpa [mixedPartial_empty] using continuousOn_univ.mp
      (hfExp_smooth.continuousOn_mixedPartial (Finset.empty_subset _))
  have hrect_rs : HasOrientedRSIntegral g (fun x ↦ rectIncrement (fun r ↦ G r * fExp r) a x) s t
      (rsIntegral g (fun r ↦ G r * fExp r) s t) := by
    have hI0 : HasOrientedRSIntegral g (fun r ↦ G r * fExp r) s t
        (rsIntegral g (fun r ↦ G r * fExp r) s t) :=
      hasOrientedRSIntegral_rsIntegral ⟨_, hasOrientedRSIntegral_def g _ s t _ ▸
        hasOrientedSubRSIntegral_of_cont_smooth (hG.mul hfExp_cont).continuousOn hg
          (right_mem_hyperrect_inf_sup s t)⟩
    have hzero_v : ∀ v ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅,
        HasOrientedRSIntegral g
          (fun x ↦ (-1 : ℝ) ^ v.card * (G (coordSplice v a x) * fExp (coordSplice v a x)))
          s t 0 := by
      intro v hv
      obtain ⟨j, hjv⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hv).1
      refine hasOrientedRSIntegral_zero_of_indep j g (fun x c ↦ ?_) s t
      have hsp : coordSplice v a (Function.update x j c) = coordSplice v a x := by
        ext k; by_cases hkv : k ∈ v
        · simp [hkv]
        · have hkj : k ≠ j := fun h ↦ hkv (h ▸ hjv)
          simp [hkv, Function.update, hkj]
      rw [hsp]
    have hsum_er : HasOrientedRSIntegral g
        (fun x ↦ ∑ v ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅,
          (-1 : ℝ) ^ v.card * (G (coordSplice v a x) * fExp (coordSplice v a x))) s t 0 := by
      classical
      let S := (Finset.univ : Finset (Finset (Fin N))).erase ∅
      suffices ∀ A : Finset (Finset (Fin N)), (∀ v ∈ A,
          HasOrientedRSIntegral g
            (fun x ↦ (-1 : ℝ) ^ v.card * (G (coordSplice v a x) * fExp (coordSplice v a x)))
            s t 0) →
          HasOrientedRSIntegral g (fun x ↦ ∑ v ∈ A,
            (-1 : ℝ) ^ v.card * (G (coordSplice v a x) * fExp (coordSplice v a x))) s t 0 from
        this S hzero_v
      intro A hA
      induction A using Finset.induction_on with
      | empty =>
          simpa using hasOrientedRSIntegral_zero_of_indep ⟨0, NeZero.pos N⟩ g (fun _ _ ↦ rfl) s t
      | insert v A hv ih =>
          have hfn : (fun x ↦ ∑ w ∈ insert v A, (-1 : ℝ) ^ w.card *
                (G (coordSplice w a x) * fExp (coordSplice w a x))) =
              fun x ↦ (-1 : ℝ) ^ v.card * (G (coordSplice v a x) * fExp (coordSplice v a x)) +
                ∑ w ∈ A, (-1 : ℝ) ^ w.card *
                  (G (coordSplice w a x) * fExp (coordSplice w a x)) :=
            funext fun _ ↦ Finset.sum_insert hv
          rw [hfn]
          simpa using (hA v (Finset.mem_insert_self v A)).add_right
            (ih fun w hw ↦ hA w (Finset.mem_insert_of_mem hw))
    have hsplit : (fun x ↦ rectIncrement (fun r ↦ G r * fExp r) a x) = fun x ↦
        G x * fExp x + ∑ v ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅,
          (-1 : ℝ) ^ v.card * (G (coordSplice v a x) * fExp (coordSplice v a x)) := by
      ext x
      rw [rectIncrement_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset _))]
      simp
    rw [hsplit]
    simpa using hI0.add_right hsum_er
  have hterm_rs : ∀ v : Finset (Fin N),
      HasOrientedRSIntegral g
        (fun x ↦ (-1 : ℝ) ^ v.card * (∏ j ∈ v, Θ j) *
          orientedSubBoxIntegral v
            (fun r ↦ subRectIncrement vᶜ (fun y ↦ G y * fExp y) a x r) a x x)
        s t
        ((-1 : ℝ) ^ v.card * (∏ j ∈ v, Θ j) *
          mixedRSIntegral v g (fun y ↦ G y * fExp y) s t) := by
    intro v
    obtain ⟨⟨Iv, hIv⟩, hval_v⟩ :=
      rsIntegral_indefBoxIncrement_eq_mixedRSIntegral v (f := fun y ↦ G y * fExp y)
        (hG.mul hfExp_cont) hg a
    rw [← hval_v, hIv.rsIntegral_eq]
    exact hIv.const_mul_right ((-1 : ℝ) ^ v.card * ∏ j ∈ v, Θ j)
  have hsum_terms : HasOrientedRSIntegral g
      (fun x ↦ ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
        (-1 : ℝ) ^ v.card * (∏ j ∈ v, Θ j) *
          orientedSubBoxIntegral v
            (fun r ↦ subRectIncrement vᶜ (fun y ↦ G y * fExp y) a x r) a x x)
      s t
      (∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅,
        (-1 : ℝ) ^ v.card * (∏ j ∈ v, Θ j) *
          mixedRSIntegral v g (fun y ↦ G y * fExp y) s t) := by
    classical
    let S := (Finset.univ : Finset (Fin N)).powerset.erase ∅
    suffices ∀ A : Finset (Finset (Fin N)),
        HasOrientedRSIntegral g
          (fun x ↦ ∑ v ∈ A, (-1 : ℝ) ^ v.card * (∏ j ∈ v, Θ j) *
            orientedSubBoxIntegral v
              (fun r ↦ subRectIncrement vᶜ (fun y ↦ G y * fExp y) a x r) a x x)
          s t
          (∑ v ∈ A, (-1 : ℝ) ^ v.card * (∏ j ∈ v, Θ j) *
            mixedRSIntegral v g (fun y ↦ G y * fExp y) s t) from this S
    intro A
    induction A using Finset.induction_on with
    | empty =>
        simpa using hasOrientedRSIntegral_zero_of_indep ⟨0, NeZero.pos N⟩ g (fun _ _ ↦ rfl) s t
    | insert v A hv ih =>
        have hfn : (fun x ↦ ∑ w ∈ insert v A, (-1 : ℝ) ^ w.card * (∏ j ∈ w, Θ j) *
              orientedSubBoxIntegral w
                (fun r ↦ subRectIncrement wᶜ (fun y ↦ G y * fExp y) a x r) a x x) =
            fun x ↦ (-1 : ℝ) ^ v.card * (∏ j ∈ v, Θ j) *
                orientedSubBoxIntegral v
                  (fun r ↦ subRectIncrement vᶜ (fun y ↦ G y * fExp y) a x r) a x x +
              ∑ w ∈ A, (-1 : ℝ) ^ w.card * (∏ j ∈ w, Θ j) *
                orientedSubBoxIntegral w
                  (fun r ↦ subRectIncrement wᶜ (fun y ↦ G y * fExp y) a x r) a x x :=
          funext fun _ ↦ Finset.sum_insert hv
        rw [hfn, Finset.sum_insert hv]
        exact (hterm_rs v).add_right ih
  have hLHS : rsIntegral g (fun x ↦ rsIntegral fExp G a x) s t =
      ∑ v : Finset (Fin N), (-1 : ℝ) ^ v.card * (∏ j ∈ v, Θ j) *
        mixedRSIntegral v g (fun y ↦ G y * fExp y) s t := by
    have hcomb := (hrect_rs.add_right hsum_terms).rsIntegral_eq
    have hfun := funext (rsIntegral_exp_linear_ibp_subBox Θ hG a)
    rw [← hfun] at hcomb
    rw [hcomb, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset _)),
      Finset.powerset_univ]
    simp
  let fNeg : (Fin N → ℝ) → ℝ := fun r ↦ Real.exp (∑ i, (-Θ i) * r i)
  have hfNeg_smooth : HasContMixedPartialsOn Finset.univ fNeg (hyperrect (s ⊓ t) (s ⊔ t)) :=
    hasContMixedPartialsOn_exp_linear Finset.univ (-Θ) (hyperrect (s ⊓ t) (s ⊔ t))
  have hgfExp_smooth : HasContMixedPartialsOn Finset.univ (fun r ↦ g r * fExp r)
      (hyperrect (s ⊓ t) (s ⊔ t)) :=
    hg.mul (hfExp_smooth.mono_set (Set.subset_univ _))
  have hprod := (rsIntegral_mul_eq_sum_mixedRSIntegral (f := fNeg)
    (g := fun y ↦ G y * fExp y) (h := fun r ↦ g r * fExp r) hfNeg_smooth
    (hG.mul hfExp_cont).continuousOn hgfExp_smooth).2.2
  have hcancel : (fun r ↦ fNeg r * (G r * fExp r)) = G := by
    ext r
    have hsum_neg : (∑ i, (-Θ i) * r i) + (∑ i, Θ i * r i) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ by ring
    dsimp only [fNeg, fExp]
    calc
      Real.exp (∑ i, (-Θ i) * r i) * (G r * Real.exp (∑ i, Θ i * r i)) =
          G r * (Real.exp (∑ i, (-Θ i) * r i) * Real.exp (∑ i, Θ i * r i)) := by ring
      _ = G r * Real.exp ((∑ i, (-Θ i) * r i) + ∑ i, Θ i * r i) := by rw [← Real.exp_add]
      _ = G r := by rw [hsum_neg, Real.exp_zero, mul_one]
  rw [hcancel] at hprod
  rw [hLHS, hprod]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hmp_neg : ∀ r, (g r * fExp r) * mixedPartial v fNeg r =
      ((-1 : ℝ) ^ v.card * ∏ j ∈ v, Θ j) * g r := fun r ↦ by
    have hmp := mixedPartial_exp_linear v (-Θ) r
    have hprod_neg : (∏ j ∈ v, (-Θ) j) = (-1 : ℝ) ^ v.card * ∏ j ∈ v, Θ j := by
      simp [Finset.prod_neg]
    have hsum_neg : (∑ i, Θ i * r i) + ∑ i, (-Θ i) * r i = 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun i _ ↦ by ring
    have hexp_one : fExp r * fNeg r = 1 := by
      dsimp only [fExp, fNeg]; rw [← Real.exp_add, hsum_neg, Real.exp_zero]
    change (g r * fExp r) * mixedPartial v (fun x ↦ Real.exp (∑ i, (-Θ) i * x i)) r = _
    rw [hmp, hprod_neg]
    calc
      g r * fExp r * ((-1 : ℝ) ^ v.card * (∏ j ∈ v, Θ j) * Real.exp (∑ i, (-Θ) i * r i)) =
          (-1 : ℝ) ^ v.card * (∏ j ∈ v, Θ j) * g r * (fExp r * fNeg r) := by
        dsimp only [fNeg]; simp only [Pi.neg_apply]; ring
      _ = (-1 : ℝ) ^ v.card * (∏ j ∈ v, Θ j) * g r := by rw [hexp_one, mul_one]
  have hfun_eq : (fun r ↦ (g r * fExp r) * mixedPartial v fNeg r) =
      fun r ↦ ((-1 : ℝ) ^ v.card * ∏ j ∈ v, Θ j) * g r := funext hmp_neg
  rw [hfun_eq, mixedRSIntegral_def, mixedRSIntegral_def]
  have hin_mul : ∀ z ∈ hyperrect (s ⊓ t) (s ⊔ t),
      subRSIntegral vᶜ (fun r ↦ ((-1 : ℝ) ^ v.card * ∏ j ∈ v, Θ j) * g r)
          (fun y ↦ G y * fExp y) s t z =
        ((-1 : ℝ) ^ v.card * ∏ j ∈ v, Θ j) * subRSIntegral vᶜ g (fun y ↦ G y * fExp y) s t z := by
    intro z hz
    have hI := hasOrientedSubRSIntegral_of_cont_smooth (u := vᶜ) (f := fun y ↦ G y * fExp y)
      (show Continuous fun y ↦ G y * fExp y by fun_prop).continuousOn
      (hg.mono_finset (Finset.subset_univ _)) hz
    rw [(hI.const_mul_left _).subRSIntegral_eq, hI.subRSIntegral_eq]
  rw [orientedSubBoxIntegral_def, orientedSubBoxIntegral_def, subBoxSetIntegral_def,
    subBoxSetIntegral_def]
  have hcongr_in : ∫ p in subBoxIcc v (s ⊓ t) (s ⊔ t),
        subRSIntegral vᶜ (fun r ↦ ((-1 : ℝ) ^ v.card * ∏ j ∈ v, Θ j) * g r)
          (fun y ↦ G y * fExp y) s t (subBoxSplice v t p) =
      ∫ p in subBoxIcc v (s ⊓ t) (s ⊔ t),
        ((-1 : ℝ) ^ v.card * ∏ j ∈ v, Θ j) *
          subRSIntegral vᶜ g (fun y ↦ G y * fExp y) s t (subBoxSplice v t p) := by
    rw [subBoxIcc_def]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun p hp ↦ ?_
    rw [← subBoxIcc_def] at hp
    exact hin_mul _ (subBoxSplice_mem_hyperrect (right_mem_hyperrect_inf_sup s t)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hp)
  rw [hcongr_in, integral_const_mul]; ring

/-- Pathwise multiple Riemann-Stieltjes differential identity: for `G` with a.e. continuous paths
and any improper exponential RS integral `Y` of `G` with a.e. continuous paths on `(0, ∞)^N`,
`dY(e^t) = exp(Θ · t) dG(t)` holds `P`-almost surely across all compact boxes `[s, t]` and smooth
integrands `g` on `[s ⊓ t, s ⊔ t]`. -/
theorem IsImproperExpRSIntegral.ae_rsIntegral_eq [NeZero N] {Θ : Fin N → ℝ}
    {G : (Fin N → ℝ) → Ω → ℝ} {Y : PosOrthant N → Ω → ℝ}
    (hGcont : HasAEContinuousPaths G P) (hY : IsImproperExpRSIntegral Θ G Y P)
    (hYcont : HasAEContinuousPosPaths Y P) :
    ∀ᵐ ω ∂P, ∀ (s t : Fin N → ℝ) {g : (Fin N → ℝ) → ℝ},
      HasContMixedPartialsOn Finset.univ g (hyperrect (s ⊓ t) (s ⊔ t)) →
        rsIntegral g (fun r ↦ Y (expPos r) ω) s t =
          rsIntegral (fun r ↦ g r * Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) s t := by
  have hrat_pair : ∀ p : {p : (Fin N → ℚ) × (Fin N → ℚ) // ∀ i, p.1 i ≤ p.2 i},
      (fun ω ↦ rectIncrement (fun r ↦ Y (expPos r) ω)
        (fun i ↦ (p.1.1 i : ℝ)) (fun i ↦ (p.1.2 i : ℝ))) =ᵐ[P]
      fun ω ↦ rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω)
        (fun i ↦ (p.1.1 i : ℝ)) (fun i ↦ (p.1.2 i : ℝ)) := fun p ↦
    hY.ae_rectIncrement_eq_rsIntegral hGcont _ _ fun i ↦ Rat.cast_le.mpr (p.2 i)
  have hY_cont : ∀ᵐ ω ∂P, Continuous fun y ↦ Y y ω :=
    (hasAEContinuousPosPaths_def Y P ▸ hYcont).2
  filter_upwards [hGcont.ae_continuous, hY_cont, MeasureTheory.ae_all_iff.mpr hrat_pair] with
    ω hGω hYω hω_rat s t g hg
  have hYe_cont : Continuous fun r ↦ Y (expPos r) ω := hYω.comp continuous_expPos
  let a_q : Fin N → ℚ := fun i ↦ (⌊(s ⊓ t) i⌋ : ℚ) - 1
  let a : Fin N → ℝ := fun i ↦ (a_q i : ℝ)
  have ha_lt : ∀ i : Fin N, a i < (s ⊓ t) i := fun i ↦ by
    dsimp only [a, a_q]; push_cast; linarith [Int.floor_le ((s ⊓ t) i)]
  have hinc_eq : ∀ x : Fin N → ℝ, (∀ i, a i ≤ x i) →
      rectIncrement (fun r ↦ Y (expPos r) ω) a x =
        rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) a x := by
    intro x hax
    have hcontL : Continuous fun z ↦ rectIncrement (fun r ↦ Y (expPos r) ω) a z := by
      simp_rw [rectIncrement_def]
      exact continuous_finset_sum_aux Finset.univ fun v _ ↦
        continuous_const.mul
          (hYe_cont.comp (continuous_coordSplice v continuous_const continuous_id))
    have hcontR : Continuous fun z ↦
        rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) a z :=
      continuous_rsIntegral_exp_linear_right Θ hGω a
    have hseq : ∃ q : ℕ → Fin N → ℚ,
        (∀ n i, a_q i ≤ q n i) ∧ Tendsto (fun n i ↦ (q n i : ℝ)) atTop (nhds x) := by
      have hcoord : ∀ (i : Fin N) (n : ℕ), ∃ r : ℚ, a_q i ≤ r ∧ x i ≤ (r : ℝ) ∧
          (r : ℝ) < x i + 1 / ((n : ℝ) + 1) := fun i n ↦ by
        have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (by linarith : x i < x i + 1 / ((n : ℝ) + 1))
        refine ⟨r, Rat.cast_le.mp ((hax i).trans hr1.le), hr1.le, hr2⟩
      choose q hq using fun n i ↦ hcoord i n
      refine ⟨q, fun n i ↦ (hq n i).1, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
      have hlim_rhs : Tendsto (fun n : ℕ ↦ x i + 1 / ((n : ℝ) + 1)) atTop (nhds (x i)) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
        (fun n ↦ (hq n i).2.1) (fun n ↦ (hq n i).2.2.le)
    obtain ⟨q, hq_le, hq_lim⟩ := hseq
    have hL := (hcontL.tendsto x).comp hq_lim
    have hR := (hcontR.tendsto x).comp hq_lim
    have hEq_n : ∀ n : ℕ,
        rectIncrement (fun r ↦ Y (expPos r) ω) a (fun i ↦ (q n i : ℝ)) =
          rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) a
            (fun i ↦ (q n i : ℝ)) := fun n ↦ hω_rat ⟨(a_q, q n), hq_le n⟩
    exact tendsto_nhds_unique hL (hR.congr fun n ↦ (hEq_n n).symm)
  let fY : (Fin N → ℝ) → ℝ := fun x ↦ Y (expPos x) ω
  let fInt : (Fin N → ℝ) → ℝ := fun x ↦
    rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) a x
  let fRem : (Fin N → ℝ) → ℝ := fun x ↦
    -∑ v ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅,
      (-1 : ℝ) ^ v.card * fY (coordSplice v a x)
  have hagree : ∀ x ∈ hyperrect (s ⊓ t) (s ⊔ t), fY x = fInt x + fRem x := fun x hx ↦ by
    have hax : ∀ i, a i ≤ x i := fun i ↦ (ha_lt i).le.trans (mem_hyperrect_iff.mp hx i).1
    have hinc := hinc_eq x hax
    rw [rectIncrement_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset _))]
      at hinc
    simp only [Finset.card_empty, pow_zero, one_mul, coordSplice_empty] at hinc
    dsimp only [fY, fInt, fRem]
    linarith
  have hRem_zero : HasOrientedRSIntegral g fRem s t 0 := by
    have hzero_v : ∀ v ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅,
        HasOrientedRSIntegral g (fun x ↦ -((-1 : ℝ) ^ v.card * fY (coordSplice v a x))) s t 0 := by
      intro v hv
      obtain ⟨j, hjv⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hv).1
      refine hasOrientedRSIntegral_zero_of_indep j g (fun x c ↦ ?_) s t
      have hsp : coordSplice v a (Function.update x j c) = coordSplice v a x := by
        ext k; by_cases hkv : k ∈ v
        · simp [hkv]
        · have hkj : k ≠ j := fun h ↦ hkv (h ▸ hjv)
          simp [hkv, Function.update, hkj]
      rw [hsp]
    have hfn_eq : fRem = fun x ↦ ∑ v ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅,
        -((-1 : ℝ) ^ v.card * fY (coordSplice v a x)) := by
      ext x; simp [fRem, Finset.sum_neg_distrib]
    rw [hfn_eq]
    classical
    let S := (Finset.univ : Finset (Finset (Fin N))).erase ∅
    suffices ∀ A : Finset (Finset (Fin N)), (∀ v ∈ A,
        HasOrientedRSIntegral g (fun x ↦ -((-1 : ℝ) ^ v.card * fY (coordSplice v a x))) s t 0) →
        HasOrientedRSIntegral g (fun x ↦ ∑ v ∈ A,
          -((-1 : ℝ) ^ v.card * fY (coordSplice v a x))) s t 0 from this S hzero_v
    intro A hA
    induction A using Finset.induction_on with
    | empty =>
        simpa using hasOrientedRSIntegral_zero_of_indep ⟨0, NeZero.pos N⟩ g (fun _ _ ↦ rfl) s t
    | insert v A hv ih =>
        have hfn : (fun x ↦ ∑ w ∈ insert v A, -((-1 : ℝ) ^ w.card * fY (coordSplice w a x))) =
            fun x ↦ -((-1 : ℝ) ^ v.card * fY (coordSplice v a x)) +
              ∑ w ∈ A, -((-1 : ℝ) ^ w.card * fY (coordSplice w a x)) :=
          funext fun _ ↦ Finset.sum_insert hv
        rw [hfn]
        simpa using (hA v (Finset.mem_insert_self v A)).add_right
          (ih fun w hw ↦ hA w (Finset.mem_insert_of_mem hw))
  have hI_int : HasOrientedRSIntegral g fInt s t (rsIntegral g fInt s t) :=
    hasOrientedRSIntegral_rsIntegral ⟨_, hasOrientedRSIntegral_def g fInt s t _ ▸
      hasOrientedSubRSIntegral_of_cont_smooth
        (continuous_rsIntegral_exp_linear_right Θ hGω a).continuousOn hg
        (right_mem_hyperrect_inf_sup s t)⟩
  have hI_sum : HasOrientedRSIntegral g (fun x ↦ fInt x + fRem x) s t (rsIntegral g fInt s t) := by
    simpa using hI_int.add_right hRem_zero
  have hI_fY : HasOrientedRSIntegral g fY s t (rsIntegral g fInt s t) := by
    have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, NeZero.pos N⟩, Finset.mem_univ _⟩
    rw [hasOrientedRSIntegral_def, hasOrientedSubRSIntegral_of_nonempty_iff huniv] at hI_sum ⊢
    rw [hasSubRestrictedRSIntegral_of_nonempty_iff huniv] at hI_sum ⊢
    refine ⟨hI_sum.1, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hP⟩ := hI_sum.2 ε hε
    refine ⟨δ, hδ, fun Q hQs hQm τ hτ ↦ ?_⟩
    have hsum_congr : subProdRSSum Finset.univ g fY t Q τ =
        subProdRSSum Finset.univ g (fun x ↦ fInt x + fRem x) t Q τ := by
      rw [subProdRSSum_def, subProdRSSum_def, subRSSum_def, subRSSum_def]
      refine Finset.sum_congr rfl fun cell _ ↦ congrArg (_ * ·) ?_
      rw [subRectIncrement_def, subRectIncrement_def]
      refine Finset.sum_congr rfl fun w _ ↦ congrArg ((-1 : ℝ) ^ w.card * ·) (hagree _ ?_)
      have hlow : Q.cellLower cell t ∈ hyperrect (s ⊓ t) (s ⊔ t) := by
        rw [mem_hyperrect_iff]; intro i
        rw [Q.cellLower_of_mem cell t (Finset.mem_univ i)]
        exact (Q ⟨i, Finset.mem_univ i⟩).lower_mem_Icc (cell ⟨i, Finset.mem_univ i⟩)
      have hup : Q.cellUpper cell t ∈ hyperrect (s ⊓ t) (s ⊔ t) := by
        rw [mem_hyperrect_iff]; intro i
        rw [Q.cellUpper_of_mem cell t (Finset.mem_univ i)]
        exact (Q ⟨i, Finset.mem_univ i⟩).upper_mem_Icc (cell ⟨i, Finset.mem_univ i⟩)
      exact coordSplice_mem_hyperrect Finset.univ (coordSplice_mem_hyperrect w hlow hup)
        (right_mem_hyperrect_inf_sup s t)
    rw [hsum_congr]
    exact hP Q hQs hQm τ hτ
  rw [hI_fY.rsIntegral_eq]
  exact rsIntegral_expRSApprox_det Θ hGω hg a

/-- Pathwise multiple Riemann-Stieltjes differential identity specialized to `mThetaInv Θ G P`
under `HasContImproperExpRSIntegral Θ G P`. -/
theorem mThetaInv_ae_rsIntegral_eq [NeZero N] {Θ : Fin N → ℝ} {G : (Fin N → ℝ) → Ω → ℝ}
    (hG : MemGTheta Θ G P) (hGc : HasContImproperExpRSIntegral Θ G P) :
    ∀ᵐ ω ∂P, ∀ (s t : Fin N → ℝ) {g : (Fin N → ℝ) → ℝ},
      HasContMixedPartialsOn Finset.univ g (hyperrect (s ⊓ t) (s ⊔ t)) →
        rsIntegral g (fun r ↦ mThetaInv Θ G P (expPos r) ω) s t =
          rsIntegral (fun r ↦ g r * Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) s t :=
  (mThetaInv_isImproperExpRSIntegral hG).ae_rsIntegral_eq hG.hasAEContinuousPaths
    (mThetaInv_hasAEContinuousPosPaths hGc)

/-! ### Dimension `N = 1`: Continuous modification of `𝓜_Θ⁻¹ G` -/

/-- In dimension `N = 1`, every field `G ∈ 𝓖_Θ` admits an a.e. path-continuous improper
exponential Riemann-Stieltjes integral. -/
theorem MemGTheta.hasContImproperExpRSIntegral_dimOne {Θ : Fin 1 → ℝ}
    {G : (Fin 1 → ℝ) → Ω → ℝ} (hG : MemGTheta Θ G P) :
    HasContImproperExpRSIntegral Θ G P := by
  obtain ⟨Y₀, hY₀⟩ := hG.exists_isImproperExpRSIntegral
  let Y : PosOrthant 1 → Ω → ℝ := fun y ω ↦
    Y₀ (expPos 0) ω +
      rsIntegral (fun u ↦ Real.exp (∑ i, Θ i * u i)) (fun r ↦ G r ω) 0 (logPos y)
  have hY_meas : ∀ y : PosOrthant 1, AEMeasurable (Y y) P := fun y ↦
    (hY₀.aemeasurable (expPos 0)).add
      (aemeasurable_rsIntegral_exp_linear Θ hG.hasAEContinuousPaths 0 (logPos y))
  have hY_cont : HasAEContinuousPosPaths Y P := by
    rw [hasAEContinuousPosPaths_def]
    refine ⟨hY_meas, ?_⟩
    filter_upwards [hG.hasAEContinuousPaths.ae_continuous] with ω hGω
    exact continuous_const.add
      ((continuous_rsIntegral_exp_linear_right Θ hGω 0).comp continuous_logPos)
  have hrect_one : ∀ (f : (Fin 1 → ℝ) → ℝ) (t : Fin 1 → ℝ),
      rectIncrement f 0 t = f t - f 0 := fun f t ↦ by
    have huniv : ({0} : Finset (Fin 1)) = Finset.univ := by
      ext i; simp [Fin.eq_zero i]
    have hupd_t : Function.update t (0 : Fin 1) (t 0) = t := Function.update_eq_self _ _
    have hupd_0 : Function.update t (0 : Fin 1) 0 = 0 := by
      ext i; rw [Fin.eq_zero i]; simp
    rw [← subRectIncrement_univ f 0 t t, ← huniv, subRectIncrement_singleton, coordDiff_apply,
      Pi.zero_apply, hupd_t, hupd_0]
  have hY_ae_eq : ∀ t : Fin 1 → ℝ, Y (expPos t) =ᵐ[P] Y₀ (expPos t) := fun t ↦ by
    filter_upwards [hY₀.ae_rectIncrement_eq_rsIntegral_any hG.hasAEContinuousPaths 0 t] with
      ω hω
    have hω' : Y₀ (expPos t) ω - Y₀ (expPos 0) ω =
        rsIntegral (fun r ↦ Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) 0 t := by
      simpa [hrect_one] using hω
    dsimp only [Y]
    rw [logPos_expPos, ← hω']
    ring
  have hY_lim : ∀ t : Fin 1 → ℝ,
      TendstoInMeasure P (fun s ω ↦ expRSApprox Θ G s t ω) atTop (Y (expPos t)) := fun t ↦ by
    have hbase := hY₀.tendstoInMeasure t
    rw [tendstoInMeasure_iff_norm] at hbase ⊢
    intro ε hε
    refine (hbase ε hε).congr fun s ↦ measure_congr ?_
    filter_upwards [hY_ae_eq t] with ω hω
    simp [hω]
  exact ((isImproperExpRSIntegral_def Θ G Y P).mpr ⟨hY_meas, hY_lim⟩).hasContImproperExpRSIntegral
    hY_cont

/-- In dimension `N = 1`, `mThetaInv Θ G P` has almost surely continuous sample paths on
`(0, ∞)^1` for every `G ∈ 𝓖_Θ`. -/
theorem mThetaInv_hasAEContinuousPosPaths_dimOne {Θ : Fin 1 → ℝ}
    {G : (Fin 1 → ℝ) → Ω → ℝ} (hG : MemGTheta Θ G P) :
    HasAEContinuousPosPaths (mThetaInv Θ G P) P :=
  mThetaInv_hasAEContinuousPosPaths hG.hasContImproperExpRSIntegral_dimOne

/-- In dimension `N = 1`, the pathwise Riemann-Stieltjes differential identity of `Lemma 4.1(b)`
holds unconditionally for `mThetaInv Θ G P` under `MemGTheta Θ G P`. -/
theorem mThetaInv_ae_rsIntegral_eq_dimOne {Θ : Fin 1 → ℝ}
    {G : (Fin 1 → ℝ) → Ω → ℝ} (hG : MemGTheta Θ G P) :
    ∀ᵐ ω ∂P, ∀ (s t : Fin 1 → ℝ) {g : (Fin 1 → ℝ) → ℝ},
      HasContMixedPartialsOn Finset.univ g (hyperrect (s ⊓ t) (s ⊔ t)) →
        rsIntegral g (fun r ↦ mThetaInv Θ G P (expPos r) ω) s t =
          rsIntegral (fun r ↦ g r * Real.exp (∑ i, Θ i * r i)) (fun r ↦ G r ω) s t :=
  mThetaInv_ae_rsIntegral_eq hG hG.hasContImproperExpRSIntegral_dimOne

end MThetaInverse

end Papers.arxiv_2511_11110

end
