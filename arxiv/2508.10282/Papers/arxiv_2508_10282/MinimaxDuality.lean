module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bondaschi, Michael Gastpar, "The
   Conditional Regret-Capacity Theorem for Batch Universal Prediction", arXiv:2508.10282 (v1),
   https://arxiv.org/abs/2508.10282. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10282.ConditionalSibson
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sion
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Unconditional Minimax Duality for Theorems 1 and 4 (Eqs. (9) and (55))

This module proves the unconditional minimax equalities for **Theorem 1** (Eq. (9)) and
**Theorem 4** (Eq. (55)) of Marco Bondaschi and Michael Gastpar, *"The Conditional Regret-Capacity
Theorem for Batch Universal Prediction"* (`arXiv:2508.10282v1`), without any positive marginal
batch probability hypothesis (`hbatch_pos`):

* `minimaxBatchRegret_eq_iSup_condMutualInfoENN` and `minimaxBatchRegret_eq_condMutualInfoENN`
  (Theorem 1, Eq. (9)).
* `minimaxBatchAlphaRegret_eq_iSup_condSibsonMutualInfoENN` and
  `minimaxBatchAlphaRegret_eq_condSibsonMutualInfoENN` (Theorem 4, Eq. (55), `1 < α`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2508_10282

private lemma continuousOn_finSum {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (t : Set α) (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def uniformPMF (X : Type*) [Fintype X] [Nonempty X] : PMF X :=
  PMF.ofFintype (fun _ ↦ (Fintype.card X : ℝ≥0∞)⁻¹) (by
    simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)])

private lemma uniformPMF_toReal {X : Type*} [Fintype X] [Nonempty X] (y : X) :
    (uniformPMF X y).toReal = (Fintype.card X : ℝ)⁻¹ := by
  change ((Fintype.card X : ℝ≥0∞)⁻¹).toReal = _; simp

private lemma tendsto_add_ofReal_log_one_div (C : ℝ≥0∞) :
    Tendsto (fun ε : ℝ ↦ C + ENNReal.ofReal (Real.log (1 / (1 - ε)))) (𝓝[>] (0 : ℝ)) (𝓝 C) := by
  have ht : Tendsto (fun ε : ℝ ↦ (1 : ℝ) - ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ (1 : ℝ) - ε) 0 := continuousAt_const.sub continuousAt_id
    simpa using hc.continuousWithinAt.tendsto
  have h1 : Tendsto (fun ε : ℝ ↦ 1 / (1 - ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).div ht one_ne_zero using 1; simp
  have htend_log : Tendsto (fun ε : ℝ ↦ Real.log (1 / (1 - ε))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).trans (by simp)
  simpa using tendsto_const_nhds.add (ENNReal.tendsto_ofReal htend_log)

private lemma iSup_prob_empty {Θ : Type*} [IsEmpty Θ] [MeasurableSpace Θ] (F : Measure Θ → ℝ≥0∞) :
    (⨆ (w : Measure Θ) (_ : IsProbabilityMeasure w), F w) = 0 :=
  le_antisymm (iSup₂_le fun w hw ↦ by
    have h0 : w Set.univ = 1 := hw.measure_univ
    rw [Set.univ_eq_empty_iff.2 ‹IsEmpty Θ›,
      measure_empty] at h0; exact absurd h0 zero_ne_one) bot_le

private def epsSimplex (n : ℕ) (X : Type*) [Fintype X] (ε : ℝ) : Set ((Fin n → X) → X → ℝ) :=
  {q | (∀ x y, ε / Fintype.card X ≤ q x y) ∧ (∀ x, ∑ y : X, q x y = 1)}

private lemma epsSimplex_convex {n : ℕ} {X : Type*} [Fintype X] {ε : ℝ} :
    Convex ℝ (epsSimplex n X ε) := fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ⟨fun x y ↦ by
  simpa [← add_mul, hab, smul_eq_mul] using add_le_add
    (mul_le_mul_of_nonneg_left (hq₁.1 x y) ha) (mul_le_mul_of_nonneg_left (hq₂.1 x y) hb),
  fun x ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hq₁.2 x, hq₂.2 x, mul_one, hab]⟩

private lemma epsSimplex_isClosed {n : ℕ} {X : Type*} [Fintype X] {ε : ℝ} :
    IsClosed (epsSimplex n X ε) := by
  rw [show epsSimplex n X ε = (⋂ x, ⋂ y, {q : (Fin n → X) → X → ℝ | ε / Fintype.card X ≤ q x y}) ∩
    (⋂ x, {q : (Fin n → X) → X → ℝ | ∑ y : X, q x y = 1}) by ext q; simp [epsSimplex]]
  exact (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_le continuous_const ((continuous_apply y).comp (continuous_apply x))).inter
    (isClosed_iInter fun x ↦ isClosed_eq (continuousOn_univ.1 (continuousOn_finSum Finset.univ
      (fun y (q : (Fin n → X) → X → ℝ) ↦ q x y) _ fun y _ ↦
      ((continuous_apply y).comp (continuous_apply x)).continuousOn)) continuous_const)

private lemma epsSimplex_pos {n : ℕ} {X : Type*} [Fintype X] {ε : ℝ} (hε0 : 0 < ε)
    {q : (Fin n → X) → X → ℝ} (hq : q ∈ epsSimplex n X ε) (x : Fin n → X) (y : X) : 0 < q x y :=
  lt_of_lt_of_le (div_pos hε0 (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨y⟩))) (hq.1 x y)

private def epsSimplexToPMF {n : ℕ} {X : Type*} [Fintype X] {ε : ℝ} (hε0 : 0 < ε)
    {q : (Fin n → X) → X → ℝ} (hq : q ∈ epsSimplex n X ε) (x : Fin n → X) : PMF X :=
  ⟨fun y ↦ ENNReal.ofReal (q x y), (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ (epsSimplex_pos hε0 hq x y).le,
      hq.2 x, ENNReal.ofReal_one] : ∑ y : X, ENNReal.ofReal (q x y) = 1) ▸ hasSum_fintype _⟩

private lemma epsSimplexToPMF_toReal {n : ℕ} {X : Type*} [Fintype X] {ε : ℝ} (hε0 : 0 < ε)
    {q : (Fin n → X) → X → ℝ} (hq : q ∈ epsSimplex n X ε) (x : Fin n → X) (y : X) :
    (epsSimplexToPMF hε0 hq x y).toReal = q x y :=
  ENNReal.toReal_ofReal (epsSimplex_pos hε0 hq x y).le

private lemma epsSimplexToPMF_toReal_pos {n : ℕ} {X : Type*} [Fintype X] {ε : ℝ} (hε0 : 0 < ε)
    {q : (Fin n → X) → X → ℝ} (hq : q ∈ epsSimplex n X ε) (x : Fin n → X) (y : X) :
    0 < (epsSimplexToPMF hε0 hq x y).toReal := by
  rw [epsSimplexToPMF_toReal hε0 hq x y]; exact epsSimplex_pos hε0 hq x y

private lemma mixUniform_mem_epsSimplex {n : ℕ} {X : Type*} [Fintype X] [Nonempty X]
    {ε : ℝ} (h1ε : 0 ≤ 1 - ε) (q₀ : (Fin n → X) → PMF X) :
    (fun x y ↦ (1 - ε) * (q₀ x y).toReal + ε / Fintype.card X) ∈ epsSimplex n X ε := by
  refine ⟨fun x y ↦ by linarith [mul_nonneg h1ε (ENNReal.toReal_nonneg : 0 ≤ (q₀ x y).toReal)],
    fun x ↦ ?_⟩
  have hc : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, PMF.sum_toReal_eq_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hc]; ring

private lemma sum_mul_sum_continuousOn {X : Type*} [Fintype X] {n : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (φ : ℝ → ℝ) (hφ : ∀ t : ℝ, 0 < t → ContinuousAt φ t)
    (a : (Fin n → X) → ℝ) (b c : (Fin n → X) → X → ℝ) :
    ContinuousOn (fun q : (Fin n → X) → X → ℝ ↦
      ∑ x : Fin n → X, a x * ∑ y : X, (c x y + b x y * φ (q x y))) (epsSimplex n X ε) :=
  continuousOn_finSum Finset.univ _ _ fun x _ ↦
    continuousOn_const.mul (continuousOn_finSum Finset.univ _ _ fun y _ ↦
      continuousOn_const.add (continuousOn_const.mul fun q hq ↦
        ((hφ (q x y) (epsSimplex_pos hε0 hq x y)).comp
          (f := fun q' : (Fin n → X) → X → ℝ ↦ q' x y)
          ((continuous_apply y).comp (continuous_apply x)).continuousAt).continuousWithinAt))

private lemma sum_mul_sum_convexOn {X : Type*} [Fintype X] {n : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ (Set.Ioi (0 : ℝ)) φ) (a : (Fin n → X) → ℝ) (ha_nn : ∀ x, 0 ≤ a x)
    (b c : (Fin n → X) → X → ℝ) (hb_nn : ∀ x y, 0 ≤ b x y) :
    ConvexOn ℝ (epsSimplex n X ε) (fun q : (Fin n → X) → X → ℝ ↦
      ∑ x : Fin n → X, a x * ∑ y : X, (c x y + b x y * φ (q x y))) := by
  refine ⟨epsSimplex_convex, fun q₁ hq₁ q₂ hq₂ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hinner : ∑ y : X, (c x y + b x y * φ ((u • q₁ + v • q₂) x y)) ≤
      ∑ y : X, (u * (c x y + b x y * φ (q₁ x y)) + v * (c x y + b x y * φ (q₂ x y))) := by
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hφ_le := hφ.2 (epsSimplex_pos hε0 hq₁ x y) (epsSimplex_pos hε0 hq₂ x y) hu hv huv
    simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at hφ_le ⊢
    have hc_eq : (u + v) * c x y = c x y := by rw [huv, one_mul]
    nlinarith [hb_nn x y]
  exact (mul_le_mul_of_nonneg_left hinner (ha_nn x)).trans_eq
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring)

private def finProbSimplex {Θ : Type*} (S : Finset Θ) : Set (S → ℝ) :=
  {w | (∀ θ : S, 0 ≤ w θ) ∧ ∑ θ : S, w θ = 1}

private lemma sion_minimax_epsSimplex {Θ X : Type*} [Fintype X] [Nonempty X]
    {n : ℕ} {ε C : ℝ} (hε1 : ε ≤ 1) (hε0 : 0 ≤ ε)
    (g : ((Fin n → X) → X → ℝ) → Θ → ℝ)
    (hg_cont : ∀ θ : Θ, ContinuousOn (fun q ↦ g q θ) (epsSimplex n X ε))
    (hg_conv : ∀ θ : Θ, ConvexOn ℝ (epsSimplex n X ε) (fun q ↦ g q θ))
    (hfin : ∀ (S : Finset Θ), S.Nonempty → ∀ w ∈ finProbSimplex S,
      ∃ q ∈ epsSimplex n X ε, ∑ θ : S, w θ * g q θ.1 ≤ C) :
    ∃ q ∈ epsSimplex n X ε, ∀ θ : Θ, g q θ ≤ C := by
  classical
  have hne_X : (epsSimplex n X ε).Nonempty := ⟨fun _ _ ↦ (Fintype.card X : ℝ)⁻¹,
    fun _ _ ↦ (div_eq_mul_inv ε (Fintype.card X : ℝ)).symm ▸
      mul_le_of_le_one_left (inv_nonneg.2 (Nat.cast_nonneg _)) hε1,
    fun _ ↦ by simp [Nat.cast_ne_zero.2 Fintype.card_ne_zero]⟩
  have hk_X : IsCompact (epsSimplex n X ε) :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
      epsSimplex_isClosed fun q hq x _ y _ ↦
        have hnn : ∀ y' : X, 0 ≤ q x y' :=
          fun y' ↦ (div_nonneg hε0 (Nat.cast_nonneg _)).trans (hq.1 x y')
        ⟨hnn y, (Finset.single_le_sum (fun y' _ ↦ hnn y') (Finset.mem_univ y)).trans_eq (hq.2 x)⟩
  have hfin_set : ∀ S : Finset Θ, S.Nonempty → ∃ q ∈ epsSimplex n X ε, ∀ θ ∈ S, g q θ ≤ C := by
    intro S hS
    have : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
    have hne_Y : (finProbSimplex S).Nonempty := ⟨fun _ ↦ (Fintype.card S : ℝ)⁻¹,
      fun _ ↦ inv_nonneg.2 (Nat.cast_nonneg _), by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]⟩
    have hconv_Y : Convex ℝ (finProbSimplex S) := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦
      ⟨fun θ ↦ add_nonneg (mul_nonneg ha (hw₁.1 θ)) (mul_nonneg hb (hw₂.1 θ)), by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hw₁.2, hw₂.2, mul_one, hab]⟩
    have hk_Y : IsCompact (finProbSimplex S) := by
      have hcl : IsClosed (finProbSimplex S) := by
        rw [show finProbSimplex S =
            (⋂ θ : S, {w : S → ℝ | 0 ≤ w θ}) ∩ {w : S → ℝ | ∑ θ : S, w θ = 1} by
          ext w; simp [finProbSimplex]]
        exact (isClosed_iInter fun θ ↦ isClosed_le continuous_const (continuous_apply θ)).inter
          (isClosed_eq (continuousOn_univ.1 (continuousOn_finSum Finset.univ _ _ fun θ _ ↦
            (continuous_apply θ).continuousOn)) continuous_const)
      exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hcl fun w hw θ _ ↦
        ⟨hw.1 θ, (Finset.single_le_sum (fun θ' _ ↦ hw.1 θ') (Finset.mem_univ θ)).trans_eq hw.2⟩
    let f : ((Fin n → X) → X → ℝ) → (S → ℝ) → ℝ := fun q w ↦ ∑ θ : S, w θ * g q θ.1
    obtain ⟨q₀, hq₀, w₀, hw₀, hsad⟩ := Sion.exists_isSaddlePointOn (f := f) hne_X epsSimplex_convex
      hk_X (fun w _ ↦ (continuousOn_finSum Finset.univ _ _ fun θ _ ↦
        continuousOn_const.mul (hg_cont θ.1)).lowerSemicontinuousOn)
      (fun w hw ↦ ConvexOn.quasiconvexOn ⟨epsSimplex_convex, fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ by
        simp only [f, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun θ _ ↦ ?_
        have hc := (hg_conv θ.1).2 hq₁ hq₂ ha hb hab; simp only [smul_eq_mul] at hc
        linarith [mul_le_mul_of_nonneg_left hc (hw.1 θ)]⟩)
      hconv_Y hne_Y hk_Y
      (fun q _ ↦ (continuousOn_finSum Finset.univ _ _ fun θ _ ↦
        ((continuous_apply θ).mul continuous_const).continuousOn).upperSemicontinuousOn)
      (fun q _ ↦ ConcaveOn.quasiconcaveOn ⟨hconv_Y, fun w₁ _ w₂ _ a b _ _ _ ↦ by
        simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun θ _ ↦ le_of_eq (by ring)⟩)
    obtain ⟨q', hq', hq'C⟩ := hfin S hS w₀ hw₀
    refine ⟨q₀, hq₀, fun θ hθ ↦ ?_⟩
    let wθ : S → ℝ := fun θ' ↦ if θ' = ⟨θ, hθ⟩ then 1 else 0
    have hwθ : wθ ∈ finProbSimplex S :=
      ⟨fun θ' ↦ by dsimp [wθ]; split_ifs <;> norm_num, by simp [wθ]⟩
    rw [show g q₀ θ = f q₀ wθ by simp [f, wθ]]; exact (hsad q' hq' wθ hwθ).trans hq'C
  let K : Finset Θ → Set ((Fin n → X) → X → ℝ) :=
    fun S ↦ {q ∈ epsSimplex n X ε | ∀ θ ∈ S, g q θ ≤ C}
  have hclosed_K : ∀ S : Finset Θ, IsClosed (K S) := fun S ↦ by
    rw [show K S = epsSimplex n X ε ∩ ⋂ θ ∈ S, {q ∈ epsSimplex n X ε | g q θ ≤ C} by
      ext q; simp only [K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hq, h⟩ ↦ ⟨hq, fun θ hθ ↦ ⟨hq, h θ hθ⟩⟩, fun ⟨hq, h⟩ ↦ ⟨hq,
        fun θ hθ ↦ (h θ hθ).2⟩⟩]
    exact epsSimplex_isClosed.inter
      (isClosed_biInter fun θ _ ↦ epsSimplex_isClosed.isClosed_le (hg_cont θ) continuousOn_const)
  obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
    (fun S₁ S₂ ↦ ⟨S₁ ∪ S₂,
      fun q hq ↦ ⟨hq.1, fun θ hθ ↦ hq.2 θ (Finset.mem_union_left S₂ hθ)⟩,
      fun q hq ↦ ⟨hq.1, fun θ hθ ↦ hq.2 θ (Finset.mem_union_right S₁ hθ)⟩⟩)
    (fun S ↦ S.eq_empty_or_nonempty.elim
      (fun hS ↦ let ⟨q, hq⟩ := hne_X; ⟨q, hq, fun _ h ↦ by simp [hS] at h⟩) (hfin_set S))
    (fun S ↦ hk_X.of_isClosed_subset (hclosed_K S) fun _ h ↦ h.1) hclosed_K
  rw [Set.mem_iInter] at hq; exact ⟨q, (hq ∅).1, fun θ ↦ (hq {θ}).2 θ (Finset.mem_singleton_self θ)⟩

private def finSuppPrior {Θ : Type*} [MeasurableSpace Θ] (S : Finset Θ) (w : S → ℝ) : Measure Θ :=
  ∑ θ : S, ENNReal.ofReal (w θ) • Measure.dirac θ.1

private lemma isProbabilityMeasure_finSuppPrior {Θ : Type*} [MeasurableSpace Θ]
    (S : Finset Θ) {w : S → ℝ} (hw : w ∈ finProbSimplex S) :
    IsProbabilityMeasure (finSuppPrior S w) := by
  classical
  have huniv : ∀ (T : Finset S) (μ : S → Measure Θ), (∑ i ∈ T, μ i) Set.univ =
      ∑ i ∈ T, μ i Set.univ := fun T μ ↦ by induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
  constructor; dsimp [finSuppPrior]; rw [huniv]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_sum_of_nonneg fun θ _ ↦ hw.1 θ]
  change ENNReal.ofReal (∑ θ : S, w θ) = 1; rw [hw.2, ENNReal.ofReal_one]

private lemma integral_finSuppPrior {Θ : Type*} [MeasurableSpace Θ] (S : Finset Θ)
    {w : S → ℝ} (hw : ∀ θ : S, 0 ≤ w θ) {h : Θ → ℝ} (hh : Measurable h) :
    (∫ θ, h θ ∂finSuppPrior S w) = ∑ θ : S, w θ * h θ.1 := by
  classical
  have hint_sum : ∀ T : Finset S,
      Integrable h (∑ i ∈ T, ENNReal.ofReal (w i) • Measure.dirac i.1) ∧
      (∫ θ, h θ ∂(∑ i ∈ T, ENNReal.ofReal (w i) • Measure.dirac i.1)) =
        ∑ i ∈ T, w i * h i.1 := fun T ↦ by induction T using Finset.induction_on with
    | empty => simp [integrable_zero_measure]
    | @insert a T ha ih =>
      have ha_int : Integrable h (ENNReal.ofReal (w a) • Measure.dirac a.1) :=
        (integrable_dirac' hh.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨integrable_add_measure.2 ⟨ha_int, ih.1⟩, by
        rw [integral_add_measure ha_int ih.1, ih.2, integral_smul_measure,
          integral_dirac' h a.1 hh.stronglyMeasurable, ENNReal.toReal_ofReal (hw a), smul_eq_mul]⟩
  exact (hint_sum Finset.univ).2

private lemma lintegral_finSuppPrior {Θ : Type*} [MeasurableSpace Θ] (S : Finset Θ)
    (w : S → ℝ) {f : Θ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ θ, f θ ∂finSuppPrior S w) = ∑ θ : S, ENNReal.ofReal (w θ) * f θ.1 := by
  classical
  have hsum : ∀ T : Finset S, (∫⁻ θ, f θ ∂(∑ i ∈ T, ENNReal.ofReal (w i) • Measure.dirac i.1)) =
      ∑ i ∈ T, ENNReal.ofReal (w i) * f i.1 := fun T ↦ by induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih,
        lintegral_smul_measure, lintegral_dirac' a.1 hf, smul_eq_mul]
  exact hsum Finset.univ

private lemma minimaxBatchRegret_ne_top {Θ X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (n : ℕ) (p : Θ → PMF X) :
    minimaxBatchRegret n p ≤ ENNReal.ofReal (Real.log (Fintype.card X)) := by
  rw [minimaxBatchRegret_def]
  let unif : (Fin n → X) → PMF X := fun _ ↦ uniformPMF X
  refine (iInf_le _ unif).trans ?_
  rw [maxBatchRegretENN_def]
  refine iSup_le fun θ ↦ ?_
  rw [batchRegretENN_eq_ofReal_batchRegret p unif θ fun _ y _ _ ↦ by simp [unif, uniformPMF]]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [batchRegret_def, ← mul_one (Real.log (Fintype.card X)),
    ← PMF.sum_toReal_eq_one (iidBatchPMF n (p θ)), Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_; rw [mul_comm (Real.log (Fintype.card X))]
  refine mul_le_mul_of_nonneg_left ?_ (iidBatchPMF_toReal_nonneg _ _ _)
  calc ∑ y : X, (p θ y).toReal * Real.log ((p θ y).toReal / (unif x y).toReal)
      ≤ ∑ y : X, (p θ y).toReal * Real.log (Fintype.card X) := Finset.sum_le_sum fun y _ ↦ by
        by_cases h0 : (p θ y).toReal = 0
        · simp [h0]
        · have hy_pos : 0 < (p θ y).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
          have hy1 : (p θ y).toReal ≤ 1 :=
            ENNReal.toReal_mono ENNReal.one_ne_top ((p θ).coe_le_one y)
          rw [show (unif x y).toReal = (Fintype.card X : ℝ)⁻¹ from uniformPMF_toReal y,
            div_inv_eq_mul, Real.log_mul hy_pos.ne' (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
            mul_add]
          linarith [mul_nonpos_of_nonneg_of_nonpos hy_pos.le (Real.log_nonpos hy_pos.le hy1)]
    _ = Real.log (Fintype.card X) := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Unconditional minimax equality for logarithmic batch regret over all conditional predictors
(Theorem 1, Eq. (9) supremum form, without `hbatch_pos`):
$\inf_{\hat{p}} \sup_{\theta \in \Theta} R(\hat{p}, \theta) = \sup_w I_w(\theta; Y \mid X^n)$. -/
theorem minimaxBatchRegret_eq_iSup_condMutualInfoENN {Θ X : Type*}
    [MeasurableSpace Θ] [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) :
    minimaxBatchRegret n p =
      ⨆ (w : Measure Θ) (_ : IsProbabilityMeasure w), condMutualInfoENN n p w := by
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · rw [iSup_prob_empty, minimaxBatchRegret_def]; refine le_antisymm ?_ bot_le
    refine iInf_le_of_le (fun _ ↦ uniformPMF X) ?_
    rw [maxBatchRegretENN_def]; exact iSup_le fun θ ↦ (IsEmpty.false θ).elim
  set C_enn : ℝ≥0∞ := ⨆ (w : Measure Θ) (_ : IsProbabilityMeasure w), condMutualInfoENN n p w
  have hlower : C_enn ≤ minimaxBatchRegret n p := by
    rw [minimaxBatchRegret_def]
    exact le_iInf fun pHat ↦ iSup₂_le fun w hw ↦
      @condMutualInfoENN_le_maxBatchRegretENN Θ X _ _ _ _ _ n p hp_meas w hw pHat
  set C : ℝ := C_enn.toReal
  have hC_eq : ENNReal.ofReal C = C_enn := ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlower.trans (minimaxBatchRegret_ne_top n p)))
  have hneg_log : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ -Real.log t) :=
    ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ by
      have h := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
      simp only [smul_eq_mul] at h ⊢; linarith⟩
  refine le_antisymm (ge_of_tendsto (tendsto_add_ofReal_log_one_div C_enn) ?_) hlower
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
  have h1ε : 0 < 1 - ε := sub_pos.2 hε1
  let g : ((Fin n → X) → X → ℝ) → Θ → ℝ := fun q θ ↦
    ∑ x : Fin n → X, (iidBatchPMF n (p θ) x).toReal *
      ∑ y : X, ((p θ y).toReal * Real.log (p θ y).toReal + (p θ y).toReal * (-Real.log (q x y)))
  have hfin : ∀ (S : Finset Θ), S.Nonempty → ∀ w ∈ finProbSimplex S,
      ∃ q ∈ epsSimplex n X ε, ∑ θ : S, w θ * g q θ.1 ≤ C + Real.log (1 / (1 - ε)) := by
    intro S hS w hw
    have hwMeas : IsProbabilityMeasure (finSuppPrior S w) := isProbabilityMeasure_finSuppPrior S hw
    let q₀ : (Fin n → X) → PMF X := condMixturePredictor n p (finSuppPrior S w)
    let qε : (Fin n → X) → X → ℝ := fun x y ↦ (1 - ε) * (q₀ x y).toReal + ε / Fintype.card X
    refine ⟨qε, mixUniform_mem_epsSimplex h1ε.le q₀, ?_⟩
    have hθ_le : ∀ θ : S, w θ * g qε θ.1 ≤
        w θ * (batchRegret p q₀ θ.1 + Real.log (1 / (1 - ε))) := fun θ ↦ by
      rcases eq_or_lt_of_le (hw.1 θ) with hw0 | hw_pos
      · simp [← hw0]
      refine mul_le_mul_of_nonneg_left ?_ hw_pos.le
      dsimp [g]; rw [batchRegret_def, show Real.log (1 / (1 - ε)) =
          ∑ x : Fin n → X, (iidBatchPMF n (p θ.1) x).toReal * Real.log (1 / (1 - ε)) by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul], ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hx_nn : 0 ≤ (iidBatchPMF n (p θ.1) x).toReal := iidBatchPMF_toReal_nonneg n (p θ.1) x
      by_cases hx0 : (iidBatchPMF n (p θ.1) x).toReal = 0
      · rw [hx0]; simp
      have hx_pos : 0 < (iidBatchPMF n (p θ.1) x).toReal := lt_of_le_of_ne hx_nn (Ne.symm hx0)
      rw [show (iidBatchPMF n (p θ.1) x).toReal * Real.log (1 / (1 - ε)) =
          (iidBatchPMF n (p θ.1) x).toReal *
            ∑ y : X, (p θ.1 y).toReal * Real.log (1 / (1 - ε)) by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul],
        ← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) hx_nn
      by_cases hy0 : (p θ.1 y).toReal = 0
      · simp [hy0]
      have hy_pos : 0 < (p θ.1 y).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hy0)
      have hjoint_pos : 0 < priorJointProb n p (finSuppPrior S w) x y := by
        rw [priorJointProb_def, integral_finSuppPrior S hw.1
          (h := fun θ' ↦ (iidBatchPMF n (p θ') x).toReal * (p θ' y).toReal)
          ((measurable_iidBatchPMF_toReal hp_meas x).mul (hp_meas y))]
        exact (mul_pos hw_pos (mul_pos hx_pos hy_pos)).trans_le (Finset.single_le_sum (fun θ' _ ↦
          mul_nonneg (hw.1 θ') (mul_nonneg (iidBatchPMF_toReal_nonneg n (p θ'.1) x)
            (ENNReal.toReal_nonneg : 0 ≤ (p θ'.1 y).toReal))) (Finset.mem_univ θ))
      have hbatch_pos : 0 < priorBatchProb n p (finSuppPrior S w) x := by
        rw [← sum_priorJointProb_eq_priorBatchProb hp_meas (finSuppPrior S w) x]
        exact hjoint_pos.trans_le (Finset.single_le_sum
          (fun y' _ ↦ priorJointProb_nonneg n p (finSuppPrior S w) x y') (Finset.mem_univ y))
      have hq0_pos : 0 < (q₀ x y).toReal := by
        dsimp [q₀]; rw [condMixturePredictor_toReal_of_pos hp_meas _ x y hbatch_pos]
        exact div_pos hjoint_pos hbatch_pos
      have hqε_ge : (1 - ε) * (q₀ x y).toReal ≤ qε x y := by
        dsimp [qε]; linarith [div_nonneg hε0.le (Nat.cast_nonneg (α := ℝ) (Fintype.card X))]
      have hlog_le := Real.log_le_log (mul_pos h1ε hq0_pos) hqε_ge
      rw [Real.log_mul h1ε.ne' hq0_pos.ne'] at hlog_le
      rw [Real.log_div hy_pos.ne' hq0_pos.ne', one_div, Real.log_inv]; nlinarith
    have hmeas_reg : Measurable fun θ ↦ batchRegret p q₀ θ := by
      simp_rw [batchRegret_def]
      exact Finset.measurable_sum Finset.univ fun x _ ↦
        (measurable_iidBatchPMF_toReal hp_meas x).mul (Finset.measurable_sum Finset.univ
          fun y _ ↦ (hp_meas y).mul ((hp_meas y).div_const _).log)
    have hI_le_C : condMutualInfo n p (finSuppPrior S w) ≤ C := by
      have hI_le : condMutualInfoENN n p (finSuppPrior S w) ≤ C_enn := le_iSup₂ (f :=
        fun (w : Measure Θ) (_ : IsProbabilityMeasure w) ↦ condMutualInfoENN n p w)
        (finSuppPrior S w) hwMeas
      rwa [← hC_eq, condMutualInfoENN_eq_ofReal_condMutualInfo (n := n) hp_meas,
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hI_le
    calc ∑ θ : S, w θ * g qε θ.1
        ≤ ∑ θ : S, w θ * (batchRegret p q₀ θ.1 + Real.log (1 / (1 - ε))) :=
          Finset.sum_le_sum fun θ _ ↦ hθ_le θ
      _ = condMutualInfo n p (finSuppPrior S w) + Real.log (1 / (1 - ε)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw.2, one_mul]
          rw [condMutualInfo_def, integral_finSuppPrior S hw.1 hmeas_reg]
      _ ≤ C + Real.log (1 / (1 - ε)) := by gcongr
  obtain ⟨q, hq, hq_le⟩ := sion_minimax_epsSimplex hε1.le hε0.le g
    (fun θ ↦ sum_mul_sum_continuousOn hε0 (fun t ↦ -Real.log t)
      (fun t ht ↦ (Real.continuousAt_log ht.ne').neg) _ _ _)
    (fun θ ↦ sum_mul_sum_convexOn hε0 (fun t ↦ -Real.log t) hneg_log
      _ (fun x ↦ iidBatchPMF_toReal_nonneg n (p θ) x) _ _ fun _ _ ↦ ENNReal.toReal_nonneg) hfin
  let pHat : (Fin n → X) → PMF X := epsSimplexToPMF hε0 hq
  rw [minimaxBatchRegret_def]
  refine (iInf_le _ pHat).trans ?_
  rw [maxBatchRegretENN_def]
  refine iSup_le fun θ ↦ ?_
  have hg_eq : g q θ = batchRegret p pHat θ := by
    dsimp [g]; rw [batchRegret_def]
    refine Finset.sum_congr rfl fun x _ ↦ congrArg _ (Finset.sum_congr rfl fun y _ ↦ ?_)
    by_cases hy0 : (p θ y).toReal = 0
    · simp [hy0]
    · rw [epsSimplexToPMF_toReal hε0 hq x y, Real.log_div hy0 (epsSimplex_pos hε0 hq x y).ne']; ring
  rw [batchRegretENN_eq_ofReal_batchRegret p pHat θ fun x y _ _ h0 ↦
    (epsSimplexToPMF_toReal_pos hε0 hq x y).ne' (by simp [pHat, h0]), ← hg_eq]
  exact (ENNReal.ofReal_le_ofReal (hq_le θ)).trans (ENNReal.ofReal_add_le.trans_eq (by rw [hC_eq]))

/-- **Theorem 1 (Eq. (9), without `hbatch_pos`)**:
If $w^*$ maximizes conditional mutual information $I_w(\theta; Y \mid X^n)$ over all probability
priors on $\Theta$, then `minimaxBatchRegret n p = condMutualInfoENN n p wStar`. -/
theorem minimaxBatchRegret_eq_condMutualInfoENN {Θ X : Type*}
    [MeasurableSpace Θ] [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {n : ℕ} {p : Θ → PMF X} (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (wStar : Measure Θ) [hwStar : IsProbabilityMeasure wStar]
    (hmax : ∀ w : Measure Θ, IsProbabilityMeasure w →
      condMutualInfoENN n p w ≤ condMutualInfoENN n p wStar) :
    minimaxBatchRegret n p = condMutualInfoENN n p wStar :=
  (minimaxBatchRegret_eq_iSup_condMutualInfoENN hp_meas).trans (le_antisymm (iSup₂_le hmax)
    (le_iSup₂ (f := fun (w : Measure Θ) (_ : IsProbabilityMeasure w) ↦
      condMutualInfoENN n p w) wStar hwStar))

private lemma minimaxBatchAlphaRegret_ne_top {Θ X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α)
    (n : ℕ) (p : Θ → PMF X) :
    minimaxBatchAlphaRegret n α p ≤ ENNReal.ofReal (Real.log (Fintype.card X)) := by
  rw [minimaxBatchAlphaRegret_def]
  let unif : (Fin n → X) → PMF X := fun _ ↦ uniformPMF X
  refine (iInf_le _ unif).trans ?_; rw [maxBatchAlphaRegretENN_def]; refine iSup_le fun θ ↦ ?_
  have hunif : ∀ x y, 0 < (unif x y).toReal := fun _ y ↦ by
    dsimp [unif]; rw [uniformPMF_toReal]; exact inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.2 hα
  have hc : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have hmom_le : batchAlphaMoment α p unif θ ≤ (Fintype.card X : ℝ) ^ (α - 1) := by
    rw [batchAlphaMoment_def]
    refine (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_
      (iidBatchPMF_toReal_nonneg n (p θ) x)).trans_eq
      (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])
    rw [pmfRenyiSum_eq_sum_rpow hα0 (p θ) (unif x) (hunif x)]
    calc ∑ y : X, (p θ y).toReal ^ α * (unif x y).toReal ^ (1 - α)
        = (Fintype.card X : ℝ) ^ (α - 1) * ∑ y : X, (p θ y).toReal ^ α := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [show (unif x y).toReal = (Fintype.card X : ℝ)⁻¹ from uniformPMF_toReal y,
            Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, neg_sub, mul_comm]
      _ ≤ (Fintype.card X : ℝ) ^ (α - 1) * ∑ y : X, (p θ y).toReal :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦
            Real.rpow_le_self_of_le_one ENNReal.toReal_nonneg
              (ENNReal.toReal_mono ENNReal.one_ne_top ((p θ).coe_le_one y)) hα.le)
            (Real.rpow_nonneg hc.le _)
      _ = (Fintype.card X : ℝ) ^ (α - 1) := by rw [PMF.sum_toReal_eq_one, mul_one]
  rw [batchAlphaRegretENN_eq_ofReal_of_support hα p unif θ fun x y _ _ h0 ↦
    (hunif x y).ne' (by simp [h0])]
  refine ENNReal.ofReal_le_ofReal ?_; rw [batchAlphaRegret_def]
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log (batchAlphaMoment_pos α p unif θ hunif)
    hmom_le) (inv_nonneg.2 hα1.le)).trans_eq
    (by rw [Real.log_rpow hc, inv_mul_cancel_left₀ hα1.ne'])

private lemma rpow_convexOn_Ioi_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ r) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; rw [zero_mul, zero_add, hab, one_mul]; exact hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  have hlog : a * Real.log x + b * Real.log y ≤ Real.log (a * x + b * y) := by
    simpa [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  have hexp := (Real.exp_le_exp.2 (show r * Real.log (a * x + b * y) ≤
      a * (r * Real.log x) + b * (r * Real.log y) by
    linarith [mul_le_mul_of_nonpos_left hlog hr])).trans
    (by simpa [smul_eq_mul] using convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)
  simpa [Real.rpow_def_of_pos hxy, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy,
    mul_comm r, smul_eq_mul] using hexp

/-- Unconditional minimax equality for batch $\alpha$-regret over all conditional predictors for
$\alpha > 1$ (Theorem 4, Eq. (55) supremum form, without `hbatch_pos`):
$\inf_{\hat{p}} \sup_{\theta \in \Theta} R_\alpha(\hat{p}, \theta) =
\sup_w I_\alpha^w(\theta, Y \mid X^n)$. -/
theorem minimaxBatchAlphaRegret_eq_iSup_condSibsonMutualInfoENN {Θ X : Type*}
    [MeasurableSpace Θ] [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {α : ℝ} (hα : 1 < α) {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal) :
    minimaxBatchAlphaRegret n α p =
      ⨆ (w : Measure Θ) (_ : IsProbabilityMeasure w), condSibsonMutualInfoENN α n p w := by
  have hα0 : 0 < α := zero_lt_one.trans hα; have hα1 : 0 < α - 1 := sub_pos.2 hα
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · rw [iSup_prob_empty, minimaxBatchAlphaRegret_def]; refine le_antisymm ?_ bot_le
    refine iInf_le_of_le (fun _ ↦ uniformPMF X) ?_
    rw [maxBatchAlphaRegretENN_def]; exact iSup_le fun θ ↦ (IsEmpty.false θ).elim
  set C_enn : ℝ≥0∞ :=
    ⨆ (w : Measure Θ) (_ : IsProbabilityMeasure w), condSibsonMutualInfoENN α n p w
  have hlower : C_enn ≤ minimaxBatchAlphaRegret n α p := by
    rw [minimaxBatchAlphaRegret_def]; exact le_iInf fun pHat ↦ iSup₂_le fun w hw ↦
      @condSibsonMutualInfoENN_le_maxBatchAlphaRegretENN Θ X _ _ _ _ _ hα n p w hw pHat
  set C : ℝ := C_enn.toReal
  have hC_eq : ENNReal.ofReal C = C_enn := ENNReal.ofReal_toReal (ne_top_of_le_ne_top
    ENNReal.ofReal_ne_top (hlower.trans (minimaxBatchAlphaRegret_ne_top hα n p)))
  refine le_antisymm (ge_of_tendsto (tendsto_add_ofReal_log_one_div C_enn) ?_) hlower
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
  have h1ε : 0 < 1 - ε := sub_pos.2 hε1
  let B : ℝ := (1 - ε) ^ (1 - α) * Real.exp ((α - 1) * C)
  let g : ((Fin n → X) → X → ℝ) → Θ → ℝ := fun q θ ↦
    ∑ x : Fin n → X, (iidBatchPMF n (p θ) x).toReal *
      ∑ y : X, (0 + (p θ y).toReal ^ α * (q x y) ^ (1 - α))
  have hfin : ∀ (S : Finset Θ), S.Nonempty → ∀ w ∈ finProbSimplex S,
      ∃ q ∈ epsSimplex n X ε, ∑ θ : S, w θ * g q θ.1 ≤ B := by
    intro S hS w hw
    have hwMeas : IsProbabilityMeasure (finSuppPrior S w) := isProbabilityMeasure_finSuppPrior S hw
    let q₀ : (Fin n → X) → PMF X := condAlphaNMLPredictor α n p (finSuppPrior S w)
    let qε : (Fin n → X) → X → ℝ := fun x y ↦ (1 - ε) * (q₀ x y).toReal + ε / Fintype.card X
    refine ⟨qε, mixUniform_mem_epsSimplex h1ε.le q₀, ?_⟩
    have hq0_pos_of : ∀ θ : S, w θ ≠ 0 → ∀ x y, (iidBatchPMF n (p θ.1) x).toReal ≠ 0 →
        (p θ.1 y).toReal ≠ 0 → 0 < (q₀ x y).toReal := fun θ hw_ne x y hx0 hy0 ↦ by
      have hAy : 0 < priorAlphaJointWeight α n p (finSuppPrior S w) x y := by
        rw [priorAlphaJointWeight_def, integral_finSuppPrior S hw.1
          (h := fun θ' ↦ (iidBatchPMF n (p θ') x).toReal * (p θ' y).toReal ^ α)
          ((measurable_iidBatchPMF_toReal hp_meas x).mul ((hp_meas y).pow_const α))]
        exact (mul_pos (lt_of_le_of_ne (hw.1 θ) (Ne.symm hw_ne)) (mul_pos
          (lt_of_le_of_ne (iidBatchPMF_toReal_nonneg n (p θ.1) x) (Ne.symm hx0))
          (Real.rpow_pos_of_pos (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hy0)) α))).trans_le
          (Finset.single_le_sum (fun θ' _ ↦ mul_nonneg (hw.1 θ') (mul_nonneg
            (iidBatchPMF_toReal_nonneg n (p θ'.1) x)
            (Real.rpow_nonneg (ENNReal.toReal_nonneg : 0 ≤ (p θ'.1 y).toReal) α)))
            (Finset.mem_univ θ))
      have hSx : 0 < condSibsonPartition α n p (finSuppPrior S w) x := by
        rw [condSibsonPartition_def]
        exact (Real.rpow_pos_of_pos hAy α⁻¹).trans_le (Finset.single_le_sum (fun y' _ ↦
          Real.rpow_nonneg (priorAlphaJointWeight_nonneg α n p (finSuppPrior S w) x y') α⁻¹)
          (Finset.mem_univ y))
      dsimp [q₀]; rw [condAlphaNMLPredictor_toReal_of_pos α n p (finSuppPrior S w) x y hSx]
      exact div_pos (Real.rpow_pos_of_pos hAy α⁻¹) hSx
    have hθ_le : ∀ θ : S, w θ * g qε θ.1 ≤
        (1 - ε) ^ (1 - α) * (w θ * batchAlphaMoment α p q₀ θ.1) := fun θ ↦ by
      rcases eq_or_lt_of_le (hw.1 θ) with hw0 | hw_pos
      · simp [← hw0]
      rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ hw_pos.le
      dsimp [g]; rw [batchAlphaMoment_def, Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hx0 : (iidBatchPMF n (p θ.1) x).toReal = 0
      · rw [hx0]; simp
      rw [mul_left_comm, pmfRenyiSum_eq_sum_rpow_of_support hα0 (p θ.1) (q₀ x)
        (fun y hy ↦ hq0_pos_of θ hw_pos.ne' x y hx0 hy)]
      refine mul_le_mul_of_nonneg_left ?_ (iidBatchPMF_toReal_nonneg n (p θ.1) x)
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hy0 : (p θ.1 y).toReal = 0
      · simp [hy0, Real.zero_rpow hα0.ne']
      have hq0_pos := hq0_pos_of θ hw_pos.ne' x y hx0 hy0
      have hrpow_le :=
        Real.rpow_le_rpow_of_nonpos (mul_pos h1ε hq0_pos) (show (1 - ε) * (q₀ x y).toReal ≤
          qε x y by
        dsimp [qε]; linarith [div_nonneg hε0.le (Nat.cast_nonneg (α :=
          ℝ) (Fintype.card X))]) (sub_nonpos.2 hα.le)
      rw [Real.mul_rpow h1ε.le hq0_pos.le] at hrpow_le
      simpa [zero_add, mul_left_comm] using mul_le_mul_of_nonneg_left hrpow_le
        (Real.rpow_nonneg (ENNReal.toReal_nonneg : 0 ≤ (p θ.1 y).toReal) α)
    have hmom_sum_le : ∑ θ : S, w θ * batchAlphaMoment α p q₀ θ.1 ≤ Real.exp ((α - 1) * C) := by
      have hofReal_eq : ENNReal.ofReal (∑ θ : S, w θ * batchAlphaMoment α p q₀ θ.1) =
          ∫⁻ θ, batchAlphaMomentENN α p q₀ θ ∂finSuppPrior S w := by
        rw [lintegral_finSuppPrior S w (measurable_batchAlphaMomentENN hα hp_meas q₀),
          ENNReal.ofReal_sum_of_nonneg fun θ _ ↦ mul_nonneg (hw.1 θ) (by
            rw [batchAlphaMoment_def]; exact Finset.sum_nonneg fun x _ ↦
              mul_nonneg (iidBatchPMF_toReal_nonneg _ _ _) (pmfRenyiSum_nonneg _ _ _))]
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        rcases eq_or_lt_of_le (hw.1 θ) with hw0 | hw_pos
        · simp [← hw0]
        rw [ENNReal.ofReal_mul hw_pos.le, batchAlphaMomentENN_eq_ofReal_of_support hα p q₀ θ.1
          fun x y hx hy hq0 ↦ by
            have hpos := hq0_pos_of θ hw_pos.ne' x y
              (ENNReal.toReal_pos hx ((iidBatchPMF n (p θ.1)).apply_ne_top x)).ne'
              (ENNReal.toReal_pos hy ((p θ.1).apply_ne_top y)).ne'
            simp [hq0] at hpos]
      have hS_le_exp : ∑ x : Fin n → X,
          (condSibsonPartition α n p (finSuppPrior S w) x) ^ α ≤ Real.exp ((α - 1) * C) := by
        have hI_le : condSibsonMutualInfoENN α n p (finSuppPrior S w) ≤ C_enn := le_iSup₂ (f :=
          fun (w : Measure Θ) (_ : IsProbabilityMeasure w) ↦ condSibsonMutualInfoENN α n p w)
          (finSuppPrior S w) hwMeas
        rw [← hC_eq, condSibsonMutualInfoENN_eq_closedForm (n := n) hα hp_meas,
          ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hI_le
        have hmul_le := mul_le_mul_of_nonneg_left hI_le hα1.le
        rw [← mul_assoc, mul_inv_cancel₀ hα1.ne', one_mul] at hmul_le
        exact (Real.exp_log (zero_lt_one.trans_le (one_le_sum_condSibsonPartition_rpow
          (n := n) hα hp_meas _))).symm.trans_le (Real.exp_le_exp.2 hmul_le)
      rw [lintegral_batchAlphaMomentENN_condAlphaNMLPredictor hα hp_meas] at hofReal_eq
      exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1
        (hofReal_eq.le.trans (ENNReal.ofReal_le_ofReal hS_le_exp))
    exact (Finset.sum_le_sum fun θ _ ↦ hθ_le θ).trans_eq (Finset.mul_sum _ _ _).symm |>.trans
      (mul_le_mul_of_nonneg_left hmom_sum_le (Real.rpow_nonneg h1ε.le _))
  obtain ⟨q, hq, hq_le⟩ := sion_minimax_epsSimplex hε1.le hε0.le g
    (fun θ ↦ sum_mul_sum_continuousOn hε0 (fun t ↦ t ^ (1 - α))
      (fun t ht ↦ Real.continuousAt_rpow_const t (1 - α) (Or.inl ht.ne')) _ _ _)
    (fun θ ↦ sum_mul_sum_convexOn hε0 (fun t ↦ t ^ (1 - α))
      (rpow_convexOn_Ioi_of_nonpos (sub_nonpos.2 hα.le))
      _ (fun x ↦ iidBatchPMF_toReal_nonneg n (p θ) x) _ _ fun _ _ ↦
      Real.rpow_nonneg ENNReal.toReal_nonneg α) hfin
  let pHat : (Fin n → X) → PMF X := epsSimplexToPMF hε0 hq
  rw [minimaxBatchAlphaRegret_def]; refine (iInf_le _ pHat).trans ?_
  rw [maxBatchAlphaRegretENN_def]; refine iSup_le fun θ ↦ ?_
  have hmom_eq : batchAlphaMoment α p pHat θ = g q θ := by
    dsimp [g]; rw [batchAlphaMoment_def]; refine Finset.sum_congr rfl fun x _ ↦ congrArg _ ?_
    rw [pmfRenyiSum_eq_sum_rpow hα0 (p θ) (pHat x) (epsSimplexToPMF_toReal_pos hε0 hq x)]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [epsSimplexToPMF_toReal hε0 hq x y, zero_add]
  have hreg_le : batchAlphaRegret α p pHat θ ≤ C + Real.log (1 / (1 - ε)) := by
    rw [batchAlphaRegret_def, hmom_eq]
    have hlog_le := Real.log_le_log
      (hmom_eq ▸ batchAlphaMoment_pos α p pHat θ (epsSimplexToPMF_toReal_pos hε0 hq)) (hq_le θ)
    rw [show Real.log B = (1 - α) * Real.log (1 - ε) + (α - 1) * C by
      dsimp [B]; rw [Real.log_mul (Real.rpow_pos_of_pos h1ε _).ne' (Real.exp_pos _).ne',
        Real.log_rpow h1ε, Real.log_exp]] at hlog_le
    exact (mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.2 hα1.le)).trans_eq (by
      rw [one_div, Real.log_inv]; field_simp [hα1.ne']; ring)
  rw [batchAlphaRegretENN_eq_ofReal_of_support hα p pHat θ fun x y _ _ h0 ↦
    (epsSimplexToPMF_toReal_pos hε0 hq x y).ne' (by simp [pHat, h0])]
  exact (ENNReal.ofReal_le_ofReal hreg_le).trans (ENNReal.ofReal_add_le.trans_eq (by rw [hC_eq]))

/-- **Theorem 4 (Eq. (55), without `hbatch_pos`)**: For $\alpha > 1$, if $w^*$ maximizes
conditional Sibson mutual information $I_\alpha^w(\theta, Y \mid X^n)$ over probability priors,
then `minimaxBatchAlphaRegret n α p = condSibsonMutualInfoENN α n p wStar`. -/
theorem minimaxBatchAlphaRegret_eq_condSibsonMutualInfoENN {Θ X : Type*}
    [MeasurableSpace Θ] [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {α : ℝ} (hα : 1 < α) {n : ℕ} {p : Θ → PMF X}
    (hp_meas : ∀ y : X, Measurable fun θ ↦ (p θ y).toReal)
    (wStar : Measure Θ) [hwStar : IsProbabilityMeasure wStar]
    (hmax : ∀ w : Measure Θ, IsProbabilityMeasure w →
      condSibsonMutualInfoENN α n p w ≤ condSibsonMutualInfoENN α n p wStar) :
    minimaxBatchAlphaRegret n α p = condSibsonMutualInfoENN α n p wStar :=
  (minimaxBatchAlphaRegret_eq_iSup_condSibsonMutualInfoENN hα hp_meas).trans (le_antisymm
    (iSup₂_le hmax) (le_iSup₂ (f := fun (w : Measure Θ) (_ : IsProbabilityMeasure w) ↦
      condSibsonMutualInfoENN α n p w) wStar hwStar))

end Papers.arxiv_2508_10282
