module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Wang, Gennady Samorodnitsky,
   "Clustering of large deviations events in heavy-tailed moving average processes: The
   catastrophe principle in the short-memory case", arXiv:2506.10256,
   https://arxiv.org/abs/2506.10256, DOI: https://doi.org/10.1016/j.spa.2025.104850. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10256.ExitTimes
public import Papers.arxiv_2506_10256.PointProcessLimit
public import Papers.arxiv_2506_10256.RangeCatastrophe

import PaperLib.Probability.RegularVariation.SingleBigJump
import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.Probability.ConditionalProbability

/-!
# Conditional Cluster-Size Weak Convergence for Heavy-Tailed Moving Averages

Common-window jump-sum asymptotics, exit-time equivalence estimates, conditional weak convergence
of $(J_n^{\Psi, +} / n,\; (-J_n^{\Psi, -}) / n)$ given $B_0(n, \Gamma)$ to `clusterSizeLimitLaw`,
the $\Psi = \Gamma$ specialization (including $(J_n^+ / n,\; (-J_n^-) / n)$), and matrix/witness
instantiations (`arXiv:2506.10256v1`), proved under standard Lean axioms.

## Source correspondence (`ClusteringLDPheavy0609.tex`)
* `\label{thm:cluster_size}`: `tendsto_cond_rescaledClusterExit`,
  `tendsto_finiteMeasure_cond_rescaledClusterExit`, `tendsto_cond_integral_rescaledClusterExit`,
  `tendsto_cond_rescaledClusterExit_self`.
* `\label{rk:spec.psi}`, `\label{e:first.stop}`: `tendsto_cond_rescaledClusterExit_self`,
  `tendsto_cond_firstStop_lastStop`.
* `\label{claim:small_common_sum}`, `\label{e:23.1}`, `\label{e:23.2}`, `\label{e:cond.p.big}`,
  `\label{e:terms.13}`: `commonJumpSum`, `tendsto_symmDiff_commonJumpSum_div`,
  `tendsto_not_mem_commonJumpSum_inter_exit_div`, `tendsto_cond_not_mem_commonJumpSum_inter_exit`,
  `tendsto_mem_commonJumpSum_inter_compl_exit_div`,
  `tendsto_mem_commonJumpSum_inter_compl_exit_div_inter`,
  `tendsto_cond_exit_given_commonJumpSum_inter_rareEvent`,
  `tendsto_cond_rescaledClusterExit_Ici_prod`.
-/

public section
noncomputable section
open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise ProbabilityTheory Topology
namespace Papers.arxiv_2506_10256

/-! ### 1. Common-Window Sum and Local Helpers -/

/-- Common-window innovation sum $T_n(\theta_1, \theta_2, \omega) \coloneqq
\sum_{i = \lfloor n \theta_1 \rfloor}^{\lfloor n (1 - \theta_2) \rfloor} \mathcal{A} Z_i(\omega)$
responsible for joint forward and backward cluster persistence. -/
def commonJumpSum {Ω : Type*} {d : ℕ}
    (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (θ₁ θ₂ : ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ i ∈ Finset.Icc ⌊(n : ℝ) * θ₁⌋ ⌊(n : ℝ) * (1 - θ₂)⌋, 𝒜 (Z i ω)

/-- Unapplied definitional equality for `commonJumpSum`. -/
theorem commonJumpSum_def {Ω : Type*} {d : ℕ}
    (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (θ₁ θ₂ : ℝ) (n : ℕ) :
    commonJumpSum 𝒜 Z θ₁ θ₂ n = fun ω ↦
      ∑ i ∈ Finset.Icc ⌊(n : ℝ) * θ₁⌋ ⌊(n : ℝ) * (1 - θ₂)⌋, 𝒜 (Z i ω) := by rfl

/-- Pointwise evaluation of `commonJumpSum`. -/
@[simp, grind =]
theorem commonJumpSum_apply {Ω : Type*} {d : ℕ}
    (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)) (θ₁ θ₂ : ℝ) (n : ℕ) (ω : Ω) :
    commonJumpSum 𝒜 Z θ₁ θ₂ n ω =
      ∑ i ∈ Finset.Icc ⌊(n : ℝ) * θ₁⌋ ⌊(n : ℝ) * (1 - θ₂)⌋, 𝒜 (Z i ω) := by rfl

private lemma measureReal_sdiff_quad_eq {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {s t : Set (ℝ × ℝ)} (hst : t ⊆ s) (ht : MeasurableSet t)
    (hsub : s \ t ⊆ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))ᶜ)
    (hs0 : μ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))ᶜ = 0) : μ.real t = μ.real s := by
  linarith [measureReal_sdiff hst ht (measure_ne_top μ _),
    show μ.real (s \ t) = 0 by rw [measureReal_def, measure_mono_null hsub hs0]; simp]

private lemma ceil_sub_one_le_floor (x : ℝ) : ⌈x⌉ - 1 ≤ ⌊x⌋ :=
  Int.le_floor.mpr (by push_cast; linarith [Int.ceil_lt_add_one x])

private lemma floor_mul_le_natCast {n : ℕ} {θ : ℝ} (hθ : θ ≤ 1) : ⌊(n : ℝ) * θ⌋ ≤ (n : ℤ) :=
  Int.cast_le (R := ℝ).mp <| by
    push_cast; exact (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg n) hθ)

private lemma eventually_two_le_ceil_mul (θ : ℝ) : ∀ᶠ n : ℕ in atTop, 0 < θ → 2 ≤ ⌈(n : ℝ) * θ⌉ :=
  if hθ : 0 < θ then (eventually_gt_atTop ⌈1 / θ⌉₊).mono fun _ hn _ ↦ Int.le_of_sub_one_lt <|
    Int.lt_ceil.mpr <| by
      simpa using (div_lt_iff₀ hθ).mp ((Nat.le_ceil (1 / θ)).trans_lt (Nat.cast_lt.mpr hn))
  else Eventually.of_forall fun _ h ↦ (hθ h).elim

private lemma tailMeasureEuclidean_mapCLE_frontier_zero {d : ℕ}
    (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Ψ : Set (EuclideanSpace ℝ (Fin d))}
    (hfront : tailMeasureEuclidean ν (frontier (𝒜 ⁻¹' Ψ)) = 0) :
    tailMeasureEuclidean (mapContinuousLinearEquivTailMeasure ν 𝒜) (frontier Ψ) = 0 := by
  rw [tailMeasureEuclidean_apply _ isClosed_frontier.measurableSet,
    mapContinuousLinearEquivTailMeasure_apply ν 𝒜
      (measurableSet_imageEuclidean isClosed_frontier.measurableSet),
    preimageEuclidean_imageEuclidean, Set.preimage_sdiff,
    show 𝒜 ⁻¹' frontier Ψ = frontier (𝒜 ⁻¹' Ψ) from 𝒜.toHomeomorph.preimage_frontier Ψ,
    show 𝒜 ⁻¹' ({0} : Set _) = {0} from Set.ext fun _ ↦ map_eq_zero_iff 𝒜 𝒜.injective,
    measure_sdiff_null (tailMeasureEuclidean_singleton_zero ν), hfront, mul_zero]

section Helpers
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma cond_real_eq_inter_div {B : Set Ω} (hB : NullMeasurableSet B P) (E : Set Ω) :
    (P[|B]).real E = P.real (E ∩ B) / P.real B := by
  have hae := hB.toMeasurable_ae_eq.symm
  rw [cond_congr_ae hae, measureReal_def, cond_apply (measurableSet_toMeasurable P _),
    ← measure_congr hae, ← measure_congr (hae.inter .rfl), Set.inter_comm, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, div_eq_inv_mul]

private lemma measureReal_union3_le (A B C : Set Ω) :
    P.real (A ∪ B ∪ C) ≤ P.real A + P.real B + P.real C :=
  (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)

private lemma tendsto_cond_sub_of_null {B X Y : ℕ → Set Ω}
    (h1 : Tendsto (fun n ↦ (P[|B n]).real (X n \ Y n)) atTop (𝓝 0))
    (h2 : Tendsto (fun n ↦ (P[|B n]).real (Y n \ X n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P[|B n]).real (X n) - (P[|B n]).real (Y n)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) ?_ (by simpa only [add_zero] using h1.add h2))
  refine Eventually.of_forall fun n ↦ ?_
  have hle s t : (P[|B n]).real s - (P[|B n]).real t ≤ (P[|B n]).real (s \ t) :=
    sub_le_iff_le_add'.mpr <| (measureReal_mono (fun _ h ↦
      or_iff_not_imp_left.mpr fun ht ↦ ⟨h, ht⟩) (measure_ne_top _ _)).trans
        (measureReal_union_le _ _)
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨by linarith [hle (X n) (Y n), measureReal_nonneg (μ := P[|B n]) (s := Y n \ X n)],
    by linarith [hle (Y n) (X n), measureReal_nonneg (μ := P[|B n]) (s := X n \ Y n)]⟩

variable {d : ℕ} {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
  (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
include h_ident

private lemma nullMeasurableSet_commonJumpSum
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΨ : MeasurableSet Ψ) (θ₁ θ₂ : ℝ) (n : ℕ) :
    NullMeasurableSet {ω | commonJumpSum 𝒜.toContinuousLinearMap Z θ₁ θ₂ n ω ∈ (n : ℝ) • Ψ} P :=
  (Finset.aemeasurable_fun_sum _ fun i _ ↦ 𝒜.continuous.measurable.comp_aemeasurable
    (h_ident i).aemeasurable_fst).nullMeasurable (measurableSet_nat_smul n hΨ)

private lemma measureReal_map_preimage_eq
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (i : ℤ) :
    P.real {ω | 𝒜 (Z i ω) ∈ S} = P.real {ω | 𝒜 (Z 0 ω) ∈ S} :=
  congrArg ENNReal.toReal (((h_ident i).comp 𝒜.continuous.measurable).measure_mem_eq hS)

variable [IsProbabilityMeasure P] {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
  (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α)
include hRV

private lemma nullMeasurableSet_rareEvent (hα : 1 < α)
    {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hA_sum : Summable fun i : ℤ ↦ ‖A i‖) {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : MeasurableSet Γ) (n : ℕ) (j : ℤ) : NullMeasurableSet (rareEvent A Z n Γ j) P :=
  (rareEvent_def A Z n Γ j).symm ▸ (aemeasurable_partialSum hA_sum h_ident hRV hα
    n j).nullMeasurable (measurableSet_nat_smul n hΓ)

private lemma eventually_single_tail_pos
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) :
    ∀ᶠ n : ℕ in atTop, 0 < P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ} := by
  obtain ⟨hΓ_m, hΓ_b, hΓ_pos, hΓ_f⟩ := isFailureSet_iff.mp hΓ
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (isVaguelyRegularlyVarying_iff.mp hRV).2.1, ((hRV.tendsto_map_tail_ratio
    (h_ident 0).aemeasurable_fst 𝒜 hΓ_m hΓ_b hΓ_f).comp tendsto_natCast_atTop_atTop).eventually
    (lt_mem_nhds hΓ_pos)] with _ hn hr using (div_pos_iff_of_pos_right hn).mp hr

private lemma tendsto_tail_ratio_cle
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Ψ Γ : Set (EuclideanSpace ℝ (Fin d))} (hΨ : IsFailureSet ν 𝒜 Ψ) (hΓ : IsFailureSet ν 𝒜 Γ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Ψ} /
        P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ}) atTop (𝓝 ((tailMeasureEuclidean ν).real
      (𝒜 ⁻¹' Ψ) / (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ))) := by
  obtain ⟨hΨ_m, hΨ_b, _, hΨ_f⟩ := isFailureSet_iff.mp hΨ
  obtain ⟨hΓ_m, hΓ_b, hΓ_pos, hΓ_f⟩ := isFailureSet_iff.mp hΓ
  have hZ0 := (h_ident 0).aemeasurable_fst
  refine (((hRV.tendsto_map_tail_ratio hZ0 𝒜 hΨ_m hΨ_b hΨ_f).comp tendsto_natCast_atTop_atTop).div
    ((hRV.tendsto_map_tail_ratio hZ0 𝒜 hΓ_m hΓ_b hΓ_f).comp tendsto_natCast_atTop_atTop)
    hΓ_pos.ne').congr' <| (tendsto_natCast_atTop_atTop.eventually
      (isVaguelyRegularlyVarying_iff.mp hRV).2.1).mono fun _ hn ↦
        div_div_div_cancel_right₀ hn.ne' _ _

end Helpers

private lemma exitWindow_endpoints {Ω : Type*} (B : ℤ → Set Ω) {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁)
    (hθ₂ : 0 ≤ θ₂) (hsum : θ₁ + θ₂ < 1) (hne : (θ₁, θ₂) ≠ (0, 0)) {n : ℕ} (hn1 : 1 ≤ n)
    (hc1 : 0 < θ₁ → 2 ≤ ⌈(n : ℝ) * θ₁⌉) (hc2 : 0 < θ₂ → 2 ≤ ⌈(n : ℝ) * θ₂⌉) :
    let a : ℤ := if 0 < θ₂ then -⌈(n : ℝ) * θ₂⌉ + 1 else 0
    let b : ℤ := if 0 < θ₁ then ⌈(n : ℝ) * θ₁⌉ - 1 else -1
    ((⋂ j ∈ Finset.Icc (0 : ℤ) (⌈(n : ℝ) * θ₁⌉ - 1), B j) ∩
      (⋂ j ∈ Finset.Icc (-⌈(n : ℝ) * θ₂⌉ + 1) (-1 : ℤ), B j)) ⊆ B a ∩ B b ∧
    a + (n : ℤ) ≤ ⌊(n : ℝ) * (1 - θ₂)⌋ + 1 ∧ ⌊(n : ℝ) * θ₁⌋ - 1 ≤ b ∧
    (-(n : ℤ) ≤ a ∧ a ≤ 0) ∧ (-1 ≤ b ∧ b ≤ (n : ℤ)) := by
  intro a b
  have hceil θ (hθ : θ ≤ 1) : ⌈(n : ℝ) * θ⌉ ≤ (n : ℤ) :=
    Int.ceil_le.mpr <| by push_cast; exact mul_le_of_le_one_right (Nat.cast_nonneg n) hθ
  refine ⟨fun ω ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> dsimp only [a, b] <;>
    split_ifs with h <;> try omega
  · exact Set.mem_iInter₂.mp h2 _ (Finset.mem_Icc.mpr ⟨le_rfl, by have := hc2 h; omega⟩)
  · have := hc1 (lt_of_le_of_ne hθ₁ fun e ↦ hne (Prod.ext e.symm (by linarith)))
    exact Set.mem_iInter₂.mp h1 0 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  · exact Set.mem_iInter₂.mp h1 _ (Finset.mem_Icc.mpr ⟨by have := hc1 h; omega, le_rfl⟩)
  · have := hc2 (lt_of_le_of_ne hθ₂ fun e ↦ hne (Prod.ext (by linarith) e.symm))
    exact Set.mem_iInter₂.mp h2 (-1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  · have := Int.le_floor.mpr (show ((n : ℤ) - ⌈(n : ℝ) * θ₂⌉ : ℤ) ≤ (n : ℝ) * (1 - θ₂) by
      push_cast; linarith [Int.le_ceil ((n : ℝ) * θ₂)]); omega
  · rw [le_antisymm (not_lt.mp h) hθ₂, sub_zero, mul_one, Int.floor_natCast]; omega
  · have := Int.floor_le_ceil ((n : ℝ) * θ₁); omega
  · rw [le_antisymm (not_lt.mp h) hθ₁, mul_zero, Int.floor_zero]; omega
  · have := hceil θ₂ (by linarith); have := hc2 h; omega
  · have := hceil θ₁ (by linarith); have := hc1 h; omega

/-! ### 2. Common-Window Catastrophe Equivalence and Joint Exit-Window Estimates -/

section ClusterSizeMain
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun Z P)
  (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : ∫ ω, Z 0 ω ∂P = 0)
  {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
  (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
  {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
  (hA_sum : Summable fun i : ℤ ↦ ‖A i‖)
  (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
include h_indep h_ident hmean0 hRV hα

/-- Single-big-jump symmetric-difference equivalence for the common-window innovation sum
$T_n(\theta_1, \theta_2) = \sum_{i = \lfloor n\theta_1 \rfloor}^{\lfloor n(1 - \theta_2)
\rfloor} \mathcal{A} Z_i$, proved under standard Lean axioms. -/
theorem tendsto_symmDiff_commonJumpSum_div
    {Γ Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) (hΨ : IsFailureSet ν 𝒜 Ψ)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) :
    Tendsto (fun n : ℕ ↦ P.real (symmDiff
        {ω | commonJumpSum (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
          Z θ₁ θ₂ n ω ∈ (n : ℝ) • Ψ}
        {ω | ∃ i ∈ Finset.Icc ⌊(n : ℝ) * θ₁⌋ ⌊(n : ℝ) * (1 - θ₂)⌋, 𝒜 (Z i ω) ∈ (n : ℝ) • Ψ}) /
      ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop (𝓝 0) := by
  have hZ0 := (h_ident 0).aemeasurable_fst
  obtain ⟨hc₀, hRV_Y⟩ := hRV.comp_continuousLinearEquiv hZ0 𝒜
  let J (n : ℕ) := Finset.Icc ⌊(n : ℝ) * θ₁⌋ ⌊(n : ℝ) * (1 - θ₂)⌋
  have hJ_card n (hn1 : 1 ≤ n) : ((J n).card : ℝ) ≤ 2 * (n : ℝ) := by
    have := Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) hθ₁)
    have := floor_mul_le_natCast (n := n) (by linarith : 1 - θ₂ ≤ 1)
    exact (Nat.cast_le.mpr <| show (J n).card ≤ n + 1 by dsimp only [J]; rw [Int.card_Icc]; omega
      ).trans (by push_cast; linarith [(Nat.one_le_cast (α := ℝ)).mpr hn1])
  obtain ⟨hΨ_m, hΨ_b, _, hΨ_f⟩ := isFailureSet_iff.mp hΨ
  obtain ⟨hΓ_m, hΓ_b, hΓ_pos, hΓ_f⟩ := isFailureSet_iff.mp hΓ
  have hΓ_pos_Y :
      0 < (tailMeasureEuclidean (mapContinuousLinearEquivTailMeasure ν 𝒜)).real Γ := by
    rw [measureReal_def, tailMeasureEuclidean_apply _ hΓ_m,
      mapContinuousLinearEquivTailMeasure_apply ν 𝒜 (measurableSet_imageEuclidean hΓ_m),
      preimageEuclidean_imageEuclidean, Set.preimage_sdiff,
      show 𝒜 ⁻¹' ({0} : Set _) = {0} from Set.ext fun _ ↦ map_eq_zero_iff 𝒜 𝒜.injective,
      measure_sdiff_null (tailMeasureEuclidean_singleton_zero ν), ENNReal.toReal_mul,
      ENNReal.coe_toReal, Real.coe_toNNReal _ (inv_nonneg.mpr hc₀.le), ← measureReal_def]
    exact mul_pos (inv_pos.mpr hc₀) hΓ_pos
  have hdiv := (hRV_Y.tendsto_symmDiff_finset_sum_mem_smul_div_norm_tail
    (h_indep.comp (fun _ ↦ 𝒜) fun _ ↦ 𝒜.continuous.measurable)
    (fun i ↦ (h_ident i).comp 𝒜.continuous.measurable)
    ((𝒜.toContinuousLinearMap.integral_comp_comm (hRV.integrable hZ0 hα)).trans <| by
      simp [hmean0]) hα (by norm_num : (0 : ℝ) < 2) hJ_card hΨ_m hΨ_b
    (tailMeasureEuclidean_mapCLE_frontier_zero ν 𝒜 hΨ_f)).div
    ((hRV_Y.tendsto_tail_ratio ((h_ident 0).comp 𝒜.continuous.measurable).aemeasurable_snd hΓ_m
      hΓ_b (tailMeasureEuclidean_mapCLE_frontier_zero ν 𝒜 hΓ_f)).comp
      tendsto_natCast_atTop_atTop) hΓ_pos_Y.ne'
  rw [zero_div] at hdiv; refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (isVaguelyRegularlyVarying_iff.mp hRV_Y).2.1,
    eventually_single_tail_pos h_ident hRV 𝒜 hΓ] with n hn1 hnorm hΓ_t
  dsimp only [Pi.div_apply, Function.comp_apply] at hnorm hΓ_t ⊢
  rw [show {ω | commonJumpSum 𝒜.toContinuousLinearMap Z θ₁ θ₂ n ω ∈ (n : ℝ) • Ψ} =
      {ω | (∑ i ∈ J n, 𝒜 (Z i ω)) ∈ (n : ℝ) • Ψ} from rfl,
    show {ω | ∃ i ∈ J n, 𝒜 (Z i ω) ∈ (n : ℝ) • Ψ} =
      ⋃ i ∈ J n, {ω | 𝒜 (Z i ω) ∈ (n : ℝ) • Ψ} from Set.ext fun _ ↦ by simp]
  field_simp [(Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n).ne', hnorm.ne', hΓ_t.ne']

variable (h𝒜 : (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = totalCoeff A)
include hA_sum h𝒜

private lemma tendsto_div_rareEvent_of_div_single_tail {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFailureSet ν 𝒜 Γ) {u : ℕ → ℝ} {L : ℝ}
    (hu : Tendsto (fun n ↦ u n / ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop (𝓝 L)) :
    Tendsto (fun n ↦ u n / P.real (rareEvent A Z n Γ 0)) atTop (𝓝 L) := by
  simpa using (hu.mul ((tendsto_rareEvent_div_single_tail h_indep h_ident hmean0 hRV hα hA_sum
    𝒜 h𝒜 hΓ).inv₀ one_ne_zero)).congr' ((asymptoticallyEquivalent_iff.mp
      (asymptoticallyEquivalent_rareEvent_single_tail h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜
        hΓ)).2.1.mono fun _ hden ↦ by rw [inv_div, div_mul_div_cancel₀ hden])

private lemma tendsto_cond_zero_of_subset_div_single_tail {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFailureSet ν 𝒜 Γ) {U V : ℕ → Set Ω} (hUV : ∀ n, U n ⊆ V n)
    (hV : Tendsto (fun n ↦ P.real (V n) / ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ}))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P[|rareEvent A Z n Γ 0]).real (U n)) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ by
    rw [cond_real_eq_inter_div (nullMeasurableSet_rareEvent h_ident hRV hα hA_sum
      (isFailureSet_iff.mp hΓ).1 n 0)]
    exact div_le_div_of_nonneg_right (measureReal_mono (Set.inter_subset_left.trans (hUV n))
      (measure_ne_top P _)) measureReal_nonneg)
    (tendsto_div_rareEvent_of_div_single_tail h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ hV)

private lemma tendsto_cond_commonJumpSum
    {Γ Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) (hΨ : IsFailureSet ν 𝒜 Ψ)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hsum : θ₁ + θ₂ < 1) :
    Tendsto (fun n : ℕ ↦ (P[|rareEvent A Z n Γ 0]).real
        {ω | commonJumpSum 𝒜.toContinuousLinearMap Z θ₁ θ₂ n ω ∈ (n : ℝ) • Ψ})
      atTop (𝓝 ((1 - θ₁ - θ₂) * failureOverlapProb ν 𝒜 Γ Ψ)) := by
  obtain ⟨hΨ_m, hΨ_b, _, hΨ_f⟩ := isFailureSet_iff.mp hΨ
  have hsymm := tendsto_symmDiff_commonJumpSum_div h_indep h_ident hmean0 hRV hα 𝒜 hΓ hΨ hθ₁ hθ₂
  simpa only [zero_add, sub_add_cancel, show 1 - θ₂ - θ₁ = 1 - θ₁ - θ₂ by ring] using
    (tendsto_cond_sub_of_null
      (tendsto_cond_zero_of_subset_div_single_tail h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ
        (fun _ _ h ↦ Or.inl h) hsymm)
      (tendsto_cond_zero_of_subset_div_single_tail h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ
        (fun _ _ h ↦ Or.inr h) hsymm)).add
      (tendsto_cond_jump_location_uniform h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ
        (a := θ₁) (b := 1 - θ₂) hθ₁ (by linarith) (by linarith) hΨ_m hΨ_b hΨ_f)

/-- Asymptotic negligibility of $\{T_n(\theta_1, \theta_2) \notin n \Psi\} \cap E_{\mathrm{exit}}$
relative to $n P(\mathcal{A} Z_0 \in n \Gamma)$, proved under standard Lean axioms. -/
theorem tendsto_not_mem_commonJumpSum_inter_exit_div
    {Γ Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    (hΨ : IsFailureSet ν 𝒜 Ψ) {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    (hsum : θ₁ + θ₂ < 1) (hne : (θ₁, θ₂) ≠ (0, 0)) :
    Tendsto (fun n : ℕ ↦ P.real ({ω | commonJumpSum
          (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z θ₁ θ₂ n ω ∉
            (n : ℝ) • Ψ} ∩
          ((⋂ j ∈ Finset.Icc (0 : ℤ) (⌈(n : ℝ) * θ₁⌉ - 1), rareEvent A Z n Ψ j) ∩
            (⋂ j ∈ Finset.Icc (-⌈(n : ℝ) * θ₂⌉ + 1) (-1 : ℤ), rareEvent A Z n Ψ j))) /
        ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop (𝓝 0) := by
  obtain ⟨hΨ_m, ⟨δ₁, hδ₁, hΨ_sub⟩, _, _⟩ := isFailureSet_iff.mp hΨ
  let C_A := max ‖𝒜.toContinuousLinearMap‖ 1; have hCA_pos : 0 < C_A := by positivity
  have hsymm_B0 := (tendsto_symmDiff_rareEvent_exists_jump_div h_indep h_ident hmean0 hRV hα
    hA_sum 𝒜 h𝒜 hΨ).mul (tendsto_tail_ratio_cle h_ident hRV 𝒜 hΨ hΓ)
  have hdbl := (tendsto_sum_double_norm_gt_div_rareEvent_zero h_indep h_ident hmean0 hRV hα hA_sum
    𝒜 h𝒜 hΓ (by norm_num : (0 : ℝ) < 2) (div_pos hδ₁ hCA_pos)).mul
    (tendsto_rareEvent_div_single_tail h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ <| by
    simpa only [zero_mul, add_zero] using (((tendsto_symmDiff_commonJumpSum_div h_indep h_ident
      hmean0 hRV hα 𝒜 hΓ hΨ hθ₁ hθ₂ |>.add hsymm_B0).add hsymm_B0).add
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul
        (tendsto_tail_ratio_cle h_ident hRV 𝒜 hΨ hΓ))).add hdbl
  filter_upwards [eventually_ge_atTop 1, eventually_two_le_ceil_mul θ₁,
    eventually_two_le_ceil_mul θ₂, eventually_single_tail_pos h_ident hRV 𝒜 hΨ,
    eventually_single_tail_pos h_ident hRV 𝒜 hΓ, eventually_measure_rareEvent_pos h_indep h_ident
      hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ] with n hn1 hc1 hc2 hΨ_pos hΓ_pos ⟨_, hB0_pos, _⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let a : ℤ := if 0 < θ₂ then -⌈(n : ℝ) * θ₂⌉ + 1 else 0
  let b : ℤ := if 0 < θ₁ then ⌈(n : ℝ) * θ₁⌉ - 1 else -1
  obtain ⟨ha_mem, ha_hi, hb_lo, ha_bd, hb_bd⟩ :=
    exitWindow_endpoints (rareEvent A Z n Ψ) hθ₁ hθ₂ hsum hne hn1 hc1 hc2
  let E := (⋂ j ∈ Finset.Icc (0 : ℤ) (⌈(n : ℝ) * θ₁⌉ - 1), rareEvent A Z n Ψ j) ∩
    (⋂ j ∈ Finset.Icc (-⌈(n : ℝ) * θ₂⌉ + 1) (-1 : ℤ), rareEvent A Z n Ψ j)
  let T_s := {ω | commonJumpSum 𝒜.toContinuousLinearMap Z θ₁ θ₂ n ω ∈ (n : ℝ) • Ψ}
  let G_T := {ω | ∃ i ∈ Finset.Icc ⌊(n : ℝ) * θ₁⌋ ⌊(n : ℝ) * (1 - θ₂)⌋, 𝒜 (Z i ω) ∈ (n : ℝ) • Ψ}
  let G_a := {ω | ∃ i ∈ Finset.Ico a (a + (n : ℤ)), 𝒜 (Z i ω) ∈ (n : ℝ) • Ψ}
  let G_b := {ω | ∃ i ∈ Finset.Ico b (b + (n : ℤ)), 𝒜 (Z i ω) ∈ (n : ℝ) • Ψ}
  let L₂ := Finset.Icc ⌈-(n : ℝ) * 2⌉ ⌊(n : ℝ) * 2⌋
  have hL₂_mem (k : ℤ) (hk1 : -2 * (n : ℤ) ≤ k) (hk2 : k ≤ 2 * (n : ℤ)) : k ∈ L₂ := by
    have h1 := Int.cast_le (R := ℝ).mpr hk1; have h2 := Int.cast_le (R := ℝ).mpr hk2
    push_cast at h1 h2
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  have hnorm_gt i ω (hi : 𝒜 (Z i ω) ∈ (n : ℝ) • Ψ) : (n : ℝ) * (δ₁ / C_A) < ‖Z i ω‖ := by
    obtain ⟨y, hyΨ, hyn⟩ := hi
    have hAy : (n : ℝ) * δ₁ < ‖𝒜 (Z i ω)‖ := by
      rw [← hyn, norm_smul, Real.norm_of_nonneg hn_pos.le]
      exact mul_lt_mul_of_pos_left (by simpa [dist_zero_right] using hΨ_sub hyΨ) hn_pos
    have hle : ‖𝒜 (Z i ω)‖ ≤ C_A * ‖Z i ω‖ := (𝒜.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ 1) (norm_nonneg _))
    rw [mul_div_assoc', div_lt_iff₀ hCA_pos]; linarith
  have hcov : T_sᶜ ∩ E ⊆ symmDiff T_s G_T ∪ symmDiff (rareEvent A Z n Ψ a) G_a ∪
      symmDiff (rareEvent A Z n Ψ b) G_b ∪ {ω | 𝒜 (Z (⌊(n : ℝ) * θ₁⌋ - 1) ω) ∈ (n : ℝ) • Ψ} ∪
      ⋃ i₁ ∈ L₂, ⋃ i₂ ∈ L₂.erase i₁,
        {ω | (n : ℝ) * (δ₁ / C_A) < ‖Z i₁ ω‖ ∧ (n : ℝ) * (δ₁ / C_A) < ‖Z i₂ ω‖} := by
    intro ω ⟨hTnot, hE⟩
    by_cases hGT : ω ∈ G_T; · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hGT, hTnot⟩))))
    have ⟨hRa, hRb⟩ := ha_mem hE
    by_cases hGa : ω ∈ G_a; swap; · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨hRa, hGa⟩))))
    by_cases hGb : ω ∈ G_b; swap; · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨hRb, hGb⟩)))
    obtain ⟨i₁, hi₁, hAi₁⟩ := hGa; obtain ⟨i₂, hi₂, hAi₂⟩ := hGb; rw [Finset.mem_Ico] at hi₁ hi₂
    have hi₁_lt : i₁ < ⌊(n : ℝ) * θ₁⌋ :=
      not_le.mp fun h ↦ hGT ⟨i₁, Finset.mem_Icc.mpr ⟨h, by omega⟩, hAi₁⟩
    by_cases hi₂_lt : i₂ < ⌊(n : ℝ) * θ₁⌋
    · exact Or.inl (Or.inr (by rwa [show ⌊(n : ℝ) * θ₁⌋ - 1 = i₂ by omega]))
    have hi₂_gt : ⌊(n : ℝ) * (1 - θ₂)⌋ < i₂ :=
      not_le.mp fun h ↦ hGT ⟨i₂, Finset.mem_Icc.mpr ⟨not_lt.mp hi₂_lt, h⟩, hAi₂⟩
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨i₁, hL₂_mem _ (by omega) (by omega),
      Set.mem_iUnion₂.mpr ⟨i₂, Finset.mem_erase.mpr ⟨by omega, hL₂_mem _ (by omega) (by omega)⟩,
        hnorm_gt i₁ ω hAi₁, hnorm_gt i₂ ω hAi₂⟩⟩)
  have hm := (measureReal_mono hcov (measure_ne_top P _)).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add (measureReal_union3_le _ _ _)
      le_rfl)) ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
        measureReal_biUnion_finset_le _ _))))
  rw [measureReal_symmDiff_rareEvent_shift_eq hA_sum h_indep h_ident hRV hα 𝒜 hΨ_m n a,
    measureReal_symmDiff_rareEvent_shift_eq hA_sum h_indep h_ident hRV hα 𝒜 hΨ_m n b,
    measureReal_map_preimage_eq h_ident 𝒜 (measurableSet_nat_smul n hΨ_m) _] at hm
  refine (div_le_div_of_nonneg_right hm (by positivity)).trans_eq ?_
  dsimp only [C_A, E, T_s, G_T, G_a, G_b, L₂, Function.comp_apply]
  field_simp [hn_pos.ne', hΨ_pos.ne', hΓ_pos.ne', hB0_pos.ne']

/-- Conditional asymptotics for $\{T_n(\theta_1, \theta_2) \notin n \Psi\} \cap E_{\mathrm{exit}}$
given $B_0(n, \Gamma)$, proved under standard Lean axioms. -/
theorem tendsto_cond_not_mem_commonJumpSum_inter_exit
    {Γ Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    (hΨ : IsFailureSet ν 𝒜 Ψ) {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    (hsum : θ₁ + θ₂ < 1) (hne : (θ₁, θ₂) ≠ (0, 0)) :
    Tendsto (fun n : ℕ ↦ (P[|rareEvent A Z n Γ 0]).real ({ω | commonJumpSum
          (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z θ₁ θ₂ n ω ∉
            (n : ℝ) • Ψ} ∩
        ((⋂ j ∈ Finset.Icc (0 : ℤ) (⌈(n : ℝ) * θ₁⌉ - 1), rareEvent A Z n Ψ j) ∩
          (⋂ j ∈ Finset.Icc (-⌈(n : ℝ) * θ₂⌉ + 1) (-1 : ℤ), rareEvent A Z n Ψ j))))
      atTop (𝓝 0) :=
  tendsto_cond_zero_of_subset_div_single_tail h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ
    (fun _ ↦ Subset.rfl) (tendsto_not_mem_commonJumpSum_inter_exit_div h_indep h_ident hmean0
      hRV hα hA_sum 𝒜 h𝒜 hΓ hΨ hθ₁ hθ₂ hsum hne)

/-- Asymptotic negligibility of $\{T_n(\theta_1, \theta_2) \in n \Psi\} \cap E_{\mathrm{exit}}^c$
relative to $n P(\mathcal{A} Z_0 \in n \Gamma)$, proved under standard Lean axioms. -/
theorem tendsto_mem_commonJumpSum_inter_compl_exit_div
    {Γ Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    (hΨ : IsFailureSet ν 𝒜 Ψ) {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hsum : θ₁ + θ₂ < 1) :
    Tendsto (fun n : ℕ ↦ P.real ({ω | commonJumpSum
          (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z θ₁ θ₂ n ω ∈
            (n : ℝ) • Ψ} ∩
          ((⋂ j ∈ Finset.Icc (0 : ℤ) (⌈(n : ℝ) * θ₁⌉ - 1), rareEvent A Z n Ψ j) ∩
            (⋂ j ∈ Finset.Icc (-⌈(n : ℝ) * θ₂⌉ + 1) (-1 : ℤ), rareEvent A Z n Ψ j))ᶜ) /
        ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop (𝓝 0) := by
  have hΨ_m := (isFailureSet_iff.mp hΨ).1
  have hsymm_T := tendsto_symmDiff_commonJumpSum_div h_indep h_ident hmean0 hRV hα 𝒜 hΓ hΨ hθ₁ hθ₂
  have hrat_ΨΓ := tendsto_tail_ratio_cle h_ident hRV 𝒜 hΨ hΓ
  have h_one_n := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hrat_ΨΓ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ <| by
    simpa only [zero_mul, add_zero] using
      (((((hsymm_T.add h_one_n).add ((tendsto_symmDiff_range_rareEvent_div h_indep h_ident hmean0
        hRV hα hA_sum 𝒜 h𝒜 hΨ hθ₁ (by linarith)).mul hrat_ΨΓ)).add hsymm_T).add h_one_n).add
        ((tendsto_symmDiff_neg_range_rareEvent_div h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΨ
          hθ₂ (by linarith)).mul hrat_ΨΓ))
  filter_upwards [eventually_ge_atTop 1, eventually_single_tail_pos h_ident hRV 𝒜 hΨ,
    eventually_single_tail_pos h_ident hRV 𝒜 hΓ] with n hn1 hΨ_pos hΓ_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let E := (⋂ j ∈ Finset.Icc (0 : ℤ) (⌈(n : ℝ) * θ₁⌉ - 1), rareEvent A Z n Ψ j) ∩
    (⋂ j ∈ Finset.Icc (-⌈(n : ℝ) * θ₂⌉ + 1) (-1 : ℤ), rareEvent A Z n Ψ j)
  let T_s := {ω | commonJumpSum 𝒜.toContinuousLinearMap Z θ₁ θ₂ n ω ∈ (n : ℝ) • Ψ}
  let G_T := {ω | ∃ i ∈ Finset.Icc ⌊(n : ℝ) * θ₁⌋ ⌊(n : ℝ) * (1 - θ₂)⌋, 𝒜 (Z i ω) ∈ (n : ℝ) • Ψ}
  let R_pos := ⋂ j ∈ Finset.Icc (0 : ℤ) ⌊(n : ℝ) * θ₁⌋, rareEvent A Z n Ψ j
  let R_neg := ⋂ j ∈ Finset.Icc (-⌊(n : ℝ) * θ₂⌋) (0 : ℤ), rareEvent A Z n Ψ j
  let G_pos := {ω | ∃ i ∈ Finset.Ico ⌊(n : ℝ) * θ₁⌋ (n : ℤ), 𝒜 (Z i ω) ∈ (n : ℝ) • Ψ}
  let G_neg := {ω | ∃ i ∈ Finset.Ico (0 : ℤ) ((n : ℤ) - ⌊(n : ℝ) * θ₂⌋), 𝒜 (Z i ω) ∈ (n : ℝ) • Ψ}
  have hcov : T_s ∩ Eᶜ ⊆ (symmDiff T_s G_T ∪ {ω | 𝒜 (Z (n : ℤ) ω) ∈ (n : ℝ) • Ψ} ∪
      symmDiff R_pos G_pos) ∪ (symmDiff T_s G_T ∪
      {ω | 𝒜 (Z ((n : ℤ) - ⌊(n : ℝ) * θ₂⌋) ω) ∈ (n : ℝ) • Ψ} ∪ symmDiff R_neg G_neg) := by
    intro ω ⟨hT, hnotE⟩
    by_cases hGT : ω ∈ G_T; swap; · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hT, hGT⟩)))
    obtain ⟨i, hiT, hAi⟩ := hGT; rw [Finset.mem_Icc] at hiT
    by_cases hRp : ω ∈ R_pos
    · have hRn : ω ∉ R_neg := fun hRn ↦ hnotE ⟨Set.mem_iInter₂.mpr fun j hj ↦
        Set.mem_iInter₂.mp hRp j (by rw [Finset.mem_Icc] at hj ⊢; exact ⟨hj.1, hj.2.trans
          (ceil_sub_one_le_floor _)⟩), Set.mem_iInter₂.mpr fun j hj ↦ Set.mem_iInter₂.mp hRn j
        (by rw [Finset.mem_Icc] at hj ⊢; have := ceil_sub_one_le_floor ((n : ℝ) * θ₂); omega)⟩
      have hi0 : 0 ≤ i := (Int.floor_nonneg.mpr (mul_nonneg hn_pos.le hθ₁)).trans hiT.1
      by_cases hin : i < (n : ℤ) - ⌊(n : ℝ) * θ₂⌋
      · exact Or.inr (Or.inr (Or.inr ⟨⟨i, Finset.mem_Ico.mpr ⟨hi0, hin⟩, hAi⟩, hRn⟩))
      have hi_le : i ≤ (n : ℤ) - ⌊(n : ℝ) * θ₂⌋ := hiT.2.trans (Int.cast_le (R := ℝ).mp <| by
        push_cast; linarith [Int.floor_le ((n : ℝ) * (1 - θ₂)), Int.floor_le ((n : ℝ) * θ₂)])
      exact Or.inr (Or.inl (Or.inr (by rwa [show (n : ℤ) - ⌊(n : ℝ) * θ₂⌋ = i by omega])))
    · by_cases hin : i < (n : ℤ)
      · exact Or.inl (Or.inr (Or.inr ⟨⟨i, Finset.mem_Ico.mpr ⟨hiT.1, hin⟩, hAi⟩, hRp⟩))
      have := floor_mul_le_natCast (n := n) (by linarith : 1 - θ₂ ≤ 1)
      exact Or.inl (Or.inl (Or.inr (by rwa [show (n : ℤ) = i by omega])))
  have hm := (measureReal_mono hcov (measure_ne_top P _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union3_le _ _ _) (measureReal_union3_le _ _ _)))
  rw [measureReal_map_preimage_eq h_ident 𝒜 (measurableSet_nat_smul n hΨ_m) (n : ℤ),
    measureReal_map_preimage_eq h_ident 𝒜 (measurableSet_nat_smul n hΨ_m)
      ((n : ℤ) - ⌊(n : ℝ) * θ₂⌋)] at hm
  refine (div_le_div_of_nonneg_right hm (by positivity)).trans_eq ?_
  dsimp only [E, T_s, G_T, R_pos, G_pos, R_neg, G_neg, Function.comp_apply]
  field_simp [hn_pos.ne', hΨ_pos.ne', hΓ_pos.ne']; ring

/-- Asymptotic negligibility of $\{T_n(\theta_1, \theta_2) \in n \Psi\} \cap E_{\mathrm{exit}}^c$
normalized by $n P(\mathcal{A} Z_0 \in n (\Psi \cap \Gamma))$ when $\nu(\mathcal{A}^{-1}(\Psi \cap
\Gamma)) > 0$, proved under standard Lean axioms. -/
theorem tendsto_mem_commonJumpSum_inter_compl_exit_div_inter
    {Γ Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    (hΨ : IsFailureSet ν 𝒜 Ψ) (hΨΓ_pos : 0 < (tailMeasureEuclidean ν).real (𝒜 ⁻¹' (Ψ ∩ Γ)))
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hsum : θ₁ + θ₂ < 1) :
    Tendsto (fun n : ℕ ↦ P.real ({ω | commonJumpSum
          (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z θ₁ θ₂ n ω ∈
            (n : ℝ) • Ψ} ∩
          ((⋂ j ∈ Finset.Icc (0 : ℤ) (⌈(n : ℝ) * θ₁⌉ - 1), rareEvent A Z n Ψ j) ∩
            (⋂ j ∈ Finset.Icc (-⌈(n : ℝ) * θ₂⌉ + 1) (-1 : ℤ), rareEvent A Z n Ψ j))ᶜ) /
        ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • (Ψ ∩ Γ)})) atTop (𝓝 0) := by
  obtain ⟨hΓ_m, ⟨δ₀, hδ₀, hΓ_sub⟩, hΓ_pos, hΓ_fr⟩ := isFailureSet_iff.mp hΓ
  obtain ⟨hΨ_m, _, _, hΨ_fr⟩ := isFailureSet_iff.mp hΨ
  have hΨΓ : IsFailureSet ν 𝒜 (Ψ ∩ Γ) := isFailureSet_iff.mpr ⟨hΨ_m.inter hΓ_m,
    ⟨δ₀, hδ₀, Set.inter_subset_right.trans hΓ_sub⟩, hΨΓ_pos, Set.preimage_inter (f := 𝒜) ▸
      measure_mono_null ((frontier_inter_subset _ _).trans (Set.union_subset_union
        Set.inter_subset_left Set.inter_subset_right)) (measure_union_null hΨ_fr hΓ_fr)⟩
  have hdiv := (tendsto_mem_commonJumpSum_inter_compl_exit_div h_indep h_ident hmean0 hRV hα
    hA_sum 𝒜 h𝒜 hΓ hΨ hθ₁ hθ₂ hsum).div (tendsto_tail_ratio_cle h_ident hRV 𝒜 hΨΓ hΓ)
    (div_pos hΨΓ_pos hΓ_pos).ne'
  rw [zero_div] at hdiv; refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_single_tail_pos h_ident hRV 𝒜 hΓ,
    eventually_single_tail_pos h_ident hRV 𝒜 hΨΓ] with n hn1 hΓ_n hΨΓ_n
  dsimp only [Pi.div_apply, Function.comp_apply]
  field_simp [(Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n).ne', hΓ_n.ne', hΨΓ_n.ne']

/-- Conditional persistence of the cluster exit intersection $E_{\mathrm{exit}}$ given
$\{T_n(\theta_1, \theta_2) \in n \Psi\} \cap B_0(n, \Gamma)$ when $\nu(\mathcal{A}^{-1}(\Psi \cap
\Gamma)) > 0$, proved under standard Lean axioms. -/
theorem tendsto_cond_exit_given_commonJumpSum_inter_rareEvent
    {Γ Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    (hΨ : IsFailureSet ν 𝒜 Ψ) (hΨΓ_pos : 0 < (tailMeasureEuclidean ν).real (𝒜 ⁻¹' (Ψ ∩ Γ)))
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hsum : θ₁ + θ₂ < 1) :
    Tendsto (fun n : ℕ ↦ (P[|{ω | commonJumpSum
          (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z θ₁ θ₂ n ω ∈
            (n : ℝ) • Ψ} ∩ rareEvent A Z n Γ 0]).real
        ((⋂ j ∈ Finset.Icc (0 : ℤ) (⌈(n : ℝ) * θ₁⌉ - 1), rareEvent A Z n Ψ j) ∩
          (⋂ j ∈ Finset.Icc (-⌈(n : ℝ) * θ₂⌉ + 1) (-1 : ℤ), rareEvent A Z n Ψ j)))
      atTop (𝓝 1) := by
  obtain ⟨hΓ_m, _, hΓ_pos, _⟩ := isFailureSet_iff.mp hΓ; have hΨ_m := (isFailureSet_iff.mp hΨ).1
  have hB0_null n := nullMeasurableSet_rareEvent h_ident hRV hα hA_sum hΓ_m n 0
  have hT_null n := nullMeasurableSet_commonJumpSum h_ident 𝒜 hΨ_m θ₁ θ₂ n
  have hT_cond :=
    tendsto_cond_commonJumpSum h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ hΨ hθ₁ hθ₂ hsum
  have hpos_lim : 0 < (1 - θ₁ - θ₂) * failureOverlapProb ν 𝒜 Γ Ψ :=
    failureOverlapProb_def ν 𝒜 Γ Ψ ▸ mul_pos (by linarith) (div_pos hΨΓ_pos hΓ_pos)
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_div_rareEvent_of_div_single_tail
    h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ (tendsto_mem_commonJumpSum_inter_compl_exit_div
      h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ hΨ hθ₁ hθ₂ hsum)).div hT_cond hpos_lim.ne')
  rw [zero_div, sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ (Eventually.of_forall
    fun n ↦ by rw [cond_real_eq_inter_div ((hT_null n).inter (hB0_null n))]
               exact div_le_one_of_le₀ (measureReal_mono Set.inter_subset_right
                 (measure_ne_top P _)) measureReal_nonneg)
  filter_upwards [eventually_measure_rareEvent_pos h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ,
    hT_cond.eventually (lt_mem_nhds hpos_lim)] with n ⟨_, hB0_pos, _⟩ hT_pos
  rw [cond_real_eq_inter_div (hB0_null n)] at hT_pos
  have hTB_pos := (div_pos_iff_of_pos_right hB0_pos).mp hT_pos
  let T_s := {ω | commonJumpSum 𝒜.toContinuousLinearMap Z θ₁ θ₂ n ω ∈ (n : ℝ) • Ψ}
  let E := (⋂ j ∈ Finset.Icc (0 : ℤ) (⌈(n : ℝ) * θ₁⌉ - 1), rareEvent A Z n Ψ j) ∩
    (⋂ j ∈ Finset.Icc (-⌈(n : ℝ) * θ₂⌉ + 1) (-1 : ℤ), rareEvent A Z n Ψ j)
  have := (measureReal_mono (μ := P) (s₁ := T_s ∩ rareEvent A Z n Γ 0)
    (s₂ := (E ∩ (T_s ∩ rareEvent A Z n Γ 0)) ∪ (T_s ∩ Eᶜ))
    (fun ω h ↦ (em (ω ∈ E)).elim (fun hE ↦ Or.inl ⟨hE, h⟩) (fun hE ↦ Or.inr ⟨h.1, hE⟩))
    (measure_ne_top P _)).trans (measureReal_union_le _ _)
  dsimp only [T_s, E] at *; simp only [Pi.div_apply]
  rw [cond_real_eq_inter_div ((hT_null n).inter (hB0_null n)),
    cond_real_eq_inter_div (hB0_null n), div_div_div_cancel_right₀ hB0_pos.ne',
    one_sub_div hTB_pos.ne', div_le_div_iff_of_pos_right hTB_pos]; linarith

/-- Quadrant survival convergence for the conditional law of `rescaledClusterExit` given
$B_0(n, \Gamma)$ across all $\theta_1, \theta_2 \ge 0$ with $\theta_1 + \theta_2 < 1$ and
$(\theta_1, \theta_2) \ne (0, 0)$, proved under standard Lean axioms. -/
theorem tendsto_cond_rescaledClusterExit_Ici_prod
    {Γ Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    (hΨ : IsFailureSet ν 𝒜 Ψ) {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    (hsum : θ₁ + θ₂ < 1) (hne : (θ₁, θ₂) ≠ (0, 0)) :
    Tendsto (fun n : ℕ ↦
        ((P[|rareEvent A Z n Γ 0]).map (rescaledClusterExit A Z Ψ n)).real
          (Set.Ici θ₁ ×ˢ Set.Ici θ₂))
      atTop (𝓝 ((1 - θ₁ - θ₂) * failureOverlapProb ν 𝒜 Γ Ψ)) := by
  obtain ⟨hΨ_m, hΨ_b, _, _⟩ := isFailureSet_iff.mp hΨ
  have hdiff_zero : Tendsto (fun n : ℕ ↦ ((P[|rareEvent A Z n Γ 0]).map
      (rescaledClusterExit A Z Ψ n)).real (Set.Ici θ₁ ×ˢ Set.Ici θ₂) -
      (P[|rareEvent A Z n Γ 0]).real
        {ω | commonJumpSum 𝒜.toContinuousLinearMap Z θ₁ θ₂ n ω ∈ (n : ℝ) • Ψ}) atTop (𝓝 0) := by
    refine (tendsto_cond_sub_of_null
      ((tendsto_cond_not_mem_commonJumpSum_inter_exit h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜
        hΓ hΨ hθ₁ hθ₂ hsum hne).congr fun _ ↦ congrArg _ (Set.ext fun _ ↦ and_comm))
      (tendsto_cond_zero_of_subset_div_single_tail h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ
        (fun _ ↦ Subset.rfl) (tendsto_mem_commonJumpSum_inter_compl_exit_div h_indep h_ident
          hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ hΨ hθ₁ hθ₂ hsum))).congr' ?_
    filter_upwards [eventually_ge_atTop 1,
      eventually_ae_exitTimes_finite hA_sum h_ident hRV hα h_indep hmean0 hΨ_b] with n hn1 hae
    let E := (⋂ j ∈ Finset.Icc (0 : ℤ) (⌈(n : ℝ) * θ₁⌉ - 1), rareEvent A Z n Ψ j) ∩
      (⋂ j ∈ Finset.Icc (-⌈(n : ℝ) * θ₂⌉ + 1) (-1 : ℤ), rareEvent A Z n Ψ j)
    congr 1; symm; rw [measureReal_def, Measure.map_apply_of_aemeasurable
      ((aemeasurable_rescaledClusterExit hA_sum h_ident hRV hα hΨ_m n).mono_ac
        cond_absolutelyContinuous) (measurableSet_Ici.prod measurableSet_Ici),
      measure_congr (show (rescaledClusterExit A Z Ψ n) ⁻¹' (Set.Ici θ₁ ×ˢ Set.Ici θ₂)
          =ᵐ[P[|rareEvent A Z n Γ 0]] E by
        filter_upwards [cond_absolutelyContinuous.ae_le hae] with ω ⟨hpos, hneg⟩
        simpa only [E, Set.mem_preimage, Set.mem_prod, Set.mem_Ici, Set.mem_inter_iff,
          Set.mem_iInter] using
            rescaledClusterExit_ge_iff_of_ne_top A Z Ψ hn1 θ₁ θ₂ hpos hneg),
      ← measureReal_def]
  simpa only [zero_add, sub_add_cancel] using hdiff_zero.add
    (tendsto_cond_commonJumpSum h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ hΨ hθ₁ hθ₂ hsum)

/-! ### 3. Conditional Weak Convergence of Cluster Exit Times and Specializations -/

/-- Conditional weak convergence of the normalized cluster exit times
$(J_n^{\Psi, +}/n,\; (-J_n^{\Psi, -})/n)$ given $B_0(n, \Gamma)$ to `clusterSizeLimitLaw`, proved
under standard Lean axioms. -/
theorem tendsto_cond_rescaledClusterExit
    {Γ Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) (hΨ : IsFailureSet ν 𝒜 Ψ) :
    (∀ᶠ n : ℕ in atTop, P (rareEvent A Z n Γ 0) ≠ 0 ∧
      IsProbabilityMeasure ((P[|rareEvent A Z n Γ 0]).map (rescaledClusterExit A Z Ψ n))) ∧
    Tendsto (fun n : ℕ ↦ FiniteMeasure.normalize (⟨(P[|rareEvent A Z n Γ 0]).map
        (rescaledClusterExit A Z Ψ n), inferInstance⟩ : FiniteMeasure (ℝ × ℝ)))
      atTop (𝓝 (clusterSizeLimitLaw ν 𝒜 hΓ Ψ)) := by
  have hΨ_meas := (isFailureSet_iff.mp hΨ).1
  have hev :=
    (eventually_measure_rareEvent_pos h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ).mono
      fun n ⟨hP_ne, _, hcp⟩ ↦ And.intro hP_ne ((Measure.isProbabilityMeasure_map_iff
        ((aemeasurable_rescaledClusterExit hA_sum h_ident hRV hα hΨ_meas n).mono_ac
          cond_absolutelyContinuous)).mpr hcp)
  let μs (n : ℕ) := FiniteMeasure.normalize (⟨(P[|rareEvent A Z n Γ 0]).map
    (rescaledClusterExit A Z Ψ n), inferInstance⟩ : FiniteMeasure (ℝ × ℝ))
  have hμs_eq : ∀ᶠ n : ℕ in atTop, (μs n : Measure (ℝ × ℝ)) =
      (P[|rareEvent A Z n Γ 0]).map (rescaledClusterExit A Z Ψ n) := hev.mono fun _ ⟨_, hmp⟩ ↦
    congr_arg ProbabilityMeasure.toMeasure
      (ProbabilityMeasure.toFiniteMeasure_normalize_eq_self (⟨_, hmp⟩ : ProbabilityMeasure _))
  have hsupp : ∀ᶠ n in atTop,
      (μs n : Measure (ℝ × ℝ)) (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))ᶜ = 0 :=
    hμs_eq.mono fun n hn ↦ by
      rw [hn, Measure.map_apply_of_aemeasurable ((aemeasurable_rescaledClusterExit hA_sum h_ident
        hRV hα hΨ_meas n).mono_ac cond_absolutelyContinuous)
        (measurableSet_Ici.prod measurableSet_Ici).compl]
      refine measure_mono_null (fun ω hω ↦ False.elim (hω ?_)) measure_empty
      have hle0 : lastExitNeg A Z Ψ n ω ≤ 0 := lastExitNeg_def A Z Ψ n ω ▸
        sSup_le fun _ ⟨j, ⟨hj0, _⟩, hj⟩ ↦
          hj ▸ EReal.coe_le_coe_iff.mpr (Int.cast_nonpos.mpr hj0.le)
      rw [rescaledClusterExit_def]
      exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), div_nonneg (neg_nonneg.mpr <|
        by cases h : lastExitNeg A Z Ψ n ω <;> simp_all) (Nat.cast_nonneg _)⟩
  have hIci {θ₁ θ₂ : ℝ} (h1 : 0 ≤ θ₁) (h2 : 0 ≤ θ₂) (hs : θ₁ + θ₂ < 1)
      (hn : (θ₁, θ₂) ≠ (0, 0)) := tendsto_cond_rescaledClusterExit_Ici_prod h_indep h_ident hmean0
    hRV hα hA_sum 𝒜 h𝒜 hΓ hΨ h1 h2 hs hn
  refine ⟨hev, tendsto_clusterSizeLimitLaw_of_quadrant_survival hΓ Ψ hsupp ?_ ?_ ?_⟩
  · refine fun _ h1 _ h2 hs ↦ (hIci h1.le h2.le hs fun h0 ↦
      h1.ne' (congrArg Prod.fst h0)).congr' (hμs_eq.mono fun _ hn ↦ by dsimp only; rw [hn])
  · intro θ₁ h1 _
    simpa only [sub_zero] using (hIci h1.le le_rfl (by linarith) fun h0 ↦ h1.ne'
      (congrArg Prod.fst h0)).congr' ((hμs_eq.and hsupp).mono fun _ ⟨hn, hs⟩ ↦ by
        rw [hn] at hs ⊢
        exact measureReal_sdiff_quad_eq (Set.prod_mono Subset.rfl (Set.subset_univ _))
          (measurableSet_Ici.prod measurableSet_Ici)
          (fun _ ⟨⟨hx, _⟩, hn'⟩ ⟨_, hy⟩ ↦ hn' ⟨hx, hy⟩) hs)
  · intro θ₂ h2 _
    simpa only [sub_zero] using (hIci le_rfl h2.le (by linarith) fun h0 ↦ h2.ne'
      (congrArg Prod.snd h0)).congr' ((hμs_eq.and hsupp).mono fun _ ⟨hn, hs⟩ ↦ by
        rw [hn] at hs ⊢
        exact measureReal_sdiff_quad_eq (Set.prod_mono (Set.subset_univ _) Subset.rfl)
          (measurableSet_Ici.prod measurableSet_Ici)
          (fun _ ⟨⟨_, hy⟩, hn'⟩ ⟨hx, _⟩ ↦ hn' ⟨hx, hy⟩) hs)

/-- Direct convergence of the conditional pushforward of `rescaledClusterExit` in
`FiniteMeasure (ℝ × ℝ)`, proved under standard Lean axioms. -/
theorem tendsto_finiteMeasure_cond_rescaledClusterExit
    {Γ Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) (hΨ : IsFailureSet ν 𝒜 Ψ) :
    Tendsto (β := FiniteMeasure (ℝ × ℝ))
      (fun n : ℕ ↦ ⟨(P[|rareEvent A Z n Γ 0]).map (rescaledClusterExit A Z Ψ n), inferInstance⟩)
      atTop (𝓝 (clusterSizeLimitLaw ν 𝒜 hΓ Ψ).toFiniteMeasure) :=
  let ⟨hev, hlim⟩ :=
    tendsto_cond_rescaledClusterExit h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ hΨ
  ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mp hlim).congr'
    (hev.mono fun _ ⟨_, hmp⟩ ↦ congr_arg ProbabilityMeasure.toFiniteMeasure
      (ProbabilityMeasure.toFiniteMeasure_normalize_eq_self (⟨_, hmp⟩ : ProbabilityMeasure _)))

/-- Bounded-continuous expectation convergence for `rescaledClusterExit` given $B_0(n, \Gamma)$,
proved under standard Lean axioms. -/
theorem tendsto_cond_integral_rescaledClusterExit
    {Γ Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) (hΨ : IsFailureSet ν 𝒜 Ψ)
    (g : (ℝ × ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, g (rescaledClusterExit A Z Ψ n ω) ∂(P[|rareEvent A Z n Γ 0]))
      atTop (𝓝 (∫ p, g p ∂clusterSizeLimitMeasure ν 𝒜 Γ Ψ)) := by
  let ⟨hev, hlim⟩ :=
    tendsto_cond_rescaledClusterExit h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ hΨ
  rw [← clusterSizeLimitLaw_toMeasure ν 𝒜 hΓ Ψ]
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) g).congr'
    (hev.mono fun n ⟨_, hmp⟩ ↦ by
      rw [show (FiniteMeasure.normalize (⟨(P[|rareEvent A Z n Γ 0]).map
            (rescaledClusterExit A Z Ψ n), inferInstance⟩ : FiniteMeasure (ℝ × ℝ)) :
            Measure _) = (P[|rareEvent A Z n Γ 0]).map (rescaledClusterExit A Z Ψ n) from
          congr_arg _ (ProbabilityMeasure.toFiniteMeasure_normalize_eq_self
            (⟨_, hmp⟩ : ProbabilityMeasure _)),
        integral_map ((aemeasurable_rescaledClusterExit hA_sum h_ident hRV hα
          (isFailureSet_iff.mp hΨ).1 n).mono_ac cond_absolutelyContinuous)
          g.continuous.aestronglyMeasurable])

/-- Self-overlap specialization ($\Psi = \Gamma$): conditional weak convergence of
$(J_n^{\Gamma, +}/n,\; (-J_n^{\Gamma, -})/n)$ given $B_0(n, \Gamma)$ to the simplex law of
$(U, 1 - U)$, proved under standard Lean axioms. -/
theorem tendsto_cond_rescaledClusterExit_self {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFailureSet ν 𝒜 Γ) :
    (∀ᶠ n : ℕ in atTop, P (rareEvent A Z n Γ 0) ≠ 0 ∧
      IsProbabilityMeasure ((P[|rareEvent A Z n Γ 0]).map (rescaledClusterExit A Z Γ n))) ∧
    Tendsto (fun n : ℕ ↦ FiniteMeasure.normalize (⟨(P[|rareEvent A Z n Γ 0]).map
        (rescaledClusterExit A Z Γ n), inferInstance⟩ : FiniteMeasure (ℝ × ℝ)))
      atTop (𝓝 ⟨uniformSimplexMeasure, inferInstance⟩) := by
  have hlaw : clusterSizeLimitLaw ν 𝒜 hΓ Γ = ⟨uniformSimplexMeasure, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective
      ((clusterSizeLimitLaw_toMeasure ν 𝒜 hΓ Γ).trans (clusterSizeLimitMeasure_self hΓ))
  exact hlaw ▸ tendsto_cond_rescaledClusterExit h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ hΓ

/-- Introduction stopping-time specialization: on $B_0(n, \Gamma)$, $(J_n^+/n,\; (-J_n^-)/n)$
agrees with $(J_n^{\Gamma, +}/n,\; (-J_n^{\Gamma, -})/n)$, and its conditional law given
$B_0(n, \Gamma)$ converges weakly to the simplex law of $(U, 1 - U)$, proved under standard Lean
axioms. -/
theorem tendsto_cond_firstStop_lastStop {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFailureSet ν 𝒜 Γ) :
    (∀ᶠ n : ℕ in atTop, P (rareEvent A Z n Γ 0) ≠ 0 ∧
      IsProbabilityMeasure ((P[|rareEvent A Z n Γ 0]).map fun ω ↦
        (((firstStopPos A Z Γ n ω).toNat : ℝ) / (n : ℝ),
          -(lastStopNeg A Z Γ n ω).toReal / (n : ℝ)))) ∧
    Tendsto (fun n : ℕ ↦ FiniteMeasure.normalize (⟨(P[|rareEvent A Z n Γ 0]).map fun ω ↦
        (((firstStopPos A Z Γ n ω).toNat : ℝ) / (n : ℝ),
          -(lastStopNeg A Z Γ n ω).toReal / (n : ℝ)), inferInstance⟩ : FiniteMeasure (ℝ × ℝ)))
      atTop (𝓝 ⟨uniformSimplexMeasure, inferInstance⟩) := by
  have hmap_eq (n : ℕ) : (P[|rareEvent A Z n Γ 0]).map (fun ω ↦
      (((firstStopPos A Z Γ n ω).toNat : ℝ) / (n : ℝ),
        -(lastStopNeg A Z Γ n ω).toReal / (n : ℝ))) =
      (P[|rareEvent A Z n Γ 0]).map (rescaledClusterExit A Z Γ n) := Measure.map_congr <|
    (ae_cond_mem₀ (nullMeasurableSet_rareEvent h_ident hRV hα hA_sum
      (isFailureSet_iff.mp hΓ).1 n 0)).mono fun _ hω ↦ by
      dsimp only; rw [rescaledClusterExit_def,
        firstExitPos_eq_firstStopPos_of_mem_rareEvent_zero hω, lastStopNeg_def]
  simpa only [hmap_eq] using
    tendsto_cond_rescaledClusterExit_self h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ

end ClusterSizeMain

/-! ### 4. Matrix-Coefficient Specialization and Concrete Two-Dimensional Witness -/

/-- Matrix-coefficient specialization of conditional cluster-size weak convergence, proved under
standard Lean axioms. -/
theorem tendsto_cond_rescaledClusterExit_matrix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : ∫ ω, Z 0 ω ∂P = 0)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
    {M : ℤ → Matrix (Fin d) (Fin d) ℝ} (hM_sum : Summable fun i : ℤ ↦ ‖matrixCoeffs M i‖)
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (h𝒜 : (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      totalCoeff (matrixCoeffs M))
    {Γ Ψ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) (hΨ : IsFailureSet ν 𝒜 Ψ) :
    (∀ᶠ n : ℕ in atTop, P (rareEvent (matrixCoeffs M) Z n Γ 0) ≠ 0 ∧
      IsProbabilityMeasure ((P[|rareEvent (matrixCoeffs M) Z n Γ 0]).map
        (rescaledClusterExit (matrixCoeffs M) Z Ψ n))) ∧
    Tendsto (fun n : ℕ ↦ FiniteMeasure.normalize (⟨(P[|rareEvent (matrixCoeffs M) Z n Γ 0]).map
        (rescaledClusterExit (matrixCoeffs M) Z Ψ n), inferInstance⟩ : FiniteMeasure (ℝ × ℝ)))
      atTop (𝓝 (clusterSizeLimitLaw ν 𝒜 hΓ Ψ)) :=
  tendsto_cond_rescaledClusterExit h_indep h_ident hmean0 hRV hα hM_sum 𝒜 h𝒜 hΓ hΨ

/-- Concrete two-sided symmetric Pareto witness instantiation in dimension $d = 2$ with
non-degenerate overlap $\mu(\Psi) = 2^{-\alpha} \in (0, 1)$ and self-overlap limit
$\mu(\Gamma) = 1$, proved under standard Lean axioms. -/
theorem tendsto_cond_rescaledClusterExit_witness {α : ℝ} (hα : 1 < α) :
    (∀ᶠ n : ℕ in atTop,
      witnessMeasure (rareEvent witnessCoeffs (witnessNoise α) n witnessGamma 0) ≠ 0 ∧
      IsProbabilityMeasure ((witnessMeasure[|rareEvent witnessCoeffs (witnessNoise α) n
        witnessGamma 0]).map (rescaledClusterExit witnessCoeffs (witnessNoise α) witnessPsi n))) ∧
    Tendsto (fun n : ℕ ↦ FiniteMeasure.normalize
      (⟨(witnessMeasure[|rareEvent witnessCoeffs (witnessNoise α) n witnessGamma 0]).map
        (rescaledClusterExit witnessCoeffs (witnessNoise α) witnessPsi n), inferInstance⟩ :
          FiniteMeasure (ℝ × ℝ)))
      atTop (𝓝 (clusterSizeLimitLaw (symmetricParetoTailMeasure 2 α) witnessTotalEquiv
        (isFailureSet_witnessGamma hα) witnessPsi)) ∧
    failureOverlapProb (symmetricParetoTailMeasure 2 α) witnessTotalEquiv
        witnessGamma witnessPsi = (2 : ℝ) ^ (-α) ∧
    failureOverlapProb (symmetricParetoTailMeasure 2 α) witnessTotalEquiv
        witnessGamma witnessPsi ∈ Set.Ioo (0 : ℝ) 1 ∧
    Tendsto (fun n : ℕ ↦ FiniteMeasure.normalize
      (⟨(witnessMeasure[|rareEvent witnessCoeffs (witnessNoise α) n witnessGamma 0]).map
        (rescaledClusterExit witnessCoeffs (witnessNoise α) witnessGamma n), inferInstance⟩ :
          FiniteMeasure (ℝ × ℝ)))
      atTop (𝓝 ⟨uniformSimplexMeasure, inferInstance⟩) := by
  obtain ⟨hi, hid, _, hm0, hrv, _, hsum, _, h𝒜, _, _, _, _⟩ := witness_joint_hypotheses hα
  have hgen := tendsto_cond_rescaledClusterExit hi hid hm0 hrv hα hsum witnessTotalEquiv h𝒜
    (isFailureSet_witnessGamma hα) (isFailureSet_witnessPsi hα)
  exact ⟨hgen.1, hgen.2, failureOverlapProb_witness hα, failureOverlapProb_witness_mem_Ioo hα,
    (tendsto_cond_rescaledClusterExit_self hi hid hm0 hrv hα hsum witnessTotalEquiv h𝒜
      (isFailureSet_witnessGamma hα)).2⟩

end Papers.arxiv_2506_10256

end
