module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikil Foss, Andrew Lamperski, "A Neural
   Network Algorithm for KL Divergence Estimation with Quantitative Error Bounds",
   arXiv:2510.05386 (v1), https://arxiv.org/abs/2510.05386. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05386.Defs
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Upper-Tail-Truncated Dudley Entropy Integral Bound and Sign-Augmented Covering Numbers

This module formalizes the finite sub-Gaussian maximal expectation bound, the upper-tail-truncated
Dudley metric entropy integral inequality for almost-surely Lipschitz sub-Gaussian processes, and
the sign-augmented pseudometric space $S \times \{-1, 1\}$ with its volumetric covering number and
numerical entropy integral estimates.

## Main declarations

- `integral_sup'_le_sqrt_two_log_card`: expected finite maximum bound
  $\mathbb{E}[\max_{i \in s} X_i] \le \sigma \sqrt{2 \log |s|}$.
- `dudley_upper_tail_bound`: $\mathbb{E}[\sup_{x \in S} f(x)] \le
  \tau \sqrt{2 \log N(\varepsilon/2, S)} + 4 \int_{(0, \varepsilon]} \sqrt{2 \log N(t, S)}\,dt$.
- `signAugDist`, `SignAugDomain`, `signAugPseudoMetricSpace`: sign-augmented distance and
  pseudometric space on $S \times \{-1, 1\}$ for $S \subseteq \overline{B}_R(0)$.
- `coveringNumber_signAugDomain_le`: $N(u R L / \sqrt{m}, S \times \{-1, 1\}) \le 2 (1 + 2/u)^n$.
- `sqrt_two_log_two_mul_41_pow_le`, `four_mul_integral_sqrt_two_log_le`,
  `dudley_signAugDomain_bound`: $\rho = 0.1$ bounds and combined expected supremum estimate.

## Source correspondence

- `elementary.tex` (`\label{lem:dudley}`).
- `approximation.tex` (`\eqref{eq:dudleyBound1}`, `\eqref{eq:dudleySub}`).
-/

namespace Papers.arxiv_2510_05386

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

public section

/-! ### Finite Maximum of Zero-Mean Sub-Gaussian Variables -/

/-- Expected maximum bound for a nonempty finite family of measurable, zero-mean,
$\sigma$-sub-Gaussian random variables on a probability space:
$\mathbb{E}[\max_{i \in s} X_i] \le \sigma \sqrt{2 \log |s|}$. -/
theorem integral_sup'_le_sqrt_two_log_card {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Finset ι} (hs : s.Nonempty) {X : ι → Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hX_meas : ∀ i ∈ s, Measurable (X i))
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (hX_subg : ∀ i ∈ s, ProbabilityTheory.HasSubgaussianMGF (X i) (Real.toNNReal σ ^ 2) P) :
    ∫ ω, s.sup' hs (fun i ↦ X i ω) ∂P ≤ σ * √(2 * Real.log (s.card : ℝ)) := by
  have _ := hX_meas
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs.card_pos) with hcard1 | hcard2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1.symm
    simp [hX_mean a (Finset.mem_singleton_self a)]
  · have hbound := ProbabilityTheory.integral_sup'_le_sqrt_of_hasSubgaussianMGF hs hX_subg
    have hrad :
        2 * (((Real.toNNReal σ ^ 2 : ℝ≥0) : ℝ)) * Real.log (s.card : ℝ) =
          σ ^ 2 * (2 * Real.log (s.card : ℝ)) := by
      push_cast; rw [Real.coe_toNNReal σ hσ]; ring
    calc
      ∫ ω, s.sup' hs (fun i ↦ X i ω) ∂P
        ≤ √(2 * (((Real.toNNReal σ ^ 2 : ℝ≥0) : ℝ)) * Real.log (s.card : ℝ)) := hbound
      _ = √(σ ^ 2 * (2 * Real.log (s.card : ℝ))) := by rw [hrad]
      _ = σ * √(2 * Real.log (s.card : ℝ)) := by
        rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ]

/-! ### Upper-Tail-Truncated Dudley Entropy Integral Bound -/

private noncomputable def dudleyIntegrand {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    (S : Set 𝒳) (t : ℝ) : ℝ :=
  √(2 * Real.log ((Metric.coveringNumber (Real.toNNReal t) S).toNat : ℝ))

private lemma dudleyIntegrand_nonneg {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    (S : Set 𝒳) (t : ℝ) : 0 ≤ dudleyIntegrand S t := Real.sqrt_nonneg _

private lemma dudleyIntegrand_le_sqrt_two_log {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    (S : Set 𝒳) (t : ℝ) {B : ℝ} (hB1 : 1 ≤ B)
    (hcov : ((Metric.coveringNumber (Real.toNNReal t) S).toNat : ℝ) ≤ B) :
    dudleyIntegrand S t ≤ √(2 * Real.log B) := by
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rcases Nat.eq_zero_or_pos (Metric.coveringNumber (Real.toNNReal t) S).toNat with h0 | hpos
  · simpa [h0] using Real.log_nonneg hB1
  · exact Real.log_le_log (by exact_mod_cast hpos) hcov

private lemma dudleyIntegrand_antitone {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    {S : Set 𝒳} (hcov : ∀ r : ℝ≥0, 0 < r → Metric.coveringNumber r S ≠ ⊤) :
    AntitoneOn (dudleyIntegrand S) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ _ hle
  have hcov_le :
      ((Metric.coveringNumber (Real.toNNReal t₂) S).toNat : ℝ) ≤
        ((Metric.coveringNumber (Real.toNNReal t₁) S).toNat : ℝ) := by
    exact_mod_cast ENat.toNat_le_toNat
      (Metric.coveringNumber_anti (Real.toNNReal_mono hle)) (hcov _ (Real.toNNReal_pos.mpr ht₁))
  rcases Nat.eq_zero_or_pos (Metric.coveringNumber (Real.toNNReal t₁) S).toNat with h0 | hpos
  · have h2 : (Metric.coveringNumber (Real.toNNReal t₂) S).toNat = 0 := by
      have hle0 : ((Metric.coveringNumber (Real.toNNReal t₂) S).toNat : ℝ) ≤ 0 := by
        simpa [h0] using hcov_le
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle0)
    simp [dudleyIntegrand, h0, h2]
  · exact dudleyIntegrand_le_sqrt_two_log S t₂ (by exact_mod_cast hpos) hcov_le

private lemma measurable_dudleyIntegrand {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    {S : Set 𝒳} (hcov : ∀ r : ℝ≥0, 0 < r → Metric.coveringNumber r S ≠ ⊤) :
    Measurable (dudleyIntegrand S) := by
  refine measurable_of_Ici fun a ↦ ?_
  set g := dudleyIntegrand S
  change MeasurableSet {t : ℝ | a ≤ g t}
  have hanti := dudleyIntegrand_antitone hcov
  have hunion : {t : ℝ | a ≤ g t} =
      ({t : ℝ | a ≤ g t} ∩ Set.Iic 0) ∪ ({t : ℝ | a ≤ g t} ∩ Set.Ioi 0) := by
    ext t; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
    exact ⟨fun ht ↦ (le_or_gt t 0).imp (fun h ↦ ⟨ht, h⟩) (fun h ↦ ⟨ht, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  rw [hunion]
  refine MeasurableSet.union ?_ ?_
  · by_cases ha0 : a ≤ g 0
    · have heq : {t : ℝ | a ≤ g t} ∩ Set.Iic 0 = Set.Iic 0 := by
        refine Set.inter_eq_right.mpr fun t ht ↦ ?_
        have hgt : g t = g 0 := by simp [g, dudleyIntegrand, Real.toNNReal_of_nonpos ht]
        rw [Set.mem_ofPred_eq, hgt]
        exact ha0
      rw [heq]; exact measurableSet_Iic
    · have heq : {t : ℝ | a ≤ g t} ∩ Set.Iic 0 = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun t ht ↦ ha0 ?_
        have hgt : g t = g 0 := by simp [g, dudleyIntegrand, Real.toNNReal_of_nonpos ht.2]
        exact hgt ▸ ht.1
      rw [heq]; exact MeasurableSet.empty
  · set E := {t : ℝ | a ≤ g t} ∩ Set.Ioi 0
    rcases Set.eq_empty_or_nonempty E with hemp | hne
    · rw [hemp]; exact MeasurableSet.empty
    · by_cases hbdd : BddAbove E
      · let b : ℝ := sSup E
        have hIoo : Set.Ioo 0 b ⊆ E := fun t ht ↦
          let ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup hne ht.2
          ⟨(show a ≤ g s from hs.1).trans (hanti ht.1 hs.2 hts.le), ht.1⟩
        have hIoc : E ⊆ Set.Ioc 0 b := fun t ht ↦ ⟨ht.2, le_csSup hbdd ht⟩
        by_cases hb : b ∈ E
        · have heq : E = Set.Ioc 0 b :=
            Set.Subset.antisymm hIoc fun t ht ↦
              (eq_or_lt_of_le ht.2).elim (fun h ↦ h ▸ hb) (fun h ↦ hIoo ⟨ht.1, h⟩)
          rw [heq]; exact measurableSet_Ioc
        · have heq : E = Set.Ioo 0 b :=
            Set.Subset.antisymm (fun t ht ↦ ⟨(hIoc ht).1,
              lt_of_le_of_ne (hIoc ht).2 fun htb ↦ hb (htb ▸ ht)⟩) hIoo
          rw [heq]; exact measurableSet_Ioo
      · have heq : E = Set.Ioi 0 := by
          refine Set.Subset.antisymm Set.inter_subset_right fun t ht ↦ ?_
          rw [not_bddAbove_iff] at hbdd
          obtain ⟨s, hs, hts⟩ := hbdd t
          exact ⟨(show a ≤ g s from hs.1).trans (hanti ht hs.2 hts.le), ht⟩
        rw [heq]; exact measurableSet_Ioi

private lemma exists_dyadic_covers {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    {S : Set 𝒳} (hS : S.Nonempty) {D : ℝ} (hD : 0 < D)
    (hcov : ∀ r : ℝ≥0, 0 < r → Metric.coveringNumber r S ≠ ⊤) :
    ∃ (U : ℕ → Finset 𝒳) (π : ℕ → 𝒳 → 𝒳),
      (∀ i, (U i).Nonempty) ∧ (∀ i, (U i : Set 𝒳) ⊆ S) ∧
      (∀ i, (U i).card =
        (Metric.coveringNumber (Real.toNNReal (D * (1 / 2 : ℝ) ^ i)) S).toNat) ∧
      (∀ i, ∀ x ∈ S, π i x ∈ U i ∧ dist x (π i x) ≤ D * (1 / 2 : ℝ) ^ i) := by
  classical
  let r : ℕ → ℝ≥0 := fun i ↦ Real.toNNReal (D * (1 / 2 : ℝ) ^ i)
  have hex : ∀ i : ℕ, ∃ (C : Finset 𝒳) (p : 𝒳 → 𝒳),
      C.Nonempty ∧ (C : Set 𝒳) ⊆ S ∧ C.card = (Metric.coveringNumber (r i) S).toNat ∧
      ∀ x ∈ S, p x ∈ C ∧ dist x (p x) ≤ D * (1 / 2 : ℝ) ^ i := by
    intro i
    obtain ⟨Cset, hC_sub, hC_fin, hC_cov, hC_enc⟩ :=
      Metric.exists_set_encard_eq_coveringNumber
        (hcov (r i) (Real.toNNReal_pos.mpr (by positivity)))
    let C : Finset 𝒳 := hC_fin.toFinset
    have hC_coe : (C : Set 𝒳) = Cset := hC_fin.coe_toFinset
    have hC_cov' : Metric.IsCover (r i) S (C : Set 𝒳) := hC_coe ▸ hC_cov
    obtain ⟨c₀, hc₀⟩ := Finset.coe_nonempty.mp (hC_cov'.nonempty hS)
    have hp_ex : ∀ x : 𝒳, ∃ c : 𝒳, x ∈ S → c ∈ C ∧ dist x c ≤ D * (1 / 2 : ℝ) ^ i := fun x ↦
      if hx : x ∈ S then
        let ⟨c, hc_mem, hxc⟩ := Set.mem_iUnion₂.mp (hC_cov'.subset_iUnion_closedBall hx)
        ⟨c, fun _ ↦ ⟨Finset.mem_coe.mp hc_mem,
          (Metric.mem_closedBall.mp hxc).trans_eq (Real.coe_toNNReal _ (by positivity))⟩⟩
      else ⟨c₀, fun h ↦ False.elim (hx h)⟩
    choose p hp using hp_ex
    refine ⟨C, p, ⟨c₀, hc₀⟩, hC_coe ▸ hC_sub, ?_, hp⟩
    have henc : (C.card : ℕ∞) = Metric.coveringNumber (r i) S := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hC_coe, hC_enc]
    exact (ENat.toNat_natCast C.card).symm.trans (congrArg ENat.toNat henc)
  choose U π hU_ne hU_sub hU_card hπ using hex
  exact ⟨U, π, hU_ne, hU_sub, hU_card, hπ⟩

private def dyadicChainDown {𝒳 : Type*} (π : ℕ → 𝒳 → 𝒳) (M : ℕ) : ℕ → 𝒳 → 𝒳
  | 0, x => π M x
  | k + 1, x => π (M - (k + 1)) (dyadicChainDown π M k x)

private noncomputable def dyadicChain {𝒳 : Type*} (π : ℕ → 𝒳 → 𝒳) (M i : ℕ) (x : 𝒳) : 𝒳 :=
  dyadicChainDown π M (M - i) x

private lemma dyadicChain_self {𝒳 : Type*} (π : ℕ → 𝒳 → 𝒳) (M : ℕ) (x : 𝒳) :
    dyadicChain π M M x = π M x := by simp [dyadicChain, dyadicChainDown]

private lemma dyadicChain_succ {𝒳 : Type*} (π : ℕ → 𝒳 → 𝒳) {M i : ℕ} (hi : i < M) (x : 𝒳) :
    dyadicChain π M i x = π i (dyadicChain π M (i + 1) x) := by
  have hsub : M - i = (M - (i + 1)) + 1 := by omega
  have hidx : M - ((M - (i + 1)) + 1) = i := by omega
  simp only [dyadicChain, hsub, dyadicChainDown, hidx]

private lemma dyadicChain_mem_cover {𝒳 : Type*} {S : Set 𝒳}
    {U : ℕ → Finset 𝒳} {π : ℕ → 𝒳 → 𝒳}
    (hU_sub : ∀ i, (U i : Set 𝒳) ⊆ S) (hπ_mem : ∀ i, ∀ x ∈ S, π i x ∈ U i)
    {M : ℕ} {x : 𝒳} (hx : x ∈ S) :
    ∀ k ≤ M, dyadicChain π M (M - k) x ∈ U (M - k) := by
  intro k hk; induction k with
  | zero => simpa [dyadicChain_self] using hπ_mem M x hx
  | succ k ih =>
    rw [dyadicChain_succ π (by omega), show M - (k + 1) + 1 = M - k by omega]
    exact hπ_mem _ _ (hU_sub _ (Finset.mem_coe.mpr (ih (Nat.le_of_succ_le hk))))

private lemma dyadicChain_telescope {𝒳 : Type*} (g : 𝒳 → ℝ) (π : ℕ → 𝒳 → 𝒳)
    {i₀ M : ℕ} (hi₀ : i₀ < M) (x : 𝒳) :
    g x = (g x - g (dyadicChain π M M x)) + g (dyadicChain π M i₀ x) +
      ∑ i ∈ Finset.Icc i₀ (M - 1), (g (dyadicChain π M (i + 1) x) - g (dyadicChain π M i x)) := by
  have hsum :
      (∑ i ∈ Finset.Icc i₀ (M - 1),
        (g (dyadicChain π M (i + 1) x) - g (dyadicChain π M i x))) =
      ∑ j ∈ Finset.range (M - i₀),
        (g (dyadicChain π M (i₀ + (j + 1)) x) - g (dyadicChain π M (i₀ + j) x)) := by
    refine Finset.sum_bij (fun i _ ↦ i - i₀)
      (fun i hi ↦ by rcases Finset.mem_Icc.mp hi with ⟨_, _⟩; rw [Finset.mem_range]; omega)
      (fun i₁ hi₁ i₂ hi₂ _ ↦ by
        rcases Finset.mem_Icc.mp hi₁ with ⟨_, _⟩
        rcases Finset.mem_Icc.mp hi₂ with ⟨_, _⟩; omega)
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        exact ⟨i₀ + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun i hi ↦ by
        rcases Finset.mem_Icc.mp hi with ⟨_, _⟩
        rw [show i₀ + (i - i₀) = i by omega, show i₀ + (i - i₀ + 1) = i + 1 by omega])
  rw [hsum, Finset.sum_range_sub (fun j ↦ g (dyadicChain π M (i₀ + j) x)) (M - i₀),
    Nat.add_sub_of_le hi₀.le, Nat.add_zero]
  ring

private lemma iSup_eq_toReal_iSup_ereal {α : Type*} [Nonempty α] {g : α → ℝ}
    (hbdd : BddAbove (Set.range g)) :
    (⨆ a, g a) = (⨆ a, ((g a : EReal))).toReal := by
  let M : ℝ := ⨆ a, g a
  have hle_M : (⨆ a, ((g a : EReal))) ≤ (M : EReal) :=
    iSup_le fun a ↦ EReal.coe_le_coe_iff.mpr (le_ciSup hbdd a)
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hge_a₀ : ((g a₀ : EReal)) ≤ (⨆ a, ((g a : EReal))) :=
    le_iSup (fun a ↦ ((g a : EReal))) a₀
  have hne_bot : (⨆ a, ((g a : EReal))) ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hge_a₀; exact (EReal.bot_lt_coe (g a₀)).not_ge hge_a₀
  have hne_top : (⨆ a, ((g a : EReal))) ≠ ⊤ := fun htop ↦ by
    rw [htop] at hle_M; exact (EReal.coe_lt_top M).not_ge hle_M
  refine le_antisymm (ciSup_le fun a ↦ ?_)
    (by simpa [M] using EReal.toReal_le_toReal hle_M hne_bot (EReal.coe_ne_top M))
  have h1 : ((g a : EReal)) ≤ (⨆ b, ((g b : EReal))) := le_iSup (fun b ↦ ((g b : EReal))) a
  rw [← EReal.coe_toReal hne_top hne_bot] at h1
  exact EReal.coe_le_coe_iff.mp h1

private lemma integrable_sSup_image_of_lipschitz {𝒳 Ω : Type*} [PseudoMetricSpace 𝒳]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Set 𝒳} (hS : S.Nonempty) {D : ℝ} (hD : 0 < D)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D)
    (hcov : ∀ r : ℝ≥0, 0 < r → Metric.coveringNumber r S ≠ ⊤)
    {f : 𝒳 → Ω → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ᵐ ω ∂P, ∀ x ∈ S, ∀ y ∈ S, |f x ω - f y ω| ≤ L * dist x y)
    (hmeas : ∀ x ∈ S, Measurable (f x))
    (hint₀ : ∃ x₀ ∈ S, Integrable (f x₀) P) :
    Integrable (fun ω ↦ sSup ((fun x ↦ f x ω) '' S)) P := by
  obtain ⟨U, π, hU_ne, hU_sub, _, hπ⟩ := exists_dyadic_covers hS hD hcov
  let Uall : Set 𝒳 := ⋃ i : ℕ, (U i : Set 𝒳)
  have hUall_sub : Uall ⊆ S := Set.iUnion_subset hU_sub
  have hUall_cnt : Countable Uall :=
    (Set.countable_iUnion fun i ↦ (U i).countable_toSet).to_subtype
  obtain ⟨u₀, hu₀⟩ := hU_ne 0
  have hUall_ne : Nonempty Uall := ⟨⟨u₀, Set.mem_iUnion.mpr ⟨0, Finset.mem_coe.mpr hu₀⟩⟩⟩
  have hmeas_sup : Measurable (fun ω ↦ (⨆ u : Uall, ((f u.1 ω : EReal))).toReal) :=
    (Measurable.iSup fun u : Uall ↦ (hmeas u.1 (hUall_sub u.2)).coe_real_ereal).ereal_toReal
  obtain ⟨x₀, hx₀, hx₀_int⟩ := hint₀
  have hbdd_of : ∀ (ω : Ω), (∀ x ∈ S, ∀ y ∈ S, |f x ω - f y ω| ≤ L * dist x y) →
      BddAbove ((fun x ↦ f x ω) '' S) := by
    intro ω hω
    refine ⟨f x₀ ω + L * D, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 : f x ω - f x₀ ω ≤ L * D :=
      (le_abs_self _).trans ((hω x hx x₀ hx₀).trans
        (mul_le_mul_of_nonneg_left (hdiam x hx x₀ hx₀) hL))
    linarith
  have hae_eq :
      (fun ω ↦ sSup ((fun x ↦ f x ω) '' S)) =ᵐ[P]
        (fun ω ↦ (⨆ u : Uall, ((f u.1 ω : EReal))).toReal) := by
    filter_upwards [hlip] with ω hω
    obtain ⟨M_S, hM_S⟩ := hbdd_of ω hω
    have hbdd_U : BddAbove (Set.range (fun u : Uall ↦ f u.1 ω)) :=
      ⟨M_S, by rintro _ ⟨u, rfl⟩; exact hM_S ⟨u.1, hUall_sub u.2, rfl⟩⟩
    have hsup_eq : sSup ((fun x ↦ f x ω) '' S) = ⨆ u : Uall, f u.1 ω := by
      refine le_antisymm (csSup_le (hS.image _) ?_)
        (ciSup_le fun u ↦ le_csSup ⟨M_S, hM_S⟩ ⟨u.1, hUall_sub u.2, rfl⟩)
      rintro _ ⟨x, hx, rfl⟩
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ (by positivity : 0 < L * D + 1))
        (by norm_num : (1 / 2 : ℝ) < 1)
      let uk : Uall := ⟨π k x, Set.mem_iUnion.mpr ⟨k, Finset.mem_coe.mpr (hπ k x hx).1⟩⟩
      have hdiff : f x ω - f uk.1 ω ≤ L * dist x uk.1 :=
        (le_abs_self _).trans (hω x hx uk.1 (hU_sub k (hπ k x hx).1))
      have hdist : L * dist x uk.1 ≤ L * D * (1 / 2 : ℝ) ^ k := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hπ k x hx).2 hL
      have h2 := mul_lt_mul_of_pos_left hk (by positivity : 0 < L * D + 1)
      rw [mul_div_cancel₀ _ (by positivity : L * D + 1 ≠ 0)] at h2
      have hpow0 : 0 ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) k
      have hle_uk : f uk.1 ω ≤ ⨆ u : Uall, f u.1 ω := le_ciSup hbdd_U uk
      nlinarith
    rw [hsup_eq, iSup_eq_toReal_iSup_ereal hbdd_U]
  refine Integrable.congr ?_ hae_eq.symm
  refine Integrable.mono' (hx₀_int.norm.add (integrable_const (L * D)))
    hmeas_sup.aestronglyMeasurable ?_
  filter_upwards [hae_eq, hlip] with ω hω_eq hω_lip
  rw [← hω_eq, Real.norm_eq_abs, abs_le]
  have hbdd_S := hbdd_of ω hω_lip
  simp only [Pi.add_apply, Real.norm_eq_abs]
  refine ⟨?_, csSup_le (hS.image _) ?_⟩
  · have hlow : f x₀ ω ≤ sSup ((fun x ↦ f x ω) '' S) := le_csSup hbdd_S ⟨x₀, hx₀, rfl⟩
    have hnorm : -|f x₀ ω| ≤ f x₀ ω := neg_abs_le _
    have hLD : 0 ≤ L * D := mul_nonneg hL hD.le
    linarith
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : f x ω - f x₀ ω ≤ L * D :=
      (le_abs_self _).trans ((hω_lip x hx x₀ hx₀).trans
        (mul_le_mul_of_nonneg_left (hdiam x hx x₀ hx₀) hL))
    have hnorm : f x₀ ω ≤ |f x₀ ω| := le_abs_self _
    linarith

private lemma dyadic_sum_le_four_mul_setIntegral {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    {S : Set 𝒳} {D : ℝ} (hD : 0 < D) {i₀ M : ℕ}
    (hanti : AntitoneOn (dudleyIntegrand S) (Set.Ioi 0))
    (hint : IntegrableOn (dudleyIntegrand S) (Set.Ioc 0 (D * (1 / 2 : ℝ) ^ i₀))) :
    (∑ i ∈ Finset.Icc i₀ (M - 1),
      (D * (1 / 2 : ℝ) ^ i) * dudleyIntegrand S (D * (1 / 2 : ℝ) ^ (i + 1))) ≤
      4 * ∫ t in Set.Ioc 0 (D * (1 / 2 : ℝ) ^ i₀), dudleyIntegrand S t := by
  let J : ℕ → Set ℝ := fun i ↦ Set.Ioc (D * (1 / 2 : ℝ) ^ (i + 2)) (D * (1 / 2 : ℝ) ^ (i + 1))
  have hsub : ∀ i ∈ Finset.Icc i₀ (M - 1), J i ⊆ Set.Ioc 0 (D * (1 / 2 : ℝ) ^ i₀) := by
    intro i hi t ht
    rw [Finset.mem_Icc] at hi
    exact ⟨lt_trans (by positivity) ht.1, ht.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hD.le)⟩
  have hterm : ∀ i ∈ Finset.Icc i₀ (M - 1),
      (D * (1 / 2 : ℝ) ^ i) * dudleyIntegrand S (D * (1 / 2 : ℝ) ^ (i + 1)) ≤
        4 * ∫ t in J i, dudleyIntegrand S t := by
    intro i hi
    have hle_ab : D * (1 / 2 : ℝ) ^ (i + 2) ≤ D * (1 / 2 : ℝ) ^ (i + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hD.le
    have hconst_le :
        ∫ _ in J i, dudleyIntegrand S (D * (1 / 2 : ℝ) ^ (i + 1)) ≤
          ∫ t in J i, dudleyIntegrand S t :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hint.mono_set (hsub i hi)) measurableSet_Ioc fun t ht ↦
          hanti (lt_trans (by positivity) ht.1)
            (show 0 < D * (1 / 2 : ℝ) ^ (i + 1) by positivity) ht.2
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hle_ab, smul_eq_mul] at hconst_le
    rw [show (D * (1 / 2 : ℝ) ^ i) * dudleyIntegrand S (D * (1 / 2 : ℝ) ^ (i + 1)) =
      4 * ((D * (1 / 2 : ℝ) ^ (i + 1) - D * (1 / 2 : ℝ) ^ (i + 2)) *
        dudleyIntegrand S (D * (1 / 2 : ℝ) ^ (i + 1))) by ring]
    exact mul_le_mul_of_nonneg_left hconst_le (by norm_num)
  have hdisj : ((Finset.Icc i₀ (M - 1) : Set ℕ)).Pairwise (Function.onFun Disjoint J) := by
    have haux : ∀ a b : ℕ, a < b → Disjoint (J a) (J b) := fun a b hab ↦
      Set.disjoint_left.mpr fun t hta htb ↦ by
        have hbd : D * (1 / 2 : ℝ) ^ (b + 1) ≤ D * (1 / 2 : ℝ) ^ (a + 2) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hD.le
        linarith [hta.1, htb.2]
    exact fun i₁ _ i₂ _ hne ↦ (lt_or_gt_of_ne hne).elim (haux i₁ i₂) fun h ↦ (haux i₂ i₁ h).symm
  calc
    (∑ i ∈ Finset.Icc i₀ (M - 1),
      (D * (1 / 2 : ℝ) ^ i) * dudleyIntegrand S (D * (1 / 2 : ℝ) ^ (i + 1)))
      ≤ 4 * ∑ i ∈ Finset.Icc i₀ (M - 1), ∫ t in J i, dudleyIntegrand S t :=
        (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    _ = 4 * ∫ t in ⋃ i ∈ Finset.Icc i₀ (M - 1), J i, dudleyIntegrand S t := by
        rw [integral_biUnion_finset (Finset.Icc i₀ (M - 1)) (fun _ _ ↦ measurableSet_Ioc) hdisj
          (fun i hi ↦ hint.mono_set (hsub i hi))]
    _ ≤ 4 * ∫ t in Set.Ioc 0 (D * (1 / 2 : ℝ) ^ i₀), dudleyIntegrand S t :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hint (ae_of_all _ (dudleyIntegrand_nonneg S))
            (Set.iUnion₂_subset hsub).eventuallySubset) (by norm_num)

private lemma exists_dyadic_scale_le {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) (hε_le : ε ≤ 2 * D) :
    ∃ i₀ : ℕ, ε / 2 ≤ D * (1 / 2 : ℝ) ^ i₀ ∧ D * (1 / 2 : ℝ) ^ i₀ ≤ ε := by
  classical
  have hex : ∃ k : ℕ, D * (1 / 2 : ℝ) ^ k ≤ ε := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hD) (by norm_num : (1 / 2 : ℝ) < 1)
    have h1 := mul_lt_mul_of_pos_left hk hD
    rw [mul_div_cancel₀ _ hD.ne'] at h1; exact ⟨k, h1.le⟩
  let i₀ : ℕ := Nat.find hex
  refine ⟨i₀, ?_, Nat.find_spec hex⟩
  cases h : i₀ with
  | zero => simp only [pow_zero, mul_one]; linarith
  | succ k =>
    have hnot : ¬ (D * (1 / 2 : ℝ) ^ k ≤ ε) := Nat.find_min hex (by omega)
    push Not at hnot
    have hpow : D * (1 / 2 : ℝ) ^ (k + 1) = (D * (1 / 2 : ℝ) ^ k) / 2 := by rw [pow_succ]; ring
    linarith

/-- Upper-tail-truncated Dudley metric entropy integral bound: for an almost-surely $L$-Lipschitz
stochastic process $(f_x)_{x \in S}$ on a nonempty bounded subset $S$ of a pseudometric space with
zero-mean $\tau$-sub-Gaussian marginals and $d(x, y)$-sub-Gaussian increments, for every
$\varepsilon > 0$,
$$\mathbb{E}\left[\sup_{x \in S} f_x\right] \le \tau \sqrt{2 \log N(\varepsilon / 2, S)}
  + 4 \int_{(0, \varepsilon]} \sqrt{2 \log N(t, S)}\,dt.$$ -/
theorem dudley_upper_tail_bound {𝒳 Ω : Type*} [PseudoMetricSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Set 𝒳} (hS : S.Nonempty) {D : ℝ} (hD : 0 < D)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D)
    {f : 𝒳 → Ω → ℝ} {L τ ε : ℝ} (hL : 0 ≤ L) (hτ : 0 ≤ τ) (hε : 0 < ε)
    (hlip : ∀ᵐ ω ∂P, ∀ x ∈ S, ∀ y ∈ S, |f x ω - f y ω| ≤ L * dist x y)
    (hmeas : ∀ x ∈ S, Measurable (f x))
    (hmean : ∀ x ∈ S, ∫ ω, f x ω ∂P = 0)
    (hsubg_marg : ∀ x ∈ S, ProbabilityTheory.HasSubgaussianMGF (f x) (Real.toNNReal τ ^ 2) P)
    (hsubg_inc : ∀ x ∈ S, ∀ y ∈ S,
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ f x ω - f y ω)
        (Real.toNNReal (dist x y) ^ 2) P)
    (hcov : ∀ r : ℝ≥0, 0 < r → Metric.coveringNumber r S ≠ ⊤)
    (hint : IntegrableOn
      (fun t : ℝ ↦ √(2 * Real.log ((Metric.coveringNumber (Real.toNNReal t) S).toNat : ℝ)))
      (Set.Ioc 0 ε)) :
    ∫ ω, sSup ((fun x ↦ f x ω) '' S) ∂P ≤
      τ * √(2 * Real.log ((Metric.coveringNumber (Real.toNNReal (ε / 2)) S).toNat : ℝ)) +
        4 * ∫ t in Set.Ioc 0 ε,
          √(2 * Real.log ((Metric.coveringNumber (Real.toNNReal t) S).toNat : ℝ)) := by
  obtain ⟨U, π, hU_ne, hU_sub, hU_card, hπ⟩ := exists_dyadic_covers hS hD hcov
  have ⟨x₀, hx₀⟩ := hS
  have hZ_int : Integrable (fun ω ↦ sSup ((fun x ↦ f x ω) '' S)) P :=
    integrable_sSup_image_of_lipschitz hS hD hdiam hcov hL hlip hmeas
      ⟨x₀, hx₀, (hsubg_marg x₀ hx₀).integrable⟩
  have hdyadic_i0 : ∀ i₀ : ℕ, D * (1 / 2 : ℝ) ^ i₀ ≤ ε →
      ∫ ω, sSup ((fun x ↦ f x ω) '' S) ∂P ≤
        τ * dudleyIntegrand S (D * (1 / 2 : ℝ) ^ i₀) +
          4 * ∫ t in Set.Ioc 0 (D * (1 / 2 : ℝ) ^ i₀), dudleyIntegrand S t := by
    intro i₀ hi₀_eps
    have hM_bound : ∀ M : ℕ, i₀ < M →
        ∫ ω, sSup ((fun x ↦ f x ω) '' S) ∂P ≤
          (τ * dudleyIntegrand S (D * (1 / 2 : ℝ) ^ i₀) +
            4 * ∫ t in Set.Ioc 0 (D * (1 / 2 : ℝ) ^ i₀), dudleyIntegrand S t) +
          (L * D) * (1 / 2 : ℝ) ^ M := by
      intro M hi₀M
      let head : Ω → ℝ := fun ω ↦ (U i₀).sup' (hU_ne i₀) (fun u ↦ f u ω)
      let step : ℕ → Ω → ℝ := fun i ω ↦
        (U (i + 1)).sup' (hU_ne (i + 1)) (fun u ↦ f u ω - f (π i u) ω)
      have hhead_int : Integrable head P :=
        ProbabilityTheory.integrable_sup'_of_hasSubgaussianMGF (hU_ne i₀) fun u hu ↦
          hsubg_marg u (hU_sub i₀ (Finset.mem_coe.mpr hu))
      have hstep_subg : ∀ i ∈ Finset.Icc i₀ (M - 1), ∀ u ∈ U (i + 1),
          ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ f u ω - f (π i u) ω)
            (Real.toNNReal (D * (1 / 2 : ℝ) ^ i) ^ 2) P := fun i _ u hu ↦ by
        have huS : u ∈ S := hU_sub (i + 1) (Finset.mem_coe.mpr hu)
        exact (hsubg_inc u huS (π i u) (hU_sub i (Finset.mem_coe.mpr (hπ i u huS).1))).mono
          (pow_le_pow_left' (Real.toNNReal_mono (hπ i u huS).2) 2)
      have hstep_int : ∀ i ∈ Finset.Icc i₀ (M - 1), Integrable (step i) P := fun i hi ↦
        ProbabilityTheory.integrable_sup'_of_hasSubgaussianMGF (hU_ne (i + 1)) (hstep_subg i hi)
      have hsum_int : Integrable (fun ω ↦ ∑ i ∈ Finset.Icc i₀ (M - 1), step i ω) P :=
        integrable_finsetSum _ hstep_int
      have hrhs_int : Integrable
          (fun ω ↦ L * D * (1 / 2 : ℝ) ^ M + head ω + ∑ i ∈ Finset.Icc i₀ (M - 1), step i ω) P :=
        ((integrable_const _).add hhead_int).add hsum_int
      have hae_le : (fun ω ↦ sSup ((fun x ↦ f x ω) '' S)) ≤ᵐ[P]
          (fun ω ↦ L * D * (1 / 2 : ℝ) ^ M + head ω + ∑ i ∈ Finset.Icc i₀ (M - 1), step i ω) := by
        filter_upwards [hlip] with ω hω
        refine csSup_le (hS.image _) ?_; rintro _ ⟨x, hx, rfl⟩; dsimp only
        rw [dyadicChain_telescope (fun y ↦ f y ω) π hi₀M x]
        have hrem_le : f x ω - f (dyadicChain π M M x) ω ≤ L * D * (1 / 2 : ℝ) ^ M := by
          rw [dyadicChain_self]
          have h1 : f x ω - f (π M x) ω ≤ L * dist x (π M x) :=
            (le_abs_self _).trans (hω x hx (π M x) (hU_sub M (Finset.mem_coe.mpr (hπ M x hx).1)))
          have h2 : L * dist x (π M x) ≤ L * D * (1 / 2 : ℝ) ^ M := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hπ M x hx).2 hL
          exact h1.trans h2
        have hhead_le : f (dyadicChain π M i₀ x) ω ≤ head ω := by
          have hk := dyadicChain_mem_cover hU_sub (fun i y hy ↦ (hπ i y hy).1) hx (M - i₀)
            (Nat.sub_le M i₀)
          rw [show M - (M - i₀) = i₀ by omega] at hk
          exact Finset.le_sup' (fun u ↦ f u ω) hk
        have hstep_le :
            (∑ i ∈ Finset.Icc i₀ (M - 1),
              (f (dyadicChain π M (i + 1) x) ω - f (dyadicChain π M i x) ω)) ≤
              ∑ i ∈ Finset.Icc i₀ (M - 1), step i ω := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
          have hiM : i < M := by omega
          rw [dyadicChain_succ π hiM]
          have hk := dyadicChain_mem_cover hU_sub (fun j y hy ↦ (hπ j y hy).1) hx
            (M - (i + 1)) (Nat.sub_le M (i + 1))
          rw [show M - (M - (i + 1)) = i + 1 by omega] at hk
          exact Finset.le_sup' (fun u ↦ f u ω - f (π i u) ω) hk
        linarith
      have hhead_exp : ∫ ω, head ω ∂P ≤ τ * dudleyIntegrand S (D * (1 / 2 : ℝ) ^ i₀) := by
        simpa [dudleyIntegrand, hU_card i₀] using integral_sup'_le_sqrt_two_log_card (hU_ne i₀) hτ
          (fun u hu ↦ hmeas u (hU_sub i₀ (Finset.mem_coe.mpr hu)))
          (fun u hu ↦ hmean u (hU_sub i₀ (Finset.mem_coe.mpr hu)))
          (fun u hu ↦ hsubg_marg u (hU_sub i₀ (Finset.mem_coe.mpr hu)))
      have hstep_exp :
          (∑ i ∈ Finset.Icc i₀ (M - 1), ∫ ω, step i ω ∂P) ≤
            4 * ∫ t in Set.Ioc 0 (D * (1 / 2 : ℝ) ^ i₀), dudleyIntegrand S t := by
        have hterm_le : ∀ i ∈ Finset.Icc i₀ (M - 1),
            ∫ ω, step i ω ∂P ≤
              (D * (1 / 2 : ℝ) ^ i) * dudleyIntegrand S (D * (1 / 2 : ℝ) ^ (i + 1)) := fun i hi ↦ by
          simpa [dudleyIntegrand, hU_card (i + 1)] using
            integral_sup'_le_sqrt_two_log_card (hU_ne (i + 1)) (by positivity)
              (fun u hu ↦ (hmeas u (hU_sub (i + 1) (Finset.mem_coe.mpr hu))).sub
                (hmeas (π i u) (hU_sub i (Finset.mem_coe.mpr
                  (hπ i u (hU_sub (i + 1) (Finset.mem_coe.mpr hu))).1))))
              (fun u hu ↦ by
                simp only [Pi.sub_apply]
                have huS := hU_sub (i + 1) (Finset.mem_coe.mpr hu)
                have hpiS := hU_sub i (Finset.mem_coe.mpr (hπ i u huS).1)
                rw [integral_sub (hsubg_marg u huS).integrable (hsubg_marg (π i u) hpiS).integrable,
                  hmean u huS, hmean (π i u) hpiS, sub_zero])
              (hstep_subg i hi)
        exact (Finset.sum_le_sum hterm_le).trans
          (dyadic_sum_le_four_mul_setIntegral hD (dudleyIntegrand_antitone hcov)
            (hint.mono_set (Set.Ioc_subset_Ioc_right hi₀_eps)))
      have hrhs_eq :
          (∫ ω, (L * D * (1 / 2 : ℝ) ^ M + head ω +
              ∑ i ∈ Finset.Icc i₀ (M - 1), step i ω) ∂P) =
            L * D * (1 / 2 : ℝ) ^ M + ∫ ω, head ω ∂P +
              ∑ i ∈ Finset.Icc i₀ (M - 1), ∫ ω, step i ω ∂P := by
        have h1 :=
          integral_add ((integrable_const (L * D * (1 / 2 : ℝ) ^ M)).add hhead_int) hsum_int
        have h2 := integral_add (integrable_const (L * D * (1 / 2 : ℝ) ^ M)) hhead_int
        simp only [Pi.add_apply] at h1 h2
        rw [h1, h2, integral_const, probReal_univ, smul_eq_mul, one_mul,
          integral_finsetSum _ hstep_int]
      calc
        ∫ ω, sSup ((fun x ↦ f x ω) '' S) ∂P
          ≤ ∫ ω, (L * D * (1 / 2 : ℝ) ^ M + head ω +
              ∑ i ∈ Finset.Icc i₀ (M - 1), step i ω) ∂P :=
            integral_mono_ae hZ_int hrhs_int hae_le
        _ = L * D * (1 / 2 : ℝ) ^ M + ∫ ω, head ω ∂P +
              ∑ i ∈ Finset.Icc i₀ (M - 1), ∫ ω, step i ω ∂P := hrhs_eq
        _ ≤ (τ * dudleyIntegrand S (D * (1 / 2 : ℝ) ^ i₀) +
              4 * ∫ t in Set.Ioc 0 (D * (1 / 2 : ℝ) ^ i₀), dudleyIntegrand S t) +
            (L * D) * (1 / 2 : ℝ) ^ M := by linarith
    have htend :
        Filter.Tendsto
          (fun M : ℕ ↦ (τ * dudleyIntegrand S (D * (1 / 2 : ℝ) ^ i₀) +
            4 * ∫ t in Set.Ioc 0 (D * (1 / 2 : ℝ) ^ i₀), dudleyIntegrand S t) +
            (L * D) * (1 / 2 : ℝ) ^ M)
          Filter.atTop
          (nhds (τ * dudleyIntegrand S (D * (1 / 2 : ℝ) ^ i₀) +
            4 * ∫ t in Set.Ioc 0 (D * (1 / 2 : ℝ) ^ i₀), dudleyIntegrand S t)) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (L * D))
    refine ge_of_tendsto htend ?_
    rw [Filter.eventually_atTop]
    exact ⟨i₀ + 1, fun M hM ↦ hM_bound M (by omega)⟩
  change ∫ ω, sSup ((fun x ↦ f x ω) '' S) ∂P ≤
    τ * dudleyIntegrand S (ε / 2) + 4 * ∫ t in Set.Ioc 0 ε, dudleyIntegrand S t
  by_cases hε_big : 2 * D < ε
  · have hD_le_eps : D ≤ ε := by linarith
    have hstep := hdyadic_i0 0 (by simpa using hD_le_eps)
    simp only [pow_zero, mul_one] at hstep
    have hcov_one : ∀ r : ℝ, D ≤ r → Metric.coveringNumber (Real.toNNReal r) S = 1 := fun r hr ↦ by
      refine Metric.coveringNumber_eq_one_of_ediam_le hS ?_
      rw [Metric.ediam_le_iff]; intro x hx y hy
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal
        ((hdiam x hx y hy).trans (hr.trans_eq (Real.coe_toNNReal r (hD.le.trans hr)).symm))
    have hint_le :
        ∫ t in Set.Ioc 0 D, dudleyIntegrand S t ≤ ∫ t in Set.Ioc 0 ε, dudleyIntegrand S t :=
      setIntegral_mono_set hint (ae_of_all _ (dudleyIntegrand_nonneg S))
        (Set.Ioc_subset_Ioc_right hD_le_eps).eventuallySubset
    have hlead : dudleyIntegrand S D = dudleyIntegrand S (ε / 2) := by
      simp [dudleyIntegrand, hcov_one D le_rfl, hcov_one (ε / 2) (by linarith)]
    rw [hlead] at hstep
    linarith [mul_le_mul_of_nonneg_left hlead.le hτ]
  · push Not at hε_big
    obtain ⟨i₀, hi₀_lo, hi₀_hi⟩ := exists_dyadic_scale_le hD hε hε_big
    have hstep := hdyadic_i0 i₀ hi₀_hi
    have hlead : dudleyIntegrand S (D * (1 / 2 : ℝ) ^ i₀) ≤ dudleyIntegrand S (ε / 2) :=
      dudleyIntegrand_antitone hcov (half_pos hε)
        (show 0 < D * (1 / 2 : ℝ) ^ i₀ by positivity) hi₀_lo
    have hint_le :
        ∫ t in Set.Ioc 0 (D * (1 / 2 : ℝ) ^ i₀), dudleyIntegrand S t ≤
          ∫ t in Set.Ioc 0 ε, dudleyIntegrand S t :=
      setIntegral_mono_set hint (ae_of_all _ (dudleyIntegrand_nonneg S))
        (Set.Ioc_subset_Ioc_right hi₀_hi).eventuallySubset
    linarith [mul_le_mul_of_nonneg_left hlead hτ]

/-! ### Sign-Augmented Metric Space and Covering Number Bound -/

/-- Sign-augmented distance $d((x, a), (y, b))$ on $\mathbb{R}^n \times \{\mathrm{false},
\mathrm{true}\}$ from `\eqref{eq:gammaSubGauss}`, equal to $\frac{L}{\sqrt{m}} \|x - y\|_2$ when
$a = b$ and $\frac{\max\{2\beta, 2 L R\}}{\sqrt{m}}$ when $a \ne b$. -/
noncomputable def signAugDist {n : ℕ} (L R β : ℝ) (m : ℕ)
    (p q : EuclideanSpace ℝ (Fin n) × Bool) : ℝ :=
  if p.2 = q.2 then L * dist p.1 q.1 / Real.sqrt m else max (2 * β) (2 * L * R) / Real.sqrt m

lemma signAugDist_def {n : ℕ} (L R β : ℝ) (m : ℕ)
    (p q : EuclideanSpace ℝ (Fin n) × Bool) :
    signAugDist L R β m p q =
      if p.2 = q.2 then L * dist p.1 q.1 / Real.sqrt m
      else max (2 * β) (2 * L * R) / Real.sqrt m := by
  unfold signAugDist; rfl

@[simp]
lemma signAugDist_of_eq {n : ℕ} (L R β : ℝ) (m : ℕ)
    {p q : EuclideanSpace ℝ (Fin n) × Bool} (h : p.2 = q.2) :
    signAugDist L R β m p q = L * dist p.1 q.1 / Real.sqrt m := by simp [signAugDist, h]

@[simp]
lemma signAugDist_of_ne {n : ℕ} (L R β : ℝ) (m : ℕ)
    {p q : EuclideanSpace ℝ (Fin n) × Bool} (h : p.2 ≠ q.2) :
    signAugDist L R β m p q = max (2 * β) (2 * L * R) / Real.sqrt m := by simp [signAugDist, h]

lemma signAugDist_self {n : ℕ} (L R β : ℝ) (m : ℕ)
    (p : EuclideanSpace ℝ (Fin n) × Bool) :
    signAugDist L R β m p p = 0 := by
  rw [signAugDist_of_eq L R β m rfl, dist_self, mul_zero, zero_div]

lemma signAugDist_comm {n : ℕ} (L R β : ℝ) (m : ℕ)
    (p q : EuclideanSpace ℝ (Fin n) × Bool) :
    signAugDist L R β m p q = signAugDist L R β m q p := by
  by_cases h : p.2 = q.2
  · rw [signAugDist_of_eq L R β m h, signAugDist_of_eq L R β m h.symm, dist_comm]
  · rw [signAugDist_of_ne L R β m h, signAugDist_of_ne L R β m (Ne.symm h)]

lemma signAugDist_nonneg {n : ℕ} {L R β : ℝ} {m : ℕ}
    (hL : 0 ≤ L) (hβ : 0 ≤ β)
    (p q : EuclideanSpace ℝ (Fin n) × Bool) :
    0 ≤ signAugDist L R β m p q := by
  by_cases h : p.2 = q.2
  · rw [signAugDist_of_eq L R β m h]; positivity
  · rw [signAugDist_of_ne L R β m h]
    exact div_nonneg (le_max_of_le_left (by positivity)) (Real.sqrt_nonneg _)

private lemma dist_le_two_mul_of_mem_closedBall {n : ℕ} {R : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    dist x y ≤ 2 * R := by
  have hx0 : dist x 0 ≤ R := Metric.mem_closedBall.mp hx
  have hy0 : dist y 0 ≤ R := Metric.mem_closedBall.mp hy
  calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
    _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
    _ ≤ 2 * R := by linarith

lemma signAugDist_triangle_of_mem_closedBall {n : ℕ} {L R β : ℝ} {m : ℕ}
    (hL : 0 ≤ L) (hβ : 0 ≤ β) (hm : 1 ≤ m)
    {p q r : EuclideanSpace ℝ (Fin n) × Bool}
    (hp : p.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    (hr : r.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    signAugDist L R β m p r ≤ signAugDist L R β m p q + signAugDist L R β m q r := by
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  by_cases hpq : p.2 = q.2
  · by_cases hqr : q.2 = r.2
    · rw [signAugDist_of_eq L R β m (hpq.trans hqr), signAugDist_of_eq L R β m hpq,
        signAugDist_of_eq L R β m hqr]
      have htri : dist p.1 r.1 ≤ dist p.1 q.1 + dist q.1 r.1 := dist_triangle p.1 q.1 r.1
      have hmul : L * dist p.1 r.1 ≤ L * dist p.1 q.1 + L * dist q.1 r.1 := by nlinarith
      exact (div_le_div_of_nonneg_right hmul hsqrt_pos.le).trans_eq (add_div _ _ _)
    · rw [signAugDist_of_ne L R β m (fun h ↦ hqr (hpq.symm.trans h)),
        signAugDist_of_eq L R β m hpq, signAugDist_of_ne L R β m hqr]
      have hnonneg : 0 ≤ L * dist p.1 q.1 / Real.sqrt m := by positivity
      linarith
  · by_cases hqr : q.2 = r.2
    · rw [signAugDist_of_ne L R β m (fun h ↦ hpq (h.trans hqr.symm)),
        signAugDist_of_ne L R β m hpq, signAugDist_of_eq L R β m hqr]
      have hnonneg : 0 ≤ L * dist q.1 r.1 / Real.sqrt m := by positivity
      linarith
    · have hpr : p.2 = r.2 := by
        cases h1 : p.2 <;> cases h2 : q.2 <;> cases h3 : r.2 <;> simp_all
      rw [signAugDist_of_eq L R β m hpr, signAugDist_of_ne L R β m hpq,
        signAugDist_of_ne L R β m hqr]
      have hnum : L * dist p.1 r.1 ≤ max (2 * β) (2 * L * R) :=
        (mul_le_mul_of_nonneg_left (dist_le_two_mul_of_mem_closedBall hp hr) hL).trans
          ((le_of_eq (by ring)).trans (le_max_right _ _))
      have hhalf : L * dist p.1 r.1 / Real.sqrt m ≤ max (2 * β) (2 * L * R) / Real.sqrt m :=
        div_le_div_of_nonneg_right hnum hsqrt_pos.le
      have hnonneg : 0 ≤ max (2 * β) (2 * L * R) / Real.sqrt m :=
        div_nonneg (le_max_of_le_left (by positivity)) hsqrt_pos.le
      linarith

lemma signAugDist_le_of_mem_closedBall {n : ℕ} {L R β : ℝ} {m : ℕ}
    (hL : 0 ≤ L) (hm : 1 ≤ m)
    {p q : EuclideanSpace ℝ (Fin n) × Bool}
    (hp : p.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    (hq : q.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    signAugDist L R β m p q ≤ max (2 * β) (2 * L * R) / Real.sqrt m := by
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  by_cases hpq : p.2 = q.2
  · rw [signAugDist_of_eq L R β m hpq]
    have hnum : L * dist p.1 q.1 ≤ max (2 * β) (2 * L * R) :=
      (mul_le_mul_of_nonneg_left (dist_le_two_mul_of_mem_closedBall hp hq) hL).trans
        ((le_of_eq (by ring)).trans (le_max_right _ _))
    exact div_le_div_of_nonneg_right hnum hsqrt_pos.le
  · rw [signAugDist_of_ne L R β m hpq]

/-- Sign-augmented domain $S \times \{\mathrm{false}, \mathrm{true}\}$ carrying parameters
$(L, R, \beta, m)$ for the induced pseudometric `signAugPseudoMetricSpace`. -/
@[ext]
structure SignAugDomain {n : ℕ} (_L _R _β : ℝ) (_m : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin n))) where
  /-- Spatial-sign pair $(x, s) \in \mathbb{R}^n \times \{\mathrm{false}, \mathrm{true}\}$. -/
  val : EuclideanSpace ℝ (Fin n) × Bool
  /-- Spatial membership $x \in S$. -/
  property : val.1 ∈ S

/-- Canonical `PseudoMetricSpace` structure on `SignAugDomain L R β m S` induced by
`signAugDist L R β m` when $S \subseteq \overline{B}_R(0)$, $L, \beta \ge 0$, and $m \ge 1$. -/
@[instance_reducible]
noncomputable def signAugPseudoMetricSpace {n : ℕ} {L R β : ℝ} {m : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    (hL : 0 ≤ L) (hβ : 0 ≤ β) (hm : 1 ≤ m) :
    PseudoMetricSpace (SignAugDomain L R β m S) where
  dist p q := signAugDist L R β m p.val q.val
  dist_self p := signAugDist_self L R β m p.val
  dist_comm p q := signAugDist_comm L R β m p.val q.val
  dist_triangle p q r :=
    signAugDist_triangle_of_mem_closedBall hL hβ hm (hS p.property) (hS r.property)
  edist_dist p q := by
    exact_mod_cast (ENNReal.ofReal_eq_coe_nnreal (signAugDist_nonneg hL hβ p.val q.val)).symm

lemma dist_signAugDomain {n : ℕ} {L R β : ℝ} {m : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    (hL : 0 ≤ L) (hβ : 0 ≤ β) (hm : 1 ≤ m)
    (p q : SignAugDomain L R β m S) :
    @dist (SignAugDomain L R β m S)
      (signAugPseudoMetricSpace hS hL hβ hm).toDist p q =
      signAugDist L R β m p.val q.val := by
  unfold signAugPseudoMetricSpace; rfl

private lemma coveringNumber_signAugDomain_ennreal_le {n : ℕ} {L R β : ℝ} {m : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    (hL : 0 < L) (hR : 0 < R) (hβ : 0 ≤ β) (hm : 1 ≤ m)
    {u : ℝ} (hu : 0 < u) :
    let _ := signAugPseudoMetricSpace hS hL.le hβ hm
    (Metric.coveringNumber (Real.toNNReal (u * R * L / Real.sqrt m))
      (Set.univ : Set (SignAugDomain L R β m S)) : ℝ≥0∞) ≤
      2 * ENNReal.ofReal ((1 + 2 / u) ^ n) := by
  let _ := signAugPseudoMetricSpace hS hL.le hβ hm
  let δ : ℝ≥0 := Real.toNNReal (u * R)
  have hS_ball : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.toNNReal R) :=
    fun x hx ↦ by simpa [Real.coe_toNNReal R hR.le] using hS hx
  have hvol :
      (Metric.coveringNumber δ S : ℝ≥0∞) ≤
        (1 + 2 * (Real.toNNReal R : ℝ≥0∞) / δ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
    TauCeti.coveringNumber_le_of_subset_closedBall
      (Real.toNNReal_pos.mpr (by positivity)).ne' hS_ball
  have hvol_real :
      (Metric.coveringNumber δ S : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + 2 / u) ^ n) := by
    rw [finrank_euclideanSpace_fin] at hvol
    have h1 : (Real.toNNReal R : ℝ≥0∞) = ENNReal.ofReal R := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal R hR.le]
    have h2 : (δ : ℝ≥0∞) = ENNReal.ofReal (u * R) := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal (u * R) (by positivity)]
    have hdiv : 2 * R / (u * R) = 2 / u := by field_simp [hR.ne', hu.ne']
    have hbase : 1 + 2 * (Real.toNNReal R : ℝ≥0∞) / δ = ENNReal.ofReal (1 + 2 / u) := by
      rw [h1, h2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_div_of_pos (by positivity : 0 < u * R), hdiv,
        ← ENNReal.ofReal_add zero_le_one (by positivity)]
    rwa [hbase, ← ENNReal.ofReal_pow (by positivity)] at hvol
  have hcov_ne_top : Metric.coveringNumber δ S ≠ ⊤ := fun htop ↦ by
    rw [htop] at hvol_real; simp at hvol_real
  obtain ⟨C, hC_sub, _, hC_cov, hC_enc⟩ := Metric.exists_set_encard_eq_coveringNumber hcov_ne_top
  let Caug : Set (SignAugDomain L R β m S) := {p | p.val.1 ∈ C}
  have hCaug_cov :
      Metric.IsCover (Real.toNNReal (u * R * L / Real.sqrt m))
        (Set.univ : Set (SignAugDomain L R β m S)) Caug := by
    intro p _
    obtain ⟨c, hcC, hpc⟩ := Set.mem_iUnion₂.mp (hC_cov.subset_iUnion_closedBall p.property)
    let q : SignAugDomain L R β m S := ⟨(c, p.val.2), hC_sub hcC⟩
    have hqC : q ∈ Caug := hcC
    refine ⟨q, hqC, ?_⟩
    change edist p q ≤ (Real.toNNReal (u * R * L / Real.sqrt m) : ℝ≥0∞)
    rw [edist_dist, dist_signAugDomain, signAugDist_of_eq L R β m (p := p.val) (q := q.val) rfl,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hdist_c : dist p.val.1 c ≤ u * R :=
      (Metric.mem_closedBall.mp hpc).trans_eq (Real.coe_toNNReal _ (by positivity))
    calc L * dist p.val.1 c / Real.sqrt m ≤ L * (u * R) / Real.sqrt m :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist_c hL.le) (Real.sqrt_nonneg _)
      _ = u * R * L / Real.sqrt m := by ring
  have hCaug_enc : Caug.encard = 2 * C.encard := by
    let e : Caug ≃ C × Bool :=
      { toFun := fun p ↦ (⟨p.1.val.1, p.2⟩, p.1.val.2)
        invFun := fun qb ↦ ⟨⟨(qb.1.1, qb.2), hC_sub qb.1.2⟩, qb.1.2⟩
        left_inv := fun _ ↦ by ext <;> rfl
        right_inv := fun _ ↦ by ext <;> rfl }
    have hcard_eq : ENat.card Caug = ENat.card (C × Bool) := ENat.card_congr e
    rw [ENat.card_coe_set_eq, ENat.card_prod, ENat.card_coe_set_eq] at hcard_eq
    have hbool : ENat.card Bool = 2 := by simp
    rwa [hbool, mul_comm] at hcard_eq
  have h1 := hCaug_cov.coveringNumber_le_encard (Set.subset_univ Caug)
  rw [hCaug_enc, hC_enc] at h1
  have h2 : (Metric.coveringNumber (Real.toNNReal (u * R * L / Real.sqrt m))
      (Set.univ : Set (SignAugDomain L R β m S)) : ℝ≥0∞) ≤
      2 * (Metric.coveringNumber δ S : ℝ≥0∞) := by exact_mod_cast h1
  exact h2.trans (mul_le_mul_of_nonneg_left hvol_real zero_le_two)

/-- Volumetric covering number bound for the sign-augmented domain $S \times \{-1, 1\}$ from
`approximation.tex`: for $S \subseteq \overline{B}_R(0)$, $u > 0$, and $t = u R L / \sqrt{m}$,
$$N(t, S \times \{-1, 1\}) \le 2 \left(1 + \frac{2}{u}\right)^n.$$ -/
theorem coveringNumber_signAugDomain_le {n : ℕ} {L R β : ℝ} {m : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    (hL : 0 < L) (hR : 0 < R) (hβ : 0 ≤ β) (hm : 1 ≤ m)
    {u : ℝ} (hu : 0 < u) :
    let _ := signAugPseudoMetricSpace hS hL.le hβ hm
    ((Metric.coveringNumber (Real.toNNReal (u * R * L / Real.sqrt m))
      (Set.univ : Set (SignAugDomain L R β m S))).toNat : ℝ) ≤
      2 * (1 + 2 / u) ^ n := by
  let _ := signAugPseudoMetricSpace hS hL.le hβ hm
  have hcov_le := coveringNumber_signAugDomain_ennreal_le hS hL hR hβ hm hu
  have hrhs_ne_top : 2 * ENNReal.ofReal ((1 + 2 / u) ^ n) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have haug_ne_top :
      Metric.coveringNumber (Real.toNNReal (u * R * L / Real.sqrt m))
        (Set.univ : Set (SignAugDomain L R β m S)) ≠ ⊤ :=
    ENat.toENNReal_ne_top.mp (ne_top_of_le_ne_top hrhs_ne_top hcov_le)
  have htoReal := ENNReal.toReal_mono hrhs_ne_top hcov_le
  have heq :
      (Metric.coveringNumber (Real.toNNReal (u * R * L / Real.sqrt m))
        (Set.univ : Set (SignAugDomain L R β m S)) : ℝ≥0∞) =
      ((Metric.coveringNumber (Real.toNNReal (u * R * L / Real.sqrt m))
        (Set.univ : Set (SignAugDomain L R β m S))).toNat : ℝ≥0∞) := by
    rw [← ENat.natCast_toNat haug_ne_top]; simp
  rwa [heq, ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by positivity)] at htoReal

/-- Numerical $\rho = 0.1$ leading-term bound (`approximation.tex`):
$\sqrt{2 \log(2 \cdot 41^n)} \le 3\sqrt{n}$ for all $n \ge 1$. -/
theorem sqrt_two_log_two_mul_41_pow_le {n : ℕ} (hn : 1 ≤ n) :
    √(2 * Real.log (2 * (41 : ℝ) ^ n)) ≤ 3 * √n := by
  have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have hprod : 2 * (41 : ℝ) ^ n ≤ (82 : ℝ) ^ n := by
    calc 2 * (41 : ℝ) ^ n ≤ (2 : ℝ) ^ n * (41 : ℝ) ^ n := by gcongr
      _ = (82 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have hlog : Real.log (2 * (41 : ℝ) ^ n) ≤ n * Real.log 82 :=
    (Real.log_le_log (by positivity) hprod).trans_eq (Real.log_pow 82 n)
  have hlog82 : 2 * Real.log 82 ≤ 9 := by
    have hpow : (2.718 : ℝ) ^ 9 < (Real.exp 1) ^ 9 :=
      pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by decide)
    rw [← Real.exp_nat_mul] at hpow
    have h1 := Real.log_lt_log (by positivity : (0 : ℝ) < 82 ^ 2) (by norm_num at hpow ⊢; linarith)
    rw [Real.log_pow, Real.log_exp] at h1; push_cast at h1; linarith
  have hrad : 2 * Real.log (2 * (41 : ℝ) ^ n) ≤ (3 * √n) ^ 2 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc 2 * Real.log (2 * (41 : ℝ) ^ n) ≤ (n : ℝ) * (2 * Real.log 82) := by linarith
      _ ≤ (n : ℝ) * 9 := mul_le_mul_of_nonneg_left hlog82 hn0
      _ = (3 * √n) ^ 2 := by rw [mul_pow, Real.sq_sqrt hn0]; ring
  exact (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by positivity))

private lemma sqrt_two_log_two_add_four_div_le {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 0.1) :
    √(2 * Real.log (2 * (1 + 2 / u))) ≤ (1.74 : ℝ) * u ^ (-(1 / 5 : ℝ)) := by
  let x : ℝ := u ^ (-(1 / 5 : ℝ))
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hu0 _
  have hx5 : x ^ 5 = u⁻¹ := by
    dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num; exact Real.rpow_neg_one u
  have hx5_ge : (10 : ℝ) ≤ x ^ 5 := by
    rw [hx5]; exact (le_inv_comm₀ (by norm_num : (0 : ℝ) < 10) hu0).mpr (by linarith)
  have hx_ge : (1.58 : ℝ) ≤ x := by
    by_contra! hlt
    have hpow := pow_lt_pow_left₀ hlt hx_pos.le (by decide : 5 ≠ 0)
    norm_num at hpow; linarith
  have harg_le : 2 * (1 + 2 / u) ≤ 4.2 * x ^ 5 := by
    rw [hx5, div_eq_mul_inv]
    have h1 : (1 : ℝ) ≤ 0.1 * u⁻¹ := by
      have h := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 10) hu0).mpr (by linarith); linarith
    linarith
  have hlog_x2 : Real.log (x ^ 2 / 2.5) ≤ x ^ 2 / 2.5 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hconst_lt : 2 * Real.log 4.2 + 5 * Real.log 2.5 < 7.5 := by
    have hpow : (4.2 : ℝ) ^ 4 * (2.5 : ℝ) ^ 10 < Real.exp 15 := by
      have h1 : (2.718 : ℝ) ^ 15 < (Real.exp 1) ^ 15 :=
        pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by decide)
      rw [← Real.exp_nat_mul] at h1
      norm_num at h1 ⊢
      linarith
    have hlog_lt := Real.log_lt_log (by positivity : (0 : ℝ) < (4.2 : ℝ) ^ 4 * (2.5 : ℝ) ^ 10) hpow
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_exp] at hlog_lt
    push_cast at hlog_lt; linarith
  have hlog_main : 2 * Real.log (2 * (1 + 2 / u)) ≤ 3.01 * x ^ 2 := by
    have h1 : Real.log (2 * (1 + 2 / u)) ≤ Real.log (4.2 * x ^ 5) :=
      Real.log_le_log (by positivity) harg_le
    have h2 : Real.log (4.2 * x ^ 5) = Real.log 4.2 + 5 * Real.log x := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
    have h3 : 2 * Real.log x = Real.log 2.5 + Real.log (x ^ 2 / 2.5) := by
      rw [← Real.log_mul (by norm_num) (by positivity),
        mul_div_cancel₀ _ (by norm_num : (2.5 : ℝ) ≠ 0), Real.log_pow]; ring
    have hx2_ge : (2.5 : ℝ) ≤ 1.01 * x ^ 2 := by nlinarith
    calc 2 * Real.log (2 * (1 + 2 / u))
        ≤ 2 * (Real.log 4.2 + 5 * Real.log x) := by linarith
      _ = 2 * Real.log 4.2 + 5 * (2 * Real.log x) := by ring
      _ = (2 * Real.log 4.2 + 5 * Real.log 2.5) + 5 * Real.log (x ^ 2 / 2.5) := by rw [h3]; ring
      _ ≤ 7.5 + 5 * (x ^ 2 / 2.5 - 1) := by linarith
      _ = 2.5 + 2 * x ^ 2 := by ring
      _ ≤ 3.01 * x ^ 2 := by linarith
  have hsq : 3.01 * x ^ 2 ≤ ((1.74 : ℝ) * x) ^ 2 := by nlinarith
  exact (Real.sqrt_le_sqrt (hlog_main.trans hsq)).trans_eq (Real.sqrt_sq (by positivity))

private lemma sqrt_two_log_two_mul_one_add_pow_le {n : ℕ} (hn : 1 ≤ n)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 0.1) :
    √(2 * Real.log (2 * (1 + 2 / u) ^ n)) ≤ √n * ((1.74 : ℝ) * u ^ (-(1 / 5 : ℝ))) := by
  have hbase_gt1 : 1 ≤ 1 + 2 / u := by linarith [show 0 ≤ 2 / u by positivity]
  have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have hprod : 2 * (1 + 2 / u) ^ n ≤ (2 * (1 + 2 / u)) ^ n := by
    calc 2 * (1 + 2 / u) ^ n ≤ (2 : ℝ) ^ n * (1 + 2 / u) ^ n := by gcongr
      _ = (2 * (1 + 2 / u)) ^ n := (mul_pow 2 (1 + 2 / u) n).symm
  have hlog : Real.log (2 * (1 + 2 / u) ^ n) ≤ n * Real.log (2 * (1 + 2 / u)) :=
    (Real.log_le_log (by positivity) hprod).trans_eq (Real.log_pow _ n)
  calc
    √(2 * Real.log (2 * (1 + 2 / u) ^ n)) ≤
        √((n : ℝ) * (2 * Real.log (2 * (1 + 2 / u)))) := Real.sqrt_le_sqrt (by linarith)
    _ = √n * √(2 * Real.log (2 * (1 + 2 / u))) := Real.sqrt_mul (Nat.cast_nonneg n) _
    _ ≤ √n * ((1.74 : ℝ) * u ^ (-(1 / 5 : ℝ))) :=
      mul_le_mul_of_nonneg_left (sqrt_two_log_two_add_four_div_le hu0 hu1) (Real.sqrt_nonneg _)

private lemma integrableOn_sqrt_two_log_one_add {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun u : ℝ ↦ √(2 * Real.log (2 * (1 + 2 / u) ^ n))) (Set.Ioc 0 0.1) := by
  have hint_rpow : IntegrableOn (fun u : ℝ ↦ √n * ((1.74 : ℝ) * u ^ (-(1 / 5 : ℝ))))
      (Set.Ioc 0 0.1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact ((intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 / 5 : ℝ))).const_mul _).const_mul _
  refine Integrable.mono' hint_rpow (by fun_prop : Measurable _).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine ae_of_all _ fun u hu ↦ ?_
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact sqrt_two_log_two_mul_one_add_pow_le hn hu.1 hu.2

/-- Numerical $\rho = 0.1$ entropy-integral bound (`approximation.tex`):
$$4 \int_{(0, 0.1]} \sqrt{2 \log(2 (1 + 2 / u)^n)}\,du \le 1.5\sqrt{n}$$
for all $n \ge 1$. -/
theorem four_mul_integral_sqrt_two_log_le {n : ℕ} (hn : 1 ≤ n) :
    4 * ∫ u in Set.Ioc (0 : ℝ) 0.1, √(2 * Real.log (2 * (1 + 2 / u) ^ n)) ≤ 1.5 * √n := by
  have hint_rpow : IntegrableOn (fun u : ℝ ↦ (1.74 : ℝ) * u ^ (-(1 / 5 : ℝ))) (Set.Ioc 0 0.1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 / 5 : ℝ))).const_mul _
  have hint_mono :
      ∫ u in Set.Ioc (0 : ℝ) 0.1, √(2 * Real.log (2 * (1 + 2 / u) ^ n)) ≤
        √n * ∫ u in Set.Ioc (0 : ℝ) 0.1, (1.74 : ℝ) * u ^ (-(1 / 5 : ℝ)) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (integrableOn_sqrt_two_log_one_add hn) (hint_rpow.const_mul √n)
      measurableSet_Ioc fun u hu ↦ sqrt_two_log_two_mul_one_add_pow_le hn hu.1 hu.2
  have heval : ∫ u in Set.Ioc (0 : ℝ) 0.1, (1.74 : ℝ) * u ^ (-(1 / 5 : ℝ)) =
      (1.74 : ℝ) * ((0.1 : ℝ) ^ (4 / 5 : ℝ) / (4 / 5 : ℝ)) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 0.1),
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 5 : ℝ)))]
    norm_num
  have hnum_le : 4 * ((1.74 : ℝ) * ((0.1 : ℝ) ^ (4 / 5 : ℝ) / (4 / 5 : ℝ))) ≤ 1.5 := by
    rw [show 4 * ((1.74 : ℝ) * ((0.1 : ℝ) ^ (4 / 5 : ℝ) / (4 / 5 : ℝ))) =
      8.7 * (0.1 : ℝ) ^ (4 / 5 : ℝ) by ring]
    have hpow5 : (8.7 * (0.1 : ℝ) ^ (4 / 5 : ℝ)) ^ 5 ≤ (1.5 : ℝ) ^ 5 := by
      rw [mul_pow, ← Real.rpow_natCast ((0.1 : ℝ) ^ (4 / 5 : ℝ)) 5,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 0.1)]
      norm_num
    by_contra! hgt
    have hlt5 := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 1.5) (by decide : 5 ≠ 0)
    linarith
  calc
    4 * ∫ u in Set.Ioc (0 : ℝ) 0.1, √(2 * Real.log (2 * (1 + 2 / u) ^ n))
      ≤ 4 * (√n * ∫ u in Set.Ioc (0 : ℝ) 0.1, (1.74 : ℝ) * u ^ (-(1 / 5 : ℝ))) :=
        mul_le_mul_of_nonneg_left hint_mono (by norm_num)
    _ = √n * (4 * ((1.74 : ℝ) * ((0.1 : ℝ) ^ (4 / 5 : ℝ) / (4 / 5 : ℝ)))) := by rw [heval]; ring
    _ ≤ √n * 1.5 := mul_le_mul_of_nonneg_left hnum_le (Real.sqrt_nonneg _)
    _ = 1.5 * √n := mul_comm _ _

/-- Combined sign-augmented Dudley entropy bound at $\rho = 0.1$ (`\eqref{eq:dudleySub}`):
for a process $(f(x, s))_{(x, s) \in S \times \{-1, 1\}}$ with $S \subseteq \overline{B}_R(0)$
that is almost-surely $\sqrt{m}$-Lipschitz with respect to `signAugDist L R β m`, has zero-mean
$(\beta / \sqrt{m})$-sub-Gaussian marginals, and has `signAugDist`-sub-Gaussian increments,
$$\mathbb{E}\left[\sup_{(x, s) \in S \times \{-1, 1\}} f(x, s)\right]
  \le \left(3\beta + \frac{3 R L}{2}\right)\sqrt{\frac{n}{m}}.$$ -/
theorem dudley_signAugDomain_bound {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_ne : S.Nonempty)
    {L R β : ℝ} (hL : 0 < L) (hR : 0 < R) (hβ : 0 ≤ β)
    (hS_ball : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
    {f : EuclideanSpace ℝ (Fin n) × Bool → Ω → ℝ}
    (hlip : ∀ᵐ ω ∂P, ∀ p : EuclideanSpace ℝ (Fin n) × Bool, p.1 ∈ S →
      ∀ q : EuclideanSpace ℝ (Fin n) × Bool, q.1 ∈ S →
      |f p ω - f q ω| ≤ Real.sqrt m * signAugDist L R β m p q)
    (hmeas : ∀ p : EuclideanSpace ℝ (Fin n) × Bool, p.1 ∈ S → Measurable (f p))
    (hmean : ∀ p : EuclideanSpace ℝ (Fin n) × Bool, p.1 ∈ S → ∫ ω, f p ω ∂P = 0)
    (hsubg_marg : ∀ p : EuclideanSpace ℝ (Fin n) × Bool, p.1 ∈ S →
      ProbabilityTheory.HasSubgaussianMGF (f p) (Real.toNNReal (β / Real.sqrt m) ^ 2) P)
    (hsubg_inc : ∀ p : EuclideanSpace ℝ (Fin n) × Bool, p.1 ∈ S →
      ∀ q : EuclideanSpace ℝ (Fin n) × Bool, q.1 ∈ S →
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ f p ω - f q ω)
        (Real.toNNReal (signAugDist L R β m p q) ^ 2) P) :
    ∫ ω, sSup ((fun p ↦ f p ω) '' (S ×ˢ (Set.univ : Set Bool))) ∂P ≤
      (3 * β + 3 * R * L / 2) * Real.sqrt ((n : ℝ) / (m : ℝ)) := by
  let _ := signAugPseudoMetricSpace hS_ball hL.le hβ hm
  have hsqrt_m : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  let D : ℝ := max (2 * β) (2 * L * R) / Real.sqrt m
  have hD : 0 < D := div_pos (lt_max_of_lt_right (by positivity)) hsqrt_m
  let c : ℝ := R * L / Real.sqrt m
  have hc : 0 < c := by positivity
  let ε : ℝ := 0.1 * c
  have hε : 0 < ε := by positivity
  have hcov_bound : ∀ u : ℝ, 0 < u →
      ((Metric.coveringNumber (Real.toNNReal (u * c))
        (Set.univ : Set (SignAugDomain L R β m S))).toNat : ℝ) ≤ 2 * (1 + 2 / u) ^ n := by
    intro u hu
    rw [show u * c = u * R * L / Real.sqrt m by dsimp [c]; ring]
    exact coveringNumber_signAugDomain_le hS_ball hL hR hβ hm hu
  have hcov_finite : ∀ r : ℝ≥0, 0 < r →
      Metric.coveringNumber r (Set.univ : Set (SignAugDomain L R β m S)) ≠ ⊤ := fun r hr ↦ by
    let u : ℝ := (r : ℝ) / c
    have hu : 0 < u := div_pos hr hc
    have huc : u * R * L / Real.sqrt m = (r : ℝ) := by
      dsimp [u, c]; field_simp [hR.ne', hL.ne', hsqrt_m.ne']
    have htr : Real.toNNReal (u * R * L / Real.sqrt m) = r := by rw [huc, Real.toNNReal_coe]
    have hle := coveringNumber_signAugDomain_ennreal_le hS_ball hL hR hβ hm hu
    rw [htr] at hle
    exact ENat.toENNReal_ne_top.mp
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hle)
  have hB1_of : ∀ (u : ℝ), 0 < u → (1 : ℝ) ≤ 2 * (1 + 2 / u) ^ n := fun u hu ↦ by
    have h1 : (1 : ℝ) ≤ (1 + 2 / u) ^ n :=
      one_le_pow₀ (by linarith [show 0 ≤ 2 / u by positivity])
    linarith
  have hint_Ioc : IntegrableOn
      (dudleyIntegrand (Set.univ : Set (SignAugDomain L R β m S))) (Set.Ioc 0 ε) := by
    have hdom_t : IntegrableOn
        (fun t : ℝ ↦ √(2 * Real.log (2 * (1 + 2 / (t / c)) ^ n))) (Set.Ioc 0 ε) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le]
      have h1 : IntervalIntegrable
          (fun u : ℝ ↦ √(2 * Real.log (2 * (1 + 2 / u) ^ n))) volume 0 0.1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
          (integrableOn_sqrt_two_log_one_add hn)
      have h2 := h1.comp_mul_left (c := c⁻¹)
      have heps_div : (0.1 : ℝ) / c⁻¹ = ε := by
        change (0.1 : ℝ) / (R * L / Real.sqrt m)⁻¹ = 0.1 * (R * L / Real.sqrt m)
        rw [div_inv_eq_mul, mul_comm]
      rw [zero_div, heps_div] at h2
      simpa [div_eq_inv_mul] using h2
    refine Integrable.mono' hdom_t
      (measurable_dudleyIntegrand hcov_finite).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun t ht ↦ ?_
    rw [Real.norm_of_nonneg (dudleyIntegrand_nonneg _ _)]
    have hcov_t := hcov_bound (t / c) (div_pos ht.1 hc)
    rw [div_mul_cancel₀ _ hc.ne'] at hcov_t
    exact dudleyIntegrand_le_sqrt_two_log _ t (hB1_of (t / c) (div_pos ht.1 hc)) hcov_t
  obtain ⟨x₀, hx₀⟩ := hS_ne
  have himg_eq : ∀ ω,
      ((fun p ↦ f p ω) '' (S ×ˢ (Set.univ : Set Bool))) =
        ((fun p : SignAugDomain L R β m S ↦ f p.val ω) '' Set.univ) := fun ω ↦ by
    ext y; simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, and_true]
    exact ⟨fun ⟨p, hp, hy⟩ ↦ ⟨⟨p, hp⟩, trivial, hy⟩, fun ⟨p, _, hy⟩ ↦ ⟨p.val, p.property, hy⟩⟩
  simp_rw [himg_eq]
  have hdudley := dudley_upper_tail_bound
    (⟨⟨(x₀, true), hx₀⟩, Set.mem_univ _⟩ : (Set.univ : Set (SignAugDomain L R β m S)).Nonempty) hD
    (fun p _ q _ ↦
      signAugDist_le_of_mem_closedBall hL.le hm (hS_ball p.property) (hS_ball q.property))
    (f := fun p : SignAugDomain L R β m S ↦ f p.val)
    hsqrt_m.le (div_nonneg hβ hsqrt_m.le) hε
    (by filter_upwards [hlip] with ω hω p _ q _; exact hω p.val p.property q.val q.property)
    (fun p _ ↦ hmeas p.val p.property)
    (fun p _ ↦ hmean p.val p.property)
    (fun p _ ↦ hsubg_marg p.val p.property)
    (fun p _ q _ ↦ hsubg_inc p.val p.property q.val q.property)
    hcov_finite hint_Ioc
  have hlead_bound :
      dudleyIntegrand (Set.univ : Set (SignAugDomain L R β m S)) (ε / 2) ≤ 3 * √n := by
    have hcov_20 := hcov_bound (1 / 20) (by norm_num)
    rw [show (1 / 20 : ℝ) * c = ε / 2 by dsimp [ε]; ring,
      show 2 * (1 + 2 / (1 / 20 : ℝ)) ^ n = 2 * (41 : ℝ) ^ n by norm_num] at hcov_20
    have hB1_41 : (1 : ℝ) ≤ 2 * (41 : ℝ) ^ n := by
      have h1 : (1 : ℝ) ≤ (41 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith
    exact (dudleyIntegrand_le_sqrt_two_log _ (ε / 2) hB1_41 hcov_20).trans
      (sqrt_two_log_two_mul_41_pow_le hn)
  have hint_bound :
      4 * ∫ t in Set.Ioc 0 ε,
        dudleyIntegrand (Set.univ : Set (SignAugDomain L R β m S)) t ≤ c * (1.5 * √n) := by
    have heps_mul : c * 0.1 = ε := by
      change (R * L / Real.sqrt m) * 0.1 = 0.1 * (R * L / Real.sqrt m); ring
    have hscale_int :
        (∫ t in Set.Ioc 0 ε, dudleyIntegrand (Set.univ : Set (SignAugDomain L R β m S)) t) =
          c * ∫ u in Set.Ioc 0 0.1,
            dudleyIntegrand (Set.univ : Set (SignAugDomain L R β m S)) (c * u) := by
      rw [← intervalIntegral.integral_of_le hε.le,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 0.1)]
      have h2 := intervalIntegral.integral_comp_mul_left
        (dudleyIntegrand (Set.univ : Set (SignAugDomain L R β m S))) hc.ne' (a := 0) (b := 0.1)
      rw [mul_zero, heps_mul, smul_eq_mul] at h2
      have h3 := congrArg (fun z ↦ c * z) h2
      rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h3
      exact h3.symm
    rw [hscale_int]
    have hinner :
        (∫ u in Set.Ioc 0 0.1,
          dudleyIntegrand (Set.univ : Set (SignAugDomain L R β m S)) (c * u)) ≤
          ∫ u in Set.Ioc 0 0.1, √(2 * Real.log (2 * (1 + 2 / u) ^ n)) := by
      refine setIntegral_mono_on ?_ (integrableOn_sqrt_two_log_one_add hn) measurableSet_Ioc
        fun u hu ↦ ?_
      · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
        have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le).mpr hint_Ioc
        have h3 := h2.comp_mul_left (c := c)
        rwa [zero_div, show ε / c = 0.1 by rw [← heps_mul]; field_simp [hc.ne']] at h3
      · have hcov_u := hcov_bound u hu.1
        rw [mul_comm u c] at hcov_u
        exact dudleyIntegrand_le_sqrt_two_log _ (c * u) (hB1_of u hu.1) hcov_u
    calc
      4 * (c * ∫ u in Set.Ioc 0 0.1,
          dudleyIntegrand (Set.univ : Set (SignAugDomain L R β m S)) (c * u))
        = c * (4 * ∫ u in Set.Ioc 0 0.1,
            dudleyIntegrand (Set.univ : Set (SignAugDomain L R β m S)) (c * u)) := by ring
      _ ≤ c * (4 * ∫ u in Set.Ioc 0 0.1, √(2 * Real.log (2 * (1 + 2 / u) ^ n))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner (by norm_num)) hc.le
      _ ≤ c * (1.5 * √n) :=
          mul_le_mul_of_nonneg_left (four_mul_integral_sqrt_two_log_le hn) hc.le
  change ∫ ω, sSup ((fun p : SignAugDomain L R β m S ↦ f p.val ω) '' Set.univ) ∂P ≤
    (3 * β + 3 * R * L / 2) * Real.sqrt ((n : ℝ) / (m : ℝ))
  calc
    ∫ ω, sSup ((fun p : SignAugDomain L R β m S ↦ f p.val ω) '' Set.univ) ∂P
      ≤ (β / Real.sqrt m) *
          dudleyIntegrand (Set.univ : Set (SignAugDomain L R β m S)) (ε / 2) +
          4 * ∫ t in Set.Ioc 0 ε,
            dudleyIntegrand (Set.univ : Set (SignAugDomain L R β m S)) t := hdudley
    _ ≤ (β / Real.sqrt m) * (3 * √n) + c * (1.5 * √n) :=
        add_le_add (mul_le_mul_of_nonneg_left hlead_bound (div_nonneg hβ hsqrt_m.le)) hint_bound
    _ = (3 * β + 3 * R * L / 2) * Real.sqrt ((n : ℝ) / (m : ℝ)) := by
        change (β / Real.sqrt m) * (3 * √n) + (R * L / Real.sqrt m) * (1.5 * √n) =
          (3 * β + 3 * R * L / 2) * Real.sqrt ((n : ℝ) / (m : ℝ))
        rw [Real.sqrt_div (Nat.cast_nonneg n)]; ring

end

end Papers.arxiv_2510_05386
