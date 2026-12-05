module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sergey Foss, Dmitriy Kim, and Andrey Turlikov, "Efficient Remote Monitoring through Noisy Random
Access with Retransmissions", arXiv:2507.12368 (v1), https://arxiv.org/abs/2507.12368v1. Original
paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Combinatorial Inclusion-Exclusion for Interval-Contiguous Events

This module formalizes the finite inclusion-exclusion identities and the interval-contiguity
double-sum reduction used in Section 3 and Appendix 1 (Eq. `\eqref{incl}`) of
Foss, Kim, and Turlikov (`arXiv:2507.12368v1`).

## Main results

* `Papers.arxiv_2507_12368.sum_powerset_pow_card`: binomial powerset expansion
  $\sum_{M \subseteq U} x^{|M|} = (1 + x)^{|U|}$.
* `Papers.arxiv_2507_12368.indicator_biUnion_eq_sum_powerset`: pointwise indicator identity for
  finite inclusion-exclusion over `Finset ℕ`.
* `Papers.arxiv_2507_12368.measureReal_biUnion_eq_sum_powerset`: finite inclusion-exclusion
  formula for real-valued probabilities (`Measure.real`).
* `Papers.arxiv_2507_12368.powerset_erase_empty_range_eq_union` and
  `Papers.arxiv_2507_12368.insert_pair_min_max`: partition of nonempty subsets of
  `{0, ..., K}` by minimum and span.
* `Papers.arxiv_2507_12368.measureReal_biUnion_interval_contiguous`: double-sum reduction for a
  union of $K + 1$ interval-contiguous events $F_i \cap G_i$ with independent slot-noise events
  $G_i$ of probability $1 - \varepsilon$.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_12368

open MeasureTheory Finset
open scoped BigOperators

/-- Binomial sum of `x ^ M.card` over all subsets `M` of a finite set `U`: `(1 + x) ^ U.card`. -/
theorem sum_powerset_pow_card {α : Type*} (U : Finset α) (x : ℝ) :
    ∑ M ∈ U.powerset, x ^ M.card = (1 + x) ^ U.card := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
      rw [Finset.powerset_insert U a, Finset.sum_union, Finset.sum_image]
      · have hcard : ∑ M ∈ U.powerset, x ^ (insert a M).card =
            ∑ M ∈ U.powerset, x ^ (M.card + 1) := by
          refine Finset.sum_congr rfl fun M hM => ?_
          have haM : a ∉ M := fun hm => ha (Finset.mem_powerset.mp hM hm)
          rw [Finset.card_insert_of_notMem haM]
        have hmul : (∑ M ∈ U.powerset, x ^ (M.card + 1)) =
            x * ∑ M ∈ U.powerset, x ^ M.card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun M _ => ?_
          ring
        rw [hcard, hmul, ih]
        simp only [Finset.card_insert_of_notMem ha, pow_succ]
        ring
      · intro M₁ hM₁ M₂ hM₂ h
        have ha1 : a ∉ M₁ := fun hm => ha (Finset.mem_powerset.mp hM₁ hm)
        have ha2 : a ∉ M₂ := fun hm => ha (Finset.mem_powerset.mp hM₂ hm)
        ext y
        have hy := Finset.ext_iff.mp h y
        simp only [Finset.mem_insert] at hy
        constructor
        · intro hy1
          rcases hy.mp (Or.inr hy1) with rfl | hy2
          · exact absurd hy1 ha1
          · exact hy2
        · intro hy2
          rcases hy.mpr (Or.inr hy2) with rfl | hy1
          · exact absurd hy2 ha2
          · exact hy1
      · rw [Finset.disjoint_left]
        intro M hM1 hM2
        rw [Finset.mem_image] at hM2
        rcases hM2 with ⟨M', _, rfl⟩
        exact ha (Finset.mem_powerset.mp hM1 (Finset.mem_insert_self a M'))

/-- Pointwise indicator identity for finite inclusion-exclusion over a `Finset ℕ`. -/
theorem indicator_biUnion_eq_sum_powerset {Ω : Type*} (S : Finset ℕ) (E : ℕ → Set Ω) (ω : Ω) :
    (⋃ i ∈ S, E i).indicator (1 : Ω → ℝ) ω =
      ∑ T ∈ S.powerset.erase ∅,
        (-1 : ℝ) ^ (T.card - 1) * (⋂ i ∈ T, E i).indicator (1 : Ω → ℝ) ω := by
  classical
  let A : Finset ℕ := S.filter (fun i => ω ∈ E i)
  have hmem_iInter : ∀ T ∈ S.powerset.erase ∅,
      (ω ∈ ⋂ i ∈ T, E i) ↔ T ∈ A.powerset.erase ∅ := by
    intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
    have hTne : T ≠ ∅ := Finset.ne_of_mem_erase hT
    simp only [Set.mem_iInter, Finset.mem_erase, ne_eq, hTne, not_false_eq_true, true_and,
      Finset.mem_powerset, Finset.subset_iff, A, Finset.mem_filter]
    exact ⟨fun h i hi => ⟨hTS hi, h i hi⟩, fun h i hi => (h hi).2⟩
  have hsubA : A.powerset.erase ∅ ⊆ S.powerset.erase ∅ :=
    Finset.erase_subset_erase ∅ (Finset.powerset_mono.mpr (Finset.filter_subset _ _))
  have hrhs :
      (∑ T ∈ S.powerset.erase ∅,
        (-1 : ℝ) ^ (T.card - 1) * (⋂ i ∈ T, E i).indicator (1 : Ω → ℝ) ω) =
        ∑ T ∈ A.powerset.erase ∅, (-1 : ℝ) ^ (T.card - 1) := by
    have hstep1 :
        (∑ T ∈ S.powerset.erase ∅,
          (-1 : ℝ) ^ (T.card - 1) * (⋂ i ∈ T, E i).indicator (1 : Ω → ℝ) ω) =
          ∑ T ∈ S.powerset.erase ∅,
            if T ∈ A.powerset.erase ∅ then (-1 : ℝ) ^ (T.card - 1) else 0 := by
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [Set.indicator_apply, Pi.one_apply, hmem_iInter T hT]
      by_cases hTA : T ∈ A.powerset.erase ∅ <;> simp [hTA]
    rw [hstep1, ← Finset.sum_filter]
    congr 1
    ext T
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => hsubA h
  rw [hrhs]
  by_cases hA : A = ∅
  · have hnot : ω ∉ ⋃ i ∈ S, E i := by
      simp only [Set.mem_iUnion, not_exists]
      intro i hiS hiE
      have : i ∈ A := Finset.mem_filter.mpr ⟨hiS, hiE⟩
      rw [hA] at this
      exact Finset.notMem_empty i this
    rw [Set.indicator_of_notMem hnot, hA]
    simp
  · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
    have hin : ω ∈ ⋃ i ∈ S, E i := by
      rcases hAne with ⟨i, hiA⟩
      rw [Finset.mem_filter] at hiA
      exact Set.mem_biUnion hiA.1 hiA.2
    rw [Set.indicator_of_mem hin, Pi.one_apply]
    have hpow := sum_powerset_pow_card A (-1 : ℝ)
    rw [add_neg_cancel, zero_pow (Finset.card_pos.mpr hAne).ne',
      ← Finset.add_sum_erase A.powerset (fun T => (-1 : ℝ) ^ T.card)
        (Finset.empty_mem_powerset A)] at hpow
    simp only [Finset.card_empty, pow_zero] at hpow
    have hsum_neg : (∑ T ∈ A.powerset.erase ∅, (-1 : ℝ) ^ T.card) = -1 := by linarith
    have hcongr :
        (∑ T ∈ A.powerset.erase ∅, (-1 : ℝ) ^ (T.card - 1)) =
          - ∑ T ∈ A.powerset.erase ∅, (-1 : ℝ) ^ T.card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hc : 1 ≤ T.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hT))
      obtain ⟨k, hk⟩ : ∃ k, T.card = k + 1 := ⟨T.card - 1, (Nat.sub_add_cancel hc).symm⟩
      rw [hk]
      simp [pow_succ]
    rw [hcongr, hsum_neg]
    norm_num

/-- Finite inclusion-exclusion formula for real-valued probabilities (`Measure.real`). -/
theorem measureReal_biUnion_eq_sum_powerset {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (S : Finset ℕ) (E : ℕ → Set Ω)
    (hE : ∀ i ∈ S, MeasurableSet (E i)) :
    μ.real (⋃ i ∈ S, E i) =
      ∑ T ∈ S.powerset.erase ∅, (-1 : ℝ) ^ (T.card - 1) * μ.real (⋂ i ∈ T, E i) := by
  have hint : ∀ T ∈ S.powerset.erase ∅,
      Integrable (fun ω => (-1 : ℝ) ^ (T.card - 1) * (⋂ i ∈ T, E i).indicator (1 : Ω → ℝ) ω) μ := by
    intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
    have hmeasT : MeasurableSet (⋂ i ∈ T, E i) :=
      MeasurableSet.biInter T.countable_toSet fun i hi => hE i (hTS hi)
    exact (integrableOn_const (measure_ne_top μ _)).integrable_indicator hmeasT |>.const_mul _
  have hmeasU : MeasurableSet (⋃ i ∈ S, E i) :=
    MeasurableSet.biUnion S.countable_toSet hE
  have h1 :
      ∫ ω, (⋃ i ∈ S, E i).indicator (1 : Ω → ℝ) ω ∂μ =
        ∫ ω, (∑ T ∈ S.powerset.erase ∅,
          (-1 : ℝ) ^ (T.card - 1) * (⋂ i ∈ T, E i).indicator (1 : Ω → ℝ) ω) ∂μ := by
    congr 1
    funext ω
    exact indicator_biUnion_eq_sum_powerset S E ω
  rw [integral_indicator_one hmeasU] at h1
  rw [h1, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
  have hmeasT : MeasurableSet (⋂ i ∈ T, E i) :=
    MeasurableSet.biInter T.countable_toSet fun i hi => hE i (hTS hi)
  rw [integral_const_mul, integral_indicator_one hmeasT]

/-- Partition of nonempty subsets of `{0, ..., K}` into singletons and subsets grouped by
minimum `a` and span `j = max - min ∈ {1, ..., K}`. -/
theorem powerset_erase_empty_range_eq_union (K : ℕ) :
    (Finset.range (K + 1)).powerset.erase ∅ =
      (Finset.range (K + 1)).image (fun a => ({a} : Finset ℕ)) ∪
        (Finset.Icc 1 K).biUnion (fun j =>
          (Finset.range (K + 1 - j)).biUnion (fun a =>
            (Finset.Ioo a (a + j)).powerset.image (fun M => insert a (insert (a + j) M)))) := by
  ext T
  simp only [Finset.mem_erase, ne_eq, Finset.mem_powerset, Finset.mem_union, Finset.mem_image,
    Finset.mem_range, Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨hTne, hTsub⟩
    have hTnonempty : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTne
    let a := T.min' hTnonempty
    let b := T.max' hTnonempty
    have haT : a ∈ T := Finset.min'_mem T hTnonempty
    have hbT : b ∈ T := Finset.max'_mem T hTnonempty
    have hab : a ≤ b := Finset.min'_le T b hbT
    have hbK : b < K + 1 := Finset.mem_range.mp (hTsub hbT)
    rcases eq_or_lt_of_le hab with heq | hlt
    · left
      refine ⟨a, Finset.mem_range.mp (hTsub haT), ?_⟩
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx => hx ▸ haT,
        fun hx => le_antisymm ((Finset.le_max' T x hx).trans heq.symm.le) (Finset.min'_le T x hx)⟩
    · right
      refine ⟨b - a, ⟨by omega, by omega⟩, a, by omega,
        T.filter (fun x => a < x ∧ x < a + (b - a)), ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_filter] at hx
        exact Finset.mem_Ioo.mpr hx.2
      · ext x
        simp only [Finset.mem_insert, Finset.mem_filter]
        constructor
        · rintro (rfl | rfl | ⟨hx, _, _⟩)
          · exact haT
          · have hba : a + (b - a) = b := by omega
            rw [hba]
            exact hbT
          · exact hx
        · intro hx
          have hax : a ≤ x := Finset.min'_le T x hx
          have hxb : x ≤ b := Finset.le_max' T x hx
          rcases eq_or_lt_of_le hax with rfl | hax'
          · exact Or.inl rfl
          · rcases eq_or_lt_of_le hxb with rfl | hxb'
            · exact Or.inr (Or.inl (by omega))
            · exact Or.inr (Or.inr ⟨hx, hax', by omega⟩)
  · rintro (⟨a, ha, rfl⟩ | ⟨j, ⟨hj1, hjK⟩, a, ha, M, hM, rfl⟩)
    · refine ⟨Finset.singleton_ne_empty a, ?_⟩
      intro x hx
      rw [Finset.mem_singleton] at hx
      exact hx ▸ Finset.mem_range.mpr ha
    · refine ⟨Finset.insert_ne_empty a _, ?_⟩
      intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxM
      · exact Finset.mem_range.mpr (by omega)
      · exact Finset.mem_range.mpr (by omega)
      · have hxIoo := Finset.mem_Ioo.mp (hM hxM)
        exact Finset.mem_range.mpr (by omega)

/-- Minimum, maximum, and interior recovery for `insert a (insert (a + j) M)` when
`M ⊆ Finset.Ioo a (a + j)` and `1 ≤ j`. -/
theorem insert_pair_min_max (a j : ℕ) (hj : 1 ≤ j) (M : Finset ℕ)
    (hM : M ⊆ Finset.Ioo a (a + j)) :
    let T := insert a (insert (a + j) M)
    have hT : T.Nonempty := ⟨a, Finset.mem_insert_self a _⟩
    T.min' hT = a ∧ T.max' hT = a + j ∧ T.filter (fun x => a < x ∧ x < a + j) = M := by
  intro T hT
  have hmin : T.min' hT = a := by
    refine le_antisymm (Finset.min'_le T a (Finset.mem_insert_self a _)) ?_
    refine (Finset.le_min'_iff T hT).mpr fun x hx => ?_
    simp only [T, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hxM
    · exact le_rfl
    · omega
    · exact (Finset.mem_Ioo.mp (hM hxM)).1.le
  have hmax : T.max' hT = a + j := by
    refine le_antisymm ?_
      (Finset.le_max' T (a + j) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    refine (Finset.max'_le_iff T hT).mpr fun x hx => ?_
    simp only [T, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hxM
    · omega
    · exact le_rfl
    · exact (Finset.mem_Ioo.mp (hM hxM)).2.le
  refine ⟨hmin, hmax, ?_⟩
  ext x
  simp only [T, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | rfl | hxM, h1, h2⟩
    · omega
    · omega
    · exact hxM
  · intro hxM
    have hx := Finset.mem_Ioo.mp (hM hxM)
    exact ⟨Or.inr (Or.inr hxM), hx.1, hx.2⟩

/-- General double-sum reduction for a union of `K + 1` interval-contiguous events `F_i ∩ G_i`
where `G_i` are independent slot-noise events of probability `1 - ε`:
$$\mathbf{P}\left(\bigcup_{i=0}^K (F_i \cap G_i)\right) =
  (1 - \varepsilon)\sum_{i=0}^K \mathbf{P}(F_i) -
  (1 - \varepsilon)^2 \sum_{j=1}^K \varepsilon^{j-1}
  \sum_{i=0}^{K-j} \mathbf{P}(F_i \cap F_{i+j}).$$ -/
theorem measureReal_biUnion_interval_contiguous {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (K : ℕ) (ε : ℝ)
    (F G : ℕ → Set Ω)
    (hF : ∀ i ≤ K, MeasurableSet (F i))
    (hG : ∀ i ≤ K, MeasurableSet (G i))
    (hcontig : ∀ a m b : ℕ, a ≤ m → m ≤ b → b ≤ K → F a ∩ F b ⊆ F m)
    (hnoise : ∀ T : Finset ℕ, T ⊆ Finset.range (K + 1) → T.Nonempty →
      μ.real (⋂ i ∈ T, (F i ∩ G i)) = (1 - ε) ^ T.card * μ.real (⋂ i ∈ T, F i)) :
    μ.real (⋃ i ∈ Finset.range (K + 1), (F i ∩ G i)) =
      (1 - ε) * (∑ i ∈ Finset.range (K + 1), μ.real (F i)) -
        (1 - ε) ^ 2 * ∑ j ∈ Finset.Icc 1 K, ε ^ (j - 1) *
          ∑ i ∈ Finset.range (K + 1 - j), μ.real (F i ∩ F (i + j)) := by
  have hE : ∀ i ∈ Finset.range (K + 1), MeasurableSet (F i ∩ G i) := fun i hi =>
    (hF i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).inter
      (hG i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  rw [measureReal_biUnion_eq_sum_powerset μ (Finset.range (K + 1)) (fun i => F i ∩ G i) hE]
  have hrew :
      (∑ T ∈ (Finset.range (K + 1)).powerset.erase ∅,
        (-1 : ℝ) ^ (T.card - 1) * μ.real (⋂ i ∈ T, (F i ∩ G i))) =
        ∑ T ∈ (Finset.range (K + 1)).powerset.erase ∅,
          (-1 : ℝ) ^ (T.card - 1) * (1 - ε) ^ T.card * μ.real (⋂ i ∈ T, F i) := by
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTS : T ⊆ Finset.range (K + 1) :=
      Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
    have hTne : T.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hT)
    rw [hnoise T hTS hTne, mul_assoc]
  rw [hrew, powerset_erase_empty_range_eq_union K]
  let P₁ : Finset (Finset ℕ) := (Finset.range (K + 1)).image (fun a => ({a} : Finset ℕ))
  let innerB (j a : ℕ) : Finset (Finset ℕ) :=
    (Finset.Ioo a (a + j)).powerset.image (fun M => insert a (insert (a + j) M))
  let midB (j : ℕ) : Finset (Finset ℕ) :=
    (Finset.range (K + 1 - j)).biUnion (innerB j)
  let P₂ : Finset (Finset ℕ) := (Finset.Icc 1 K).biUnion midB
  let f : Finset ℕ → ℝ := fun T =>
    (-1 : ℝ) ^ (T.card - 1) * (1 - ε) ^ T.card * μ.real (⋂ i ∈ T, F i)
  have hdisj12 : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    rw [Finset.mem_image] at hT1
    rcases hT1 with ⟨a, _, rfl⟩
    simp only [P₂, midB, innerB, Finset.mem_biUnion, Finset.mem_image] at hT2
    rcases hT2 with ⟨j, hj, a', _, M, _, hEq⟩
    have hcard := congrArg Finset.card hEq
    rw [Finset.card_singleton] at hcard
    have h2 : 2 ≤ (insert a' (insert (a' + j) M)).card := by
      have hsub : ({a', a' + j} : Finset ℕ) ⊆ insert a' (insert (a' + j) M) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hpair : ({a', a' + j} : Finset ℕ).card = 2 :=
        Finset.card_pair (by omega)
      exact hpair ▸ Finset.card_le_card hsub
    omega
  rw [Finset.sum_union hdisj12]
  have hsum1 : ∑ T ∈ P₁, f T = (1 - ε) * ∑ i ∈ Finset.range (K + 1), μ.real (F i) := by
    rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [f]
  have hdisj_mid : Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ) midB := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro T hT1 hT2
    simp only [midB, innerB, Finset.mem_biUnion, Finset.mem_image] at hT1 hT2
    rcases hT1 with ⟨a₁, _, M₁, hM₁, rfl⟩
    rcases hT2 with ⟨a₂, _, M₂, hM₂, hEq⟩
    have p1 := insert_pair_min_max a₁ j₁ (Finset.mem_Icc.mp hj₁).1 M₁ (Finset.mem_powerset.mp hM₁)
    have p2 := insert_pair_min_max a₂ j₂ (Finset.mem_Icc.mp hj₂).1 M₂ (Finset.mem_powerset.mp hM₂)
    dsimp only at p1 p2
    have hmin_eq : a₁ = a₂ := by
      rw [← p1.1, ← p2.1]
      congr 1
      exact hEq.symm
    have hmax_eq : a₁ + j₁ = a₂ + j₂ := by
      rw [← p1.2.1, ← p2.2.1]
      congr 1
      exact hEq.symm
    omega
  have hdisj_inner : ∀ j ∈ Finset.Icc 1 K,
      Set.PairwiseDisjoint (Finset.range (K + 1 - j) : Set ℕ) (innerB j) := by
    intro j hj a₁ _ a₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro T hT1 hT2
    simp only [innerB, Finset.mem_image] at hT1 hT2
    rcases hT1 with ⟨M₁, hM₁, rfl⟩
    rcases hT2 with ⟨M₂, hM₂, hEq⟩
    have p1 := insert_pair_min_max a₁ j (Finset.mem_Icc.mp hj).1 M₁ (Finset.mem_powerset.mp hM₁)
    have p2 := insert_pair_min_max a₂ j (Finset.mem_Icc.mp hj).1 M₂ (Finset.mem_powerset.mp hM₂)
    dsimp only at p1 p2
    have hmin_eq : a₁ = a₂ := by
      rw [← p1.1, ← p2.1]
      congr 1
      exact hEq.symm
    exact hne hmin_eq
  have hsum2 :
      ∑ T ∈ P₂, f T =
        - ((1 - ε) ^ 2 * ∑ j ∈ Finset.Icc 1 K, ε ^ (j - 1) *
          ∑ i ∈ Finset.range (K + 1 - j), μ.real (F i ∩ F (i + j))) := by
    rw [Finset.sum_biUnion hdisj_mid, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
    rw [Finset.sum_biUnion (hdisj_inner j hj), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haK : a + j ≤ K := by
      have := Finset.mem_range.mp ha
      omega
    have hinj : Set.InjOn (fun M : Finset ℕ => insert a (insert (a + j) M))
        (Finset.Ioo a (a + j)).powerset := by
      intro M₁ hM₁ M₂ hM₂ hEq
      have p1 := insert_pair_min_max a j hj1 M₁ (Finset.mem_powerset.mp hM₁)
      have p2 := insert_pair_min_max a j hj1 M₂ (Finset.mem_powerset.mp hM₂)
      dsimp only at p1 p2 hEq
      rw [← p1.2.2, ← p2.2.2, hEq]
    rw [Finset.sum_image hinj]
    have hterm :
        (∑ M ∈ (Finset.Ioo a (a + j)).powerset, f (insert a (insert (a + j) M))) =
          -(1 - ε) ^ 2 * ε ^ (j - 1) * μ.real (F a ∩ F (a + j)) := by
      have hcongr :
          (∑ M ∈ (Finset.Ioo a (a + j)).powerset, f (insert a (insert (a + j) M))) =
            ∑ M ∈ (Finset.Ioo a (a + j)).powerset,
              (-(1 - ε) ^ 2 * μ.real (F a ∩ F (a + j))) * (-(1 - ε)) ^ M.card := by
        refine Finset.sum_congr rfl fun M hM => ?_
        have hMsub : M ⊆ Finset.Ioo a (a + j) := Finset.mem_powerset.mp hM
        have ha_not : a ∉ insert (a + j) M := by
          simp only [Finset.mem_insert, not_or]
          refine ⟨by omega, fun hx => ?_⟩
          have := (Finset.mem_Ioo.mp (hMsub hx)).1
          omega
        have haj_not : a + j ∉ M := by
          intro hx
          have := (Finset.mem_Ioo.mp (hMsub hx)).2
          omega
        have hcard : (insert a (insert (a + j) M)).card = M.card + 2 := by
          rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem haj_not]
        have hinter : (⋂ i ∈ insert a (insert (a + j) M), F i) = F a ∩ F (a + j) := by
          ext ω
          simp only [Finset.mem_insert, Set.mem_iInter, Set.mem_inter_iff]
          constructor
          · intro h
            exact ⟨h a (Or.inl rfl), h (a + j) (Or.inr (Or.inl rfl))⟩
          · rintro ⟨hFa, hFaj⟩ i (rfl | rfl | hiM)
            · exact hFa
            · exact hFaj
            · have hiIoo := Finset.mem_Ioo.mp (hMsub hiM)
              exact hcontig a i (a + j) hiIoo.1.le hiIoo.2.le haK ⟨hFa, hFaj⟩
        dsimp only [f]
        rw [hcard, hinter]
        have hpow : (-1 : ℝ) ^ (M.card + 2 - 1) * (1 - ε) ^ (M.card + 2) =
            -(1 - ε) ^ 2 * (-(1 - ε)) ^ M.card := by
          have hsub : M.card + 2 - 1 = M.card + 1 := by omega
          have hneg : (-1 : ℝ) * (1 - ε) = -(1 - ε) := by ring
          rw [hsub, pow_succ, pow_add, ← hneg, mul_pow]
          ring
        calc
          (-1 : ℝ) ^ (M.card + 2 - 1) * (1 - ε) ^ (M.card + 2) * μ.real (F a ∩ F (a + j))
            = (-(1 - ε) ^ 2 * (-(1 - ε)) ^ M.card) * μ.real (F a ∩ F (a + j)) := by rw [hpow]
          _ = -(1 - ε) ^ 2 * μ.real (F a ∩ F (a + j)) * (-(1 - ε)) ^ M.card := by ring
      rw [hcongr, ← Finset.mul_sum, sum_powerset_pow_card, Nat.card_Ioo]
      have hsub : a + j - a - 1 = j - 1 := by omega
      rw [hsub]
      ring
    rw [hterm]
    ring
  rw [hsum1, hsum2, ← sub_eq_add_neg]

end Papers.arxiv_2507_12368
