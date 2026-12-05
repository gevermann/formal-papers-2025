module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Johnston, "Totalities of Infinite
   Sets", arXiv:2512.09940 (v2), https://arxiv.org/abs/2512.09940. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2512_09940.InfiniteStepTotality

import Mathlib.Analysis.Real.Cardinality

/-!
# Totality as a Limit and Theorem 2

Formalizes the limit totality `limitTotality`, convergence and uniqueness, totality and refinement
properties, Continuum Hypothesis cardinality preservation for `infStepTotality` and `limitTotality`,
concrete examples, and Theorem 2 from Section 4 (`TotalitiesOfInfiniteSetsArXiv.tex`, lines
259–260 and 290–302) of William Johnston, *Totalities of Infinite Sets* (`arXiv:2512.09940v2`).

## Main definitions

- `limitTotality`: the limit totality `|A|_∞ = lim_{n → ∞} |A|_n` on `Set ℝ` taking values in
  `TotalityVal StepOmegaIdx`.

## Main results

- `infStepTotality_eq_iff_equiv_iff_ch` and `limitTotality_eq_iff_equiv_iff_ch`: exact equivalence
  between Cantor-cardinality preservation (`|A| = |B| → Nonempty (A ≃ B)`) and
  `Cardinal.ContinuumHypothesis`.
- `tendsto_limitTotality`, `tendsto_stepOmegaIdx_limitTotality`, and `limitTotality_unique`:
  order-topological convergence `|A|_n → |A|_∞` and uniqueness of the limit.
- `isTotality_limitTotality`, `limitTotality_refines_infStepTotality`, and
  `limitTotality_surjective`: totality axioms, refinement over every finite step `n`, and
  surjectivity onto `TotalityVal StepOmegaIdx`.
- `theorem2`, `theorem2_no_totality_between_negOne_and_zero`, and
  `theorem2_dense_uncountable_totalities`: Theorem 2 establishing the gap between `Ω_{-1}` and `Ω_0`
  and order-density of uncountable limit totalities.

## Source correspondence

- `TotalitiesOfInfiniteSetsArXiv.tex`, Section 4 (lines 259–260 and 290–302).
-/

public section

namespace Papers.arxiv_2512_09940

open Set MeasureTheory Filter
open scoped Cardinal ENNReal NNReal Topology

/-! ### Continuum Hypothesis Equivalence Helpers -/

private theorem nonempty_equiv_of_totality_eq {f : Set ℝ → TotalityVal StepOmegaIdx}
    (hfin : ∀ {S : Set ℝ}, S.Finite → f S = .fin S.ncard)
    (hcnt : ∀ {S : Set ℝ}, S.Infinite → S.Countable → f S = .omega .negOne)
    (hunc : ∀ {S : Set ℝ}, ¬ S.Countable → TotalityVal.omega .negOne < f S)
    (hch : Cardinal.ContinuumHypothesis) {A B : Set ℝ} (h : f A = f B) :
    Nonempty (A ≃ B) := by
  obtain ⟨hfin_iff, hfin_ncard, hcnt_iff⟩ := totality_same_class hfin hcnt hunc h
  by_cases hAf : A.Finite
  · have hBf : B.Finite := hfin_iff.mp hAf
    have : Fintype A := hAf.fintype
    have : Fintype B := hBf.fintype
    have hcard : Fintype.card A = Fintype.card B := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq, Nat.card_coe_set_eq, hfin_ncard hAf]
    exact ⟨Fintype.equivOfCardEq hcard⟩
  · have hBf : B.Infinite := fun hB ↦ hAf (hfin_iff.mpr hB)
    by_cases hAc : A.Countable
    · have hBc : B.Countable := hcnt_iff.mp hAc
      have : Infinite A := Set.infinite_coe_iff.mpr hAf
      have : Countable A := hAc.to_subtype
      have : Infinite B := hBf.to_subtype
      have : Countable B := hBc.to_subtype
      have mk_eq_aleph0 : ∀ (α : Type) [Countable α] [Infinite α], (#α) = ℵ₀ := fun α _ _ ↦
        le_antisymm Cardinal.mk_le_aleph0 (Cardinal.aleph0_le_mk α)
      exact Cardinal.eq.mp ((mk_eq_aleph0 A).trans (mk_eq_aleph0 B).symm)
    · have hBc : ¬ B.Countable := fun hB ↦ hAc (hcnt_iff.mpr hB)
      have hreal : (#ℝ) = Cardinal.aleph 1 := by
        rw [Cardinal.mk_real, Cardinal.continuumHypothesis_iff.mp hch]
      have mk_eq_aleph1 : ∀ S : Set ℝ, ¬ S.Countable → (#S) = Cardinal.aleph 1 := fun S hSu ↦
        le_antisymm ((Cardinal.mk_set_le S).trans_eq hreal)
          (Cardinal.aleph_one_le_iff.mpr (Cardinal.aleph0_lt_mk_iff.mpr
            ⟨fun hc ↦ hSu (Set.countable_coe_iff.mp hc)⟩))
      exact Cardinal.eq.mp ((mk_eq_aleph1 A hAc).trans (mk_eq_aleph1 B hBc).symm)

private theorem exists_aleph1_subset_cantorSet (hnch : ¬ Cardinal.ContinuumHypothesis) :
    ∃ A : Set ℝ, A ⊆ cantorSet ∧ ¬ A.Countable ∧ volume A = 0 ∧ IsEmpty (A ≃ cantorSet) := by
  have h1_lt : Cardinal.aleph 1 < Cardinal.continuum.{0} :=
    lt_of_le_of_ne (Cardinal.aleph_one_le_iff.mpr Cardinal.aleph0_lt_continuum)
      fun heq ↦ hnch (Cardinal.continuumHypothesis_iff.mpr heq.symm)
  have hcantor_card : (#(cantorSet : Set ℝ)) = 𝔠 := by
    have hcc : (#(ℕ → Bool)) = 𝔠 := by simp [Cardinal.mk_pi]
    rw [Cardinal.mk_congr cantorSetEquivNatToBool, hcc]
  have hle : #((Cardinal.aleph 1 : Cardinal.{0}).out) ≤ #(cantorSet : Set ℝ) := by
    rw [Cardinal.mk_out, hcantor_card]
    exact h1_lt.le
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
  let g : (Cardinal.aleph 1 : Cardinal.{0}).out → ℝ := Subtype.val ∘ e
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  refine ⟨Set.range g, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact (e y).2
  · intro hc
    have hle0 : (#(Set.range g)) ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hc
    rw [Cardinal.mk_range_eq g hg, Cardinal.mk_out] at hle0
    exact not_lt_of_ge hle0 Cardinal.aleph0_lt_aleph_one
  · refine le_antisymm ?_ zero_le
    calc
      volume (Set.range g) ≤ volume cantorSet :=
        measure_mono (by rintro _ ⟨y, rfl⟩; exact (e y).2)
      _ = 0 := volume_cantorSet
  · refine ⟨fun eqv ↦ h1_lt.ne ?_⟩
    rw [← Cardinal.mk_out (Cardinal.aleph 1 : Cardinal.{0}), ← Cardinal.mk_range_eq g hg,
      Cardinal.mk_congr eqv, hcantor_card]

private theorem infStepTotality_of_uncountable_volume_zero (n : ℕ) {A : Set ℝ}
    (hu : ¬ A.Countable) (hvol : volume A = 0) :
    infStepTotality n A = .omega (.low 0) := by
  have hpos : (0 : ℝ) < ((0 : ℝ) + 1) / (2 : ℝ) ^ n := by positivity
  simpa using infStepTotality_of_uncountable_measure_in_Ico (n := n) (k := 0) hu
    (pow_pos (by norm_num) (2 * n)) (by simp) (by simp [hvol])

/-! ### Continuum Hypothesis Equivalence for `infStepTotality` -/

/-- Under the Continuum Hypothesis, any two subsets of `ℝ` with equal Step `n` totality have equal
Cantor cardinality (`Nonempty (A ≃ B)`). -/
theorem infStepTotality_eq_imp_equiv (hch : Cardinal.ContinuumHypothesis) (n : ℕ) {A B : Set ℝ}
    (h : infStepTotality n A = infStepTotality n B) : Nonempty (A ≃ B) :=
  nonempty_equiv_of_totality_eq infStepTotality_of_finite infStepTotality_of_countable_infinite
    (infStepTotality_uncountable_gt_negOne (n := n)) hch h

/-- Under the negation of the Continuum Hypothesis, for every `n : ℕ` there exist subsets
`A, B ⊆ ℝ` with `infStepTotality n A = infStepTotality n B` and `IsEmpty (A ≃ B)`. -/
theorem not_infStepTotality_imp_equiv_of_not_ch (hnch : ¬ Cardinal.ContinuumHypothesis) (n : ℕ) :
    ∃ A B : Set ℝ, infStepTotality n A = infStepTotality n B ∧ IsEmpty (A ≃ B) := by
  obtain ⟨A, -, hAu, hAvol, hempty⟩ := exists_aleph1_subset_cantorSet hnch
  refine ⟨A, cantorSet, ?_, hempty⟩
  rw [infStepTotality_of_uncountable_volume_zero n hAu hAvol,
    infStepTotality_of_uncountable_volume_zero n not_countable_cantorSet volume_cantorSet]

/-- For every `n : ℕ`, equal Step `n` totality implies equal Cantor cardinality for all subsets
of `ℝ` if and only if the Continuum Hypothesis holds. -/
theorem infStepTotality_eq_iff_equiv_iff_ch (n : ℕ) :
    (∀ A B : Set ℝ, infStepTotality n A = infStepTotality n B → Nonempty (A ≃ B)) ↔
      Cardinal.ContinuumHypothesis := by
  refine ⟨fun h ↦ ?_, fun hch _ _ h ↦ infStepTotality_eq_imp_equiv hch n h⟩
  by_contra hnch
  obtain ⟨A, B, heq, hempty⟩ := not_infStepTotality_imp_equiv_of_not_ch hnch n
  obtain ⟨eqv⟩ := h A B heq
  exact hempty.false eqv

/-! ### Limit Totality Definition and Basic API -/

/-- Limit totality `|A|_∞ = lim_{n → ∞} |A|_n` on `Set ℝ` (Section 4, lines 292–296): finite sets
map to `.fin A.ncard`, countably infinite sets to `Ω_{-1}`, uncountable sets with `volume A < ⊤`
to `Ω_{m(A)}`, uncountable sets with `volume Aᶜ < ⊤` to `Ω_{M - m(Aᶜ)}`, and remaining uncountable
sets (`volume A = ⊤ ∧ volume Aᶜ = ⊤`) to `Ω_M`. -/
noncomputable def limitTotality (A : Set ℝ) : TotalityVal StepOmegaIdx := by
  classical
  exact if A.Finite then .fin A.ncard
    else if A.Countable then .omega .negOne
    else if volume A < ⊤ then .omega (.low (volume A).toNNReal)
    else if volume Aᶜ < ⊤ then .omega (.highSub (volume Aᶜ).toNNReal)
    else .omega .mid

/-- Characterization of `limitTotality` on finite subsets of `ℝ`. -/
@[simp]
theorem limitTotality_of_finite {A : Set ℝ} (hA : A.Finite) :
    limitTotality A = .fin A.ncard := by
  classical
  simp only [limitTotality, hA, ↓reduceIte]

/-- Characterization of `limitTotality` on countably infinite subsets of `ℝ`. -/
@[simp]
theorem limitTotality_of_countable_infinite {A : Set ℝ} (hinf : A.Infinite) (hc : A.Countable) :
    limitTotality A = .omega .negOne := by
  classical
  have hnf : ¬ A.Finite := hinf
  simp only [limitTotality, hnf, hc, ↓reduceIte]

/-- Characterization of `limitTotality` on uncountable subsets of finite Lebesgue outer measure. -/
@[simp]
theorem limitTotality_of_uncountable_volume_lt_top {A : Set ℝ} (hu : ¬ A.Countable)
    (hA : volume A < ⊤) :
    limitTotality A = .omega (.low (volume A).toNNReal) := by
  classical
  have hnf : ¬ A.Finite := fun hf ↦ hu hf.countable
  simp only [limitTotality, hnf, hu, hA, ↓reduceIte]

/-- Characterization of `limitTotality` on uncountable subsets whose complement has finite
Lebesgue outer measure. -/
@[simp]
theorem limitTotality_of_uncountable_compl_volume_lt_top {A : Set ℝ} (hu : ¬ A.Countable)
    (hAc : volume Aᶜ < ⊤) :
    limitTotality A = .omega (.highSub (volume Aᶜ).toNNReal) := by
  classical
  have hnf : ¬ A.Finite := fun hf ↦ hu hf.countable
  have hAt : volume A = ⊤ := volume_eq_top_of_volume_compl_lt_top hAc
  simp only [limitTotality, hnf, hu, hAt, lt_self_iff_false, hAc, ↓reduceIte]

/-- Characterization of `limitTotality` on uncountable subsets with both `volume A = ⊤` and
`volume Aᶜ = ⊤`. -/
@[simp]
theorem limitTotality_of_uncountable_mid {A : Set ℝ} (hu : ¬ A.Countable)
    (hA : volume A = ⊤) (hAc : volume Aᶜ = ⊤) :
    limitTotality A = .omega .mid := by
  classical
  have hnf : ¬ A.Finite := fun hf ↦ hu hf.countable
  simp only [limitTotality, hnf, hu, hA, hAc, lt_self_iff_false, ↓reduceIte]

/-- Every uncountable subset `A : Set ℝ` satisfies `Ω_0 ≤ |A|_∞`. -/
theorem limitTotality_uncountable_ge_low_zero {A : Set ℝ} (hu : ¬ A.Countable) :
    TotalityVal.omega (.low 0) ≤ limitTotality A := by
  by_cases hA : volume A < ⊤
  · rw [limitTotality_of_uncountable_volume_lt_top hu hA, TotalityVal.omega_le_omega_iff,
      StepOmegaIdx.low_le_low_iff]
    exact zero_le
  · by_cases hAc : volume Aᶜ < ⊤
    · rw [limitTotality_of_uncountable_compl_volume_lt_top hu hAc, TotalityVal.omega_le_omega_iff]
      exact (StepOmegaIdx.low_lt_highSub _ _).le
    · rw [limitTotality_of_uncountable_mid hu (top_unique (not_lt.mp hA))
        (top_unique (not_lt.mp hAc)), TotalityVal.omega_le_omega_iff]
      exact (StepOmegaIdx.low_lt_mid _).le

/-- Every uncountable subset `A : Set ℝ` satisfies `Ω_{-1} < |A|_∞`. -/
theorem limitTotality_uncountable_gt_negOne {A : Set ℝ} (hu : ¬ A.Countable) :
    TotalityVal.omega .negOne < limitTotality A :=
  (TotalityVal.omega_lt_omega_iff.mpr (StepOmegaIdx.negOne_lt_low 0)).trans_le
    (limitTotality_uncountable_ge_low_zero hu)

/-! ### Order-Topological Convergence and Uniqueness -/

private theorem tendsto_low {a : ℕ → ℝ≥0} {a₀ : ℝ≥0}
    (ha : Filter.Tendsto a Filter.atTop (𝓝 a₀)) :
    Filter.Tendsto (fun n ↦ StepOmegaIdx.low (a n)) Filter.atTop (𝓝 (.low a₀)) := by
  refine tendsto_order.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · cases x with
    | negOne => exact Filter.Eventually.of_forall fun n ↦ StepOmegaIdx.negOne_lt_low (a n)
    | low b =>
      have hb : b < a₀ := StepOmegaIdx.low_lt_low_iff.mp hx
      exact ((tendsto_order.mp ha).1 b hb).mono fun _ hn ↦ StepOmegaIdx.low_lt_low_iff.mpr hn
    | mid => exact absurd hx (not_lt_of_ge (StepOmegaIdx.low_lt_mid a₀).le)
    | highSub b => exact absurd hx (not_lt_of_ge (StepOmegaIdx.low_lt_highSub a₀ b).le)
  · cases x with
    | negOne => exact absurd hx (not_lt_of_ge (StepOmegaIdx.negOne_lt_low a₀).le)
    | low b =>
      have hb : a₀ < b := StepOmegaIdx.low_lt_low_iff.mp hx
      exact ((tendsto_order.mp ha).2 b hb).mono fun _ hn ↦ StepOmegaIdx.low_lt_low_iff.mpr hn
    | mid => exact Filter.Eventually.of_forall fun n ↦ StepOmegaIdx.low_lt_mid (a n)
    | highSub b => exact Filter.Eventually.of_forall fun n ↦ StepOmegaIdx.low_lt_highSub (a n) b

private theorem tendsto_highSub {a : ℕ → ℝ≥0} {a₀ : ℝ≥0}
    (ha : Filter.Tendsto a Filter.atTop (𝓝 a₀)) :
    Filter.Tendsto (fun n ↦ StepOmegaIdx.highSub (a n)) Filter.atTop (𝓝 (.highSub a₀)) := by
  refine tendsto_order.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · cases x with
    | negOne => exact Filter.Eventually.of_forall fun n ↦ StepOmegaIdx.negOne_lt_highSub (a n)
    | low b => exact Filter.Eventually.of_forall fun n ↦ StepOmegaIdx.low_lt_highSub b (a n)
    | mid => exact Filter.Eventually.of_forall fun n ↦ StepOmegaIdx.mid_lt_highSub (a n)
    | highSub b =>
      have hb : a₀ < b := StepOmegaIdx.highSub_lt_highSub_iff.mp hx
      exact ((tendsto_order.mp ha).2 b hb).mono fun _ hn ↦
        StepOmegaIdx.highSub_lt_highSub_iff.mpr hn
  · cases x with
    | negOne => exact absurd hx (not_lt_of_ge (StepOmegaIdx.negOne_lt_highSub a₀).le)
    | low b => exact absurd hx (not_lt_of_ge (StepOmegaIdx.low_lt_highSub b a₀).le)
    | mid => exact absurd hx (not_lt_of_ge (StepOmegaIdx.mid_lt_highSub a₀).le)
    | highSub b =>
      have hb : b < a₀ := StepOmegaIdx.highSub_lt_highSub_iff.mp hx
      exact ((tendsto_order.mp ha).1 b hb).mono fun _ hn ↦
        StepOmegaIdx.highSub_lt_highSub_iff.mpr hn

private theorem tendsto_omega_of_tendsto {s : ℕ → StepOmegaIdx} {s₀ : StepOmegaIdx}
    (hs : Filter.Tendsto s Filter.atTop (𝓝 s₀)) :
    Filter.Tendsto (fun n ↦ TotalityVal.omega (s n)) Filter.atTop (𝓝 (.omega s₀)) := by
  refine tendsto_order.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · cases x with
    | fin m => exact Filter.Eventually.of_forall fun n ↦ TotalityVal.fin_lt_omega m (s n)
    | omega t =>
      have ht : t < s₀ := TotalityVal.omega_lt_omega_iff.mp hx
      exact ((tendsto_order.mp hs).1 t ht).mono fun _ hn ↦ TotalityVal.omega_lt_omega_iff.mpr hn
  · cases x with
    | fin m => exact absurd hx (not_lt_of_ge (TotalityVal.fin_lt_omega m s₀).le)
    | omega t =>
      have ht : s₀ < t := TotalityVal.omega_lt_omega_iff.mp hx
      exact ((tendsto_order.mp hs).2 t ht).mono fun _ hn ↦ TotalityVal.omega_lt_omega_iff.mpr hn

private noncomputable def dyadicFloorNNReal (v : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  (⌊(v : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ n

private theorem tendsto_dyadicFloorNNReal (v : ℝ≥0) :
    Filter.Tendsto (dyadicFloorNNReal v) Filter.atTop (𝓝 v) := by
  rw [← NNReal.tendsto_coe]
  have hpow_half :
      Filter.Tendsto (fun n : ℕ ↦ (v : ℝ) - (1 / 2 : ℝ) ^ n) Filter.atTop (𝓝 (v : ℝ)) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hpow_half tendsto_const_nhds (fun n ↦ ?_)
    fun n ↦ ?_
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hlt : (v : ℝ) * (2 : ℝ) ^ n < (⌊(v : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hdiv : (v : ℝ) < ((⌊(v : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) + 1) / (2 : ℝ) ^ n :=
      (lt_div_iff₀ hpos).mpr hlt
    have h12 : (1 / 2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by rw [div_pow, one_pow]
    have hcoe : (dyadicFloorNNReal v n : ℝ) = (⌊(v : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n := by
      simp [dyadicFloorNNReal]
    rw [hcoe, h12]
    linarith [add_div (⌊(v : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) (1 : ℝ) ((2 : ℝ) ^ n)]
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hle : (⌊(v : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) ≤ (v : ℝ) * (2 : ℝ) ^ n :=
      Nat.floor_le (by positivity)
    have hcoe : (dyadicFloorNNReal v n : ℝ) = (⌊(v : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n := by
      simp [dyadicFloorNNReal]
    rw [hcoe]
    exact (div_le_iff₀ hpos).mpr hle

private theorem dyadic_floor_eq_of_Ico {v : ℝ≥0} {n k : ℕ}
    (hlo : ENNReal.ofReal ((k : ℝ) / (2 : ℝ) ^ n) ≤ (v : ℝ≥0∞))
    (hhi : (v : ℝ≥0∞) < ENNReal.ofReal (((k : ℝ) + 1) / (2 : ℝ) ^ n)) :
    (k : ℝ≥0) / (2 : ℝ≥0) ^ n = dyadicFloorNNReal v n := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [← ENNReal.ofReal_coe_nnreal] at hlo hhi
  have hloR : (k : ℝ) / (2 : ℝ) ^ n ≤ (v : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff v.2).mp hlo
  have hhiR : (v : ℝ) < ((k : ℝ) + 1) / (2 : ℝ) ^ n :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hhi
  have hfloor : ⌊(v : ℝ) * (2 : ℝ) ^ n⌋₊ = k :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨(div_le_iff₀ hpos).mp hloR, (lt_div_iff₀ hpos).mp hhiR⟩
  simp [dyadicFloorNNReal, hfloor]

private theorem exists_pow_two_gt_nnreal (v : ℝ≥0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (v : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ) ^ n) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (v : ℝ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (hN.trans (hNn.trans_lt hn2))

private noncomputable def stepOmegaPart (n : ℕ) (A : Set ℝ) : StepOmegaIdx :=
  match infStepTotality n A with
  | .fin _ => .negOne
  | .omega idx => idx

private theorem infStepTotality_eq_omega_stepOmegaPart {A : Set ℝ} (hAf : A.Infinite) (n : ℕ) :
    infStepTotality n A = .omega (stepOmegaPart n A) := by
  by_cases hAc : A.Countable
  · simp [stepOmegaPart, infStepTotality_of_countable_infinite hAf hAc]
  · rcases uncountableStepSpec_of (n := n) hAc with
      ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ | ⟨_, _, heq⟩ <;> simp [stepOmegaPart, heq]

/-- For every infinite `A : Set ℝ`, the Step `n` totality labels `|A|_n = Ω_{s_n}` converge in the
order topology on `StepOmegaIdx` to the limit totality label `s_∞` of `|A|_∞ = Ω_{s_∞}`
(Section 4, line 292). -/
theorem tendsto_stepOmegaIdx_limitTotality {A : Set ℝ} (hAf : A.Infinite) :
    ∃ (s : ℕ → StepOmegaIdx) (sInf : StepOmegaIdx),
      (∀ n, infStepTotality n A = .omega (s n)) ∧
      limitTotality A = .omega sInf ∧
      Filter.Tendsto s Filter.atTop (𝓝 sInf) := by
  by_cases hAc : A.Countable
  · refine ⟨fun _ ↦ .negOne, .negOne, fun _ ↦ infStepTotality_of_countable_infinite hAf hAc,
      limitTotality_of_countable_infinite hAf hAc, tendsto_const_nhds⟩
  · by_cases hA : volume A < ⊤
    · refine ⟨fun n ↦ stepOmegaPart n A, .low (volume A).toNNReal,
        infStepTotality_eq_omega_stepOmegaPart hAf,
        limitTotality_of_uncountable_volume_lt_top hAc hA, ?_⟩
      set v : ℝ≥0 := (volume A).toNNReal
      have hv_eq : (v : ℝ≥0∞) = volume A := ENNReal.coe_toNNReal hA.ne
      obtain ⟨N, hN⟩ := exists_pow_two_gt_nnreal v
      have hev : ∀ᶠ n in Filter.atTop,
          stepOmegaPart n A = .low (dyadicFloorNNReal v n) := by
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        have hlt : volume A < ENNReal.ofReal ((2 : ℝ) ^ n) := hv_eq ▸ hN n hn
        rcases uncountableStepSpec_of (n := n) hAc with
          ⟨k, _, hlo, hhi, heq⟩ | ⟨k, _, _, hhi, _⟩ | ⟨hge, _, _⟩
        · have hfl := dyadic_floor_eq_of_Ico (hv_eq.symm ▸ hlo) (hv_eq.symm ▸ hhi)
          simp [stepOmegaPart, heq, hfl]
        · have hAt := volume_eq_top_of_volume_compl_lt_top (hhi.trans ENNReal.ofReal_lt_top)
          exact absurd (hAt ▸ hA) (lt_irrefl ⊤)
        · exact absurd (hge.trans_lt hlt) (lt_irrefl _)
      exact (tendsto_low (tendsto_dyadicFloorNNReal v)).congr' (hev.mono fun _ h ↦ h.symm)
    · by_cases hAcv : volume Aᶜ < ⊤
      · refine ⟨fun n ↦ stepOmegaPart n A, .highSub (volume Aᶜ).toNNReal,
          infStepTotality_eq_omega_stepOmegaPart hAf,
          limitTotality_of_uncountable_compl_volume_lt_top hAc hAcv, ?_⟩
        set v : ℝ≥0 := (volume Aᶜ).toNNReal
        have hv_eq : (v : ℝ≥0∞) = volume Aᶜ := ENNReal.coe_toNNReal hAcv.ne
        have hAt : volume A = ⊤ := volume_eq_top_of_volume_compl_lt_top hAcv
        obtain ⟨N, hN⟩ := exists_pow_two_gt_nnreal v
        have hev : ∀ᶠ n in Filter.atTop,
            stepOmegaPart n A = .highSub (dyadicFloorNNReal v n) := by
          refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
          have hlt : volume Aᶜ < ENNReal.ofReal ((2 : ℝ) ^ n) := hv_eq ▸ hN n hn
          rcases uncountableStepSpec_of (n := n) hAc with
            ⟨k, _, _, hhi, _⟩ | ⟨k, _, hlo, hhi, heq⟩ | ⟨_, hge, _⟩
          · exact absurd (hAt ▸ hhi.trans ENNReal.ofReal_lt_top) (lt_irrefl ⊤)
          · have hfl := dyadic_floor_eq_of_Ico (hv_eq.symm ▸ hlo) (hv_eq.symm ▸ hhi)
            simp [stepOmegaPart, heq, hfl]
          · exact absurd (hge.trans_lt hlt) (lt_irrefl _)
        exact (tendsto_highSub (tendsto_dyadicFloorNNReal v)).congr' (hev.mono fun _ h ↦ h.symm)
      · have hAt : volume A = ⊤ := top_unique (not_lt.mp hA)
        have hAct : volume Aᶜ = ⊤ := top_unique (not_lt.mp hAcv)
        refine ⟨fun _ ↦ .mid, .mid, fun n ↦ ?_,
          limitTotality_of_uncountable_mid hAc hAt hAct, tendsto_const_nhds⟩
        exact infStepTotality_of_uncountable_mid (n := n) hAc (hAt ▸ le_top) (hAct ▸ le_top)

/-- Order-topological convergence of Step `n` totality to limit totality: for every `A : Set ℝ`,
`infStepTotality n A → limitTotality A` as `n → ∞` (Section 4, line 292). -/
theorem tendsto_limitTotality (A : Set ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ infStepTotality n A) Filter.atTop (𝓝 (limitTotality A)) := by
  by_cases hAf : A.Finite
  · simp [infStepTotality_of_finite hAf, limitTotality_of_finite hAf]
  · obtain ⟨s, sInf, hs_eq, hlim_eq, hst⟩ := tendsto_stepOmegaIdx_limitTotality hAf
    simp_rw [hs_eq, hlim_eq]
    exact tendsto_omega_of_tendsto hst

/-- Uniqueness of the limit totality `limitTotality A` in the order topology on
`TotalityVal StepOmegaIdx`. -/
theorem limitTotality_unique {A : Set ℝ} {v : TotalityVal StepOmegaIdx}
    (hv : Filter.Tendsto (fun n : ℕ ↦ infStepTotality n A) Filter.atTop (𝓝 v)) :
    v = limitTotality A :=
  tendsto_nhds_unique hv (tendsto_limitTotality A)

/-! ### Totality Axioms, Refinement, CH Equivalence, Surjectivity, and Concrete Evaluations -/

/-- `limitTotality` satisfies the totality axioms `IsTotality` (Section 2 and Section 4,
line 294). -/
theorem isTotality_limitTotality : IsTotality limitTotality where
  finite_eq _ hA := limitTotality_of_finite hA
  monotone A B hAB :=
    le_of_tendsto_of_tendsto (tendsto_limitTotality A) (tendsto_limitTotality B)
      (Filter.Eventually.of_forall fun n ↦ (isTotality_infStepTotality n).monotone hAB)

/-- Limit totality refines every finite-step totality `infStepTotality n`: if
`limitTotality A = limitTotality B`, then `infStepTotality n A = infStepTotality n B` for all
`n : ℕ` (Section 4, line 294). -/
theorem limitTotality_refines_infStepTotality {A B : Set ℝ}
    (h : limitTotality A = limitTotality B) (n : ℕ) :
    infStepTotality n A = infStepTotality n B := by
  obtain ⟨hfin, hfin_eq, hcnt⟩ := totality_same_class limitTotality_of_finite
    limitTotality_of_countable_infinite limitTotality_uncountable_gt_negOne h
  by_cases hAf : A.Finite
  · rw [infStepTotality_of_finite hAf, infStepTotality_of_finite (hfin.mp hAf), hfin_eq hAf]
  · have hBf : B.Infinite := fun hB ↦ hAf (hfin.mpr hB)
    by_cases hAc : A.Countable
    · rw [infStepTotality_of_countable_infinite hAf hAc,
        infStepTotality_of_countable_infinite hBf (hcnt.mp hAc)]
    · have hBc : ¬ B.Countable := fun hB ↦ hAc (hcnt.mpr hB)
      have hvol : volume A = volume B ∧ volume Aᶜ = volume Bᶜ := by
        by_cases hA : volume A < ⊤
        · rw [limitTotality_of_uncountable_volume_lt_top hAc hA] at h
          by_cases hB : volume B < ⊤
          · rw [limitTotality_of_uncountable_volume_lt_top hBc hB, TotalityVal.omega.injEq,
              StepOmegaIdx.low.injEq] at h
            have hAB : volume A = volume B := by
              rw [← ENNReal.coe_toNNReal hA.ne, ← ENNReal.coe_toNNReal hB.ne, h]
            exact ⟨hAB, (volume_compl_eq_top_of_volume_lt_top hA).trans
              (volume_compl_eq_top_of_volume_lt_top hB).symm⟩
          · by_cases hBc_lt : volume Bᶜ < ⊤
            · rw [limitTotality_of_uncountable_compl_volume_lt_top hBc hBc_lt] at h; cases h
            · rw [limitTotality_of_uncountable_mid hBc (top_unique (not_lt.mp hB))
                (top_unique (not_lt.mp hBc_lt))] at h; cases h
        · by_cases hAc_lt : volume Aᶜ < ⊤
          · rw [limitTotality_of_uncountable_compl_volume_lt_top hAc hAc_lt] at h
            by_cases hB : volume B < ⊤
            · rw [limitTotality_of_uncountable_volume_lt_top hBc hB] at h; cases h
            · by_cases hBc_lt : volume Bᶜ < ⊤
              · rw [limitTotality_of_uncountable_compl_volume_lt_top hBc hBc_lt,
                  TotalityVal.omega.injEq, StepOmegaIdx.highSub.injEq] at h
                have hABc : volume Aᶜ = volume Bᶜ := by
                  rw [← ENNReal.coe_toNNReal hAc_lt.ne, ← ENNReal.coe_toNNReal hBc_lt.ne, h]
                exact ⟨(volume_eq_top_of_volume_compl_lt_top hAc_lt).trans
                  (volume_eq_top_of_volume_compl_lt_top hBc_lt).symm, hABc⟩
              · rw [limitTotality_of_uncountable_mid hBc (top_unique (not_lt.mp hB))
                  (top_unique (not_lt.mp hBc_lt))] at h; cases h
          · have hAt : volume A = ⊤ := top_unique (not_lt.mp hA)
            have hAct : volume Aᶜ = ⊤ := top_unique (not_lt.mp hAc_lt)
            rw [limitTotality_of_uncountable_mid hAc hAt hAct] at h
            by_cases hB : volume B < ⊤
            · rw [limitTotality_of_uncountable_volume_lt_top hBc hB] at h; cases h
            · by_cases hBc_lt : volume Bᶜ < ⊤
              · rw [limitTotality_of_uncountable_compl_volume_lt_top hBc hBc_lt] at h; cases h
              · exact ⟨hAt.trans (top_unique (not_lt.mp hB)).symm,
                  hAct.trans (top_unique (not_lt.mp hBc_lt)).symm⟩
      rcases uncountableStepSpec_of (n := n) hAc with
        ⟨k, hk, hlo, hhi, heq⟩ | ⟨k, hk, hlo, hhi, heq⟩ | ⟨hAge, hAcge, heq⟩
      · rw [heq, infStepTotality_of_uncountable_measure_in_Ico hBc hk
          (hvol.1 ▸ hlo) (hvol.1 ▸ hhi)]
      · rw [heq, infStepTotality_of_uncountable_compl_measure_in_Ico hBc hk
          (hvol.2 ▸ hlo) (hvol.2 ▸ hhi)]
      · rw [heq, infStepTotality_of_uncountable_mid hBc (hvol.1 ▸ hAge) (hvol.2 ▸ hAcge)]

/-- Under the Continuum Hypothesis, any two subsets of `ℝ` with equal limit totality have equal
Cantor cardinality (`Nonempty (A ≃ B)`). -/
theorem limitTotality_eq_imp_equiv (hch : Cardinal.ContinuumHypothesis) {A B : Set ℝ}
    (h : limitTotality A = limitTotality B) : Nonempty (A ≃ B) :=
  infStepTotality_eq_imp_equiv hch 0 (limitTotality_refines_infStepTotality h 0)

/-- Under the negation of the Continuum Hypothesis, there exist subsets `A, B ⊆ ℝ` with
`limitTotality A = limitTotality B` and `IsEmpty (A ≃ B)`. -/
theorem not_limitTotality_imp_equiv_of_not_ch (hnch : ¬ Cardinal.ContinuumHypothesis) :
    ∃ A B : Set ℝ, limitTotality A = limitTotality B ∧ IsEmpty (A ≃ B) := by
  obtain ⟨A, -, hAu, hAvol, hempty⟩ := exists_aleph1_subset_cantorSet hnch
  refine ⟨A, cantorSet, ?_, hempty⟩
  rw [limitTotality_of_uncountable_volume_lt_top hAu (hAvol ▸ ENNReal.zero_lt_top),
    limitTotality_of_uncountable_volume_lt_top not_countable_cantorSet
      (volume_cantorSet ▸ ENNReal.zero_lt_top), hAvol, volume_cantorSet]

/-- Equal limit totality implies equal Cantor cardinality for all subsets of `ℝ` if and only if
the Continuum Hypothesis holds. -/
theorem limitTotality_eq_iff_equiv_iff_ch :
    (∀ A B : Set ℝ, limitTotality A = limitTotality B → Nonempty (A ≃ B)) ↔
      Cardinal.ContinuumHypothesis := by
  refine ⟨fun h ↦ ?_, fun hch _ _ h ↦ limitTotality_eq_imp_equiv hch h⟩
  by_contra hnch
  obtain ⟨A, B, heq, hempty⟩ := not_limitTotality_imp_equiv_of_not_ch hnch
  obtain ⟨eqv⟩ := h A B heq
  exact hempty.false eqv

private theorem exists_uncountable_volume_eq_nnreal (a : ℝ≥0) :
    ∃ A : Set ℝ, ¬ A.Countable ∧ volume A = (a : ℝ≥0∞) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact ⟨cantorSet, not_countable_cantorSet, by simp [volume_cantorSet]⟩
  · have hapos : (0 : ℝ) < (a : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha0)
    refine ⟨Set.Icc (0 : ℝ) (a : ℝ), ?_, ?_⟩
    · exact fun hc ↦ not_countable_Ioo hapos (hc.mono Set.Ioo_subset_Icc_self)
    · rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal]

/-- Every uncountable totality label `s > Ω_{-1}` in `StepOmegaIdx` is realized by `limitTotality`
on an uncountable subset of `ℝ`. -/
theorem limitTotality_surjective_uncountable :
    ∀ s : StepOmegaIdx, StepOmegaIdx.negOne < s →
      ∃ A : Set ℝ, ¬ A.Countable ∧ limitTotality A = .omega s := by
  intro s hs
  cases s with
  | negOne => exact (lt_irrefl _ hs).elim
  | low a =>
    obtain ⟨A, hAu, hAvol⟩ := exists_uncountable_volume_eq_nnreal a
    refine ⟨A, hAu, ?_⟩
    rw [limitTotality_of_uncountable_volume_lt_top hAu (hAvol ▸ ENNReal.coe_lt_top), hAvol,
      ENNReal.toNNReal_coe]
  | mid =>
    have hu : ¬ (Set.Ioi (0 : ℝ)).Countable :=
      fun hc ↦ not_countable_Ioo zero_lt_one (hc.mono fun _ hx ↦ hx.1)
    have hc : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := by ext x; simp
    exact ⟨Set.Ioi (0 : ℝ), hu,
      limitTotality_of_uncountable_mid hu Real.volume_Ioi (by rw [hc, Real.volume_Iic])⟩
  | highSub a =>
    obtain ⟨B, _, hBvol⟩ := exists_uncountable_volume_eq_nnreal a
    have hBlt : volume B < ⊤ := hBvol ▸ ENNReal.coe_lt_top
    have hBctop : volume Bᶜ = ⊤ := volume_compl_eq_top_of_volume_lt_top hBlt
    have hBcu : ¬ Bᶜ.Countable := fun hc ↦ by
      have h0 : volume Bᶜ = 0 := hc.measure_zero volume
      rw [hBctop] at h0
      exact ENNReal.top_ne_zero h0
    refine ⟨Bᶜ, hBcu, ?_⟩
    rw [limitTotality_of_uncountable_compl_volume_lt_top hBcu (by simpa [compl_compl] using hBlt),
      compl_compl, hBvol, ENNReal.toNNReal_coe]

/-- `limitTotality : Set ℝ → TotalityVal StepOmegaIdx` is surjective. -/
theorem limitTotality_surjective : Function.Surjective limitTotality := by
  intro v
  cases v with
  | fin n =>
    let S : Set ℝ := ((↑) : ℕ → ℝ) '' (Finset.range n : Set ℕ)
    have hSfin : S.Finite := (Finset.range n).finite_toSet.image _
    refine ⟨S, ?_⟩
    dsimp only [S]
    rw [limitTotality_of_finite hSfin, Set.ncard_image_of_injective _ Nat.cast_injective,
      Set.ncard_coe_finset, Finset.card_range]
  | omega s =>
    cases s with
    | negOne =>
      exact ⟨Set.range ((↑) : ℕ → ℝ), limitTotality_of_countable_infinite
        (Set.infinite_range_of_injective Nat.cast_injective) (Set.countable_range _)⟩
    | low a =>
      obtain ⟨A, _, hA⟩ :=
        limitTotality_surjective_uncountable (.low a) (StepOmegaIdx.negOne_lt_low a)
      exact ⟨A, hA⟩
    | mid =>
      obtain ⟨A, _, hA⟩ := limitTotality_surjective_uncountable .mid StepOmegaIdx.negOne_lt_mid
      exact ⟨A, hA⟩
    | highSub a =>
      obtain ⟨A, _, hA⟩ :=
        limitTotality_surjective_uncountable (.highSub a) (StepOmegaIdx.negOne_lt_highSub a)
      exact ⟨A, hA⟩

/-- Limit totality of `ℕ ⊆ ℝ` is `Ω_{-1}`. -/
theorem limitTotality_range_natCast :
    limitTotality (Set.range ((↑) : ℕ → ℝ)) = .omega .negOne :=
  limitTotality_of_countable_infinite (Set.infinite_range_of_injective Nat.cast_injective)
    (Set.countable_range _)

/-- Limit totality of the ternary Cantor set is `Ω_0`. -/
theorem limitTotality_cantorSet : limitTotality cantorSet = .omega (.low 0) := by
  rw [limitTotality_of_uncountable_volume_lt_top not_countable_cantorSet
    (volume_cantorSet ▸ ENNReal.zero_lt_top), volume_cantorSet, ENNReal.toNNReal_zero]

/-- Limit totality of `[0, 1]` is `Ω_1`. -/
theorem limitTotality_Icc_zero_one :
    limitTotality (Set.Icc (0 : ℝ) 1) = .omega (.low 1) := by
  have hu : ¬ (Set.Icc (0 : ℝ) 1).Countable :=
    fun hc ↦ not_countable_Ioo zero_lt_one (hc.mono Set.Ioo_subset_Icc_self)
  have hvol : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  rw [limitTotality_of_uncountable_volume_lt_top hu (hvol ▸ ENNReal.one_lt_top), hvol,
    ENNReal.toNNReal_one]

/-- Limit totality of `(0, ∞)` is `Ω_M`. -/
theorem limitTotality_Ioi_zero : limitTotality (Set.Ioi (0 : ℝ)) = .omega .mid := by
  have hu : ¬ (Set.Ioi (0 : ℝ)).Countable :=
    fun hc ↦ not_countable_Ioo zero_lt_one (hc.mono fun _ hx ↦ hx.1)
  have hc : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := by ext x; simp
  exact limitTotality_of_uncountable_mid hu Real.volume_Ioi (by rw [hc, Real.volume_Iic])

/-- Limit totality of `ℝ` is `Ω_{M - 0}`. -/
theorem limitTotality_univ : limitTotality Set.univ = .omega (.highSub 0) := by
  have hu : ¬ (Set.univ : Set ℝ).Countable :=
    fun hc ↦ not_countable_Ioo zero_lt_one (hc.mono (Set.subset_univ _))
  rw [limitTotality_of_uncountable_compl_volume_lt_top hu (by simp)]
  simp

/-- Limit totality of `(-∞, 0) ∪ (1, ∞)` is `Ω_{M - 1}`. -/
theorem limitTotality_Iio_zero_union_Ioi_one :
    limitTotality (Set.Iio (0 : ℝ) ∪ Set.Ioi 1) = .omega (.highSub 1) := by
  have hu : ¬ (Set.Iio (0 : ℝ) ∪ Set.Ioi 1).Countable :=
    fun hc ↦ not_countable_Ioo (by norm_num : (1 : ℝ) < 2) (hc.mono fun _ hx ↦ Or.inr hx.1)
  have hcompl : (Set.Iio (0 : ℝ) ∪ Set.Ioi 1)ᶜ = Set.Icc (0 : ℝ) 1 := by ext x; simp
  have hvolc : volume (Set.Iio (0 : ℝ) ∪ Set.Ioi 1)ᶜ = 1 := by
    rw [hcompl, Real.volume_Icc]; norm_num
  rw [limitTotality_of_uncountable_compl_volume_lt_top hu (hvolc ▸ ENNReal.one_lt_top), hvolc,
    ENNReal.toNNReal_one]

/-! ### Theorem 2 (Section 4, line 301) -/

/-- Every subset `A : Set ℝ` satisfies either `|A|_∞ ≤ Ω_{-1}` or `Ω_0 ≤ |A|_∞`. -/
theorem limitTotality_not_between_negOne_and_zero (A : Set ℝ) :
    limitTotality A ≤ .omega .negOne ∨ .omega (.low 0) ≤ limitTotality A := by
  by_cases hAf : A.Finite
  · rw [limitTotality_of_finite hAf]
    exact Or.inl (TotalityVal.fin_lt_omega A.ncard StepOmegaIdx.negOne).le
  · by_cases hAc : A.Countable
    · rw [limitTotality_of_countable_infinite hAf hAc]
      exact Or.inl le_rfl
    · exact Or.inr (limitTotality_uncountable_ge_low_zero hAc)

/-- **Theorem 2, Part 1** (`TotalitiesOfInfiniteSetsArXiv.tex`, line 301): for `limitTotality`, no
subset of `ℝ` has totality strictly between `Ω_{-1}` and `Ω_0`. -/
theorem theorem2_no_totality_between_negOne_and_zero :
    ¬ ∃ A : Set ℝ,
      TotalityVal.omega StepOmegaIdx.negOne < limitTotality A ∧
        limitTotality A < TotalityVal.omega (.low 0) := by
  rintro ⟨A, hlo, hhi⟩
  rcases limitTotality_not_between_negOne_and_zero A with hle | hge
  · exact hlo.not_ge hle
  · exact hhi.not_ge hge

private theorem stepOmegaIdx_dense_gt_negOne {s₁ s₂ : StepOmegaIdx}
    (hs₁ : StepOmegaIdx.negOne < s₁) (h12 : s₁ < s₂) :
    ∃ s₃ : StepOmegaIdx, StepOmegaIdx.negOne < s₃ ∧ s₁ < s₃ ∧ s₃ < s₂ := by
  cases s₁ with
  | negOne => exact (lt_irrefl _ hs₁).elim
  | low a =>
    cases s₂ with
    | negOne => exact absurd h12 (not_lt_of_ge (StepOmegaIdx.negOne_lt_low a).le)
    | low b =>
      have hab : a < b := StepOmegaIdx.low_lt_low_iff.mp h12
      refine ⟨.low ((a + b) / 2), StepOmegaIdx.negOne_lt_low _, ?_, ?_⟩ <;>
        rw [StepOmegaIdx.low_lt_low_iff]
      · exact left_lt_add_div_two.mpr hab
      · exact add_div_two_lt_right.mpr hab
    | mid =>
      refine ⟨.low (a + 1), StepOmegaIdx.negOne_lt_low _, ?_, StepOmegaIdx.low_lt_mid _⟩
      rw [StepOmegaIdx.low_lt_low_iff]
      exact lt_add_one a
    | highSub b =>
      exact ⟨.mid, StepOmegaIdx.negOne_lt_mid, StepOmegaIdx.low_lt_mid a,
        StepOmegaIdx.mid_lt_highSub b⟩
  | mid =>
    cases s₂ with
    | negOne => exact absurd h12 (not_lt_of_ge StepOmegaIdx.negOne_lt_mid.le)
    | low b => exact absurd h12 (not_lt_of_ge (StepOmegaIdx.low_lt_mid b).le)
    | mid => exact (lt_irrefl _ h12).elim
    | highSub b =>
      refine ⟨.highSub (b + 1), StepOmegaIdx.negOne_lt_highSub _,
        StepOmegaIdx.mid_lt_highSub _, ?_⟩
      rw [StepOmegaIdx.highSub_lt_highSub_iff]
      exact lt_add_one b
  | highSub a =>
    cases s₂ with
    | negOne => exact absurd h12 (not_lt_of_ge (StepOmegaIdx.negOne_lt_highSub a).le)
    | low b => exact absurd h12 (not_lt_of_ge (StepOmegaIdx.low_lt_highSub b a).le)
    | mid => exact absurd h12 (not_lt_of_ge (StepOmegaIdx.mid_lt_highSub a).le)
    | highSub b =>
      have hba : b < a := StepOmegaIdx.highSub_lt_highSub_iff.mp h12
      refine ⟨.highSub ((a + b) / 2), StepOmegaIdx.negOne_lt_highSub _, ?_, ?_⟩ <;>
        rw [StepOmegaIdx.highSub_lt_highSub_iff]
      · rw [add_comm]
        exact add_div_two_lt_right.mpr hba
      · rw [add_comm]
        exact left_lt_add_div_two.mpr hba

private theorem exists_stepOmegaIdx_of_uncountable {A : Set ℝ} (hu : ¬ A.Countable) :
    ∃ s : StepOmegaIdx, StepOmegaIdx.negOne < s ∧ limitTotality A = .omega s := by
  by_cases hA : volume A < ⊤
  · exact ⟨.low (volume A).toNNReal, StepOmegaIdx.negOne_lt_low _,
      limitTotality_of_uncountable_volume_lt_top hu hA⟩
  · by_cases hAc : volume Aᶜ < ⊤
    · exact ⟨.highSub (volume Aᶜ).toNNReal, StepOmegaIdx.negOne_lt_highSub _,
        limitTotality_of_uncountable_compl_volume_lt_top hu hAc⟩
    · exact ⟨.mid, StepOmegaIdx.negOne_lt_mid,
        limitTotality_of_uncountable_mid hu (top_unique (not_lt.mp hA))
          (top_unique (not_lt.mp hAc))⟩

/-- **Theorem 2, Part 2** (`TotalitiesOfInfiniteSetsArXiv.tex`, line 301): between any two
uncountable limit totalities `|A|_∞ < |B|_∞` there exists an uncountable set `C : Set ℝ` with
`|A|_∞ < |C|_∞ < |B|_∞`. -/
theorem theorem2_dense_uncountable_totalities :
    ∀ A B : Set ℝ, ¬ A.Countable → ¬ B.Countable → limitTotality A < limitTotality B →
      ∃ C : Set ℝ, ¬ C.Countable ∧ limitTotality A < limitTotality C ∧
        limitTotality C < limitTotality B := by
  intro A B hAu hBu hAB
  obtain ⟨s₁, hs₁, hAs⟩ := exists_stepOmegaIdx_of_uncountable hAu
  obtain ⟨s₂, _, hBs⟩ := exists_stepOmegaIdx_of_uncountable hBu
  rw [hAs, hBs, TotalityVal.omega_lt_omega_iff] at hAB
  obtain ⟨s₃, hs₃, h13, h32⟩ := stepOmegaIdx_dense_gt_negOne hs₁ hAB
  obtain ⟨C, hCu, hCs⟩ := limitTotality_surjective_uncountable s₃ hs₃
  refine ⟨C, hCu, ?_, ?_⟩ <;> simp only [hAs, hBs, hCs, TotalityVal.omega_lt_omega_iff]
  · exact h13
  · exact h32

/-- **Theorem 2** (`TotalitiesOfInfiniteSetsArXiv.tex`, line 301): for the Totality as a Limit,
no subset of `ℝ` has totality strictly between `Ω_{-1}` and `Ω_0`, and between any two uncountable
limit totalities always lies another. -/
theorem theorem2 :
    (¬ ∃ A : Set ℝ,
      TotalityVal.omega StepOmegaIdx.negOne < limitTotality A ∧
        limitTotality A < TotalityVal.omega (.low 0)) ∧
    (∀ A B : Set ℝ, ¬ A.Countable → ¬ B.Countable → limitTotality A < limitTotality B →
      ∃ C : Set ℝ, ¬ C.Countable ∧ limitTotality A < limitTotality C ∧
        limitTotality C < limitTotality B) :=
  ⟨theorem2_no_totality_between_negOne_and_zero, theorem2_dense_uncountable_totalities⟩

end Papers.arxiv_2512_09940
