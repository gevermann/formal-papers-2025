module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Dupre la Tour, Kaito Fujii,
   "Discrepancy And Fair Division For Non-Additive Valuations", arXiv:2509.16802,
   https://arxiv.org/abs/2509.16802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16802.Defs
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic

import Papers.arxiv_2509_16802.JojicNecklace
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.McDiarmid.Independent

/-!
# McDiarmid's Inequality, Randomized Rounding, and Non-Additive Discrepancy

Formalizes Section 2.1 (`lem:McDiarmid`) and Section 3 (`lem:rounding`, `thm:main`,
`thm:mainintro`) of arXiv:2509.16802:

- `mcdiarmid_inequality`: uniform two-sided McDiarmid bounded-differences inequality
  (`lem:McDiarmid`, `main.tex:246-264`), recalled from `TauCeti.Probability.McDiarmid.Independent`.
- `randomized_rounding_discrepancy`: randomized rounding of a balanced fractional `k`-coloring with
  at most `t` non-integral coordinates per color (`lem:rounding`, `main.tex:282-296`), using
  `CslibFrontier.Probability.BoundedDifferences`.
- `nonadditive_discrepancy` (`thm:main` / `thm:mainintro`, `main.tex:90-96, 273-278`) and its
  rescaled form `nonadditive_discrepancy_scaled` (`main.tex:274` footnote).
-/

public section

namespace Papers.arxiv_2509_16802

open scoped BigOperators

/-! ### 1. Uniform Two-Sided McDiarmid Inequality (`lem:McDiarmid`) -/

private theorem mcdiarmid_inequality_zero {Ω : Type*} {α : Fin 0 → Type*}
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {X : ∀ i : Fin 0, Ω → α i} {f : (∀ i, α i) → ℝ} {L a : ℝ} :
    P.real {ω | a ≤ |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P|} ≤
      2 * Real.exp (-2 * a ^ 2 / (((0 : ℕ) : ℝ) * L ^ 2)) := by
  simp only [Nat.cast_zero, zero_mul, div_zero, Real.exp_zero, mul_one]
  have hle1 : P.real {ω | a ≤ |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P|} ≤ 1 := by
    calc P.real {ω | a ≤ |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P|}
        ≤ P.real Set.univ := MeasureTheory.measureReal_mono (Set.subset_univ _)
      _ = 1 := by
          rw [MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one]
  linarith

/-- **Uniform two-sided McDiarmid inequality** (`lem:McDiarmid`, `main.tex:246-264`), recalled from
`TauCeti.Probability.McDiarmid.Independent`. -/
theorem mcdiarmid_inequality {t : ℕ} {Ω : Type*} {α : Fin t → Type*}
    [∀ i, MeasurableSpace (α i)] [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {X : ∀ i : Fin t, Ω → α i} (hindep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ i, Measurable (X i))
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) {L : ℝ}
    (hbd : ∀ (i : Fin t) (x x' : ∀ j, α j), (∀ j, j ≠ i → x j = x' j) → |f x - f x'| ≤ L)
    {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | a ≤ |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂P|} ≤
      2 * Real.exp (-2 * a ^ 2 / ((t : ℝ) * L ^ 2)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · exact mcdiarmid_inequality_zero
  have hL : 0 ≤ L := by
    have hΩ : (Set.univ : Set Ω).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦ by
        have h1 : P Set.univ = 1 := MeasureTheory.measure_univ
        rw [h, MeasureTheory.measure_empty] at h1
        exact zero_ne_one h1
    obtain ⟨ω₀, _⟩ := hΩ
    have h0 := hbd ⟨0, ht_pos⟩ (fun j ↦ X j ω₀) (fun j ↦ X j ω₀) fun _ _ ↦ rfl
    simpa only [sub_self, abs_zero] using h0
  have htau := hindep.measureReal_abs_sub_integral_ge_le_of_bounded_differences
    (fun i ↦ (hX i).aemeasurable) f hf (fun _ ↦ Real.toNNReal L)
    (fun i x x' h ↦ by rw [Real.coe_toNNReal L hL]; exact hbd i x x' h) ha
  have hsum : (∑ _i : Fin t, ((Real.toNNReal L : NNReal) : ℝ) ^ 2) = (t : ℝ) * L ^ 2 := by
    simp only [Real.coe_toNNReal L hL, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rwa [hsum] at htau

/-! ### 2. Randomized Rounding of Fractional Colorings (`lem:rounding`) -/

private noncomputable def itemColorPMF {k : ℕ} {p : Fin k → ℝ} (hp : p ∈ probSimplex k) :
    PMF (Fin k) :=
  ⟨fun ℓ ↦ ENNReal.ofReal (p ℓ), by
    have h := hasSum_fintype (fun ℓ ↦ ENNReal.ofReal (p ℓ))
    rwa [← ENNReal.ofReal_sum_of_nonneg (fun ℓ _ ↦ hp.1 ℓ), hp.2, ENNReal.ofReal_one] at h⟩

private theorem itemColorPMF_toReal {k : ℕ} {p : Fin k → ℝ} (hp : p ∈ probSimplex k) (ℓ : Fin k) :
    (itemColorPMF hp ℓ).toReal = p ℓ :=
  ENNReal.toReal_ofReal (hp.1 ℓ)

private theorem pi_itemColorPMF_toReal {M : Type*} [Fintype M] {k : ℕ}
    {χ : M → Fin k → ℝ} (hχ : IsFractionalColoring χ) (φ : M → Fin k) :
    (Cslib.Probability.PMF.pi (fun j ↦ itemColorPMF (hχ j)) φ).toReal = ∏ j : M, χ j (φ j) := by
  rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ itemColorPMF_toReal (hχ j) (φ j)

private theorem sum_pi_itemColorPMF_mul_val {M : Type*} [Fintype M] [DecidableEq M] {k : ℕ}
    {χ : M → Fin k → ℝ} (hχ : IsFractionalColoring χ) (v : Valuation M) (ℓ : Fin k) :
    ∑ φ : M → Fin k,
      (Cslib.Probability.PMF.pi (fun j ↦ itemColorPMF (hχ j)) φ).toReal * v (colorClass φ ℓ) =
      multilinearExtension v (fracColorVec χ ℓ) := by
  simp_rw [pi_itemColorPMF_toReal hχ]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Finset M)))
    (g := fun φ : M → Fin k ↦ colorClass φ ℓ) (fun _ _ ↦ Finset.mem_univ _),
    multilinearExtension_fracColorVec_eq_sum_prod_ite]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hfact : ∑ φ ∈ Finset.univ.filter (fun φ : M → Fin k ↦ colorClass φ ℓ = S),
      (∏ j : M, χ j (φ j)) * v (colorClass φ ℓ) =
      (∑ φ ∈ Finset.univ.filter (fun φ : M → Fin k ↦ colorClass φ ℓ = S),
        ∏ j : M, χ j (φ j)) * v S := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun φ hφ ↦ ?_
    rw [(Finset.mem_filter.mp hφ).2]
  rw [hfact]
  congr 1
  let A : M → Finset (Fin k) := fun j ↦ if j ∈ S then {ℓ} else Finset.univ.erase ℓ
  have hfib : (Finset.univ.filter fun φ : M → Fin k ↦ colorClass φ ℓ = S) = Fintype.piFinset A := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hS j
      dsimp only [A]
      by_cases hj : j ∈ S
      · rw [ite_eq_left hj, Finset.mem_singleton]
        rw [← hS] at hj
        exact mem_colorClass.mp hj
      · rw [ite_eq_right hj, Finset.mem_erase]
        refine ⟨fun heq ↦ hj (hS ▸ mem_colorClass.mpr heq), Finset.mem_univ _⟩
    · intro hA
      ext j
      rw [mem_colorClass]
      have hj := hA j
      dsimp only [A] at hj
      by_cases hjS : j ∈ S
      · rw [ite_eq_left hjS, Finset.mem_singleton] at hj
        simp [hj, hjS]
      · rw [ite_eq_right hjS, Finset.mem_erase] at hj
        simp [hj.1, hjS]
  rw [hfib, ← Finset.prod_univ_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp only [A]
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj, ite_eq_left hj, Finset.sum_singleton]
  · rw [ite_eq_right hj, ite_eq_right hj,
      Finset.sum_erase_eq_sub (Finset.mem_univ ℓ), (hχ j).2]

private theorem colorClass_eq_of_mem_support {M : Type*} [Fintype M] [DecidableEq M] {k : ℕ}
    {χ : M → Fin k → ℝ} (hχ : IsFractionalColoring χ) (ℓ : Fin k) {φ : M → Fin k}
    (hφ : φ ∈ (Cslib.Probability.PMF.pi (fun j ↦ itemColorPMF (hχ j))).support) :
    colorClass φ ℓ =
      (Finset.univ.filter fun j : M ↦ χ j ℓ = 1) ∪
        (colorClass φ ℓ ∩ nonIntegralCoords (fracColorVec χ ℓ)) := by
  rw [Cslib.Probability.PMF.mem_support_pi_iff] at hφ
  ext j
  simp only [mem_colorClass, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_inter, mem_nonIntegralCoords_fracColorVec]
  have hpos : 0 < χ j (φ j) := by
    have hne : itemColorPMF (hχ j) (φ j) ≠ 0 := (PMF.mem_support_iff _ _).mp (hφ j)
    unfold itemColorPMF at hne
    change ENNReal.ofReal (χ j (φ j)) ≠ 0 at hne
    by_contra hle
    exact hne (ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle))
  have hle1 : χ j ℓ ≤ 1 := probSimplex_le_one (hχ j) ℓ
  have hge0 : 0 ≤ χ j ℓ := (hχ j).1 ℓ
  constructor
  · intro heq
    rw [heq] at hpos
    rcases lt_or_eq_of_le hle1 with hlt | h1
    · exact Or.inr ⟨heq, hpos, hlt⟩
    · exact Or.inl h1
  · rintro (h1 | ⟨heq, _, _⟩)
    · by_contra hne
      have hsum : χ j ℓ + χ j (φ j) ≤ ∑ c : Fin k, χ j c :=
        Finset.add_le_sum (fun c _ ↦ (hχ j).1 c) (Finset.mem_univ ℓ) (Finset.mem_univ (φ j))
          (Ne.symm hne)
      linarith [(hχ j).2]
    · exact heq

private theorem hasBoundedDifferences_clamped {M : Type*} [Fintype M] [DecidableEq M] {k : ℕ}
    (v : Valuation M) (hv : HasBoundedMarginals v 1) (T J : Finset M) (ℓ : Fin k) :
    Cslib.Probability.HasBoundedDifferences
      (fun φ : M → Fin k ↦ v (T ∪ (colorClass φ ℓ ∩ J)))
      (fun j : M ↦ if j ∈ J then (1 : ℝ) else 0) := by
  intro φ j c
  dsimp only
  set S₁ := T ∪ (colorClass (Function.update φ j c) ℓ ∩ J)
  set S₂ := T ∪ (colorClass φ ℓ ∩ J)
  by_cases hjJ : j ∈ J
  · rw [ite_eq_left hjJ]
    have hsd : symmDiff S₁ S₂ ⊆ {j} := by
      intro x hx
      rw [Finset.mem_singleton]
      by_contra hne
      have hmem : x ∈ S₁ ↔ x ∈ S₂ := by
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter, mem_colorClass,
          Function.update_of_ne hne]
      rw [Finset.mem_symmDiff] at hx
      tauto
    have hcard : (symmDiff S₁ S₂).card ≤ 1 :=
      le_trans (Finset.card_le_card hsd) (by simp)
    have hcard' : ((symmDiff S₁ S₂).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    calc |v S₁ - v S₂|
        ≤ 1 * ((symmDiff S₁ S₂).card : ℝ) := hv.abs_sub_le_card_symmDiff S₁ S₂
      _ ≤ 1 * (1 : ℝ) := mul_le_mul_of_nonneg_left hcard' zero_le_one
      _ = 1 := one_mul 1
  · rw [ite_eq_right hjJ]
    have hEq : S₁ = S₂ := by
      ext x
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter, mem_colorClass]
      by_cases hxj : x = j
      · subst hxj; simp [hjJ]
      · simp [Function.update_of_ne hxj]
    rw [hEq, sub_self, abs_zero]

/-- **Randomized rounding lemma** (`lem:rounding`, `main.tex:282-296`): if there exists a balanced
fractional `k`-coloring whose color vectors each have at most `t` non-integral coordinates, then
`discrepancy hk V ≤ 2 * √(2 * t * log(n * k))`. -/
theorem randomized_rounding_discrepancy {M : Type*} [Fintype M] [DecidableEq M]
    {n k t : ℕ} (hk : 0 < k) (V : Fin n → Valuation M)
    (hV : ∀ i : Fin n, HasBoundedMarginals (V i) 1)
    (χ : M → Fin k → ℝ) (hχ : IsFractionalColoring χ)
    (hbal : ∀ (i : Fin n) (ℓ ℓ' : Fin k),
      multilinearExtension (V i) (fracColorVec χ ℓ) =
        multilinearExtension (V i) (fracColorVec χ ℓ'))
    (hfrac : ∀ ℓ : Fin k, (nonIntegralCoords (fracColorVec χ ℓ)).card ≤ t) :
    discrepancy hk V ≤ 2 * Real.sqrt (2 * (t : ℝ) * Real.log ((n * k : ℕ) : ℝ)) := by
  have hB_nn : 0 ≤ 2 * Real.sqrt (2 * (t : ℝ) * Real.log ((n * k : ℕ) : ℝ)) := by positivity
  by_cases hn0 : n = 0
  · subst hn0
    rw [discrepancy_le_iff]
    refine ⟨fun _ ↦ ⟨0, hk⟩, (coloringDiscrepancy_le_iff V _ hB_nn).mpr fun i ↦ i.elim0⟩
  by_cases hk1 : k = 1
  · subst hk1
    rw [discrepancy_le_iff]
    refine ⟨fun _ ↦ 0, (coloringDiscrepancy_le_iff V _ hB_nn).mpr fun i ℓ ℓ' ↦ ?_⟩
    have : ℓ = ℓ' := Subsingleton.elim ℓ ℓ'
    simpa [this] using hB_nn
  by_cases ht0 : t = 0
  · subst ht0
    have hex_col : ∀ j : M, ∃ ℓ : Fin k, χ j ℓ = 1 := by
      intro j
      by_contra hno
      push Not at hno
      have hzero : ∀ ℓ : Fin k, χ j ℓ = 0 := by
        intro ℓ
        have hle1 : χ j ℓ ≤ 1 := probSimplex_le_one (hχ j) ℓ
        have hlt1 : χ j ℓ < 1 := lt_of_le_of_ne hle1 (hno ℓ)
        have hge0 : 0 ≤ χ j ℓ := (hχ j).1 ℓ
        by_contra hne0
        have hpos : 0 < χ j ℓ := lt_of_le_of_ne hge0 (Ne.symm hne0)
        have hmem : j ∈ nonIntegralCoords (fracColorVec χ ℓ) :=
          mem_nonIntegralCoords.mpr ⟨hpos, hlt1⟩
        have hcard0 : (nonIntegralCoords (fracColorVec χ ℓ)).card = 0 :=
          Nat.eq_zero_of_le_zero (hfrac ℓ)
        rw [Finset.card_eq_zero] at hcard0
        exact absurd (hcard0 ▸ hmem) (Finset.notMem_empty j)
      have hsum := (hχ j).2
      simp [hzero] at hsum
    classical
    let φ : M → Fin k := fun j ↦ Classical.choose (hex_col j)
    have hφ1 : ∀ j : M, χ j (φ j) = 1 := fun j ↦ Classical.choose_spec (hex_col j)
    have hvec : ∀ ℓ : Fin k,
        fracColorVec χ ℓ = fun j ↦ if j ∈ colorClass φ ℓ then (1 : ℝ) else 0 :=
      fun ℓ ↦ hχ.fracColorVec_eq_indicator hφ1 ℓ
    rw [discrepancy_le_iff]
    refine ⟨φ, (coloringDiscrepancy_le_iff V φ hB_nn).mpr fun i ℓ ℓ' ↦ ?_⟩
    have hv1 : V i (colorClass φ ℓ) = multilinearExtension (V i) (fracColorVec χ ℓ) := by
      rw [hvec ℓ, multilinearExtension_indicator]
    have hv2 : V i (colorClass φ ℓ') = multilinearExtension (V i) (fracColorVec χ ℓ') := by
      rw [hvec ℓ', multilinearExtension_indicator]
    rw [hv1, hv2, hbal i ℓ ℓ', sub_self, abs_zero]
    exact hB_nn
  -- Main probabilistic regime: `n ≥ 1`, `k ≥ 2`, `t ≥ 1`.
  have hnk2 : 2 ≤ n * k := by
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hk2 : 2 ≤ k := by omega
    nlinarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
  have hnk_gt1 : (1 : ℝ) < ((n * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n * k)
  have hlog_pos : 0 < Real.log ((n * k : ℕ) : ℝ) := Real.log_pos hnk_gt1
  set a : ℝ := Real.sqrt (2 * (t : ℝ) * Real.log ((n * k : ℕ) : ℝ))
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 2 * (t : ℝ) * Real.log ((n * k : ℕ) : ℝ) :=
    Real.sq_sqrt (by positivity)
  let P : PMF (M → Fin k) := Cslib.Probability.PMF.pi (fun j ↦ itemColorPMF (hχ j))
  let T : Fin k → Finset M := fun ℓ ↦ Finset.univ.filter fun j : M ↦ χ j ℓ = 1
  let J : Fin k → Finset M := fun ℓ ↦ nonIntegralCoords (fracColorVec χ ℓ)
  let f' : Fin n → Fin k → (M → Fin k) → ℝ :=
    fun i ℓ φ ↦ V i (T ℓ ∪ (colorClass φ ℓ ∩ J ℓ))
  let bad : Fin n × Fin k → Set (M → Fin k) := fun p ↦
    {φ | a ≤ |f' p.1 p.2 φ - multilinearExtension (V p.1) (fracColorVec χ p.2)|}
  have hmean : ∀ (i : Fin n) (ℓ : Fin k),
      ∑ φ : M → Fin k, (P φ).toReal * f' i ℓ φ =
        multilinearExtension (V i) (fracColorVec χ ℓ) := by
    intro i ℓ
    rw [← sum_pi_itemColorPMF_mul_val hχ (V i) ℓ]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    by_cases hsupp : φ ∈ P.support
    · dsimp only [f']
      rw [← colorClass_eq_of_mem_support hχ ℓ hsupp]
    · have h0 : P φ = 0 := by
        simpa [PMF.mem_support_iff] using hsupp
      change (P φ).toReal * f' i ℓ φ = (P φ).toReal * V i (colorClass φ ℓ)
      rw [h0, ENNReal.toReal_zero, zero_mul, zero_mul]
  have hbad_le : ∀ p : Fin n × Fin k,
      (P.toOuterMeasure (bad p)).toReal ≤ 2 * Real.exp (-2 * a ^ 2 / (t : ℝ)) := by
    rintro ⟨i, ℓ⟩
    let c : M → ℝ := fun j ↦ if j ∈ J ℓ then (1 : ℝ) else 0
    have hsum_c : ∑ j : M, (c j) ^ 2 = ((J ℓ).card : ℝ) := by
      have hsq : ∀ j : M, (c j) ^ 2 = if j ∈ J ℓ then (1 : ℝ) else 0 := fun j ↦ by
        dsimp only [c]; split_ifs <;> norm_num
      simp_rw [hsq]
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    by_cases hJ0 : (J ℓ).card = 0
    · have hJemp : J ℓ = ∅ := Finset.card_eq_zero.mp hJ0
      have hconst : ∀ φ : M → Fin k, f' i ℓ φ = V i (T ℓ) := fun φ ↦ by
        simp [f', hJemp]
      have hsumP : ∑ φ : M → Fin k, (P φ).toReal = 1 := by
        have h1 : ∑ φ : M → Fin k, P φ = 1 := by
          have := P.tsum_coe
          rwa [tsum_fintype] at this
        have hne : ∀ φ : M → Fin k, P φ ≠ ⊤ := fun φ ↦ P.apply_ne_top φ
        rw [← ENNReal.toReal_sum (fun φ _ ↦ hne φ), h1, ENNReal.toReal_one]
      have hmu : multilinearExtension (V i) (fracColorVec χ ℓ) = V i (T ℓ) := by
        rw [← hmean i ℓ]
        simp_rw [hconst, ← Finset.sum_mul, hsumP, one_mul]
      have hemp : bad (i, ℓ) = ∅ := by
        ext φ
        simp only [bad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hconst, hmu,
          sub_self, abs_zero]
        linarith
      have h0 : P.toOuterMeasure ∅ = 0 := by simp
      rw [hemp, h0, ENNReal.toReal_zero]
      positivity
    · have hJpos : (0 : ℝ) < ((J ℓ).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hJ0)
      have hJle : ((J ℓ).card : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (hfrac ℓ)
      have hbd := hasBoundedDifferences_clamped (V i) (hV i) (T ℓ) (J ℓ) ℓ
      have htail := hbd.pi_abs_sub_mean_ge (fun j ↦ itemColorPMF (hχ j)) ha_pos.le
      rw [hmean i ℓ, hsum_c] at htail
      refine le_trans htail ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have hdiv : 2 * a ^ 2 / (t : ℝ) ≤ 2 * a ^ 2 / ((J ℓ).card : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hJpos hJle
      rw [show -2 * a ^ 2 / ((J ℓ).card : ℝ) = -(2 * a ^ 2 / ((J ℓ).card : ℝ)) by ring,
        show -2 * a ^ 2 / (t : ℝ) = -(2 * a ^ 2 / (t : ℝ)) by ring]
      linarith
  have hexp_val : 2 * Real.exp (-2 * a ^ 2 / (t : ℝ)) = 2 / ((n * k : ℕ) : ℝ) ^ 4 := by
    have harg : -2 * a ^ 2 / (t : ℝ) = Real.log ((((n * k : ℕ) : ℝ) ^ 4)⁻¹) := by
      rw [Real.log_inv, Real.log_pow, ha_sq]
      field_simp [ne_of_gt ht_pos]
      ring
    rw [harg, Real.exp_log (by positivity), div_eq_mul_inv]
  let badAll : Set (M → Fin k) := ⋃ p ∈ (Finset.univ : Finset (Fin n × Fin k)), bad p
  have hbadAll_lt : (P.toOuterMeasure badAll).toReal < 1 := by
    have hunion := Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le P
      (Finset.univ : Finset (Fin n × Fin k)) bad
    have hsum_le : ∑ p : Fin n × Fin k, (P.toOuterMeasure (bad p)).toReal ≤
        ∑ _p : Fin n × Fin k, 2 / ((n * k : ℕ) : ℝ) ^ 4 :=
      Finset.sum_le_sum fun p _ ↦ hexp_val ▸ hbad_le p
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul] at hsum_le
    have hnk2_real : (2 : ℝ) ≤ ((n * k : ℕ) : ℝ) := by exact_mod_cast hnk2
    have hlt1 : ((n * k : ℕ) : ℝ) * (2 / ((n * k : ℕ) : ℝ) ^ 4) < 1 := by
      have hpos : (0 : ℝ) < ((n * k : ℕ) : ℝ) ^ 4 := by positivity
      rw [mul_div_assoc', div_lt_one hpos]
      have hsq : (4 : ℝ) ≤ ((n * k : ℕ) : ℝ) ^ 2 := by nlinarith
      have hcb : (8 : ℝ) ≤ ((n * k : ℕ) : ℝ) ^ 3 := by nlinarith
      nlinarith [show ((n * k : ℕ) : ℝ) ^ 4 = ((n * k : ℕ) : ℝ) * ((n * k : ℕ) : ℝ) ^ 3 by ring]
    have hle_all : (P.toOuterMeasure badAll).toReal ≤
        ((n * k : ℕ) : ℝ) * (2 / ((n * k : ℕ) : ℝ) ^ 4) := by
      exact le_trans hunion (by simpa [Nat.cast_mul] using hsum_le)
    linarith
  have hcompl_pos : 0 < (P.toOuterMeasure badAllᶜ).toReal := by
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl P badAll
    linarith
  obtain ⟨φ, hφ_good, hφ_supp⟩ :=
    (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff P badAllᶜ).mp hcompl_pos
  rw [discrepancy_le_iff]
  refine ⟨φ, (coloringDiscrepancy_le_iff V φ hB_nn).mpr fun i ℓ ℓ' ↦ ?_⟩
  have hnot : ∀ p : Fin n × Fin k,
      ¬ a ≤ |f' p.1 p.2 φ - multilinearExtension (V p.1) (fracColorVec χ p.2)| := fun p hp ↦
    hφ_good (Set.mem_biUnion (Finset.mem_univ p) hp)
  have h1 : |V i (colorClass φ ℓ) - multilinearExtension (V i) (fracColorVec χ ℓ)| < a := by
    have hlt := not_le.mp (hnot (i, ℓ))
    dsimp only [f'] at hlt
    rwa [← colorClass_eq_of_mem_support hχ ℓ hφ_supp] at hlt
  have h2 : |V i (colorClass φ ℓ') - multilinearExtension (V i) (fracColorVec χ ℓ')| < a := by
    have hlt := not_le.mp (hnot (i, ℓ'))
    dsimp only [f'] at hlt
    rwa [← colorClass_eq_of_mem_support hχ ℓ' hφ_supp] at hlt
  rw [← hbal i ℓ ℓ'] at h2
  calc |V i (colorClass φ ℓ) - V i (colorClass φ ℓ')|
      = |(V i (colorClass φ ℓ) - multilinearExtension (V i) (fracColorVec χ ℓ)) -
          (V i (colorClass φ ℓ') - multilinearExtension (V i) (fracColorVec χ ℓ))| := by ring_nf
    _ ≤ |V i (colorClass φ ℓ) - multilinearExtension (V i) (fracColorVec χ ℓ)| +
          |V i (colorClass φ ℓ') - multilinearExtension (V i) (fracColorVec χ ℓ)| :=
        abs_sub _ _
    _ ≤ 2 * a := by linarith

/-! ### 3. Main Non-Additive Discrepancy Theorem (`thm:main` and `thm:mainintro`) -/

private theorem nonIntegral_card_le_two_mul_intervals {m k : ℕ} (hm : 0 < m)
    (P : IntervalPartition k) (ℓ : Fin k) :
    (nonIntegralCoords fun j : Fin m ↦
      (m : ℝ) * intervalMeasure ((j.val : ℝ) / (m : ℝ))
        (((j.val + 1 : ℕ) : ℝ) / (m : ℝ)) (P.bundle ℓ)).card ≤
      2 * P.bundleIntervalCount ℓ := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let S_ℓ : Finset (Fin (P.numCuts + 1)) := Finset.univ.filter fun r ↦ P.assign r = ℓ
  let x : Fin m → ℝ := fun j ↦
    (m : ℝ) * intervalMeasure ((j.val : ℝ) / (m : ℝ))
      (((j.val + 1 : ℕ) : ℝ) / (m : ℝ)) (P.bundle ℓ)
  have hex_end : ∀ j ∈ nonIntegralCoords x,
      ∃ e ∈ S_ℓ ×ˢ ({false, true} : Finset Bool),
        (if e.2 then P.cuts e.1.succ else P.cuts e.1.castSucc) ∈
          Set.Ioo ((j.val : ℝ) / (m : ℝ)) (((j.val + 1 : ℕ) : ℝ) / (m : ℝ)) := by
    intro j hj
    obtain ⟨hx_pos, hx_lt1⟩ := mem_nonIntegralCoords.mp hj
    set a := (j.val : ℝ) / (m : ℝ)
    set b := ((j.val + 1 : ℕ) : ℝ) / (m : ℝ)
    have hab : a < b := by
      dsimp only [a, b]
      rw [div_lt_div_iff_of_pos_right hm_pos]
      push_cast; linarith
    have hba : b - a = 1 / (m : ℝ) := by
      dsimp only [a, b]; push_cast; field_simp; ring
    by_contra hno
    push Not at hno
    have hpiece_cases : ∀ r ∈ S_ℓ,
        intervalMeasure a b (P.piece r) = 0 ∨ Set.Ico a b ⊆ P.piece r := by
      intro r hr
      have hlo_not : P.cuts r.castSucc ∉ Set.Ioo a b :=
        hno (r, false) (Finset.mem_product.mpr ⟨hr, by simp⟩)
      have hhi_not : P.cuts r.succ ∉ Set.Ioo a b :=
        hno (r, true) (Finset.mem_product.mpr ⟨hr, by simp⟩)
      by_cases h1 : P.cuts r.succ ≤ a ∨ b ≤ P.cuts r.castSucc
      · left
        rw [IntervalPartition.piece_eq_Ico, intervalMeasure_Ico]
        rcases h1 with hle | hge
        · have : min (P.cuts r.succ) b ≤ max (P.cuts r.castSucc) a :=
            le_trans (min_le_left _ _) (le_trans hle (le_max_right _ _))
          exact max_eq_left (sub_nonpos.mpr this)
        · have : min (P.cuts r.succ) b ≤ max (P.cuts r.castSucc) a :=
            le_trans (min_le_right _ _) (le_trans hge (le_max_left _ _))
          exact max_eq_left (sub_nonpos.mpr this)
      · right
        push Not at h1
        have hlo_le : P.cuts r.castSucc ≤ a := by
          by_contra hgt
          exact hlo_not ⟨not_le.mp hgt, h1.2⟩
        have hhi_ge : b ≤ P.cuts r.succ := by
          by_contra hlt
          exact hhi_not ⟨h1.1, not_le.mp hlt⟩
        intro y hy
        exact ⟨le_trans hlo_le hy.1, lt_of_lt_of_le hy.2 hhi_ge⟩
    by_cases hcov : ∃ r ∈ S_ℓ, Set.Ico a b ⊆ P.piece r
    · obtain ⟨r, hr, hsub⟩ := hcov
      have hsubB : Set.Ico a b ⊆ P.bundle ℓ := fun y hy ↦
        Set.mem_biUnion hr (hsub hy)
      have hmeas_eq : intervalMeasure a b (P.bundle ℓ) = 1 / (m : ℝ) := by
        rw [intervalMeasure_of_Ico_subset hab.le hsubB, hba]
      have hx1 : x j = 1 := by
        dsimp only [x]
        rw [hmeas_eq]
        field_simp [ne_of_gt hm_pos]
      linarith
    · push Not at hcov
      have hzero : intervalMeasure a b (P.bundle ℓ) = 0 := by
        rw [intervalMeasure_bundle_eq_sum]
        exact Finset.sum_eq_zero fun r hr ↦ (hpiece_cases r hr).resolve_right (hcov r hr)
      have hx0 : x j = 0 := by
        dsimp only [x]; rw [hzero, mul_zero]
      linarith
  let f : Fin m → Fin (P.numCuts + 1) × Bool := fun j ↦
    if hj : j ∈ nonIntegralCoords x then Classical.choose (hex_end j hj)
    else (⟨0, Nat.succ_pos _⟩, false)
  let tgt : Finset (Fin (P.numCuts + 1) × Bool) := S_ℓ ×ˢ ({false, true} : Finset Bool)
  have hmaps : Set.MapsTo f (nonIntegralCoords x : Set (Fin m)) (tgt : Set _) := by
    intro j hj
    have hj' : j ∈ nonIntegralCoords x := Finset.mem_coe.mp hj
    rw [Finset.mem_coe]
    dsimp only [f]
    rw [dite_eq_left hj']
    exact (Classical.choose_spec (hex_end j hj')).1
  have hinj : Set.InjOn f (nonIntegralCoords x : Set (Fin m)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hj₁' : j₁ ∈ nonIntegralCoords x := Finset.mem_coe.mp hj₁
    have hj₂' : j₂ ∈ nonIntegralCoords x := Finset.mem_coe.mp hj₂
    dsimp only [f] at heq
    rw [dite_eq_left hj₁', dite_eq_left hj₂'] at heq
    have hmem1 := (Classical.choose_spec (hex_end j₁ hj₁')).2
    have hmem2 := (Classical.choose_spec (hex_end j₂ hj₂')).2
    rw [heq] at hmem1
    have hlt1 : (j₁.val : ℝ) < ((j₂.val + 1 : ℕ) : ℝ) := by
      have := lt_trans hmem1.1 hmem2.2
      rwa [div_lt_div_iff_of_pos_right hm_pos] at this
    have hlt2 : (j₂.val : ℝ) < ((j₁.val + 1 : ℕ) : ℝ) := by
      have := lt_trans hmem2.1 hmem1.2
      rwa [div_lt_div_iff_of_pos_right hm_pos] at this
    have h1 : j₁.val < j₂.val + 1 := by exact_mod_cast hlt1
    have h2 : j₂.val < j₁.val + 1 := by exact_mod_cast hlt2
    exact Fin.ext (by omega)
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  dsimp only [tgt] at hle
  rw [Finset.card_product] at hle
  have hbool : ({false, true} : Finset Bool).card = 2 := by decide
  rw [hbool, mul_comm] at hle
  exact hle

private theorem nonadditive_discrepancy_fin {m n k : ℕ} (hk : IsPrimePow k)
    (V : Fin n → Valuation (Fin m)) (hV : ∀ i : Fin n, HasBoundedMarginals (V i) 1) :
    discrepancy hk.pos V ≤ 4 * Real.sqrt ((n : ℝ) * Real.log ((n * k : ℕ) : ℝ)) := by
  have hB_nn : 0 ≤ 4 * Real.sqrt ((n : ℝ) * Real.log ((n * k : ℕ) : ℝ)) := by positivity
  by_cases hn0 : n = 0
  · subst hn0
    rw [discrepancy_le_iff]
    refine ⟨fun _ ↦ ⟨0, hk.pos⟩, (coloringDiscrepancy_le_iff V _ hB_nn).mpr fun i ↦ i.elim0⟩
  by_cases hm0 : m = 0
  · subst hm0
    rw [discrepancy_le_iff]
    refine ⟨fun _ ↦ ⟨0, hk.pos⟩, (coloringDiscrepancy_le_iff V _ hB_nn).mpr fun i ℓ ℓ' ↦ ?_⟩
    have hsub : colorClass (fun _ : Fin 0 ↦ (⟨0, hk.pos⟩ : Fin k)) ℓ =
        colorClass (fun _ : Fin 0 ↦ (⟨0, hk.pos⟩ : Fin k)) ℓ' := by
      ext j; exact j.elim0
    rw [hsub, sub_self, abs_zero]
    exact hB_nn
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hk2 : 2 ≤ k := hk.two_le
  let itemVec : Set ℝ → Fin m → ℝ := fun S j ↦
    (m : ℝ) * intervalMeasure ((j.val : ℝ) / (m : ℝ)) (((j.val + 1 : ℕ) : ℝ) / (m : ℝ)) S
  let μ : Fin n → Set ℝ → ℝ := fun i S ↦ multilinearExtension (V i) (itemVec S)
  have hμ : ∀ i : Fin n, IsContinuousIntervalSetFn (μ i) := fun i d J ↦ by
    refine (continuous_multilinearExtension (V i)).comp (continuous_pi fun j ↦ ?_)
    exact continuous_const.mul (isContinuousIntervalSetFn_intervalMeasure _ _ d J)
  obtain ⟨P, _, hP_eq, hP_cnt⟩ := jojic_necklace_splitting hk μ hμ
  let χ : Fin m → Fin k → ℝ := fun j ℓ ↦ itemVec (P.bundle ℓ) j
  have hχ : IsFractionalColoring χ := by
    intro j
    refine ⟨fun ℓ ↦ mul_nonneg (Nat.cast_nonneg m) (intervalMeasure_nonneg _ _ _), ?_⟩
    dsimp only [χ, itemVec]
    rw [← Finset.mul_sum, intervalMeasure_iUnion_bundles, intervalMeasure_Ico]
    have hj0 : (0 : ℝ) ≤ (j.val : ℝ) / (m : ℝ) := by positivity
    have hj1 : ((j.val + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm_rpos]
      exact_mod_cast j.isLt
    have hba : ((j.val + 1 : ℕ) : ℝ) / (m : ℝ) - (j.val : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
      push_cast; field_simp; ring
    rw [min_eq_right hj1, max_eq_right hj0, hba, max_eq_right (by positivity)]
    field_simp [ne_of_gt hm_rpos]
  have hbal : ∀ (i : Fin n) (ℓ ℓ' : Fin k),
      multilinearExtension (V i) (fracColorVec χ ℓ) =
        multilinearExtension (V i) (fracColorVec χ ℓ') :=
    fun i ℓ ℓ' ↦ hP_eq i ℓ ℓ'
  have hfrac : ∀ ℓ : Fin k, (nonIntegralCoords (fracColorVec χ ℓ)).card ≤ 2 * n := by
    intro ℓ
    have h1 := nonIntegral_card_le_two_mul_intervals hm_pos P ℓ
    have h2 : P.bundleIntervalCount ℓ ≤ n := by
      have hdiv_lt : n * (k - 1) / k < n := by
        rw [Nat.div_lt_iff_lt_mul hk.pos]
        have : n * (k - 1) + n = n * k := by
          calc n * (k - 1) + n = n * (k - 1 + 1) := by ring
            _ = n * k := by rw [Nat.sub_add_cancel hk.pos]
        omega
      have := hP_cnt ℓ
      omega
    exact le_trans h1 (Nat.mul_le_mul_left 2 h2)
  have hround := randomized_rounding_discrepancy hk.pos V hV χ hχ hbal hfrac
  refine le_trans hround ?_
  have heq : 2 * Real.sqrt (2 * ((2 * n : ℕ) : ℝ) * Real.log ((n * k : ℕ) : ℝ)) =
      4 * Real.sqrt ((n : ℝ) * Real.log ((n * k : ℕ) : ℝ)) := by
    have hmul : 2 * ((2 * n : ℕ) : ℝ) * Real.log ((n * k : ℕ) : ℝ) =
        4 * ((n : ℝ) * Real.log ((n * k : ℕ) : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; ring
    rw [hmul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  exact le_of_eq heq

/-- **Main theorem: non-additive multi-color discrepancy** (`thm:main`, `main.tex:273-278`):
for any prime power `k` and `n` valuations with marginals bounded by `1`,
`disc(V, k) ≤ 4 * √(n * log(n * k))`. -/
theorem nonadditive_discrepancy {M : Type*} [Fintype M] [DecidableEq M]
    {n k : ℕ} (hk : IsPrimePow k)
    (V : Fin n → Valuation M) (hV : ∀ i : Fin n, HasBoundedMarginals (V i) 1) :
    discrepancy hk.pos V ≤ 4 * Real.sqrt ((n : ℝ) * Real.log ((n * k : ℕ) : ℝ)) := by
  let e : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
  let V' : Fin n → Valuation (Fin (Fintype.card M)) :=
    fun i S ↦ V i (S.map e.symm.toEmbedding)
  have hV' : ∀ i : Fin n, HasBoundedMarginals (V' i) 1 := by
    intro i S j
    dsimp only [V']
    by_cases hj : j ∈ S
    · rw [Finset.insert_eq_of_mem hj, sub_self, abs_zero]; norm_num
    · have hmap : (insert j S).map e.symm.toEmbedding =
          insert (e.symm j) (S.map e.symm.toEmbedding) := by
        ext x; simp
      rw [hmap]
      exact hV i (S.map e.symm.toEmbedding) (e.symm j)
  have hfin := nonadditive_discrepancy_fin hk V' hV'
  obtain ⟨χ', hχ'⟩ := (discrepancy_le_iff hk.pos V').mp hfin
  rw [discrepancy_le_iff]
  refine ⟨fun x ↦ χ' (e x), ?_⟩
  have hcd_le : coloringDiscrepancy V (fun x ↦ χ' (e x)) ≤ coloringDiscrepancy V' χ' := by
    have hcls : ∀ ℓ : Fin k,
        (colorClass χ' ℓ).map e.symm.toEmbedding = colorClass (fun x ↦ χ' (e x)) ℓ := by
      intro ℓ
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_colorClass]
      constructor
      · rintro ⟨j, hj, rfl⟩; simpa using hj
      · intro hx; exact ⟨e x, hx, e.symm_apply_apply x⟩
    refine (coloringDiscrepancy_le_iff V _ (coloringDiscrepancy_nonneg V' χ')).mpr fun i ℓ ℓ' ↦ ?_
    have h := abs_sub_le_coloringDiscrepancy V' χ' i ℓ ℓ'
    dsimp only [V'] at h
    rwa [hcls ℓ, hcls ℓ'] at h
  exact le_trans hcd_le hχ'

/-- **Rescaled non-additive multi-color discrepancy** (`main.tex:274` footnote): if all marginals
are bounded by `L ≥ 0`, then `disc(V, k) ≤ 4 * L * √(n * log(n * k))`. -/
theorem nonadditive_discrepancy_scaled {M : Type*} [Fintype M] [DecidableEq M]
    {n k : ℕ} (hk : IsPrimePow k) {L : ℝ} (hL : 0 ≤ L)
    (V : Fin n → Valuation M) (hV : ∀ i : Fin n, HasBoundedMarginals (V i) L) :
    discrepancy hk.pos V ≤ 4 * L * Real.sqrt ((n : ℝ) * Real.log ((n * k : ℕ) : ℝ)) := by
  by_cases hL0 : L = 0
  · subst hL0
    rw [discrepancy_le_iff]
    let χ₀ : M → Fin k := fun _ ↦ ⟨0, hk.pos⟩
    refine ⟨χ₀, (coloringDiscrepancy_le_iff V χ₀ (by simp)).mpr fun i ℓ ℓ' ↦ ?_⟩
    have hle := (hV i).abs_sub_le_card_symmDiff (colorClass χ₀ ℓ) (colorClass χ₀ ℓ')
    simp only [zero_mul] at hle
    simpa using hle
  have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
  let V' : Fin n → Valuation M := fun i S ↦ L⁻¹ * V i S
  have hV' : ∀ i : Fin n, HasBoundedMarginals (V' i) 1 := fun i ↦ by
    have h := (hV i).smul L⁻¹
    rwa [abs_of_pos (inv_pos.mpr hLpos), inv_mul_cancel₀ (ne_of_gt hLpos)] at h
  have hmain := nonadditive_discrepancy hk V' hV'
  obtain ⟨χ, hχ⟩ := (discrepancy_le_iff hk.pos V').mp hmain
  rw [discrepancy_le_iff]
  refine ⟨χ, (coloringDiscrepancy_le_iff V χ (by positivity)).mpr fun i ℓ ℓ' ↦ ?_⟩
  have h1 := le_trans (abs_sub_le_coloringDiscrepancy V' χ i ℓ ℓ') hχ
  have h2 : |V i (colorClass χ ℓ) - V i (colorClass χ ℓ')| =
      L * |V' i (colorClass χ ℓ) - V' i (colorClass χ ℓ')| := by
    dsimp only [V']
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hLpos), ← mul_assoc,
      mul_inv_cancel₀ (ne_of_gt hLpos), one_mul]
  rw [h2]
  calc L * |V' i (colorClass χ ℓ) - V' i (colorClass χ ℓ')|
      ≤ L * (4 * Real.sqrt ((n : ℝ) * Real.log ((n * k : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 hL
    _ = 4 * L * Real.sqrt ((n : ℝ) * Real.log ((n * k : ℕ) : ℝ)) := by ring

/-- **Informal-introduction statement of the main theorem** (`thm:mainintro`, `main.tex:90-96`):
for any prime power `k` and `n` valuations with marginals bounded by `1`,
`disc(V, k) ≤ 4 * √(n * log(n * k))`. -/
theorem main_intro_discrepancy {M : Type*} [Fintype M] [DecidableEq M]
    {n k : ℕ} (hk : IsPrimePow k)
    (V : Fin n → Valuation M) (hV : ∀ i : Fin n, HasBoundedMarginals (V i) 1) :
    discrepancy hk.pos V ≤ 4 * Real.sqrt ((n : ℝ) * Real.log ((n * k : ℕ) : ℝ)) :=
  nonadditive_discrepancy hk V hV

end Papers.arxiv_2509_16802
