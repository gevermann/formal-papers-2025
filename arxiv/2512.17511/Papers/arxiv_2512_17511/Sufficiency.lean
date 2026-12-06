module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francois Dufour, Tomas Prieto-Rumeau,
   "Absorbing Markov Decision Processes: Geometric Properties and Sufficiency of Finite Mixtures
   of Deterministic Policies", arXiv:2512.17511v2, https://arxiv.org/abs/2512.17511. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17511.ChatteringSufficiency
public import Papers.arxiv_2512_17511.ExtremeOccupancy
public import Papers.arxiv_2512_17511.OccupancyGeometry
public import Papers.arxiv_2512_17511.RestrictedExtreme

import Papers.arxiv_2512_17511.FiniteDimFace
import Mathlib.Tactic.Module

/-!
# Sufficiency of Finite Mixtures of Deterministic Stationary Policies

This module formalizes Section 4 of Dufour–Prieto-Rumeau 2025
(`arXiv:2512.17511`):
- `lissage` (Lemma 4.1): smoothing of a chattering stationary policy
  `Φ ∈ ℂ_p` (`p ≥ 1`) to an equivalent chattering policy `Φ* ∈ ℂ_p` with strictly positive
  weights everywhere;
- `isLinearlyClosed_signedOccupancySet`: linear closedness of `𝒪` in `SignedMeasure (X × A)`;
- `finite_face_equivalence_part1` (Theorem 4.3, item 1):
  if `dim(ℱ(μ)) ≤ p`, then `μ ∈ 𝒪_{𝔽_{p+1}}`;
- `main_theorem` (Theorem 4.4): `ℛ(𝔽_{d+1}) = ℛ(Π)` for uniformly
  `Δ`-absorbing models;
- `d_sigma_sufficiency` (Theorem 4.2): `ℛ(𝔽) = ℛ(Π)` for uniformly
  `Δ`-absorbing models;
- `optimal_order_upper_bound` & `optimal_order_min_upper_bound` (Proposition 4.5, upper bound,
  rank-nullity decomposition, and existence of a finite-dimensional minimizer `μ* ∈ 𝒪(r, α)`
  with `p* ≤ d`): if `μ ∈ 𝒪(r, α)` has finite-dimensional `𝒱(μ)` of dimension `p`, then
  `dim(𝒱(μ)) = dim(ker(ℛ_μ)) + dim(im(ℛ_μ))` and there exists `γ ∈ 𝔽_{p+1}` achieving
  `ℛ(γ) = α`; moreover, for every `α ∈ ℛ(Π)` there exists a finite-dimensional minimizer
  `μ* ∈ 𝒪(r, α)` with `p* = min dim(𝒱(μ)) ≤ d`.

## Main declarations

- `Papers.arxiv_2512_17511.lissage`: Lemma 4.1 strictly positive smoothing of chattering policies.
- `Papers.arxiv_2512_17511.d_sigma_sufficiency`: Theorem 4.2 (`ℛ(𝔽) = ℛ(Π)`).
- `Papers.arxiv_2512_17511.finite_face_equivalence_part1`: Theorem 4.3(1).
- `Papers.arxiv_2512_17511.main_theorem`: Theorem 4.4 (`ℛ(𝔽_{d+1}) = ℛ(Π)`).
- `Papers.arxiv_2512_17511.optimal_order_upper_bound`: Proposition 4.5 upper bound and
  rank-nullity formula.
- `Papers.arxiv_2512_17511.optimal_order_min_upper_bound`: Proposition 4.5 unconditional
  existence and `p* ≤ d` bound for arbitrary `α ∈ ℛ(Π)`.

## Source correspondence

- Section 4: full formalization of valid statements;
  item 2 of Theorem 4.3 and equality in Proposition 4.5 are refuted by a 3-state, 2-action,
  2-criterion counterexample in `Counterexample.lean` (see `README.md`).

## Formalization Notes

See `Counterexample.lean` and `README.md` for the counterexample to
Theorem 4.3(2) and the equality claim in Proposition 4.5.
-/

public section

open AffineSubspace MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2512_17511

section Smoothing

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
  [BorelSpace A] [CompactSpace A] {d : ℕ}

/-- **Lemma 4.1**: every chattering stationary policy `Φ ∈ ℂ_p` (`p ≥ 1`)
admits an equivalent chattering stationary policy `Φ* ∈ ℂ_p` inducing the exact same kernel
`Φ*.kernel = Φ.kernel` with strictly positive weights `Φ*.weights x i > 0` (and hence
`Φ*.kernel x {(Φ*.selectors i).selector x} > 0`) for every `x ∈ X` and `i : Fin p`. -/
theorem lissage (M : AbsorbingMDP X A d) {p : ℕ} (hp : 0 < p) (Φ : ChatteringPolicy M p) :
    ∃ Φ' : ChatteringPolicy M p,
      Φ'.kernel = Φ.kernel ∧
      ∀ (x : X) (i : Fin p),
        0 < Φ'.weights x i ∧ 0 < Φ'.kernel x {(Φ'.selectors i).selector x} := by
  classical
  have _ : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  let Z : X → Finset (Fin p) := fun x ↦ Finset.univ.filter (fun k : Fin p ↦ Φ.weights x k = 0)
  let S : X → Finset (Fin p) := fun x ↦ Finset.univ.filter (fun j : Fin p ↦ 0 < Φ.weights x j)
  have hS_ne : ∀ x : X, (S x).Nonempty := by
    intro x
    have hsum1 : ∑ j : Fin p, Φ.weights x j = 1 := (Φ.weights_mem_simplex x).2
    have hex : ∃ j ∈ Finset.univ, Φ.weights x j ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : ∑ j : Fin p, Φ.weights x j = 0 := Finset.sum_eq_zero hall
      linarith
    obtain ⟨j, _, hj_ne⟩ := hex
    have hj_pos : 0 < Φ.weights x j := lt_of_le_of_ne ((Φ.weights_mem_simplex x).1 j) hj_ne.symm
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_pos⟩⟩
  let τ : X → Fin p := fun x ↦ (S x).min' (hS_ne x)
  have hτ_pos : ∀ x : X, 0 < Φ.weights x (τ x) := fun x ↦
    (Finset.mem_filter.mp ((S x).min'_mem (hS_ne x))).2
  have hτ_le : ∀ (x : X) (j : Fin p), 0 < Φ.weights x j → τ x ≤ j := fun x j hj ↦
    Finset.min'_le (S x) j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  have hτ_notMem_Z : ∀ x : X, τ x ∉ Z x := by
    intro x hmem
    have hz : Φ.weights x (τ x) = 0 := (Finset.mem_filter.mp hmem).2
    linarith [hτ_pos x]
  have hτ_eq_iff : ∀ (x : X) (k : Fin p),
      τ x = k ↔ 0 < Φ.weights x k ∧ ∀ j : Fin p, j < k → Φ.weights x j ≤ 0 := by
    intro x k
    constructor
    · rintro rfl
      refine ⟨hτ_pos x, fun j hj ↦ ?_⟩
      by_contra hpos
      push Not at hpos
      exact not_lt_of_ge (hτ_le x j hpos) hj
    · rintro ⟨hk_pos, hlt⟩
      refine le_antisymm (hτ_le x k hk_pos) ?_
      by_contra hnot
      push Not at hnot
      have hle0 := hlt (τ x) hnot
      linarith [hτ_pos x]
  have hτ_pre : ∀ k : Fin p, MeasurableSet {x : X | τ x = k} := by
    intro k
    have heq : {x : X | τ x = k} =
        {x : X | 0 < Φ.weights x k} ∩
          ⋂ (j : Fin p) (_hj : j < k), {x : X | Φ.weights x j ≤ 0} := by
      ext x
      simp only [mem_ofPred_eq, hτ_eq_iff, mem_inter_iff, mem_iInter]
    rw [heq]
    refine (measurableSet_Ioi.preimage
      ((measurable_pi_apply k).comp Φ.measurable_weights)).inter ?_
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_Iic.preimage ((measurable_pi_apply j).comp Φ.measurable_weights)
  have hZ_pre : ∀ i : Fin p, MeasurableSet {x : X | i ∈ Z x} := by
    intro i
    have heq : {x : X | i ∈ Z x} = {x : X | Φ.weights x i = 0} := by
      ext x; simp [Z]
    rw [heq]
    exact (measurableSet_singleton 0).preimage ((measurable_pi_apply i).comp Φ.measurable_weights)
  let sel' : Fin p → DeterministicPolicy M := fun i ↦
    { selector := fun x ↦ if i ∈ Z x then (Φ.selectors (τ x)).selector x
        else (Φ.selectors i).selector x
      measurable := by
        refine fun B hB ↦ ?_
        have heq : (fun x ↦ if i ∈ Z x then (Φ.selectors (τ x)).selector x
              else (Φ.selectors i).selector x) ⁻¹' B =
            ({x | i ∈ Z x} ∩
              ⋃ k : Fin p, ({x | τ x = k} ∩ (Φ.selectors k).selector ⁻¹' B)) ∪
            ({x | i ∈ Z x}ᶜ ∩ (Φ.selectors i).selector ⁻¹' B) := by
          ext x
          simp only [mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq, mem_iUnion,
            mem_compl_iff]
          by_cases hz : i ∈ Z x
          · simp only [hz, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
            exact ⟨fun hx ↦ ⟨τ x, rfl, hx⟩, fun ⟨k, hk, hx⟩ ↦ hk ▸ hx⟩
          · simp [hz]
        rw [heq]
        refine ((hZ_pre i).inter (MeasurableSet.iUnion fun k ↦
          (hτ_pre k).inter ((Φ.selectors k).measurable hB))).union ?_
        exact (hZ_pre i).compl.inter ((Φ.selectors i).measurable hB)
      admissible := by
        intro x
        split_ifs
        · exact (Φ.selectors (τ x)).admissible x
        · exact (Φ.selectors i).admissible x }
  let w' : X → (Fin p → ℝ) := fun x i ↦
    if i ∈ Z x ∨ i = τ x then Φ.weights x (τ x) / ((Z x).card + 1 : ℝ)
    else Φ.weights x i
  have hw'_meas : Measurable w' := by
    refine Measurable.of_eval fun i B hB ↦ ?_
    have heq : (fun x ↦ w' x i) ⁻¹' B =
        (({x | i ∈ Z x} ∪ {x | τ x = i}) ∩
          ⋃ k : Fin p, ({x | τ x = k} ∩
            (fun x ↦ Φ.weights x k / ((Z x).card + 1 : ℝ)) ⁻¹' B)) ∪
        (({x | i ∈ Z x} ∪ {x | τ x = i})ᶜ ∩
          (fun x ↦ Φ.weights x i) ⁻¹' B) := by
      ext x
      simp only [w', mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq, mem_iUnion,
        mem_compl_iff]
      by_cases hcond : i ∈ Z x ∨ i = τ x
      · have hcond' : i ∈ Z x ∨ τ x = i := hcond.imp id Eq.symm
        simp only [hcond, ↓reduceIte, hcond', true_and, not_true_eq_false, false_and, or_false]
        exact ⟨fun hx ↦ ⟨τ x, rfl, hx⟩, fun ⟨k, hk, hx⟩ ↦ hk ▸ hx⟩
      · have hcond' : ¬ (i ∈ Z x ∨ τ x = i) := fun h ↦ hcond (h.imp id Eq.symm)
        simp [hcond, hcond']
    have hcard_meas : Measurable (fun x : X ↦ ((Z x).card : ℝ)) := by
      have heq_card : (fun x : X ↦ ((Z x).card : ℝ)) =
          fun x : X ↦ ∑ j : Fin p, if j ∈ Z x then (1 : ℝ) else 0 := by
        ext x
        simp
      rw [heq_card]
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      exact Measurable.ite (hZ_pre j) measurable_const measurable_const
    rw [heq]
    refine (((hZ_pre i).union (hτ_pre i)).inter (MeasurableSet.iUnion fun k ↦ ?_)).union ?_
    · refine (hτ_pre k).inter ?_
      have hk_meas : Measurable (fun x : X ↦ Φ.weights x k / ((Z x).card + 1 : ℝ)) :=
        ((measurable_pi_apply k).comp Φ.measurable_weights).div (hcard_meas.add measurable_const)
      exact hk_meas hB
    · exact ((hZ_pre i).union (hτ_pre i)).compl.inter
        (((measurable_pi_apply i).comp Φ.measurable_weights) hB)
  have hw'_pos : ∀ (x : X) (i : Fin p), 0 < w' x i := by
    intro x i
    dsimp [w']
    split_ifs with hcond
    · exact div_pos (hτ_pos x) (by positivity)
    · push Not at hcond
      have hne0 : Φ.weights x i ≠ 0 := fun hz ↦
        hcond.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz⟩)
      exact lt_of_le_of_ne ((Φ.weights_mem_simplex x).1 i) hne0.symm
  have hw'_simplex : ∀ x : X, IsSimplexWeight (w' x) := by
    intro x
    refine ⟨fun i ↦ (hw'_pos x i).le, ?_⟩
    let U : Finset (Fin p) := insert (τ x) (Z x)
    have hU_card : (U.card : ℝ) = (Z x).card + 1 := by
      rw [Finset.card_insert_of_notMem (hτ_notMem_Z x), Nat.cast_add, Nat.cast_one]
    have hU_ne : (U.card : ℝ) ≠ 0 := by rw [hU_card]; positivity
    have hsplit_w' := Finset.sum_sdiff (Finset.subset_univ U) (f := fun i ↦ w' x i)
    have hsplit_w := Finset.sum_sdiff (Finset.subset_univ U) (f := fun i ↦ Φ.weights x i)
    have h_on_U_w' : ∑ i ∈ U, w' x i = Φ.weights x (τ x) := by
      have hterm : ∀ i ∈ U, w' x i = Φ.weights x (τ x) / ((Z x).card + 1 : ℝ) := by
        intro i hi
        have hcond : i ∈ Z x ∨ i = τ x := by
          rcases Finset.mem_insert.mp hi with rfl | hz
          · exact Or.inr rfl
          · exact Or.inl hz
        simp [w', hcond]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← hU_card,
        mul_div_cancel₀ _ hU_ne]
    have h_on_U_w : ∑ i ∈ U, Φ.weights x i = Φ.weights x (τ x) := by
      dsimp [U]
      rw [Finset.sum_insert (hτ_notMem_Z x)]
      have hz_sum : ∑ i ∈ Z x, Φ.weights x i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ (Finset.mem_filter.mp hi).2
      linarith
    have h_off_U : ∑ i ∈ Finset.univ \ U, w' x i = ∑ i ∈ Finset.univ \ U, Φ.weights x i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hnotU : i ∉ U := (Finset.mem_sdiff.mp hi).2
      have hcond : ¬ (i ∈ Z x ∨ i = τ x) := by
        rintro (hz | rfl)
        · exact hnotU (Finset.mem_insert_of_mem hz)
        · exact hnotU (Finset.mem_insert_self _ _)
      simp [w', hcond]
    linarith [(Φ.weights_mem_simplex x).2]
  let Φ' : ChatteringPolicy M p :=
    { selectors := sel'
      weights := w'
      measurable_weights := hw'_meas
      weights_mem_simplex := hw'_simplex }
  refine ⟨Φ', ?_, fun x i ↦ ⟨hw'_pos x i, ?_⟩⟩
  · ext x s hs
    simp only [ChatteringPolicy.kernel_def, sum_apply,
      smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Φ']
    let U : Finset (Fin p) := insert (τ x) (Z x)
    have hU_card : (U.card : ℝ) = (Z x).card + 1 := by
      rw [Finset.card_insert_of_notMem (hτ_notMem_Z x), Nat.cast_add, Nat.cast_one]
    have hU_ne : (U.card : ℝ) ≠ 0 := by rw [hU_card]; positivity
    have hsplit1 := Finset.sum_sdiff (Finset.subset_univ U)
      (f := fun i ↦ ENNReal.ofReal (w' x i) * s.indicator 1 ((sel' i).selector x))
    have hsplit2 := Finset.sum_sdiff (Finset.subset_univ U)
      (f := fun i ↦ ENNReal.ofReal (Φ.weights x i) * s.indicator 1 ((Φ.selectors i).selector x))
    have h_on_U1 :
        ∑ i ∈ U, ENNReal.ofReal (w' x i) * s.indicator 1 ((sel' i).selector x) =
          ENNReal.ofReal (Φ.weights x (τ x)) * s.indicator 1 ((Φ.selectors (τ x)).selector x) := by
      have hterm : ∀ i ∈ U,
          ENNReal.ofReal (w' x i) * s.indicator 1 ((sel' i).selector x) =
            ENNReal.ofReal (Φ.weights x (τ x) / ((Z x).card + 1 : ℝ)) *
              s.indicator 1 ((Φ.selectors (τ x)).selector x) := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hz
        · have hnotZ : τ x ∉ Z x := hτ_notMem_Z x
          simp [w', sel', hnotZ]
        · simp [w', sel', hz]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← hU_card,
        mul_div_cancel₀ _ hU_ne]
    have h_on_U2 :
        ∑ i ∈ U, ENNReal.ofReal (Φ.weights x i) * s.indicator 1 ((Φ.selectors i).selector x) =
          ENNReal.ofReal (Φ.weights x (τ x)) * s.indicator 1 ((Φ.selectors (τ x)).selector x) := by
      dsimp [U]
      rw [Finset.sum_insert (hτ_notMem_Z x)]
      have hz_sum :
          ∑ i ∈ Z x, ENNReal.ofReal (Φ.weights x i) * s.indicator 1 ((Φ.selectors i).selector x) =
            0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hz : Φ.weights x i = 0 := (Finset.mem_filter.mp hi).2
          simp [hz]
      rw [hz_sum, add_zero]
    have h_off_U :
        ∑ i ∈ Finset.univ \ U, ENNReal.ofReal (w' x i) * s.indicator 1 ((sel' i).selector x) =
          ∑ i ∈ Finset.univ \ U,
            ENNReal.ofReal (Φ.weights x i) * s.indicator 1 ((Φ.selectors i).selector x) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hnotU : i ∉ U := (Finset.mem_sdiff.mp hi).2
      have hnotZ : i ∉ Z x := fun hz ↦ hnotU (Finset.mem_insert_of_mem hz)
      have hne_τ : i ≠ τ x := fun h ↦ hnotU (h ▸ Finset.mem_insert_self _ _)
      simp [w', sel', hnotZ, hne_τ]
    rw [← hsplit1, ← hsplit2, h_on_U1, h_on_U2, h_off_U]
  · simp only [ChatteringPolicy.kernel_def, sum_apply,
      smul_apply, smul_eq_mul, Φ']
    have hterm_pos :
        0 < ENNReal.ofReal (w' x i) *
          Measure.dirac ((sel' i).selector x) {(sel' i).selector x} := by
      rw [Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one]
      exact ENNReal.ofReal_pos.mpr (hw'_pos x i)
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun j : Fin p ↦
        ENNReal.ofReal (w' x j) * Measure.dirac ((sel' j).selector x) {(sel' i).selector x})
        (fun j _ ↦ bot_le) (Finset.mem_univ i))

end Smoothing

section LinearClosedOccupancy

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
  [BorelSpace A] [CompactSpace A] {d : ℕ}

private lemma mem_signedOccupancy_of_char_of_dom [StandardBorelSpace A]
    {M : AbsorbingMDP X A d} (hM : IsAbsorbing M)
    {μ ν : SignedMeasure (X × A)} (hμ : μ ∈ signedOccupancySet hM)
    (hνC : ν ∈ characteristicSet M) {c : ℝ} (_hc : 0 < c) (hle : ν ≤ c • μ) :
    ν ∈ signedOccupancySet hM := by
  obtain ⟨π₀, rfl⟩ := hμ
  let _ : IsFiniteMeasure (occupancyMeasure M π₀) := isFiniteMeasure_occupancyMeasure hM π₀
  have hac : ν.toJordanDecomposition.posPart ≪ occupancyMeasure M π₀ := by
    refine Measure.AbsolutelyContinuous.mk fun Γ hΓ h0 ↦ ?_
    have hleΓ := (VectorMeasure.le_iff.mp hle) Γ hΓ
    have hν_signed : ν.toJordanDecomposition.posPart.toSignedMeasure = ν :=
      toSignedMeasure_posPart_eq_of_nonneg hνC.1
    have hev := congrArg (fun ζ : SignedMeasure (X × A) ↦ ζ Γ) hν_signed
    simp only [Measure.toSignedMeasure_apply, hΓ, ↓reduceIte, Measure.real_def,
      smul_apply, smul_eq_mul, h0, ENNReal.toReal_zero, mul_zero] at hev hleΓ
    have hnn : 0 ≤ (ν.toJordanDecomposition.posPart Γ).toReal := ENNReal.toReal_nonneg
    have hzero : (ν.toJordanDecomposition.posPart Γ).toReal = 0 := by linarith
    exact ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right (measure_ne_top _ _)
  obtain ⟨φ, hφ⟩ :=
    mem_occupancySet_of_mem_characteristicSet_of_absolutelyContinuous hM hνC π₀ hac
  exact ⟨φ.toPolicy, hφ⟩

/-- For a `Δ`-absorbing control model `M`, the convex occupancy set `signedOccupancySet hM` (`𝒪`)
is linearly closed in `SignedMeasure (X × A)`. -/
theorem isLinearlyClosed_signedOccupancySet [StandardBorelSpace A]
    {M : AbsorbingMDP X A d} (hM : IsAbsorbing M) :
    Set.IsLinearlyClosed (signedOccupancySet hM) := by
  classical
  rw [Set.isLinearlyClosed_iff]
  intro ν₀ ν₁
  let S : Set ℝ := {t : ℝ | ν₀ + t • ν₁ ∈ signedOccupancySet hM}
  change IsClosed S
  by_cases hsub : S.Subsingleton
  · exact hsub.isClosed
  · rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hsub
    rw [← closure_eq_iff_isClosed]
    refine Subset.antisymm (fun t ht ↦ ?_) subset_closure
    have hSC : S ⊆ {s : ℝ | ν₀ + s • ν₁ ∈ characteristicSet M} := by
      rintro s ⟨π, hπ⟩
      change ν₀ + s • ν₁ ∈ characteristicSet M
      rw [← hπ]
      exact occupancyMeasure_mem_characteristicSet hM π
    have htC : ν₀ + t • ν₁ ∈ characteristicSet M :=
      (Set.isLinearlyClosed_iff.mp
        (isLinearlyClosed_characteristicSet M) ν₀ ν₁).closure_subset_iff.mpr hSC ht
    let μ_mid : SignedMeasure (X × A) :=
      (1 / 2 : ℝ) • (ν₀ + t₁ • ν₁) + (1 / 2 : ℝ) • (ν₀ + t₂ • ν₁)
    have hmidO : μ_mid ∈ signedOccupancySet hM :=
      convex_signedOccupancySet hM ht₁ ht₂ (by norm_num) (by norm_num) (by norm_num)
    have hmid_nn : 0 ≤ μ_mid := signedOccupancy_nonneg hmidO
    let a : ℝ := (t₂ - t) / (t₂ - t₁)
    let b : ℝ := (t - t₁) / (t₂ - t₁)
    have hdiff : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    have hab : a + b = 1 := by
      dsimp [a, b]
      field_simp [hdiff]
      ring
    have haff : ν₀ + t • ν₁ = a • (ν₀ + t₁ • ν₁) + b • (ν₀ + t₂ • ν₁) := by
      have ht_comb : t = a * t₁ + b * t₂ := by
        dsimp [a, b]
        field_simp [hdiff]
        ring
      calc
        ν₀ + t • ν₁ = (a + b) • ν₀ + (a * t₁ + b * t₂) • ν₁ := by rw [hab, one_smul, ht_comb]
        _ = a • (ν₀ + t₁ • ν₁) + b • (ν₀ + t₂ • ν₁) := by module
    let c : ℝ := 2 * (|a| + |b|) + 1
    have hc : 0 < c := by positivity
    have hle : ν₀ + t • ν₁ ≤ c • μ_mid := by
      rw [VectorMeasure.le_iff]
      intro s hs
      have h1_nn : 0 ≤ (ν₀ + t₁ • ν₁) s :=
        (VectorMeasure.le_iff.mp (signedOccupancy_nonneg (hM := hM) ht₁)) s hs
      have h2_nn : 0 ≤ (ν₀ + t₂ • ν₁) s :=
        (VectorMeasure.le_iff.mp (signedOccupancy_nonneg (hM := hM) ht₂)) s hs
      have hmid_s := (VectorMeasure.le_iff.mp hmid_nn) s hs
      have hev := congrArg (fun ξ : SignedMeasure (X × A) ↦ ξ s) haff
      simp only [zero_apply, add_apply, smul_apply, smul_eq_mul, μ_mid, c]
        at h1_nn h2_nn hmid_s hev ⊢
      have ha_le : a * (ν₀ s + t₁ * ν₁ s) ≤ |a| * (ν₀ s + t₁ * ν₁ s) :=
        mul_le_mul_of_nonneg_right (le_abs_self a) h1_nn
      have hb_le : b * (ν₀ s + t₂ * ν₁ s) ≤ |b| * (ν₀ s + t₂ * ν₁ s) :=
        mul_le_mul_of_nonneg_right (le_abs_self b) h2_nn
      nlinarith [abs_nonneg a, abs_nonneg b]
    exact mem_signedOccupancy_of_char_of_dom hM hmidO htC hc hle

end LinearClosedOccupancy

section MainTheorems

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
  [BorelSpace A] [CompactSpace A] {d : ℕ}

private lemma mem_signedFiniteMixtureOfOrder_of_le [StandardBorelSpace A]
    {M : AbsorbingMDP X A d} (hM : IsAbsorbing M) {m n : ℕ} (hmn : m ≤ n) (hn : 0 < n)
    {w : Fin m → ℝ} {φ : Fin m → DeterministicPolicy M}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    (∑ i : Fin m, w i • signedOccupancyOf hM (φ i).toPolicy) ∈
      signedFiniteMixtureOfOrderOccupancySet hM n := by
  classical
  have hm_pos : 0 < m := by
    by_contra hm0
    rw [not_lt, Nat.le_zero] at hm0
    subst hm0
    simp at hw1
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
  let i₀ : Fin m := ⟨0, hm_pos⟩
  let w' : Fin n → ℝ := fun j ↦ if h : j.1 < m then w ⟨j.1, h⟩ else 0
  let φ' : Fin n → DeterministicPolicy M := fun j ↦ if h : j.1 < m then φ ⟨j.1, h⟩ else φ i₀
  let idxSet : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.1 < m)
  have hw'_simplex : IsSimplexWeight w' := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · dsimp [w']
      split_ifs with h
      · exact hw0 _
      · exact le_rfl
    · have hfilt : ∑ j : Fin n, w' j = ∑ j ∈ idxSet, w' j :=
        (Finset.sum_filter_of_ne fun j _ hne ↦ by
          by_contra hge
          simp [w', hge] at hne).symm
      have hsum_eq : ∑ j ∈ idxSet, w' j = ∑ i : Fin m, w i := by
        refine Finset.sum_bij'
          (fun (j : Fin n) (hj : j ∈ idxSet) ↦
            (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m))
          (fun (i : Fin m) _ ↦ (⟨i.1, lt_of_lt_of_le i.2 hmn⟩ : Fin n))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun j _ ↦ Fin.ext rfl)
          (fun i _ ↦ Fin.ext rfl)
          (fun j hj ↦ ?_)
        simp [w', (Finset.mem_filter.mp hj).2]
      rw [hfilt, hsum_eq, hw1]
  have hcomb_eq : ∑ j : Fin n, w' j • signedOccupancyOf hM (φ' j).toPolicy =
      ∑ i : Fin m, w i • signedOccupancyOf hM (φ i).toPolicy := by
    have hfilt : ∑ j : Fin n, w' j • signedOccupancyOf hM (φ' j).toPolicy =
        ∑ j ∈ idxSet, w' j • signedOccupancyOf hM (φ' j).toPolicy :=
      (Finset.sum_filter_of_ne fun j _ hne ↦ by
        by_contra hge
        simp [w', hge] at hne).symm
    rw [hfilt]
    refine Finset.sum_bij'
      (fun (j : Fin n) (hj : j ∈ idxSet) ↦
        (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m))
      (fun (i : Fin m) _ ↦ (⟨i.1, lt_of_lt_of_le i.2 hmn⟩ : Fin n))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun j _ ↦ Fin.ext rfl)
      (fun i _ ↦ Fin.ext rfl)
      (fun j hj ↦ ?_)
    simp [w', φ', (Finset.mem_filter.mp hj).2]
  have hmem_hull : (∑ j : Fin n, w' j • signedOccupancyOf hM (φ' j).toPolicy) ∈
      convexHull ℝ (signedDetOccupancySet hM) := by
    have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hdet : ∀ j : Fin n,
        signedOccupancyOf hM (φ' j).toPolicy ∈ signedDetOccupancySet hM :=
      fun j ↦ ⟨φ' j, rfl⟩
    have hcenter := Finset.centerMass_mem_convexHull Finset.univ
      (fun j _ ↦ hw'_simplex.1 j) (by rw [hw'_simplex.2]; exact zero_lt_one)
      (fun j _ ↦ hdet j)
    simpa [Finset.centerMass, hw'_simplex.2] using hcenter
  have hmem_O : (∑ j : Fin n, w' j • signedOccupancyOf hM (φ' j).toPolicy) ∈
      signedOccupancySet hM := by
    rw [← (convex_signedOccupancySet hM).convexHull_eq]
    refine convexHull_mono ?_ hmem_hull
    rintro _ ⟨ψ, rfl⟩
    exact ⟨ψ.toPolicy, rfl⟩
  obtain ⟨π, hπ⟩ := hmem_O
  obtain ⟨_, ⟨γ, rfl⟩, hγ_eq⟩ := (occupancySet_eq_stationary hM).symm.subset ⟨π, rfl⟩
  have hγ_signed : signedOccupancyOf hM γ.toPolicy =
      ∑ j : Fin n, w' j • signedOccupancyOf hM (φ' j).toPolicy := by
    have h1 : signedOccupancyOf hM γ.toPolicy = signedOccupancyOf hM π := by
      let _ : IsFiniteMeasure (occupancyMeasure M γ.toPolicy) :=
        isFiniteMeasure_occupancyMeasure hM γ.toPolicy
      let _ : IsFiniteMeasure (occupancyMeasure M π) := isFiniteMeasure_occupancyMeasure hM π
      rw [signedOccupancyOf_def, signedOccupancyOf_def]
      simp only [hγ_eq]
    exact h1.trans hπ
  exact ⟨γ, ⟨w', φ', hw'_simplex, hγ_signed⟩, hγ_signed.trans hcomb_eq⟩

/-- **Theorem 4.3, Item 1**: for a uniformly `Δ`-absorbing
control model `M`, if `μ ∈ 𝒪` generates a finite-dimensional face `ℱ(μ)` of dimension at most `p`,
then `μ ∈ 𝒪_{𝔽_{p+1}}`. -/
theorem finite_face_equivalence_part1 [StandardBorelSpace A]
    {M : AbsorbingMDP X A d} (hM : IsUniformlyAbsorbing M)
    {μ : SignedMeasure (X × A)} (hμ : μ ∈ signedOccupancySet hM.1) {p : ℕ}
    [hfin : Module.Finite ℝ (parallelSubspace (signedOccupancySet hM.1) μ)]
    (hdim : Module.finrank ℝ (parallelSubspace (signedOccupancySet hM.1) μ) ≤ p) :
    μ ∈ signedFiniteMixtureOfOrderOccupancySet hM.1 (p + 1) := by
  have _ : Module.Finite ℝ (affineSpan ℝ (generatedFace (signedOccupancySet hM.1) μ)).direction :=
    hfin
  have hconv := convex_signedOccupancySet hM.1
  have hclosed := isLinearlyClosed_signedOccupancySet hM.1
  have hbdd := isLinearlyBounded_signedOccupancySet hM
  obtain ⟨n, hn, w, e, hw0, hw1, he_face, hcomb⟩ :=
    exists_convexHull_extremePoints_le_of_finrank (convex_generatedFace hconv μ)
      (isLinearlyClosed_generatedFace hconv hclosed hμ)
      (isLinearlyBounded_generatedFace hbdd μ) hdim (mem_generatedFace_self hμ)
  have he_det : ∀ i : Fin n, ∃ φ : DeterministicPolicy M,
      signedOccupancyOf hM.1 (φ.toPolicy) = e i := by
    intro i
    have hi_ext : e i ∈ extremePoints ℝ (signedOccupancySet hM.1) :=
      (isExtreme_generatedFace hconv hμ).extremePoints_subset_extremePoints (he_face i)
    exact extremePoints_signedOccupancySet_subset_det hM.1 hi_ext
  choose φ hφ using he_det
  have hcomb' : ∑ i : Fin n, w i • signedOccupancyOf hM.1 (φ i).toPolicy = μ := by
    simp_rw [hφ]
    exact hcomb
  rw [← hcomb']
  exact mem_signedFiniteMixtureOfOrder_of_le hM.1 hn (Nat.succ_pos p) hw0 hw1

private lemma exists_extremePoint_constrainedOccupancySet [StandardBorelSpace A]
    {M : AbsorbingMDP X A d} (hM : IsUniformlyAbsorbing M) (π : Policy M) :
    (extremePoints ℝ (constrainedOccupancySet hM.1 (performanceVec hM.1 π))).Nonempty := by
  obtain ⟨γ, hγ_perf⟩ := exists_chatteringPolicy_performanceVec_eq hM π
  let μ₀ : SignedMeasure (X × A) := signedOccupancyOf hM.1 γ.toPolicy
  have hμ₀_rew : rewardLinearMap M μ₀ = performanceVec hM.1 π := by
    rw [← hγ_perf, performanceVec_eq_rewardLinearMap hM.1 γ.toPolicy]
    rfl
  have hμ₀_con : μ₀ ∈ constrainedOccupancySet hM.1 (performanceVec hM.1 π) :=
    ⟨⟨γ.toPolicy, rfl⟩, hμ₀_rew⟩
  let K_tilde : Set (X × A) :=
    {p : X × A | ∃ i : Fin (d + 1), p.2 = (γ.selectors i).selector p.1}
  have hμ₀_supp : μ₀ K_tildeᶜ = 0 := by
    let _ : IsFiniteMeasure (occupancyMeasure M γ.toPolicy) :=
      isFiniteMeasure_occupancyMeasure hM.1 γ.toPolicy
    have hK_meas : MeasurableSet K_tilde := by
      have heq : K_tilde =
          ⋃ i : Fin (d + 1), {p : X × A | (γ.selectors i).selector p.1 = p.2} := by
        ext p
        simp only [K_tilde, mem_ofPred_eq, mem_iUnion]
        exact exists_congr fun _ ↦ eq_comm
      rw [heq]
      refine MeasurableSet.iUnion fun i ↦ ?_
      exact measurableSet_eq_fun ((γ.selectors i).measurable.comp measurable_fst) measurable_snd
    have hnull_meas : occupancyMeasure M γ.toPolicy K_tildeᶜ = 0 := by
      rw [occupancyMeasure_apply M γ.toPolicy hK_meas.compl, tsum_eq_zero_iff]
      intro t
      have hstep : strategicMeasure M γ.toPolicy
          ({ω | (t : ℕ∞) < absorbingTime M ω} ∩ (fun ω ↦ ω t) ⁻¹' K_tildeᶜ) ≤
          strategicMeasure M γ.toPolicy ((fun ω ↦ ω t) ⁻¹' K_tildeᶜ) :=
        measure_mono inter_subset_right
      suffices h0 : strategicMeasure M γ.toPolicy ((fun ω ↦ ω t) ⁻¹' K_tildeᶜ) = 0 from
        le_antisymm (hstep.trans h0.le) bot_le
      cases t with
      | zero =>
        rw [← Measure.map_apply (measurable_pi_apply 0) hK_meas.compl,
          strategicMeasure_map_zero, initStateAction_def, Measure.compProd_apply hK_meas.compl]
        refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x ↦ ?_)
        simp only [Kernel.comap_apply, ChatteringPolicy.toPolicy_def,
          ChatteringPolicy.toStationaryPolicy_def, StationaryPolicy.toPolicy_def,
          ChatteringPolicy.kernel_def, sum_apply,
          smul_apply, smul_eq_mul, History.currentState_def, stateToHistoryZero_def,
          Set.preimage_compl]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hmem : (γ.selectors i).selector x ∈ Prod.mk x ⁻¹' K_tilde := ⟨i, rfl⟩
        rw [Measure.dirac_apply' _ (hK_meas.preimage measurable_prodMk_left).compl,
          Set.indicator_of_notMem (notMem_compl_iff.mpr hmem), mul_zero]
      | succ m =>
        have hcomp : (fun ω : ℕ → X × A ↦ ω (m + 1)) ⁻¹' K_tildeᶜ =
            (fun ω : ℕ → X × A ↦ (frestrictLe m ω, ω (m + 1))) ⁻¹'
              (Set.univ ×ˢ K_tildeᶜ) := by
          ext ω; simp
        rw [hcomp, ← Measure.map_apply (by fun_prop) (MeasurableSet.univ.prod hK_meas.compl),
          strategicMeasure_map_frestrictLe_succ,
          Measure.compProd_apply (MeasurableSet.univ.prod hK_meas.compl)]
        refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun w ↦ ?_)
        have hpre_w : Prod.mk w ⁻¹' (Set.univ ×ˢ K_tildeᶜ) = K_tildeᶜ := by ext p; simp
        simp_rw [hpre_w]
        rw [stepKernel_def, Kernel.compProd_apply hK_meas.compl]
        refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x' ↦ ?_)
        simp only [Kernel.comap_apply, ChatteringPolicy.toPolicy_def,
          ChatteringPolicy.toStationaryPolicy_def, StationaryPolicy.toPolicy_def,
          ChatteringPolicy.kernel_def, sum_apply,
          smul_apply, smul_eq_mul, History.currentState_def, prefixToHistory_def,
          Nat.not_succ_le_self, ↓reduceDIte, Set.preimage_compl]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hmem : (γ.selectors i).selector x' ∈ Prod.mk x' ⁻¹' K_tilde := ⟨i, rfl⟩
        rw [Measure.dirac_apply' _ (hK_meas.preimage measurable_prodMk_left).compl,
          Set.indicator_of_notMem (notMem_compl_iff.mpr hmem), mul_zero]
    simp only [μ₀, signedOccupancyOf_def, Measure.toSignedMeasure_apply, hK_meas.compl,
      ↓reduceIte, Measure.real_def, hnull_meas, ENNReal.toReal_zero]
  exact exists_extremePoint_constrainedOccupancySet_of_supported hM (performanceVec hM.1 π)
    (Nat.succ_pos d) γ.selectors μ₀ hμ₀_con hμ₀_supp

/-- **Theorem 4.4**: for a uniformly `Δ`-absorbing control model `M`,
the class `𝔽_{d+1}` of finite mixtures of at most `d + 1` deterministic stationary policies is
sufficient: `ℛ(𝔽_{d+1}) = ℛ(Π)`. -/
theorem main_theorem [StandardBorelSpace A]
    {M : AbsorbingMDP X A d} (hM : IsUniformlyAbsorbing M) :
    {performanceVec hM.1 γ.toPolicy |
        (γ : StationaryPolicy M) (_ : IsFiniteMixtureOfOrder hM.1 (d + 1) γ)} =
      Set.range (performanceVec hM.1) := by
  ext α
  constructor
  · rintro ⟨γ, _, rfl⟩
    exact ⟨γ.toPolicy, rfl⟩
  · rintro ⟨π, rfl⟩
    obtain ⟨μ_ext, hμ_ext⟩ := exists_extremePoint_constrainedOccupancySet hM π
    obtain ⟨n, hn, w, e, hw0, hw1, he_ext, hcomb⟩ :=
      dubins_extremePoint_inter_linear (convex_signedOccupancySet hM.1)
        (isLinearlyClosed_signedOccupancySet hM.1)
        (isLinearlyBounded_signedOccupancySet hM)
        (rewardLinearMap M) (performanceVec hM.1 π) hμ_ext
    choose φ hφ using
      fun i : Fin n ↦ extremePoints_signedOccupancySet_subset_det hM.1 (he_ext i)
    have hcomb' : ∑ i : Fin n, w i • signedOccupancyOf hM.1 (φ i).toPolicy = μ_ext := by
      simp_rw [hφ]; exact hcomb
    have hmem_order : μ_ext ∈ signedFiniteMixtureOfOrderOccupancySet hM.1 (d + 1) := by
      rw [← hcomb']
      exact mem_signedFiniteMixtureOfOrder_of_le hM.1 hn (Nat.succ_pos d) hw0 hw1
    obtain ⟨γ', hγ'_order, hγ'_occ⟩ := hmem_order
    refine ⟨γ', hγ'_order, ?_⟩
    rw [performanceVec_eq_rewardLinearMap hM.1 γ'.toPolicy]
    change rewardLinearMap M (signedOccupancyOf hM.1 γ'.toPolicy) = performanceVec hM.1 π
    rw [hγ'_occ]
    exact hμ_ext.1.2

/-- **Theorem 4.2**: for a uniformly `Δ`-absorbing control model
`M`, the class `𝔽` of finite mixtures of deterministic stationary policies is sufficient:
`ℛ(𝔽) = ℛ(Π)`. -/
theorem d_sigma_sufficiency [StandardBorelSpace A]
    {M : AbsorbingMDP X A d} (hM : IsUniformlyAbsorbing M) :
    {performanceVec hM.1 γ.toPolicy | (γ : StationaryPolicy M) (_ : IsFiniteMixture hM.1 γ)} =
      Set.range (performanceVec hM.1) := by
  ext α
  constructor
  · rintro ⟨γ, _, rfl⟩
    exact ⟨γ.toPolicy, rfl⟩
  · intro hα
    rw [← main_theorem hM] at hα
    obtain ⟨γ, hγ_ord, rfl⟩ := hα
    exact ⟨γ, ⟨d + 1, Nat.succ_pos d, hγ_ord⟩, rfl⟩

/-- **Proposition 4.5 (Rank-Nullity Decomposition and Upper Bound)**:
for a uniformly `Δ`-absorbing control model `M`, `α : Fin d → ℝ`, and `μ ∈ 𝒪(r, α)` whose
parallel subspace `𝒱(μ)` is finite-dimensional of dimension `p = dim(𝒱(μ))`,
1. `dim(𝒱(μ)) = dim(ker(ℛ_μ)) + dim(im(ℛ_μ))`, where `ℛ_μ` is the restriction of `ν ↦ ν(r)` to
   `𝒱(μ)`;
2. there exists a finite mixture `γ ∈ 𝔽_{p+1}` of deterministic stationary policies of order at most
   `p + 1` achieving `ℛ(γ) = α`.
See `optimal_order_min_upper_bound` for the unconditional existence of a finite-dimensional
minimizer `μ* ∈ 𝒪(r, α)` with `p* ≤ d` for every `α ∈ ℛ(Π)`, and `Counterexample.lean` for the
refutation of the minimal-order equality with `p* + 1`. -/
theorem optimal_order_upper_bound [StandardBorelSpace A]
    {M : AbsorbingMDP X A d} (hM : IsUniformlyAbsorbing M)
    {α : Fin d → ℝ} {μ : SignedMeasure (X × A)} (hμ : μ ∈ constrainedOccupancySet hM.1 α)
    [Module.Finite ℝ (occupancyParallelSubspace M μ (signedOccupancy_nonneg hμ.1))] :
    let V := occupancyParallelSubspace M μ (signedOccupancy_nonneg hμ.1)
    let R_μ : V →ₗ[ℝ] (Fin d → ℝ) := (rewardLinearMap M).domRestrict V
    Module.finrank ℝ V =
        Module.finrank ℝ (LinearMap.ker R_μ) + Module.finrank ℝ (LinearMap.range R_μ) ∧
      ∃ γ : StationaryPolicy M,
        IsFiniteMixtureOfOrder hM.1 (Module.finrank ℝ V + 1) γ ∧
        performanceVec hM.1 γ.toPolicy = α := by
  intro V R_μ
  have hrank : Module.finrank ℝ V =
      Module.finrank ℝ (LinearMap.ker R_μ) + Module.finrank ℝ (LinearMap.range R_μ) := by
    rw [add_comm]
    exact (LinearMap.finrank_range_add_finrank_ker R_μ).symm
  refine ⟨hrank, ?_⟩
  obtain ⟨_, _, _, hpar⟩ := elementary_face hM.1 hμ.1
  have hfin_par : Module.Finite ℝ (parallelSubspace (signedOccupancySet hM.1) μ) := by
    rw [hpar]; infer_instance
  have hdim : Module.finrank ℝ (parallelSubspace (signedOccupancySet hM.1) μ) ≤
      Module.finrank ℝ V := by
    rw [hpar]
  have hmem := finite_face_equivalence_part1 hM hμ.1 hdim
  obtain ⟨γ, hγ_order, hγ_occ⟩ := hmem
  refine ⟨γ, hγ_order, ?_⟩
  rw [performanceVec_eq_rewardLinearMap hM.1 γ.toPolicy]
  change rewardLinearMap M (signedOccupancyOf hM.1 γ.toPolicy) = α
  rw [hγ_occ]
  exact hμ.2

/-- **Proposition 4.5 (Existence and Upper Bound for Minimal Face Dimension)**:
for a uniformly `Δ`-absorbing control model `M` and any achievable performance vector
`α ∈ ℛ(Π)`, there exists `μ* ∈ 𝒪(r, α)` with finite-dimensional parallel subspace `𝒱(μ*)`
achieving the minimal dimension `p* = min_{μ ∈ 𝒪(r, α), dim 𝒱(μ) < ∞} dim(𝒱(μ))`, satisfying:
1. `p* ≤ d` and `p* = dim(ker(ℛ_{μ*})) + dim(im(ℛ_{μ*}))`;
2. for every `μ ∈ 𝒪(r, α)` with finite-dimensional `𝒱(μ)`, `p* ≤ dim(𝒱(μ))` and
   `dim(𝒱(μ)) = dim(ker(ℛ_μ)) + dim(im(ℛ_μ))`;
3. there exists a finite mixture `γ ∈ 𝔽_{p*+1}` of deterministic stationary policies achieving
   `ℛ(γ) = α` (equality of the minimal mixture order with `p* + 1` fails in general; see
   `Counterexample.lean`). -/
theorem optimal_order_min_upper_bound [StandardBorelSpace A]
    {M : AbsorbingMDP X A d} (hM : IsUniformlyAbsorbing M)
    {α : Fin d → ℝ} (hα : α ∈ Set.range (performanceVec hM.1)) :
    ∃ (μ_star : SignedMeasure (X × A)) (hμ_star : μ_star ∈ constrainedOccupancySet hM.1 α)
      (_ : Module.Finite ℝ (occupancyParallelSubspace M μ_star
          (signedOccupancy_nonneg hμ_star.1))),
      let V_star := occupancyParallelSubspace M μ_star (signedOccupancy_nonneg hμ_star.1)
      let R_star : V_star →ₗ[ℝ] (Fin d → ℝ) := (rewardLinearMap M).domRestrict V_star
      Module.finrank ℝ V_star ≤ d ∧
        Module.finrank ℝ V_star =
          Module.finrank ℝ (LinearMap.ker R_star) + Module.finrank ℝ (LinearMap.range R_star) ∧
        (∀ (μ : SignedMeasure (X × A)) (hμ : μ ∈ constrainedOccupancySet hM.1 α)
            [Module.Finite ℝ (occupancyParallelSubspace M μ (signedOccupancy_nonneg hμ.1))],
          let V := occupancyParallelSubspace M μ (signedOccupancy_nonneg hμ.1)
          let R_μ : V →ₗ[ℝ] (Fin d → ℝ) := (rewardLinearMap M).domRestrict V
          Module.finrank ℝ V_star ≤ Module.finrank ℝ V ∧
            Module.finrank ℝ V =
              Module.finrank ℝ (LinearMap.ker R_μ) + Module.finrank ℝ (LinearMap.range R_μ)) ∧
        ∃ γ : StationaryPolicy M,
          IsFiniteMixtureOfOrder hM.1 (Module.finrank ℝ V_star + 1) γ ∧
          performanceVec hM.1 γ.toPolicy = α := by
  obtain ⟨π, rfl⟩ := hα
  obtain ⟨μ_ext, hμ_ext⟩ := exists_extremePoint_constrainedOccupancySet hM π
  have hconv_hyp : Convex ℝ (rewardHyperplane M (performanceVec hM.1 π)) := by
    intro x hx y hy a b _ _ hab
    rw [rewardHyperplane_def] at hx hy ⊢
    change rewardLinearMap M x = performanceVec hM.1 π at hx
    change rewardLinearMap M y = performanceVec hM.1 π at hy
    change rewardLinearMap M (a • x + b • y) = performanceVec hM.1 π
    rw [map_add, map_smul, map_smul, hx, hy, ← add_smul, hab, one_smul]
  have hconv_con : Convex ℝ (constrainedOccupancySet hM.1 (performanceVec hM.1 π)) :=
    (convex_signedOccupancySet hM.1).inter hconv_hyp
  have hpar_bot : parallelSubspace (constrainedOccupancySet hM.1 (performanceVec hM.1 π))
      μ_ext = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro ν hν
    rw [mem_parallelSubspace_iff hconv_con hμ_ext.1] at hν
    obtain ⟨ε, hε, hp, hm⟩ := hν
    have hmid : μ_ext ∈ openSegment ℝ (μ_ext + ε • ν) (μ_ext - ε • ν) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      module
    have heq := hμ_ext.2 hp hm hmid
    have hsmul : ε • ν = 0 := by
      have hsub := congrArg (· - μ_ext) heq
      simpa using hsub
    exact (smul_eq_zero.mp hsmul).resolve_left hε.ne'
  obtain ⟨_, _, _, hpar_con⟩ := aff_rai_elementary_face hM.1 (performanceVec hM.1 π) hμ_ext.1
  let V_ext := occupancyParallelSubspace M μ_ext (signedOccupancy_nonneg hμ_ext.1.1)
  let R_ext : V_ext →ₗ[ℝ] (Fin d → ℝ) := (rewardLinearMap M).domRestrict V_ext
  have hR_inj : Function.Injective R_ext := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨v, hv⟩ hker
    rw [LinearMap.mem_ker] at hker
    have hv_inter : v ∈ V_ext ⊓ LinearMap.ker (rewardLinearMap M) :=
      ⟨hv, LinearMap.mem_ker.mpr hker⟩
    rw [← hpar_con, hpar_bot, Submodule.mem_bot] at hv_inter
    exact Subtype.ext hv_inter
  have hfin_ext : Module.Finite ℝ V_ext := Module.Finite.of_injective R_ext hR_inj
  have hdim_ext : Module.finrank ℝ V_ext ≤ d :=
    (R_ext.finrank_le_finrank_of_injective hR_inj).trans_eq (Module.finrank_fin_fun ℝ)
  let P : ℕ → Prop := fun p ↦
    ∃ (μ : SignedMeasure (X × A)) (hμ : μ ∈ constrainedOccupancySet hM.1 (performanceVec hM.1 π))
      (_ : Module.Finite ℝ (occupancyParallelSubspace M μ (signedOccupancy_nonneg hμ.1))),
      Module.finrank ℝ (occupancyParallelSubspace M μ (signedOccupancy_nonneg hμ.1)) = p
  have hP_ex : ∃ p, P p := ⟨Module.finrank ℝ V_ext, μ_ext, hμ_ext.1, hfin_ext, rfl⟩
  classical
  let p_star := Nat.find hP_ex
  obtain ⟨μ_star, hμ_star, hfin_star, hp_eq⟩ := Nat.find_spec hP_ex
  have hp_le_d : p_star ≤ d :=
    (Nat.find_le ⟨μ_ext, hμ_ext.1, hfin_ext, rfl⟩).trans hdim_ext
  let _ : Module.Finite ℝ (occupancyParallelSubspace M μ_star (signedOccupancy_nonneg hμ_star.1)) :=
    hfin_star
  obtain ⟨hrank_star, hmix_star⟩ := optimal_order_upper_bound hM hμ_star
  refine ⟨μ_star, hμ_star, hfin_star, ?_, hrank_star, ?_, hmix_star⟩
  · rw [hp_eq]
    exact hp_le_d
  · intro μ hμ hfin_μ
    have hp_le : p_star ≤ Module.finrank ℝ
        (occupancyParallelSubspace M μ (signedOccupancy_nonneg hμ.1)) :=
      Nat.find_min' hP_ex ⟨μ, hμ, hfin_μ, rfl⟩
    obtain ⟨hrank_μ, _⟩ := optimal_order_upper_bound hM hμ
    refine ⟨?_, hrank_μ⟩
    rw [hp_eq]
    exact hp_le

end MainTheorems

end Papers.arxiv_2512_17511
