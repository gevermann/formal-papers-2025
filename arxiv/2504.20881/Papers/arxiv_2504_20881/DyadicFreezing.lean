module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, T. Kucherenko, A. Quas,
   "Freezing Phase Transitions for Lattice Systems and Higher-Dimensional Subshifts",
   arXiv:2504.20881, https://arxiv.org/abs/2504.20881v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20881.DyadicOdometer
public import Papers.arxiv_2504_20881.Folklore

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Dyadic Freezing Potentials, Theorem 3.6, and Theorem A

This module formalizes Section 3.3 (Lemmas 3.9--3.10 and Theorem 3.6) and Theorem A of
Chazottes--Kucherenko--Quas (arXiv:2504.20881):

## Main declarations

* `dyadic_entropy_bound_repaired`, `dyadic_entropy_bound_of_all_symbols`: Lemma 3.9 (`lem:hest`),
  both the repaired version (replacing $n_0$ at scale $i = 0$ by $|\mathcal{A}|$) and the verbatim
  statement when $|\mathcal{L}_1(X_0)| = |\mathcal{A}|$.
* `dyadic_potential_integral_bound`: Lemma 3.10 (`lem:phiest`).
* `HasSubshiftFreezingTransition`: bundled freezing-transition conclusions at critical inverse
  temperature $\beta_c$ relative to a subshift $X_0$.
* `thm_existence_repaired`, `thm_existence_of_all_symbols`, `thm_existence_verbatim_freezes`:
  Theorem 3.6 (`thm:existence`), including the repaired version for arbitrary proper subshifts,
  the verbatim version under $|\mathcal{L}_1(X_0)| = |\mathcal{A}|$, and the rescaled freezing
  theorem showing every proper subshift freezes under the verbatim decay inequality.
* `explicitDyadicLevel`, `explicitFreezingSeq`, `explicitFreezingPotential`, `thm_A`:
  Theorem A (`thm:A`) with explicit variation control.

## Source correspondence

* Theorem A (`thm:A`), Theorem 3.6 (`thm:existence`), Lemma 3.9 (`lem:hest`), and Lemma 3.10
  (`lem:phiest`) of `arXiv:2504.20881`.

## Formalization Notes

* Lemma 3.9 (`lem:hest`) and Theorem 3.6 (`thm:existence`) use $n_0 = |\mathcal{L}_1(X_0)|$ for
  scale-$0$ tiles, whereas symbols outside $\mathcal{L}_1(X_0)$ may occur at scale $0$ when
  $\mathcal{L}_1(X_0) \subsetneq \mathcal{A}$; replacing $n_0$ at $i = 0$ by $|\mathcal{A}|$
  repairs both bounds without altering the $i \ge 1$ decay rate.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift Dynamics
open scoped Topology ENNReal BigOperators

namespace Papers.arxiv_2504_20881

/-! ### 1. Lemma 3.9 (`lem:hest`): Dyadic Tiling Entropy Estimate -/

section Lemma39

lemma card_filter_zdBoxPatterns {A : Type*} [Fintype A] [TopologicalSpace A] {d : ℕ}
    (X₀ : Subshift A (Fin d → ℤ)) (n : ℕ)
    [DecidablePred fun w : ergBox d n → A ↦ w ∈ zdBoxPatterns X₀.carrier (ergBox d n)] :
    (Finset.univ.filter fun w : ergBox d n → A ↦
        w ∈ zdBoxPatterns X₀.carrier (ergBox d n)).card =
      zdLanguageCard X₀ n := by
  let W : Finset (ergBox d n → A) :=
    Finset.univ.filter fun w ↦ w ∈ zdBoxPatterns X₀.carrier (ergBox d n)
  have hW : (W : Set (ergBox d n → A)) = zdBoxPatterns X₀.carrier (ergBox d n) := by
    ext w; simp [W]
  calc W.card = (W : Set (ergBox d n → A)).ncard := (Set.ncard_coe_finset W).symm
    _ = (zdBoxPatterns X₀.carrier (ergBox d n)).ncard := by rw [hW]
    _ = zdLanguageCard X₀ n := by rw [zdLanguageCard_def, Nat.card_coe_set_eq]

private lemma tendsto_two_pow_atTop : Tendsto (fun i : ℕ ↦ 2 ^ i) atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ Nat.lt_two_pow_self.le) tendsto_id

private lemma dyadic_tiling_kac {A : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {d : ℕ} {X₀ : Subshift A (Fin d → ℤ)}
    {μ : Measure ((Fin d → ℤ) → A)} {μbar : Measure (((Fin d → ℤ) → A) × ZdOdometer d)}
    (hjoin : IsJoining μ (odometerMeasure d) μbar) :
    let c := μbar.real (dyadicBaseSet X₀)
    0 < c ∧
      HasSum (fun i : ℕ ↦ ((2 ^ i : ℕ) : ℝ) ^ d * μbar.real (dyadicAnchorSet X₀ i)) 1 ∧
      HasSum (fun i : ℕ ↦ μbar.real (dyadicAnchorSet X₀ i)) c ∧
      HasSum (fun i : ℕ ↦ μbar.real (dyadicAnchorSet X₀ i) / c) 1 := by
  rw [isJoining_def] at hjoin
  have : IsProbabilityMeasure μbar := hjoin.1
  rw [dyadicBaseSet_eq_iUnion]
  exact tiling_kac_identity prodAction_zero hjoin.2.1 (measurableSet_dyadicAnchorSet X₀)
    (fun _ ↦ Nat.one_le_two_pow) (disjoint_prodAction_dyadicAnchorSet X₀)
    (by rw [iUnion_prodAction_dyadicAnchorSet_eq_univ, Set.compl_univ, measure_empty])

private lemma max_log_nat_le (i : ℕ) : max (Real.log i) 0 ≤ (i : ℝ) := by
  refine max_le ?_ (Nat.cast_nonneg i)
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hi)]

private lemma pow_le_pow_pow_of_pos {d : ℕ} (hd : 0 < d) (i : ℕ) :
    ((2 : ℝ) ^ i) ≤ ((2 ^ i : ℕ) : ℝ) ^ d := by
  have hcast : ((2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ i := by push_cast; rfl
  rw [hcast]
  calc (2 : ℝ) ^ i = ((2 : ℝ) ^ i) ^ 1 := (pow_one _).symm
    _ ≤ ((2 : ℝ) ^ i) ^ d := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hd

private lemma dyadic_anchor_le_inv_two_pow {A : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] {d : ℕ} (hd : 0 < d)
    {X₀ : Subshift A (Fin d → ℤ)} {μ : Measure ((Fin d → ℤ) → A)}
    {μbar : Measure (((Fin d → ℤ) → A) × ZdOdometer d)}
    (hjoin : IsJoining μ (odometerMeasure d) μbar) (i : ℕ) :
    μbar.real (dyadicAnchorSet X₀ i) ≤ ((2 : ℝ)⁻¹) ^ i := by
  have hKac := (dyadic_tiling_kac (X₀ := X₀) hjoin).2.1
  have hterm : ((2 ^ i : ℕ) : ℝ) ^ d * μbar.real (dyadicAnchorSet X₀ i) ≤ 1 :=
    le_hasSum hKac i fun j _ ↦ mul_nonneg (by positivity) measureReal_nonneg
  have hpos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have hle : (2 : ℝ) ^ i * μbar.real (dyadicAnchorSet X₀ i) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_pow_of_pos hd i) measureReal_nonneg).trans hterm
  calc μbar.real (dyadicAnchorSet X₀ i)
      = ((2 : ℝ) ^ i)⁻¹ * ((2 : ℝ) ^ i * μbar.real (dyadicAnchorSet X₀ i)) := by
        field_simp [hpos.ne']
    _ ≤ ((2 : ℝ) ^ i)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ((2 : ℝ)⁻¹) ^ i := by rw [mul_one, inv_pow]

variable {A : Type*} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] {d : ℕ}

/-- **Lemma 3.9 (`lem:hest`, repaired at scale `0`)**: for `d ≥ 1`, any nonempty subshift `X₀`,
and invariant joining `μ̄` of `μ` with `odometerMeasure d`, setting `c = μ̄(E)`, `p_i = μ̄(E_i)/c`,
and `M_i = |A|` for `i = 0` and `zdLanguageCard X₀ (2^i)` for `i ≥ 1`, we have
`h(μ) < c * ∑' i, p_i * (3 + 2 log^+ i + log M_i)`. -/
theorem dyadic_entropy_bound_repaired (hd : 0 < d) {X₀ : Subshift A (Fin d → ℤ)}
    (hX₀ : X₀.carrier.Nonempty) {μ : Measure ((Fin d → ℤ) → A)}
    {μbar : Measure (((Fin d → ℤ) → A) × ZdOdometer d)}
    (hjoin : IsJoining μ (odometerMeasure d) μbar) :
    let c := μbar.real (dyadicBaseSet X₀)
    let p := fun i : ℕ ↦ μbar.real (dyadicAnchorSet X₀ i) / c
    let M := fun i : ℕ ↦ if i = 0 then Fintype.card A else zdLanguageCard X₀ (2 ^ i)
    0 < c ∧
      HasSum (fun i : ℕ ↦ ((2 ^ i : ℕ) : ℝ) ^ d * μbar.real (dyadicAnchorSet X₀ i)) 1 ∧
      HasSum p 1 ∧
      Summable (fun i : ℕ ↦ p i * (3 + 2 * max (Real.log i) 0 + Real.log (M i))) ∧
      zdMeasureEntropy μ <
        c * ∑' i : ℕ, p i * (3 + 2 * max (Real.log i) 0 + Real.log (M i)) := by
  classical
  have hjoin' := hjoin
  rw [isJoining_def] at hjoin'
  have : IsProbabilityMeasure μbar := hjoin'.1
  intro c p M
  obtain ⟨hc_pos, hKac, hc_sum, hp_sum⟩ := dyadic_tiling_kac (X₀ := X₀) hjoin
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hp0 : ∀ i, 0 ≤ p i := fun i ↦ div_nonneg measureReal_nonneg hc_pos.le
  have hgeom : Summable (fun i : ℕ ↦ (i : ℝ) * ((2 : ℝ)⁻¹) ^ i) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖(2 : ℝ)⁻¹‖ < 1 by norm_num)
  have hlog : Summable (fun i : ℕ ↦ p i * max (Real.log i) 0) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hp0 i) (le_max_right _ _)) (fun i ↦ by
      have h1 := dyadic_anchor_le_inv_two_pow hd (X₀ := X₀) hjoin i
      have h3 : μbar.real (dyadicAnchorSet X₀ i) / c * max (Real.log i) 0 ≤
          ((2 : ℝ)⁻¹) ^ i / c * (i : ℝ) :=
        mul_le_mul (div_le_div_of_nonneg_right h1 hc_pos.le) (max_log_nat_le i)
          (le_max_right _ _) (by positivity)
      calc p i * max (Real.log i) 0 ≤ ((2 : ℝ)⁻¹) ^ i / c * (i : ℝ) := h3
        _ = c⁻¹ * ((i : ℝ) * ((2 : ℝ)⁻¹) ^ i) := by ring) (hgeom.mul_left c⁻¹)
  obtain ⟨hsum_p_ent, hlt_shannon⟩ := tsum_negMulLog_lt_three_add hp0 hp_sum hlog
  have hsum_ent : Summable (fun i : ℕ ↦ Real.negMulLog (μbar.real (dyadicAnchorSet X₀ i))) :=
    (summable_negMulLog_div_iff hc_pos.ne' hc_sum).mp hsum_p_ent
  have hM_pos : ∀ i, 1 ≤ M i := fun i ↦ by
    rcases i with _ | m
    · simpa [M] using Nat.succ_le_of_lt (Fintype.card_pos (α := A))
    · simp only [M, Nat.succ_ne_zero, ↓reduceIte]; exact one_le_zdLanguageCard hX₀ _
  have hlogM_le : ∀ i, Real.log (M i) ≤ ((2 ^ i : ℕ) : ℝ) ^ d * Real.log (Fintype.card A) := by
    intro i
    have hM_le : M i ≤ Fintype.card A ^ ((2 ^ i) ^ d) := by
      rcases i with _ | m
      · simp [M]
      · simp only [M, Nat.succ_ne_zero, ↓reduceIte]; exact zdLanguageCard_le_card_pow X₀ _
    simpa [Nat.cast_pow, Real.log_pow] using
      Real.log_le_log (Nat.cast_pos.mpr (hM_pos i))
        (by exact_mod_cast hM_le : (M i : ℝ) ≤ ((Fintype.card A ^ ((2 ^ i) ^ d) : ℕ) : ℝ))
  have hsum_logM : Summable (fun i : ℕ ↦ μbar.real (dyadicAnchorSet X₀ i) * Real.log (M i)) :=
    Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg measureReal_nonneg (Real.log_nonneg (by exact_mod_cast hM_pos i)))
      (fun i ↦ by
        calc μbar.real (dyadicAnchorSet X₀ i) * Real.log (M i)
            ≤ μbar.real (dyadicAnchorSet X₀ i) *
                (((2 ^ i : ℕ) : ℝ) ^ d * Real.log (Fintype.card A)) :=
              mul_le_mul_of_nonneg_left (hlogM_le i) measureReal_nonneg
          _ = Real.log (Fintype.card A) *
                (((2 ^ i : ℕ) : ℝ) ^ d * μbar.real (dyadicAnchorSet X₀ i)) := by ring)
      (hKac.summable.mul_left (Real.log (Fintype.card A)))
  have hpat : ∀ i : ℕ, ∃ W : Finset (ergBox d (2 ^ i) → A),
      W.card ≤ M i ∧ ∀ᵐ q ∂(μbar.restrict (dyadicAnchorSet X₀ i)),
        (fun w : ergBox d (2 ^ i) ↦ q.1 w.1) ∈ W := by
    intro i
    rcases i with _ | m
    · refine ⟨Finset.univ, ?_, Eventually.of_forall fun _ ↦ Finset.mem_univ _⟩
      simp [M, card_ergBox]
    · let W : Finset (ergBox d (2 ^ (m + 1)) → A) :=
        Finset.univ.filter fun w ↦ w ∈ zdBoxPatterns X₀.carrier (ergBox d (2 ^ (m + 1)))
      refine ⟨W, ?_, ?_⟩
      · simp only [M, Nat.succ_ne_zero, ↓reduceIte]
        exact (card_filter_zdBoxPatterns X₀ (2 ^ (m + 1))).le
      · rw [ae_restrict_iff' (measurableSet_dyadicAnchorSet X₀ (m + 1))]
        refine Eventually.of_forall fun ⟨x, y⟩ hmem ↦ ?_
        rw [dyadicAnchorSet_def] at hmem
        rcases hmem with ⟨horig, hscale⟩
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
        have hadm := isAdmissibleDyadicTile_of_pos_dyadicScale (X₀ := X₀) (x := x) (y := y)
          (j := 0) (hscale.symm ▸ Nat.succ_pos m)
        rw [hscale] at hadm
        have htile : dyadicGridTile (m + 1) y 0 = ergBox d (2 ^ (m + 1)) := by
          simp [dyadicGridTile_def, horig]
        obtain ⟨z, hzX, hzx⟩ := mem_zdBoxPatterns.mp (isAdmissibleDyadicTile_iff.mp hadm)
        exact mem_zdBoxPatterns.mpr ⟨z, hzX, fun w ↦ hzx ⟨w.1, htile.symm ▸ w.2⟩⟩
  have htiling := zdMeasureEntropy_le_tiling_bound prodAction_zero prodAction_add hjoin'.2.1
    measurable_fst (fun _ _ ↦ by simp [prodAction_def]) (measurableSet_dyadicAnchorSet X₀)
    (fun _ ↦ Nat.one_le_two_pow) (disjoint_prodAction_dyadicAnchorSet X₀)
    (by rw [iUnion_prodAction_dyadicAnchorSet_eq_univ, Set.compl_univ, measure_empty])
    hM_pos hpat hsum_ent hsum_logM
  have hent_le : zdMeasureEntropy μ ≤
      c * (∑' i, Real.negMulLog (p i)) +
        ∑' i, μbar.real (dyadicAnchorSet X₀ i) * Real.log (M i) := by
    simpa [c, p, dyadicBaseSet_eq_iUnion, hjoin'.2.2.1] using htiling.2.2.2
  have hsum_p_logM : Summable (fun i : ℕ ↦ p i * Real.log (M i)) :=
    (hsum_logM.mul_left c⁻¹).congr fun i ↦ by simp [p]; ring
  have hsum_2log : Summable (fun i : ℕ ↦ 2 * p i * max (Real.log i) 0) :=
    (hlog.mul_left 2).congr fun i ↦ by ring
  have hsum_rhs : Summable (fun i : ℕ ↦ p i * (3 + 2 * max (Real.log i) 0 + Real.log (M i))) :=
    (((hp_sum.summable.mul_right 3).add hsum_2log).add hsum_p_logM).congr fun i ↦ by ring
  refine ⟨hc_pos, hKac, hp_sum, hsum_rhs, ?_⟩
  have hlogM_eq : ∑' i, μbar.real (dyadicAnchorSet X₀ i) * Real.log (M i) =
      c * ∑' i, p i * Real.log (M i) := by
    rw [← tsum_mul_left]; exact tsum_congr fun i ↦ by simp only [p]; field_simp [hc_ne]
  have hsum_split : ∑' i : ℕ, p i * (3 + 2 * max (Real.log i) 0 + Real.log (M i)) =
      3 + (∑' i, 2 * p i * max (Real.log i) 0) + ∑' i, p i * Real.log (M i) := by
    have h1 : (fun i : ℕ ↦ p i * (3 + 2 * max (Real.log i) 0 + Real.log (M i))) =
        fun i ↦ (p i * 3 + 2 * p i * max (Real.log i) 0) + p i * Real.log (M i) :=
      funext fun i ↦ by ring
    rw [h1, ((hp_sum.summable.mul_right 3).add hsum_2log).tsum_add hsum_p_logM,
      (hp_sum.summable.mul_right 3).tsum_add hsum_2log, tsum_mul_right, hp_sum.tsum_eq, one_mul]
  have hstrict : c * (∑' i, Real.negMulLog (p i)) <
      c * (3 + ∑' i, 2 * p i * max (Real.log i) 0) :=
    mul_lt_mul_of_pos_left hlt_shannon hc_pos
  rw [hsum_split, mul_add]
  linarith [hent_le, hlogM_eq, hstrict]

/-- **Lemma 3.9 (`lem:hest`, verbatim under `zdLanguageCard X₀ 1 = Fintype.card A`)**. -/
theorem dyadic_entropy_bound_of_all_symbols (hd : 0 < d) {X₀ : Subshift A (Fin d → ℤ)}
    (hX₀ : X₀.carrier.Nonempty) (hall : zdLanguageCard X₀ 1 = Fintype.card A)
    {μ : Measure ((Fin d → ℤ) → A)}
    {μbar : Measure (((Fin d → ℤ) → A) × ZdOdometer d)}
    (hjoin : IsJoining μ (odometerMeasure d) μbar) :
    let c := μbar.real (dyadicBaseSet X₀)
    let p := fun i : ℕ ↦ μbar.real (dyadicAnchorSet X₀ i) / c
    zdMeasureEntropy μ <
      c * ∑' i : ℕ, p i * (3 + 2 * max (Real.log i) 0 + Real.log (zdLanguageCard X₀ (2 ^ i))) := by
  have h := (dyadic_entropy_bound_repaired hd hX₀ hjoin).2.2.2.2
  have hM : ∀ i : ℕ, (if i = 0 then Fintype.card A else zdLanguageCard X₀ (2 ^ i)) =
      zdLanguageCard X₀ (2 ^ i) := fun i ↦ by rcases i with _ | m <;> simp [hall]
  simpa only [hM] using h

end Lemma39

/-! ### 2. Lemma 3.10 (`lem:phiest`): Dyadic Potential Integral Estimate -/

section Lemma310

variable {A : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] {d : ℕ}

/-- **Lemma 3.10 (`lem:phiest`)**: for a nonnegative antitone sequence `a → 0`, probability measure
`μ` with `μ(X₀) = 0`, and invariant joining `μ̄` of `μ` with `odometerMeasure d`,
`∫ potentialOfSeq X₀ a dμ ≤ -μ̄(E) * ∑' i, p_i * 2^{id} * a_{2^{i+1}}`. -/
theorem dyadic_potential_integral_bound {X₀ : Subshift A (Fin d → ℤ)}
    {a : ℕ → ℝ} (ha_anti : Antitone a) (ha_nonneg : ∀ j, 0 ≤ a j)
    (ha_tend : Tendsto a atTop (𝓝 0))
    {μ : Measure ((Fin d → ℤ) → A)} (hμ_null : μ X₀.carrier = 0)
    {μbar : Measure (((Fin d → ℤ) → A) × ZdOdometer d)}
    (hjoin : IsJoining μ (odometerMeasure d) μbar) :
    let c := μbar.real (dyadicBaseSet X₀)
    let p := fun i : ℕ ↦ μbar.real (dyadicAnchorSet X₀ i) / c
    Summable (fun i : ℕ ↦ p i * (((2 ^ i : ℕ) : ℝ) ^ d * a (2 ^ (i + 1)))) ∧
      ∫ x, potentialOfSeq X₀ a x ∂μ ≤
        -c * ∑' i : ℕ, p i * (((2 ^ i : ℕ) : ℝ) ^ d * a (2 ^ (i + 1))) := by
  have hjoin' := hjoin
  rw [isJoining_def] at hjoin'
  have : IsProbabilityMeasure μbar := hjoin'.1
  intro c p
  obtain ⟨hc_pos, hKac, _, _⟩ := dyadic_tiling_kac (X₀ := X₀) hjoin
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hφ_cont : Continuous (potentialOfSeq X₀ a) :=
    continuous_potentialOfSeq ha_anti ha_nonneg ha_tend
  have hφ_int : Integrable (fun q : ((Fin d → ℤ) → A) × ZdOdometer d ↦ potentialOfSeq X₀ a q.1)
      μbar :=
    (hφ_cont.comp continuous_fst).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_eq : ∫ x, potentialOfSeq X₀ a x ∂μ = ∫ q, potentialOfSeq X₀ a q.1 ∂μbar := by
    rw [← hjoin'.2.2.1, integral_map measurable_fst.aemeasurable hφ_cont.aestronglyMeasurable]
  let S : ℕ → Set (((Fin d → ℤ) → A) × ZdOdometer d) :=
    fun i ↦ ⋃ v ∈ ergBox d (2 ^ i), prodAction (-v) ⁻¹' dyadicAnchorSet X₀ i
  have hS_meas : ∀ i, MeasurableSet (S i) := fun i ↦
    Finset.measurableSet_biUnion _ fun v _ ↦
      (measurable_prodAction (-v)) (measurableSet_dyadicAnchorSet X₀ i)
  have hS_disj : Pairwise (Disjoint on S) := by
    intro i₁ i₂ hne; rw [Function.onFun, Set.disjoint_left]; intro q hq₁ hq₂
    simp only [S, Set.mem_iUnion, exists_prop] at hq₁ hq₂
    obtain ⟨v₁, hv₁, h₁⟩ := hq₁; obtain ⟨v₂, hv₂, h₂⟩ := hq₂
    exact Set.disjoint_left.mp
      (disjoint_prodAction_dyadicAnchorSet X₀ i₁ i₂ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ (by simp [hne])) h₁ h₂
  have hS_real : ∀ i, μbar.real (S i) =
      ((2 ^ i : ℕ) : ℝ) ^ d * μbar.real (dyadicAnchorSet X₀ i) := by
    intro i
    have hdisj_i : (ergBox d (2 ^ i) : Set (Fin d → ℤ)).PairwiseDisjoint
        (fun v ↦ prodAction (-v) ⁻¹' dyadicAnchorSet X₀ i) := fun v₁ hv₁ v₂ hv₂ hne ↦
      disjoint_prodAction_dyadicAnchorSet X₀ i i ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ (by simp [hne])
    rw [measureReal_biUnion_finset hdisj_i
      (fun v _ ↦ (measurable_prodAction (-v)) (measurableSet_dyadicAnchorSet X₀ i))
      (fun _ _ ↦ measure_ne_top μbar _)]
    have hconst : ∀ v ∈ ergBox d (2 ^ i),
        μbar.real (prodAction (-v) ⁻¹' dyadicAnchorSet X₀ i) =
          μbar.real (dyadicAnchorSet X₀ i) := fun v _ ↦
      (hjoin'.2.1 (-v)).measureReal_preimage (measurableSet_dyadicAnchorSet X₀ i).nullMeasurableSet
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_ergBox, nsmul_eq_mul, Nat.cast_pow]
  have hsum_int : HasSum (fun i ↦ ∫ q in S i, potentialOfSeq X₀ a q.1 ∂μbar)
      (∫ q, potentialOfSeq X₀ a q.1 ∂μbar) := by
    have huniv : (⋃ i : ℕ, S i) = Set.univ := iUnion_prodAction_dyadicAnchorSet_eq_univ X₀
    simpa only [huniv, Measure.restrict_univ] using
      hasSum_integral_iUnion hS_meas hS_disj hφ_int.integrableOn
  have hsum_a : Summable (fun i : ℕ ↦
      ((2 ^ i : ℕ) : ℝ) ^ d * μbar.real (dyadicAnchorSet X₀ i) * a (2 ^ (i + 1))) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg)
        (ha_nonneg _)) (fun i ↦ by
      calc ((2 ^ i : ℕ) : ℝ) ^ d * μbar.real (dyadicAnchorSet X₀ i) * a (2 ^ (i + 1))
          ≤ ((2 ^ i : ℕ) : ℝ) ^ d * μbar.real (dyadicAnchorSet X₀ i) * a 0 :=
            mul_le_mul_of_nonneg_left (ha_anti (Nat.zero_le _))
              (mul_nonneg (by positivity) measureReal_nonneg)
        _ = a 0 * (((2 ^ i : ℕ) : ℝ) ^ d * μbar.real (dyadicAnchorSet X₀ i)) := by ring)
      (hKac.summable.mul_left (a 0))
  have hsum_p : Summable (fun i : ℕ ↦ p i * (((2 ^ i : ℕ) : ℝ) ^ d * a (2 ^ (i + 1)))) :=
    (hsum_a.mul_left c⁻¹).congr fun i ↦ by simp only [p]; ring
  refine ⟨hsum_p, ?_⟩
  have hlem := (lem_dyadic_tiling hμ_null hjoin).2
  have hterm_le : ∀ i : ℕ, ∫ q in S i, potentialOfSeq X₀ a q.1 ∂μbar ≤
      -(((2 ^ i : ℕ) : ℝ) ^ d * μbar.real (dyadicAnchorSet X₀ i) * a (2 ^ (i + 1))) := by
    intro i
    have hae : ∀ᵐ q ∂(μbar.restrict (S i)), potentialOfSeq X₀ a q.1 ≤ -a (2 ^ (i + 1)) := by
      rw [ae_restrict_iff' (hS_meas i)]
      filter_upwards [hlem] with ⟨x, y⟩ hxy hmem
      simp only [S, Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨v, hv, hpv⟩ := hmem
      have hsc := (dyadicScale_and_origin_of_mem_preimage hv hpv).1
      have hnot := (hxy 0).2.2
      rw [hsc] at hnot
      exact potentialOfSeq_le_neg_of_not_mem_subset ha_anti
        (dyadicGridTile_subset_statBox (i + 1) y) (isAdmissibleDyadicTile_iff.not.mp hnot)
    calc ∫ q in S i, potentialOfSeq X₀ a q.1 ∂μbar
        ≤ ∫ _q in S i, (-a (2 ^ (i + 1))) ∂μbar :=
          integral_mono_ae hφ_int.integrableOn (integrableOn_const (hs := measure_ne_top _ _)) hae
      _ = -(((2 ^ i : ℕ) : ℝ) ^ d * μbar.real (dyadicAnchorSet X₀ i) * a (2 ^ (i + 1))) := by
          rw [setIntegral_const, smul_eq_mul, hS_real i]; ring
  rw [hint_eq, ← hsum_int.tsum_eq]
  calc (∑' i, ∫ q in S i, potentialOfSeq X₀ a q.1 ∂μbar)
      ≤ ∑' i, -(((2 ^ i : ℕ) : ℝ) ^ d * μbar.real (dyadicAnchorSet X₀ i) * a (2 ^ (i + 1))) :=
        hsum_int.summable.tsum_le_tsum hterm_le hsum_a.neg
    _ = -(∑' i, ((2 ^ i : ℕ) : ℝ) ^ d * μbar.real (dyadicAnchorSet X₀ i) * a (2 ^ (i + 1))) :=
        tsum_neg
    _ = -c * ∑' i, p i * (((2 ^ i : ℕ) : ℝ) ^ d * a (2 ^ (i + 1))) := by
        rw [neg_mul, ← tsum_mul_left]; congr 1
        exact tsum_congr fun i ↦ by simp only [p]; field_simp [hc_ne]

end Lemma310

/-! ### 3. Theorem 3.6 (`thm:existence`): Freezing Potentials from Dyadic Decay Bounds -/

section Theorem36

/-- Bundled freezing-transition conclusions at critical inverse temperature `βc` relative to a
subshift `X₀`: `φ` has a freezing phase transition at `βc`, `ES(β φ) = MME(X₀)` for `β > βc`,
`ZTA(φ) = MME(X₀)`, `μ(X₀) = 0` for `β < βc` and `μ ∈ ES(β φ)`, and `FreezesOnAt X₀ φ βc`
whenever `X₀` is the smallest subshift containing the supports of `MME(X₀)`. -/
def HasSubshiftFreezingTransition {A : Type*} [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    {d : ℕ} [OpensMeasurableSpace ((Fin d → ℤ) → A)] (X₀ : Subshift A (Fin d → ℤ))
    (φ : ((Fin d → ℤ) → A) → ℝ) (βc : ℝ) : Prop :=
  HasFreezingPhaseTransition φ βc ∧
    (∀ β > βc, zdEquilibriumStates (fun x ↦ β * φ x) = zdMME X₀) ∧
    zdZeroTempAccum φ = zdMME X₀ ∧
    (∀ β < βc, ∀ μ ∈ zdEquilibriumStates (fun x ↦ β * φ x),
      (μ : Measure ((Fin d → ℤ) → A)) X₀.carrier = 0) ∧
    (IsSmallestSubshiftContainingSupports X₀ (zdMME X₀) → FreezesOnAt X₀ φ βc)

@[simp]
lemma hasSubshiftFreezingTransition_iff {A : Type*} [Fintype A] [TopologicalSpace A]
    [MeasurableSpace A] {d : ℕ} [OpensMeasurableSpace ((Fin d → ℤ) → A)]
    (X₀ : Subshift A (Fin d → ℤ)) (φ : ((Fin d → ℤ) → A) → ℝ) (βc : ℝ) :
    HasSubshiftFreezingTransition X₀ φ βc ↔
      HasFreezingPhaseTransition φ βc ∧
        (∀ β > βc, zdEquilibriumStates (fun x ↦ β * φ x) = zdMME X₀) ∧
        zdZeroTempAccum φ = zdMME X₀ ∧
        (∀ β < βc, ∀ μ ∈ zdEquilibriumStates (fun x ↦ β * φ x),
          (μ : Measure ((Fin d → ℤ) → A)) X₀.carrier = 0) ∧
        (IsSmallestSubshiftContainingSupports X₀ (zdMME X₀) → FreezesOnAt X₀ φ βc) := Iff.rfl

private lemma integral_potentialOfSeq_eq_zero_of_supp {A : Type*} [TopologicalSpace A]
    [MeasurableSpace A] {d : ℕ} {X₀ : Subshift A (Fin d → ℤ)} {a : ℕ → ℝ}
    {μ : Measure ((Fin d → ℤ) → A)} (hsupp : μ X₀.carrierᶜ = 0) :
    ∫ x, potentialOfSeq X₀ a x ∂μ = 0 := by
  have hae : potentialOfSeq X₀ a =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hsupp] with x hx
    exact potentialOfSeq_eq_zero_of_mem (not_not.mp hx)
  rw [integral_congr_ae hae, integral_zero]

variable {A : Type*} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] {d : ℕ}

private lemma ergodic_entropy_add_integral_lt_repaired (hd : 0 < d) {X₀ : Subshift A (Fin d → ℤ)}
    (hX₀ : X₀.carrier.Nonempty) {a : ℕ → ℝ} (ha_anti : Antitone a) (ha_nonneg : ∀ j, 0 ≤ a j)
    (ha_tend : Tendsto a atTop (𝓝 0))
    (ha_bound : ∀ i : ℕ,
      (Real.log (if i = 0 then Fintype.card A else zdLanguageCard X₀ (2 ^ i)) /
          ((2 ^ i : ℕ) : ℝ) ^ d - zdTopEntropy X₀) +
        (2 * max (Real.log i) 0 + 3) / ((2 ^ i : ℕ) : ℝ) ^ d ≤ a (2 ^ (i + 1)))
    {μ : Measure ((Fin d → ℤ) → A)} [IsProbabilityMeasure μ]
    (hμ_erg : IsZdShiftErgodic μ) (hμ_null : μ X₀.carrier = 0) :
    zdMeasureEntropy μ + ∫ x, potentialOfSeq X₀ a x ∂μ < zdTopEntropy X₀ := by
  obtain ⟨μbar, hμbar⟩ := exists_ergodicJoining hμ_erg
  rw [isErgodicJoining_def] at hμbar
  have hjoin := hμbar.1
  let c := μbar.real (dyadicBaseSet X₀)
  let p := fun i : ℕ ↦ μbar.real (dyadicAnchorSet X₀ i) / c
  let M := fun i : ℕ ↦ if i = 0 then Fintype.card A else zdLanguageCard X₀ (2 ^ i)
  obtain ⟨hc_pos, hKac, _, hsum_ent, hent_lt⟩ := dyadic_entropy_bound_repaired hd hX₀ hjoin
  have hc_ne : c ≠ 0 := hc_pos.ne'
  obtain ⟨hsum_pot, hpot_le⟩ :=
    dyadic_potential_integral_bound ha_anti ha_nonneg ha_tend hμ_null hjoin
  have hsum_top : Summable (fun i : ℕ ↦ p i * (((2 ^ i : ℕ) : ℝ) ^ d * zdTopEntropy X₀)) :=
    (hKac.summable.mul_left (c⁻¹ * zdTopEntropy X₀)).congr fun i ↦ by simp only [p]; ring
  have htop_eq : zdTopEntropy X₀ =
      c * ∑' i : ℕ, p i * (((2 ^ i : ℕ) : ℝ) ^ d * zdTopEntropy X₀) := by
    rw [← tsum_mul_left]
    have h1 : (fun i : ℕ ↦ c * (p i * (((2 ^ i : ℕ) : ℝ) ^ d * zdTopEntropy X₀))) =
        fun i ↦ zdTopEntropy X₀ * (((2 ^ i : ℕ) : ℝ) ^ d * μbar.real (dyadicAnchorSet X₀ i)) :=
      funext fun i ↦ by simp only [p]; field_simp [hc_ne]
    rw [h1, tsum_mul_left, hKac.tsum_eq, mul_one]
  have hterm : ∀ i : ℕ,
      p i * (3 + 2 * max (Real.log i) 0 + Real.log (M i)) -
        p i * (((2 ^ i : ℕ) : ℝ) ^ d * a (2 ^ (i + 1))) ≤
        p i * (((2 ^ i : ℕ) : ℝ) ^ d * zdTopEntropy X₀) := by
    intro i
    have h2d_pos : (0 : ℝ) < ((2 ^ i : ℕ) : ℝ) ^ d := by positivity
    have hM_cast : (if i = 0 then (Fintype.card A : ℝ) else (zdLanguageCard X₀ (2 ^ i) : ℝ)) =
        (M i : ℝ) := by rcases i with _ | m <;> simp [M]
    have hb := mul_le_mul_of_nonneg_left (ha_bound i) h2d_pos.le
    rw [hM_cast] at hb
    have hsim : ((2 ^ i : ℕ) : ℝ) ^ d *
        ((Real.log (M i) / ((2 ^ i : ℕ) : ℝ) ^ d - zdTopEntropy X₀) +
          (2 * max (Real.log i) 0 + 3) / ((2 ^ i : ℕ) : ℝ) ^ d) =
        3 + 2 * max (Real.log i) 0 + Real.log (M i) -
          ((2 ^ i : ℕ) : ℝ) ^ d * zdTopEntropy X₀ := by
      field_simp [h2d_pos.ne']; ring
    rw [hsim] at hb
    nlinarith [div_nonneg (measureReal_nonneg (μ := μbar) (s := dyadicAnchorSet X₀ i)) hc_pos.le]
  have htsum_sub : (∑' i, p i * (3 + 2 * max (Real.log i) 0 + Real.log (M i))) -
      (∑' i, p i * (((2 ^ i : ℕ) : ℝ) ^ d * a (2 ^ (i + 1)))) ≤
      ∑' i, p i * (((2 ^ i : ℕ) : ℝ) ^ d * zdTopEntropy X₀) := by
    rw [← hsum_ent.tsum_sub hsum_pot]
    exact (hsum_ent.sub hsum_pot).tsum_le_tsum hterm hsum_top
  linarith [hent_lt, hpot_le, htop_eq, mul_le_mul_of_nonneg_left htsum_sub hc_pos.le]

/-- **Theorem 3.6 (`thm:existence`, repaired at `i = 0`)**: for `d ≥ 1`, any proper nonempty
subshift `X₀`, and any positive antitone sequence `a → 0` satisfying the repaired dyadic decay
bound (using `|A|` at `i = 0`), `φ = potentialOfSeq X₀ a` satisfies all conditions and conclusions
of Proposition 3.5 (`lem:special-class`). -/
theorem thm_existence_repaired (hd : 0 < d) {X₀ : Subshift A (Fin d → ℤ)}
    (hX₀ : X₀.carrier.Nonempty) (hproper : X₀.carrier ≠ Set.univ)
    {a : ℕ → ℝ} (ha_pos : ∀ j, 0 < a j) (ha_anti : Antitone a)
    (ha_tend : Tendsto a atTop (𝓝 0))
    (ha_bound : ∀ i : ℕ,
      (Real.log (if i = 0 then Fintype.card A else zdLanguageCard X₀ (2 ^ i)) /
          ((2 ^ i : ℕ) : ℝ) ^ d - zdTopEntropy X₀) +
        (2 * max (Real.log i) 0 + 3) / ((2 ^ i : ℕ) : ℝ) ^ d ≤ a (2 ^ (i + 1))) :
    let φ := potentialOfSeq X₀ a
    Continuous φ ∧
      (∀ x ∈ X₀.carrier, φ x = 0) ∧
      (∀ x ∉ X₀.carrier, φ x < 0) ∧
      zdPressureFn φ 1 = zdTopEntropy X₀ ∧
      zdEquilibriumStates φ = zdMME X₀ ∧
      ∃ βc ∈ Set.Ioc (0 : ℝ) 1, HasSubshiftFreezingTransition X₀ φ βc := by
  intro φ
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j ↦ (ha_pos j).le
  have hφ_cont : Continuous φ := continuous_potentialOfSeq ha_anti ha_nonneg ha_tend
  have hzero : ∀ x ∈ X₀.carrier, φ x = 0 := fun _ hx ↦ potentialOfSeq_eq_zero_of_mem hx
  have hneg : ∀ x ∉ X₀.carrier, φ x < 0 := fun _ hx ↦ potentialOfSeq_neg_of_not_mem ha_pos hx
  obtain ⟨μ₀, hμ₀⟩ := zdMME_nonempty hX₀
  have hμ₀_on := (mem_zdMME_iff.mp hμ₀).1
  have hP_ge : zdTopEntropy X₀ ≤ zdPressure φ := by
    have h := le_zdPressure hφ_cont (mem_zdInvariantProbOn_iff.mp hμ₀_on).1
    rw [(mem_zdMME_iff.mp hμ₀).2,
      integral_potentialOfSeq_eq_zero_of_supp (mem_zdInvariantProbOn_iff.mp hμ₀_on).2,
      add_zero] at h
    exact h
  have hES_sub : zdEquilibriumStates φ ⊆ zdInvariantProb A d := fun _ h ↦
    (mem_zdEquilibriumStates_iff.mp h).1
  obtain ⟨η, hη_es, hη_erg⟩ := exists_isZdShiftErgodic_of_isCompact_face hES_sub
    (zdEquilibriumStates_nonempty hφ_cont) (isCompact_zdEquilibriumStates hφ_cont)
    (fun hμ hμ₁ hμ₂ ha hb hab hcomb ↦
      zdEquilibriumStates_isFace hd hφ_cont hμ hμ₁ hμ₂ ha hb hab hcomb)
  have hP_le : zdPressure φ ≤ zdTopEntropy X₀ := by
    rcases hη_erg.measure_subshift_zero_or_compl_zero X₀ with hnull | hsupp
    · linarith [ergodic_entropy_add_integral_lt_repaired hd hX₀ ha_anti ha_nonneg ha_tend
        ha_bound hη_erg hnull, (mem_zdEquilibriumStates_iff.mp hη_es).2]
    · have hint := integral_potentialOfSeq_eq_zero_of_supp (a := a) hsupp
      have hent := zdMeasureEntropy_le_zdTopEntropy hX₀
        (hμ := mem_zdInvariantProb_iff.mp (mem_zdEquilibriumStates_iff.mp hη_es).1) hsupp
      linarith [(mem_zdEquilibriumStates_iff.mp hη_es).2]
  have hP_eq : zdPressure φ = zdTopEntropy X₀ := le_antisymm hP_le hP_ge
  have hp1 : zdPressureFn φ 1 = zdTopEntropy X₀ := by simpa [zdPressureFn_def] using hP_eq
  have hES_eq : zdEquilibriumStates φ = zdMME X₀ := by
    refine subset_antisymm ?_ ?_
    · refine subset_of_ergodic_subset_closed_convex hES_sub (isCompact_zdEquilibriumStates hφ_cont)
        (convex_toMeasure_image_zdEquilibriumStates hd hφ_cont)
        (fun hμ hμ₁ hμ₂ ha hb hab hcomb ↦
          zdEquilibriumStates_isFace hd hφ_cont hμ hμ₁ hμ₂ ha hb hab hcomb)
        (isClosed_zdMME hX₀) (convex_toMeasure_image_zdMME hd X₀) fun μ hμ hμ_erg ↦ ?_
      rcases hμ_erg.measure_subshift_zero_or_compl_zero X₀ with hnull | hsupp
      · linarith [ergodic_entropy_add_integral_lt_repaired hd hX₀ ha_anti ha_nonneg ha_tend
          ha_bound hμ_erg hnull, (mem_zdEquilibriumStates_iff.mp hμ).2, hP_eq]
      · rw [mem_zdMME_iff, mem_zdInvariantProbOn_iff]
        refine ⟨⟨(mem_zdEquilibriumStates_iff.mp hμ).1, hsupp⟩, ?_⟩
        linarith [integral_potentialOfSeq_eq_zero_of_supp (a := a) hsupp,
          (mem_zdEquilibriumStates_iff.mp hμ).2, hP_eq]
    · intro μ hμ
      rw [mem_zdMME_iff, mem_zdInvariantProbOn_iff] at hμ
      rw [mem_zdEquilibriumStates_iff]
      refine ⟨hμ.1.1, ?_⟩
      rw [hμ.2, integral_potentialOfSeq_eq_zero_of_supp hμ.1.2, add_zero, hP_eq]
  exact ⟨hφ_cont, hzero, hneg, hp1, hES_eq,
    prop_special_class hd hX₀ hproper hφ_cont hzero hneg hp1 hES_eq⟩

/-- **Theorem 3.6 (`thm:existence`, verbatim under `zdLanguageCard X₀ 1 = Fintype.card A`)**. -/
theorem thm_existence_of_all_symbols (hd : 0 < d) {X₀ : Subshift A (Fin d → ℤ)}
    (hX₀ : X₀.carrier.Nonempty) (hproper : X₀.carrier ≠ Set.univ)
    (hall : zdLanguageCard X₀ 1 = Fintype.card A)
    {a : ℕ → ℝ} (ha_pos : ∀ j, 0 < a j) (ha_anti : Antitone a)
    (ha_tend : Tendsto a atTop (𝓝 0))
    (ha_bound : ∀ i : ℕ,
      (Real.log (zdLanguageCard X₀ (2 ^ i)) / ((2 ^ i : ℕ) : ℝ) ^ d - zdTopEntropy X₀) +
        (2 * max (Real.log i) 0 + 3) / ((2 ^ i : ℕ) : ℝ) ^ d ≤ a (2 ^ (i + 1))) :
    let φ := potentialOfSeq X₀ a
    Continuous φ ∧
      (∀ x ∈ X₀.carrier, φ x = 0) ∧
      (∀ x ∉ X₀.carrier, φ x < 0) ∧
      zdPressureFn φ 1 = zdTopEntropy X₀ ∧
      zdEquilibriumStates φ = zdMME X₀ ∧
      ∃ βc ∈ Set.Ioc (0 : ℝ) 1, HasSubshiftFreezingTransition X₀ φ βc :=
  thm_existence_repaired hd hX₀ hproper ha_pos ha_anti ha_tend fun i ↦ by
    rcases i with _ | m
    · simpa [hall] using ha_bound 0
    · simpa using ha_bound (m + 1)

/-- **Theorem 3.6 (`thm:existence`, verbatim decay freezes for every proper subshift)**: even when
`L₁(X₀) ⊊ A`, positive rescaling shows that `φ = potentialOfSeq X₀ a` freezes at some `βc > 0`. -/
theorem thm_existence_verbatim_freezes (hd : 0 < d) {X₀ : Subshift A (Fin d → ℤ)}
    (hX₀ : X₀.carrier.Nonempty) (hproper : X₀.carrier ≠ Set.univ)
    {a : ℕ → ℝ} (ha_pos : ∀ j, 0 < a j) (ha_anti : Antitone a)
    (ha_tend : Tendsto a atTop (𝓝 0))
    (ha_bound : ∀ i : ℕ,
      (Real.log (zdLanguageCard X₀ (2 ^ i)) / ((2 ^ i : ℕ) : ℝ) ^ d - zdTopEntropy X₀) +
        (2 * max (Real.log i) 0 + 3) / ((2 ^ i : ℕ) : ℝ) ^ d ≤ a (2 ^ (i + 1))) :
    let φ := potentialOfSeq X₀ a
    Continuous φ ∧ ∃ βc : ℝ, 0 < βc ∧ HasSubshiftFreezingTransition X₀ φ βc := by
  intro φ
  let R₀ : ℝ := (Real.log (Fintype.card A) - zdTopEntropy X₀) + 3
  let c : ℝ := max 1 (R₀ / a 2)
  have hc_ge_one : 1 ≤ c := le_max_left _ _
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc_ge_one
  let b : ℕ → ℝ := fun j ↦ c * a j
  have hb_bound : ∀ i : ℕ,
      (Real.log (if i = 0 then Fintype.card A else zdLanguageCard X₀ (2 ^ i)) /
          ((2 ^ i : ℕ) : ℝ) ^ d - zdTopEntropy X₀) +
        (2 * max (Real.log i) 0 + 3) / ((2 ^ i : ℕ) : ℝ) ^ d ≤ b (2 ^ (i + 1)) := by
    intro i
    rcases i with _ | m
    · simp only [↓reduceIte, pow_zero, Nat.cast_one, one_pow, div_one, Nat.cast_zero, Real.log_zero,
        max_self, mul_zero, zero_add, pow_one, b]
      have hmul := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (R₀ / a 2)) (ha_pos 2).le
      rwa [div_mul_cancel₀ _ (ha_pos 2).ne'] at hmul
    · simp only [Nat.succ_ne_zero, ↓reduceIte, b]
      exact (ha_bound (m + 1)).trans (le_mul_of_one_le_left (ha_pos _).le hc_ge_one)
  have hsmul : potentialOfSeq X₀ b = fun x ↦ c * φ x :=
    funext fun x ↦ (potentialOfSeq_smul X₀ a c x).symm
  obtain ⟨_, _, _, _, _, βc', hβc'_mem, hfr', hes', hzta', hbelow', _⟩ :=
    thm_existence_repaired hd hX₀ hproper (fun j ↦ mul_pos hc_pos (ha_pos j))
      (fun _ _ h ↦ mul_le_mul_of_nonneg_left (ha_anti h) hc_pos.le)
      (by simpa [b, mul_zero] using ha_tend.const_mul c) hb_bound
  rw [hsmul] at hfr' hes' hzta' hbelow'
  have hmul_eq : ∀ β : ℝ, (fun x ↦ β * φ x) = fun x ↦ (β / c) * (c * φ x) := fun β ↦
    funext fun x ↦ by rw [← mul_assoc, div_mul_cancel₀ _ hc_pos.ne']
  refine ⟨continuous_potentialOfSeq ha_anti (fun j ↦ (ha_pos j).le) ha_tend, c * βc',
    mul_pos hc_pos hβc'_mem.1, (hasFreezingPhaseTransition_smul hc_pos).mp hfr',
    fun β hβ ↦ by rw [hmul_eq β]; exact hes' (β / c) ((lt_div_iff₀ hc_pos).mpr (by linarith)),
    (zdZeroTempAccum_smul hc_pos).symm.trans hzta',
    fun β hβ μ hμ ↦ by
      rw [hmul_eq β] at hμ; exact hbelow' (β / c) ((div_lt_iff₀ hc_pos).mpr (by linarith)) μ hμ,
    fun hsmall ↦ freezesOnAt_iff.mpr ⟨(hasFreezingPhaseTransition_smul hc_pos).mp hfr',
      ((zdZeroTempAccum_smul hc_pos).symm.trans hzta').symm ▸ hsmall⟩⟩

end Theorem36

/-! ### 4. Theorem A (`thm:A`): Canonical Explicit Freezing Potential -/

section TheoremA

private lemma zdLanguageCard_two_mul_le {A : Type*} [Finite A] [TopologicalSpace A] {d : ℕ}
    (X₀ : Subshift A (Fin d → ℤ)) (n : ℕ) :
    zdLanguageCard X₀ (2 * n) ≤ zdLanguageCard X₀ n ^ (2 ^ d) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [mul_zero]; exact Nat.le_self_pow (Nat.two_pow_pos d).ne' _
  let W2 : Finset (ergBox d (2 * n) → A) :=
    Finset.univ.filter fun w ↦ w ∈ zdBoxPatterns X₀.carrier (ergBox d (2 * n))
  let W1 : Finset (ergBox d n → A) :=
    Finset.univ.filter fun w ↦ w ∈ zdBoxPatterns X₀.carrier (ergBox d n)
  let split : (ergBox d (2 * n) → A) → ((Fin d → Fin 2) → (ergBox d n → A)) :=
    fun w ε u ↦ w ⟨u.1 + fun r ↦ (ε r : ℤ) * (n : ℤ), mem_ergBox.mpr fun r ↦ by
      have hu := mem_ergBox.mp u.2 r
      have hε : (ε r : ℤ) = 0 ∨ (ε r : ℤ) = 1 := by have := (ε r).2; omega
      simp only [Pi.add_apply]; push_cast; rcases hε with h | h <;> rw [h] <;> omega⟩
  have hsplit_inj : Function.Injective split := by
    intro w₁ w₂ heq; ext ⟨v, hv⟩
    have hvr := mem_ergBox.mp hv
    let ε : Fin d → Fin 2 := fun r ↦ ⟨(v r / (n : ℤ)).toNat, by
      have h := hvr r; push_cast at h
      have h1 : 0 ≤ v r / (n : ℤ) := Int.ediv_nonneg h.1 (by omega)
      have h2 : v r / (n : ℤ) < 2 := Int.ediv_lt_of_lt_mul (by omega) (by linarith)
      omega⟩
    let u : ergBox d n := ⟨fun r ↦ v r % (n : ℤ), mem_ergBox.mpr fun r ↦
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩⟩
    have hv_eq : u.1 + (fun r ↦ (ε r : ℤ) * (n : ℤ)) = v := by
      ext r; have h := hvr r; push_cast at h
      have hcoe : ((ε r : ℕ) : ℤ) = v r / (n : ℤ) :=
        Int.toNat_of_nonneg (Int.ediv_nonneg h.1 (by omega))
      simp only [Pi.add_apply, u, hcoe]
      linarith [Int.mul_ediv_add_emod (v r) (n : ℤ)]
    have hsub : (⟨u.1 + fun r ↦ (ε r : ℤ) * (n : ℤ), hv_eq.symm ▸ hv⟩ : ergBox d (2 * n)) =
        ⟨v, hv⟩ := Subtype.ext hv_eq
    simpa only [split, hsub] using congrFun (congrFun heq ε) u
  have hsplit_maps : ∀ w ∈ W2, split w ∈ Fintype.piFinset (fun _ : Fin d → Fin 2 ↦ W1) := by
    intro w hw
    simp only [W2, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨z, hzX, hzw⟩ := mem_zdBoxPatterns.mp hw
    rw [Fintype.mem_piFinset]; intro ε
    simp only [W1, Finset.mem_filter, Finset.mem_univ, true_and, mem_zdBoxPatterns]
    let s : Fin d → ℤ := fun r ↦ (ε r : ℤ) * (n : ℤ)
    refine ⟨shift s z, X₀.mapsTo s hzX, fun u ↦ ?_⟩
    simp only [shift_apply, split, add_comm s u.1]; exact hzw ⟨u.1 + s, _⟩
  rw [← card_filter_zdBoxPatterns X₀ (2 * n), ← card_filter_zdBoxPatterns X₀ n]
  calc W2.card = (W2.image split).card := (Finset.card_image_of_injective W2 hsplit_inj).symm
    _ ≤ (Fintype.piFinset (fun _ : Fin d → Fin 2 ↦ W1)).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr hsplit_maps)
    _ = W1.card ^ (2 ^ d) := by simp [Fintype.card_piFinset]

variable {A : Type*} [Fintype A] [TopologicalSpace A] {d : ℕ}

/-- The explicit dyadic level `b_i = (log M_i / 2^{id} - h_top(X₀)) + (2 log^+ i + 3) / 2^{id}`
with `M_0 = |A|` and `M_i = zdLanguageCard X₀ (2 ^ i)` for `i ≥ 1`. -/
def explicitDyadicLevel (X₀ : Subshift A (Fin d → ℤ)) (i : ℕ) : ℝ :=
  (Real.log (if i = 0 then Fintype.card A else zdLanguageCard X₀ (2 ^ i)) /
      ((2 ^ i : ℕ) : ℝ) ^ d - zdTopEntropy X₀) +
    (2 * max (Real.log i) 0 + 3) / ((2 ^ i : ℕ) : ℝ) ^ d

lemma explicitDyadicLevel_def (X₀ : Subshift A (Fin d → ℤ)) (i : ℕ) :
    explicitDyadicLevel X₀ i =
      (Real.log (if i = 0 then Fintype.card A else zdLanguageCard X₀ (2 ^ i)) /
          ((2 ^ i : ℕ) : ℝ) ^ d - zdTopEntropy X₀) +
        (2 * max (Real.log i) 0 + 3) / ((2 ^ i : ℕ) : ℝ) ^ d := by rfl

/-- The explicit positive decreasing sequence `a_j = explicitDyadicLevel X₀ (Nat.log 2 (j - 1))`,
satisfying `a_j = b_i` whenever `2 ^ i < j ≤ 2 ^ (i + 1)`. -/
def explicitFreezingSeq (X₀ : Subshift A (Fin d → ℤ)) (j : ℕ) : ℝ :=
  explicitDyadicLevel X₀ (Nat.log 2 (j - 1))

lemma explicitFreezingSeq_def (X₀ : Subshift A (Fin d → ℤ)) (j : ℕ) :
    explicitFreezingSeq X₀ j = explicitDyadicLevel X₀ (Nat.log 2 (j - 1)) := by rfl

/-- The canonical explicit freezing potential `φ = potentialOfSeq X₀ (explicitFreezingSeq X₀)`
for Theorem A (`thm:A`). -/
def explicitFreezingPotential (X₀ : Subshift A (Fin d → ℤ)) : ((Fin d → ℤ) → A) → ℝ :=
  potentialOfSeq X₀ (explicitFreezingSeq X₀)

lemma explicitFreezingPotential_def (X₀ : Subshift A (Fin d → ℤ)) :
    explicitFreezingPotential X₀ = potentialOfSeq X₀ (explicitFreezingSeq X₀) := by rfl

lemma explicitDyadicLevel_pos {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty) (i : ℕ) :
    0 < explicitDyadicLevel X₀ i := by
  have h1 : 0 ≤ Real.log (if i = 0 then Fintype.card A else zdLanguageCard X₀ (2 ^ i)) /
      ((2 ^ i : ℕ) : ℝ) ^ d - zdTopEntropy X₀ := by
    rcases i with _ | m
    · simp only [↓reduceIte, pow_zero, Nat.cast_one, one_pow, div_one, sub_nonneg]
      exact zdTopEntropy_le_log_card hX₀
    · simp only [Nat.succ_ne_zero, ↓reduceIte, sub_nonneg]
      exact zdTopEntropy_le_div hX₀ Nat.one_le_two_pow
  exact add_pos_of_nonneg_of_pos h1
    (div_pos (by linarith [le_max_right (Real.log i) 0]) (by positivity))

lemma explicitDyadicLevel_antitone (hd : 0 < d) {X₀ : Subshift A (Fin d → ℤ)}
    (hX₀ : X₀.carrier.Nonempty) : Antitone (explicitDyadicLevel X₀) := by
  refine antitone_nat_of_succ_le fun i ↦ add_le_add (sub_le_sub_right ?_ _) ?_
  · have h2d_pos : (0 : ℝ) < ((2 ^ i : ℕ) : ℝ) ^ d := by positivity
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hpow_succ : ((2 ^ (i + 1) : ℕ) : ℝ) ^ d = (2 : ℝ) ^ d * ((2 ^ i : ℕ) : ℝ) ^ d := by
      rw [pow_succ', Nat.cast_mul, mul_pow, Nat.cast_ofNat]
    rw [hpow_succ]
    rcases i with _ | m
    · simp only [↓reduceIte, Nat.succ_ne_zero, zero_add, pow_zero, pow_one, Nat.cast_one, one_pow,
        div_one, mul_one]
      have hcard := zdLanguageCard_le_card_pow X₀ 2
      have hlog : Real.log (zdLanguageCard X₀ 2) ≤ (2 : ℝ) ^ d * Real.log (Fintype.card A) := by
        have h := Real.log_le_log (Nat.cast_pos.mpr (one_le_zdLanguageCard hX₀ 2))
          (by exact_mod_cast hcard :
            (zdLanguageCard X₀ 2 : ℝ) ≤ ((Fintype.card A ^ (2 ^ d) : ℕ) : ℝ))
        simpa [Nat.cast_pow, Real.log_pow] using h
      exact (div_le_iff₀ h2_pos).mpr (by linarith)
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hcard := zdLanguageCard_two_mul_le X₀ (2 ^ (m + 1))
      rw [← pow_succ'] at hcard
      have hlog : Real.log (zdLanguageCard X₀ (2 ^ (m + 2))) ≤
          (2 : ℝ) ^ d * Real.log (zdLanguageCard X₀ (2 ^ (m + 1))) := by
        have h := Real.log_le_log (Nat.cast_pos.mpr (one_le_zdLanguageCard hX₀ _))
          (by exact_mod_cast hcard :
            (zdLanguageCard X₀ (2 ^ (m + 2)) : ℝ) ≤
              ((zdLanguageCard X₀ (2 ^ (m + 1)) ^ (2 ^ d) : ℕ) : ℝ))
        simpa [Nat.cast_pow, Real.log_pow] using h
      rw [div_le_div_iff₀ (mul_pos h2_pos h2d_pos) h2d_pos]
      nlinarith
  · have h2d_ge : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    have hpow_succ : ((2 ^ (i + 1) : ℕ) : ℝ) ^ d = (2 : ℝ) ^ d * ((2 ^ i : ℕ) : ℝ) ^ d := by
      rw [pow_succ', Nat.cast_mul, mul_pow, Nat.cast_ofNat]
    rw [hpow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum : 2 * max (Real.log (i + 1 : ℕ)) 0 + 3 ≤
        (2 : ℝ) ^ d * (2 * max (Real.log i) 0 + 3) := by
      rcases i with _ | _ | m
      · simp; linarith
      · simp only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, Real.log_one, max_self,
          mul_zero, zero_add]
        rw [max_eq_left (Real.log_nonneg (by norm_num))]
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      · have hlog_nn : 0 ≤ Real.log ((m + 2 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ m + 2 by omega))
        have hlog1_nn : 0 ≤ Real.log ((m + 3 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ m + 3 by omega))
        have hsq : ((m + 3 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast (show m + 3 ≤ (m + 2) ^ 2 by nlinarith)
        have hlog_sq : Real.log ((m + 3 : ℕ) : ℝ) ≤ 2 * Real.log ((m + 2 : ℕ) : ℝ) := by
          simpa [Real.log_pow] using Real.log_le_log (by positivity) hsq
        rw [max_eq_left hlog1_nn, max_eq_left hlog_nn]; nlinarith
    have hmul := mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ ((2 ^ i : ℕ) : ℝ) ^ d)
    linarith

lemma tendsto_explicitDyadicLevel (hd : 0 < d) {X₀ : Subshift A (Fin d → ℤ)}
    (hX₀ : X₀.carrier.Nonempty) : Tendsto (explicitDyadicLevel X₀) atTop (𝓝 0) := by
  have h1 : Tendsto (fun i : ℕ ↦
      Real.log (if i = 0 then Fintype.card A else zdLanguageCard X₀ (2 ^ i)) /
        ((2 ^ i : ℕ) : ℝ) ^ d - zdTopEntropy X₀) atTop (𝓝 0) := by
    have hbase := ((tendsto_log_zdLanguageCard_div_zdTopEntropy hX₀).comp
      tendsto_two_pow_atTop).sub_const (zdTopEntropy X₀)
    rw [sub_self] at hbase
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    simp only [Function.comp_def, show i ≠ 0 by omega, ↓reduceIte]
  have h2 : Tendsto (fun i : ℕ ↦ (2 * max (Real.log i) 0 + 3) / ((2 ^ i : ℕ) : ℝ) ^ d)
      atTop (𝓝 0) := by
    have hgeom1 : Tendsto (fun i : ℕ ↦ (i : ℝ) * ((2 : ℝ)⁻¹) ^ i) atTop (𝓝 0) := by
      simpa [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1
        (show ‖(2 : ℝ)⁻¹‖ < 1 by norm_num)).tendsto_atTop_zero
    have hgeom0 : Tendsto (fun i : ℕ ↦ ((2 : ℝ)⁻¹) ^ i) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hup : Tendsto (fun i : ℕ ↦ 2 * ((i : ℝ) * ((2 : ℝ)⁻¹) ^ i) + 3 * ((2 : ℝ)⁻¹) ^ i)
        atTop (𝓝 0) := by simpa using (hgeom1.const_mul 2).add (hgeom0.const_mul 3)
    refine squeeze_zero (fun i ↦ div_nonneg (by linarith [le_max_right (Real.log i) 0])
        (by positivity)) (fun i ↦ ?_) hup
    calc (2 * max (Real.log i) 0 + 3) / ((2 ^ i : ℕ) : ℝ) ^ d
        ≤ (2 * (i : ℝ) + 3) / (2 : ℝ) ^ i :=
          (div_le_div_of_nonneg_right (by linarith [max_log_nat_le i]) (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_pow_of_pos hd i))
      _ = 2 * ((i : ℝ) * ((2 : ℝ)⁻¹) ^ i) + 3 * ((2 : ℝ)⁻¹) ^ i := by rw [inv_pow]; ring
  have hsum : Tendsto (fun i : ℕ ↦
      (Real.log (if i = 0 then Fintype.card A else zdLanguageCard X₀ (2 ^ i)) /
          ((2 ^ i : ℕ) : ℝ) ^ d - zdTopEntropy X₀) +
        (2 * max (Real.log i) 0 + 3) / ((2 ^ i : ℕ) : ℝ) ^ d) atTop (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  exact hsum

lemma explicitFreezingSeq_two_pow_succ (X₀ : Subshift A (Fin d → ℤ)) (i : ℕ) :
    explicitFreezingSeq X₀ (2 ^ (i + 1)) = explicitDyadicLevel X₀ i := by
  have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hne : 2 ^ (i + 1) - 1 ≠ 0 := by rw [pow_succ]; omega
  have hlog : Nat.log 2 (2 ^ (i + 1) - 1) = i :=
    (Nat.log_eq_iff (Or.inr ⟨by omega, hne⟩)).mpr
      ⟨by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩
  simp only [explicitFreezingSeq, hlog]

lemma explicitFreezingSeq_pos {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty) (j : ℕ) :
    0 < explicitFreezingSeq X₀ j := explicitDyadicLevel_pos hX₀ _

lemma explicitFreezingSeq_antitone (hd : 0 < d) {X₀ : Subshift A (Fin d → ℤ)}
    (hX₀ : X₀.carrier.Nonempty) : Antitone (explicitFreezingSeq X₀) := fun _ _ h ↦
  explicitDyadicLevel_antitone hd hX₀ (Nat.log_mono_right (Nat.sub_le_sub_right h 1))

lemma tendsto_explicitFreezingSeq (hd : 0 < d) {X₀ : Subshift A (Fin d → ℤ)}
    (hX₀ : X₀.carrier.Nonempty) : Tendsto (explicitFreezingSeq X₀) atTop (𝓝 0) := by
  have hlog : Tendsto (fun j : ℕ ↦ Nat.log 2 (j - 1)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro k
    refine ⟨2 ^ k + 1, fun j hj ↦ ?_⟩
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
  exact (tendsto_explicitDyadicLevel hd hX₀).comp hlog

lemma shiftVar_explicitFreezingPotential_le (hd : 0 < d) {X₀ : Subshift A (Fin d → ℤ)}
    (hX₀ : X₀.carrier.Nonempty) (n : ℕ) :
    shiftVar (explicitFreezingPotential X₀) n ≤ explicitDyadicLevel X₀ (Nat.log 2 n) := by
  have : Nonempty A := ⟨hX₀.some 0⟩
  simpa [explicitFreezingPotential, explicitFreezingSeq] using
    shiftVar_potentialOfSeq_le (explicitFreezingSeq_antitone hd hX₀)
      (fun j ↦ (explicitFreezingSeq_pos hX₀ j).le) n

/-- **Theorem A (`thm:A`)**: for any proper nonempty subshift `X₀` of `A^(ℤ^d)` (`d ≥ 1`),
`explicitFreezingPotential X₀` is an explicit continuous potential with a freezing phase transition
at some `βc ∈ (0, 1]` such that `ES(β φ) = MME(X₀) = ZTA(φ)` for `β > βc`, `μ(X₀) = 0` for
`β < βc` and `μ ∈ ES(β φ)`, `FreezesOnAt X₀ φ βc` whenever `X₀` is the smallest subshift
containing the supports of `MME(X₀)`, and `var_n(φ) ≤ explicitDyadicLevel X₀ (Nat.log 2 n)`. -/
theorem thm_A [Nonempty A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (hd : 0 < d) {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty)
    (hproper : X₀.carrier ≠ Set.univ) :
    let φ := explicitFreezingPotential X₀
    Continuous φ ∧
      (∀ n : ℕ, shiftVar φ n ≤ explicitDyadicLevel X₀ (Nat.log 2 n)) ∧
      ∃ βc ∈ Set.Ioc (0 : ℝ) 1, HasSubshiftFreezingTransition X₀ φ βc := by
  have h := thm_existence_repaired hd hX₀ hproper (explicitFreezingSeq_pos hX₀)
    (explicitFreezingSeq_antitone hd hX₀) (tendsto_explicitFreezingSeq hd hX₀)
    (fun i ↦ (explicitFreezingSeq_two_pow_succ X₀ i).symm.le)
  exact ⟨h.1, shiftVar_explicitFreezingPotential_le hd hX₀, h.2.2.2.2.2⟩

end TheoremA

end Papers.arxiv_2504_20881
