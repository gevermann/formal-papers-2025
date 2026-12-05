module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derong Kong, Beibei Sun, Zhiqiang Wang,
   "Open dynamical systems with a moving hole", arXiv:2505.02336,
   https://arxiv.org/abs/2505.02336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.SymbolicFrostman
public import Papers.arxiv_2505_02336.Symbolic

/-!
# Symbolic Ultrametrics and Hausdorff Dimension of Alternating Stretch Classes

This module equips the moving-hole sequence space `ℕ → Fin m → Fin b` and the digit sequence space
`ℕ → Fin b` with their canonical first-difference symbolic ultrametrics, proves that both full
symbolic spaces have Hausdorff dimension `1`, introduces the alternating progressively overlapping /
totally distinct stretch classes `L({p_n}, {q_n})`, and proves via the last-digit `(1 / m)`-Hölder
projection and an explicit causal right-digit section that every alternating stretch class has
Hausdorff dimension at least `1 / m` (and in particular is uncountable).

## Main declarations

- `MovingHole.holeSeqDist`, `MovingHole.holeSeqMetricSpace`: the symbolic ultrametric
  `\varrho(\omega, \tau) = b^{-m \cdot \inf\{k : \omega^k \neq \tau^k\}}` on `ℕ → Fin m → Fin b`
  and its associated `MetricSpace` structure (`MovingHole.holeSeqDist_of_ne`,
  `MovingHole.holeSeqDist_of_ne_rpow`, `MovingHole.isUltrametricDist_holeSeqMetricSpace`).
- `MovingHole.digitSeqDist`, `MovingHole.digitSeqMetricSpace`: the `b`-adic first-difference
  ultrametric `\widetilde{\varrho}(d, d') = b^{-\inf\{k : d_k \neq d'_k\}}` on `ℕ → Fin b` and its
  associated `MetricSpace` structure (`MovingHole.digitSeqDist_of_ne`,
  `MovingHole.digitSeqDist_of_ne_rpow`, `MovingHole.isUltrametricDist_digitSeqMetricSpace`).
- `MovingHole.dimH_univ_digitSeqMetricSpace`, `MovingHole.dimH_univ_holeSeqMetricSpace`: full-space
  Hausdorff dimension `1` for `(ℕ → Fin b, digitSeqMetricSpace)` and
  `(ℕ → Fin m → Fin b, holeSeqMetricSpace)`.
- `MovingHole.stretchBound`, `MovingHole.alternatingStretchSet`: cumulative stretch indices
  `\ell_n = \sum_{i < n} (p_i + q_i) + m n` and the compact alternating stretch class
  `L(\{p_n\}, \{q_n\})`, together with projection helpers, compactness, and `[Nontrivial]`
  membership / non-membership witnesses (`MovingHole.isClosed_alternatingStretchSet`,
  `MovingHole.isCompact_alternatingStretchSet`, `MovingHole.exists_mem_alternatingStretchSet`,
  `MovingHole.exists_notMem_alternatingStretchSet`).
- `MovingHole.lastDigitProj`, `MovingHole.holderWith_lastDigitProj`,
  `MovingHole.dimH_ge_inv_of_surjOn_lastDigitProj`: last-digit projection `(ℕ → Fin m → Fin b) →
  (ℕ → Fin b)`, its `(1 / m)`-Hölder regularity with constant `1`, and the resulting `1 / m`
  Hausdorff dimension lower bound for sets projecting onto `ℕ → Fin b`.
- `MovingHole.rightDigitSection`, `MovingHole.lastDigitProj_rightDigitSection`,
  `MovingHole.rightDigitSection_mem_alternatingStretchSet`,
  `MovingHole.holeSeqDist_rightDigitSection_eq`,
  `MovingHole.pow_digitSeqDist_le_holeSeqDist_rightDigitSection`,
  `MovingHole.dimH_alternatingStretchSet_ge`, `MovingHole.uncountable_alternatingStretchSet`:
  explicit causal right-digit section `\Upsilon : (ℕ → Fin b) → (ℕ → Fin m → Fin b)` into
  `alternatingStretchSet b m p q`, exact power-`m` metric identity, and the lower bound
  `\dim_H L(\{p_n\}, \{q_n\}) \ge 1 / m`.

## Source correspondence

- `Revision-Kong-Sun-Wang-2025.tex`:
  - `\label{eq:metric-varrho}`: `MovingHole.holeSeqDist`, `MovingHole.holeSeqMetricSpace`,
    `MovingHole.dimH_univ_holeSeqMetricSpace`.
  - Section 4 (`\ell_n` and `L(\{p_n\}, \{q_n\})`) and `\label{lem:dimension-L}`:
    `MovingHole.digitSeqDist`, `MovingHole.digitSeqMetricSpace`,
    `MovingHole.dimH_univ_digitSeqMetricSpace`, `MovingHole.stretchBound`,
    `MovingHole.alternatingStretchSet`, `MovingHole.lastDigitProj`,
    `MovingHole.holderWith_lastDigitProj`, `MovingHole.dimH_ge_inv_of_surjOn_lastDigitProj`,
    `MovingHole.rightDigitSection`, `MovingHole.rightDigitSection_mem_alternatingStretchSet`,
    `MovingHole.holeSeqDist_rightDigitSection_eq`,
    `MovingHole.pow_digitSeqDist_le_holeSeqDist_rightDigitSection`,
    `MovingHole.dimH_alternatingStretchSet_ge`, `MovingHole.uncountable_alternatingStretchSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MovingHole

/-! ### Part 1: Symbolic Ultrametrics and Full-Space Hausdorff Dimension -/

section SymbolicUltrametrics

/-- The symbolic first-difference distance on moving-hole sequences `ℕ → Fin m → Fin b`, equal to
`0` on the diagonal and `(b ^ (m * firstDiff ω τ))⁻¹` when `ω ≠ τ`. -/
noncomputable def holeSeqDist (b m : ℕ) :
    (ℕ → Fin m → Fin b) → (ℕ → Fin m → Fin b) → ℝ :=
  PiNat.weightedSymDist (fun _ : Fin m → Fin b ↦ ((b : ℝ) ^ m)⁻¹)

/-- Definitional unfolding of `MovingHole.holeSeqDist` in terms of `PiNat.weightedSymDist`. -/
theorem holeSeqDist_def (b m : ℕ) (ω τ : ℕ → Fin m → Fin b) :
    holeSeqDist b m ω τ =
      PiNat.weightedSymDist (fun _ : Fin m → Fin b ↦ ((b : ℝ) ^ m)⁻¹) ω τ := rfl

@[simp, grind =]
theorem holeSeqDist_self (b m : ℕ) (ω : ℕ → Fin m → Fin b) :
    holeSeqDist b m ω ω = 0 :=
  PiNat.weightedSymDist_self _ ω

/-- Symmetry of `MovingHole.holeSeqDist`. -/
theorem holeSeqDist_comm (b m : ℕ) (ω τ : ℕ → Fin m → Fin b) :
    holeSeqDist b m ω τ = holeSeqDist b m τ ω :=
  PiNat.weightedSymDist_comm _ ω τ

/-- Nonnegativity of `MovingHole.holeSeqDist`. -/
theorem holeSeqDist_nonneg (b m : ℕ) (ω τ : ℕ → Fin m → Fin b) :
    0 ≤ holeSeqDist b m ω τ :=
  PiNat.weightedSymDist_nonneg (fun _ ↦ by positivity) ω τ

private lemma inv_natCast_pow_le_one (b m : ℕ) : ((b : ℝ) ^ m)⁻¹ ≤ 1 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · simp [zero_pow hm.ne']
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.mpr hb))

/-- Upper bound `holeSeqDist b m ω τ ≤ 1` for all `b`, `m`, `ω`, `τ`. -/
theorem holeSeqDist_le_one (b m : ℕ) (ω τ : ℕ → Fin m → Fin b) :
    holeSeqDist b m ω τ ≤ 1 :=
  PiNat.weightedSymDist_le_one (fun _ ↦ by positivity) (fun _ ↦ inv_natCast_pow_le_one b m) ω τ

/-- Explicit formula `holeSeqDist b m ω τ = ((b : ℝ) ^ (m * firstDiff ω τ))⁻¹` for distinct hole
sequences `ω ≠ τ`. -/
theorem holeSeqDist_of_ne {b m : ℕ} {ω τ : ℕ → Fin m → Fin b} (h : ω ≠ τ) :
    holeSeqDist b m ω τ = ((b : ℝ) ^ (m * PiNat.firstDiff ω τ))⁻¹ := by
  rw [holeSeqDist_def, PiNat.weightedSymDist_of_ne _ h, Finset.prod_const, Finset.card_range,
    inv_pow, ← pow_mul]

/-- Real-power form `holeSeqDist b m ω τ = (b : ℝ) ^ (-(m * firstDiff ω τ : ℝ))` for `0 < b` and
distinct hole sequences `ω ≠ τ`. -/
theorem holeSeqDist_of_ne_rpow {b m : ℕ} (hb : 0 < b) {ω τ : ℕ → Fin m → Fin b} (h : ω ≠ τ) :
    holeSeqDist b m ω τ = (b : ℝ) ^ (-(m * PiNat.firstDiff ω τ : ℝ)) := by
  rw [holeSeqDist_of_ne h, Real.rpow_neg (Nat.cast_pos.mpr hb).le,
    show (m * PiNat.firstDiff ω τ : ℝ) = ((m * PiNat.firstDiff ω τ : ℕ) : ℝ) by push_cast; rfl,
    Real.rpow_natCast]

/-- The symbolic ultrametric space structure on `ℕ → Fin m → Fin b` (`2 ≤ b`, `1 ≤ m`) induced by
`MovingHole.holeSeqDist`, whose topology coincides definitionally with the product topology. -/
@[instance_reducible]
noncomputable def holeSeqMetricSpace {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    MetricSpace (ℕ → Fin m → Fin b) :=
  PiNat.weightedSymMetricSpace (fun _ : Fin m → Fin b ↦ ((b : ℝ) ^ m)⁻¹)
    (fun _ ↦ inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (by omega)) m))
    (fun _ ↦ inv_lt_one_of_one_lt₀ (one_lt_pow₀ (Nat.one_lt_cast.mpr hb) (by omega)))

/-- Definitional unfolding of `MovingHole.holeSeqMetricSpace`. -/
theorem holeSeqMetricSpace_def {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    holeSeqMetricSpace hb hm =
      PiNat.weightedSymMetricSpace (fun _ : Fin m → Fin b ↦ ((b : ℝ) ^ m)⁻¹)
        (fun _ ↦ inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (by omega)) m))
        (fun _ ↦ inv_lt_one_of_one_lt₀ (one_lt_pow₀ (Nat.one_lt_cast.mpr hb) (by omega))) := rfl

/-- Evaluation of `dist` in `MovingHole.holeSeqMetricSpace` as `MovingHole.holeSeqDist`. -/
theorem holeSeqMetricSpace_dist_eq {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    (ω τ : ℕ → Fin m → Fin b) :
    @dist (ℕ → Fin m → Fin b) (holeSeqMetricSpace hb hm).toDist ω τ = holeSeqDist b m ω τ := rfl

/-- The topology induced by `MovingHole.holeSeqMetricSpace` is definitionally the product topology
on `ℕ → Fin m → Fin b`. -/
theorem topologicalSpace_holeSeqMetricSpace_eq {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    (holeSeqMetricSpace hb hm).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ℕ → Fin m → Fin b)) := rfl

/-- `MovingHole.holeSeqMetricSpace` satisfies the strong (ultrametric) triangle inequality. -/
theorem isUltrametricDist_holeSeqMetricSpace {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    @IsUltrametricDist (ℕ → Fin m → Fin b) (holeSeqMetricSpace hb hm).toDist :=
  PiNat.isUltrametricDist_weightedSymMetricSpace _ _ _

/-- The `b`-adic first-difference distance on digit sequences `ℕ → Fin b`, equal to `0` on the
diagonal and `(b ^ firstDiff d d')⁻¹` when `d ≠ d'`. -/
noncomputable def digitSeqDist (b : ℕ) : (ℕ → Fin b) → (ℕ → Fin b) → ℝ :=
  PiNat.weightedSymDist (fun _ : Fin b ↦ (b : ℝ)⁻¹)

/-- Definitional unfolding of `MovingHole.digitSeqDist` in terms of `PiNat.weightedSymDist`. -/
theorem digitSeqDist_def (b : ℕ) (d d' : ℕ → Fin b) :
    digitSeqDist b d d' = PiNat.weightedSymDist (fun _ : Fin b ↦ (b : ℝ)⁻¹) d d' := rfl

@[simp, grind =]
theorem digitSeqDist_self (b : ℕ) (d : ℕ → Fin b) :
    digitSeqDist b d d = 0 :=
  PiNat.weightedSymDist_self _ d

/-- Symmetry of `MovingHole.digitSeqDist`. -/
theorem digitSeqDist_comm (b : ℕ) (d d' : ℕ → Fin b) :
    digitSeqDist b d d' = digitSeqDist b d' d :=
  PiNat.weightedSymDist_comm _ d d'

/-- Nonnegativity of `MovingHole.digitSeqDist`. -/
theorem digitSeqDist_nonneg (b : ℕ) (d d' : ℕ → Fin b) :
    0 ≤ digitSeqDist b d d' :=
  PiNat.weightedSymDist_nonneg (fun _ ↦ by positivity) d d'

/-- Upper bound `digitSeqDist b d d' ≤ 1` for all `b`, `d`, `d'`. -/
theorem digitSeqDist_le_one (b : ℕ) (d d' : ℕ → Fin b) :
    digitSeqDist b d d' ≤ 1 :=
  PiNat.weightedSymDist_le_one (fun _ ↦ by positivity)
    (fun _ ↦ by simpa using inv_natCast_pow_le_one b 1) d d'

/-- Explicit formula `digitSeqDist b d d' = ((b : ℝ) ^ firstDiff d d')⁻¹` for distinct digit
sequences `d ≠ d'`. -/
theorem digitSeqDist_of_ne {b : ℕ} {d d' : ℕ → Fin b} (h : d ≠ d') :
    digitSeqDist b d d' = ((b : ℝ) ^ PiNat.firstDiff d d')⁻¹ := by
  rw [digitSeqDist_def, PiNat.weightedSymDist_of_ne _ h, Finset.prod_const, Finset.card_range,
    inv_pow]

/-- Real-power form `digitSeqDist b d d' = (b : ℝ) ^ (-(firstDiff d d' : ℝ))` for `0 < b` and
distinct digit sequences `d ≠ d'`. -/
theorem digitSeqDist_of_ne_rpow {b : ℕ} (hb : 0 < b) {d d' : ℕ → Fin b} (h : d ≠ d') :
    digitSeqDist b d d' = (b : ℝ) ^ (-(PiNat.firstDiff d d' : ℝ)) := by
  rw [digitSeqDist_of_ne h, Real.rpow_neg (Nat.cast_pos.mpr hb).le, Real.rpow_natCast]

/-- The `b`-adic symbolic ultrametric space structure on `ℕ → Fin b` (`2 ≤ b`) induced by
`MovingHole.digitSeqDist`, whose topology coincides definitionally with the product topology. -/
@[instance_reducible]
noncomputable def digitSeqMetricSpace {b : ℕ} (hb : 2 ≤ b) :
    MetricSpace (ℕ → Fin b) :=
  PiNat.weightedSymMetricSpace (fun _ : Fin b ↦ (b : ℝ)⁻¹)
    (fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
    (fun _ ↦ inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hb))

/-- Definitional unfolding of `MovingHole.digitSeqMetricSpace`. -/
theorem digitSeqMetricSpace_def {b : ℕ} (hb : 2 ≤ b) :
    digitSeqMetricSpace hb =
      PiNat.weightedSymMetricSpace (fun _ : Fin b ↦ (b : ℝ)⁻¹)
        (fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
        (fun _ ↦ inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hb)) := rfl

/-- Evaluation of `dist` in `MovingHole.digitSeqMetricSpace` as `MovingHole.digitSeqDist`. -/
theorem digitSeqMetricSpace_dist_eq {b : ℕ} (hb : 2 ≤ b) (d d' : ℕ → Fin b) :
    @dist (ℕ → Fin b) (digitSeqMetricSpace hb).toDist d d' = digitSeqDist b d d' := rfl

/-- The topology induced by `MovingHole.digitSeqMetricSpace` is definitionally the product topology
on `ℕ → Fin b`. -/
theorem topologicalSpace_digitSeqMetricSpace_eq {b : ℕ} (hb : 2 ≤ b) :
    (digitSeqMetricSpace hb).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ℕ → Fin b)) := rfl

/-- `MovingHole.digitSeqMetricSpace` satisfies the strong (ultrametric) triangle inequality. -/
theorem isUltrametricDist_digitSeqMetricSpace {b : ℕ} (hb : 2 ≤ b) :
    @IsUltrametricDist (ℕ → Fin b) (digitSeqMetricSpace hb).toDist :=
  PiNat.isUltrametricDist_weightedSymMetricSpace _ _ _

private lemma card_filter_prefix_eq {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ} (w : List A)
    (hn : w.length ≤ n) :
    (Finset.univ.filter fun f : Fin n → A ↦
      ∀ (i : ℕ) (hi : i < w.length), f ⟨i, hi.trans_le hn⟩ = w[i]).card =
      Fintype.card A ^ (n - w.length) := by
  have hbij := Finset.card_bij
    (s := (Finset.univ : Finset (Fin (n - w.length) → A)))
    (t := Finset.univ.filter fun f : Fin n → A ↦
      ∀ (i : ℕ) (hi : i < w.length), f ⟨i, hi.trans_le hn⟩ = w[i])
    (i := fun tail _ j ↦ if hj : j.1 < w.length then w[j.1] else tail ⟨j.1 - w.length, by omega⟩)
    (fun tail _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ dite_eq_left hi⟩)
    (fun t₁ _ t₂ _ hEq ↦ funext fun k ↦ by
      have hk := congrFun hEq ⟨w.length + k.1, by omega⟩
      simpa [show ¬ (w.length + k.1 < w.length) by omega] using hk)
    (fun f hf ↦ ⟨fun k ↦ f ⟨w.length + k.1, by omega⟩, Finset.mem_univ _, funext fun j ↦ by
      by_cases hj : j.1 < w.length
      · exact (dite_eq_left hj).trans ((Finset.mem_filter.mp hf).2 j.1 hj).symm
      · rw [dite_eq_right hj]
        exact congrArg f (Fin.ext (by simp; omega))⟩)
  rw [← hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

private lemma dimH_univ_weightedSym_uniform {A : Type*} [Fintype A] [Nontrivial A]
    [TopologicalSpace A] [DiscreteTopology A] {ρ : ℝ}
    (hr0 : ∀ _ : A, 0 < ρ) (hr1 : ∀ _ : A, ρ < 1) (hρ : ρ = (Fintype.card A : ℝ)⁻¹) :
    @dimH (ℕ → A) (PiNat.weightedSymMetricSpace (fun _ : A ↦ ρ) hr0 hr1).toEMetricSpace
      Set.univ = 1 := by
  classical
  let _ : MeasurableSpace A := borel A
  let _ : BorelSpace A := ⟨rfl⟩
  let _ : MetricSpace (ℕ → A) := PiNat.weightedSymMetricSpace (fun _ : A ↦ ρ) hr0 hr1
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  have hcard_pos : 0 < Fintype.card A := Fintype.card_pos
  have hρ0 : 0 < ρ := hr0 a₀
  have hρ1 : ρ < 1 := hr1 a₀
  refine le_antisymm ?_ ?_
  · have hH_le : μH[(1 : ℝ)] (Set.univ : Set (ℕ → A)) ≤ 1 := by
      have hr_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (ρ ^ n)) atTop (𝓝 0) :=
        ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1)
      have hdiam : ∀ n : ℕ, ∀ w : Fin n → A,
          Metric.ediam (PiNat.wordCylinder (List.ofFn w)) ≤ ENNReal.ofReal (ρ ^ n) := fun n w ↦ by
        rw [PiNat.ediam_wordCylinder_weightedSym hr0 hr1, PiNat.wordWeight_const, List.length_ofFn]
      have hcov : ∀ n : ℕ, (Set.univ : Set (ℕ → A)) ⊆
          ⋃ w : Fin n → A, PiNat.wordCylinder (List.ofFn w) := fun n x _ ↦
        Set.mem_iUnion.mpr ⟨fun i : Fin n ↦ x i, PiNat.mem_wordCylinder_iff.mpr fun _ _ ↦ by simp⟩
      have hle := Measure.hausdorffMeasure_le_liminf_sum (1 : ℝ) (Set.univ : Set (ℕ → A))
        (fun n ↦ ENNReal.ofReal (ρ ^ n)) hr_tend
        (fun n (w : Fin n → A) ↦ PiNat.wordCylinder (List.ofFn w))
        (Eventually.of_forall hdiam) (Eventually.of_forall hcov)
      refine hle.trans (le_of_eq ?_)
      have hsum : ∀ n : ℕ,
          (∑ w : Fin n → A, Metric.ediam (PiNat.wordCylinder (List.ofFn w)) ^ (1 : ℝ)) = 1 :=
        fun n ↦ by
          simp_rw [ENNReal.rpow_one, PiNat.ediam_wordCylinder_weightedSym hr0 hr1,
            PiNat.wordWeight_const, List.length_ofFn, Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow,
            hρ, ← mul_pow, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hcard_pos.ne'), one_pow,
            ENNReal.ofReal_one]
      simp_rw [hsum]
      exact tendsto_const_nhds.liminf_eq
    exact dimH_le_of_hausdorffMeasure_ne_top (d := 1)
      (ne_top_of_le_ne_top ENNReal.one_ne_top hH_le)
  · let extFn (n : ℕ) (f : Fin n → A) : ℕ → A := fun k ↦ if hk : k < n then f ⟨k, hk⟩ else a₀
    let μn : ℕ → Measure (ℕ → A) := fun n ↦
      (((Fintype.card A : ℝ≥0∞) ^ n)⁻¹) •
        Measure.sum fun f : Fin n → A ↦ Measure.dirac (extFn n f)
    have hcard_ne0 : (Fintype.card A : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    have hcard_nt : (Fintype.card A : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hprob : ∀ n, IsProbabilityMeasure (μn n) := fun n ↦ ⟨by
      dsimp only [μn]
      rw [smul_apply, smul_eq_mul, Measure.sum_apply_of_countable, tsum_fintype]
      simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
      exact ENNReal.inv_mul_cancel (pow_ne_zero n hcard_ne0) (ENNReal.pow_ne_top hcard_nt)⟩
    obtain ⟨μ, hμ_prob, _, hμ_upper⟩ :=
      exists_probabilityMeasure_clusterPt_wordCylinder isCompact_univ μn hprob (fun _ ↦ by simp)
    have hμ_cyl : ∀ w : List A,
        μ (PiNat.wordCylinder w) ≤
          ENNReal.ofReal (PiNat.wordWeight (fun _ : A ↦ ρ) w ^ (1 : ℝ)) := fun w ↦ by
      refine hμ_upper w (ENNReal.ofReal (PiNat.wordWeight (fun _ : A ↦ ρ) w ^ (1 : ℝ))) ?_
      refine (Filter.eventually_ge_atTop w.length).mono fun n hn ↦ ?_
      have hm_cyl : MeasurableSet (PiNat.wordCylinder w) :=
        (PiNat.isClopen_wordCylinder w).isOpen.measurableSet
      have hmem_iff : ∀ f : Fin n → A, extFn n f ∈ PiNat.wordCylinder w ↔
          ∀ (i : ℕ) (hi : i < w.length), f ⟨i, hi.trans_le hn⟩ = w[i] := fun f ↦ by
        rw [PiNat.mem_wordCylinder_iff]
        exact ⟨fun h i hi ↦ by simpa [extFn, hi.trans_le hn] using h i hi,
          fun h i hi ↦ by simpa [extFn, hi.trans_le hn] using h i hi⟩
      have hsum_dirac : (∑ f : Fin n → A,
          Measure.dirac (extFn n f) (PiNat.wordCylinder w)) =
          (Fintype.card A : ℝ≥0∞) ^ (n - w.length) := by
        simp_rw [Measure.dirac_apply' _ hm_cyl, Set.indicator_apply, Pi.one_apply, hmem_iff]
        rw [← Finset.sum_filter, Finset.sum_const, card_filter_prefix_eq w hn, nsmul_eq_mul,
          mul_one, Nat.cast_pow]
      have hcalc : μn n (PiNat.wordCylinder w) = ((Fintype.card A : ℝ≥0∞) ^ w.length)⁻¹ := by
        dsimp only [μn]
        rw [smul_apply, smul_eq_mul, Measure.sum_apply_of_countable, tsum_fintype, hsum_dirac]
        have hsplit : (Fintype.card A : ℝ≥0∞) ^ n =
            (Fintype.card A : ℝ≥0∞) ^ w.length * (Fintype.card A : ℝ≥0∞) ^ (n - w.length) := by
          rw [← pow_add, Nat.add_sub_of_le hn]
        rw [hsplit, ENNReal.mul_inv (Or.inl (pow_ne_zero _ hcard_ne0))
          (Or.inl (ENNReal.pow_ne_top hcard_nt)), mul_assoc,
          ENNReal.inv_mul_cancel (pow_ne_zero _ hcard_ne0) (ENNReal.pow_ne_top hcard_nt), mul_one]
      have hrhs : ENNReal.ofReal (PiNat.wordWeight (fun _ : A ↦ ρ) w ^ (1 : ℝ)) =
          ((Fintype.card A : ℝ≥0∞) ^ w.length)⁻¹ := by
        rw [Real.rpow_one, PiNat.wordWeight_const, hρ, ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hcard_pos), ENNReal.ofReal_natCast,
          ENNReal.inv_pow]
      exact (hcalc.trans hrhs.symm).le
    simpa using le_dimH_of_weightedSym_wordCylinder_bound hr0 hr1 zero_lt_one hμ_cyl
      (by simp [hμ_prob.measure_univ])

/-- For `2 ≤ b`, the digit sequence space `ℕ → Fin b` equipped with `MovingHole.digitSeqMetricSpace`
has Hausdorff dimension `1`. -/
theorem dimH_univ_digitSeqMetricSpace {b : ℕ} (hb : 2 ≤ b) :
    @dimH (ℕ → Fin b) (digitSeqMetricSpace hb).toEMetricSpace Set.univ = 1 := by
  let _ : Nontrivial (Fin b) := Fin.nontrivial_iff_two_le.mpr hb
  exact dimH_univ_weightedSym_uniform _ _ (by simp)

/-- For `2 ≤ b` and `1 ≤ m`, the moving-hole sequence space `ℕ → Fin m → Fin b` equipped with
`MovingHole.holeSeqMetricSpace` has Hausdorff dimension `1`. -/
theorem dimH_univ_holeSeqMetricSpace {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    @dimH (ℕ → Fin m → Fin b) (holeSeqMetricSpace hb hm).toEMetricSpace Set.univ = 1 := by
  let _ : Nontrivial (Fin b) := Fin.nontrivial_iff_two_le.mpr hb
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact dimH_univ_weightedSym_uniform _ _ (by simp)

end SymbolicUltrametrics

/-! ### Part 2: Alternating Stretch Cumulative Indices and Class `L({p_n}, {q_n})` -/

section AlternatingStretch

/-- Cumulative index `\ell_n = (\sum_{i < n} (p_i + q_i)) + m n` separating consecutive
progressively overlapping / totally distinct stretches with length-`m` transition buffers. -/
def stretchBound (m : ℕ) (p q : ℕ → ℕ) (n : ℕ) : ℕ :=
  (∑ i ∈ Finset.range n, (p i + q i)) + m * n

/-- Definitional unfolding of `MovingHole.stretchBound`. -/
theorem stretchBound_def (m : ℕ) (p q : ℕ → ℕ) (n : ℕ) :
    stretchBound m p q n = (∑ i ∈ Finset.range n, (p i + q i)) + m * n := rfl

@[simp, grind =]
theorem stretchBound_zero (m : ℕ) (p q : ℕ → ℕ) :
    stretchBound m p q 0 = 0 := by
  simp [stretchBound_def]

@[simp, grind =]
theorem stretchBound_succ (m : ℕ) (p q : ℕ → ℕ) (n : ℕ) :
    stretchBound m p q (n + 1) = stretchBound m p q n + p n + q n + m := by
  rw [stretchBound_def, stretchBound_def, Finset.sum_range_succ]
  ring

/-- `MovingHole.stretchBound m p q` is monotone in `n`. -/
theorem stretchBound_mono (m : ℕ) (p q : ℕ → ℕ) :
    Monotone (stretchBound m p q) :=
  monotone_nat_of_le_succ fun n ↦ by rw [stretchBound_succ]; omega

/-- The alternating stretch class `L(\{p_n\}, \{q_n\})` of hole sequences `ω : ℕ → Fin m → Fin b`
that are progressively overlapping at every position `k` with
`stretchBound m p q n < k ≤ stretchBound m p q n + p n` and totally distinct at every position `k`
with `stretchBound m p q n + p n < k ≤ stretchBound m p q n + p n + q n`. -/
def alternatingStretchSet (b m : ℕ) (p q : ℕ → ℕ) : Set (ℕ → Fin m → Fin b) :=
  {ω | ∀ n k : ℕ,
    (stretchBound m p q n < k → k ≤ stretchBound m p q n + p n →
      IsProgressivelyOverlappingAt ω k) ∧
    (stretchBound m p q n + p n < k → k ≤ stretchBound m p q n + p n + q n →
      IsTotallyDistinctAt ω k)}

/-- Definitional unfolding of `MovingHole.alternatingStretchSet`. -/
theorem alternatingStretchSet_def (b m : ℕ) (p q : ℕ → ℕ) :
    alternatingStretchSet b m p q =
      {ω | ∀ n k : ℕ,
        (stretchBound m p q n < k → k ≤ stretchBound m p q n + p n →
          IsProgressivelyOverlappingAt ω k) ∧
        (stretchBound m p q n + p n < k → k ≤ stretchBound m p q n + p n + q n →
          IsTotallyDistinctAt ω k)} := rfl

@[simp, grind =]
theorem mem_alternatingStretchSet_iff {b m : ℕ} {p q : ℕ → ℕ} {ω : ℕ → Fin m → Fin b} :
    ω ∈ alternatingStretchSet b m p q ↔
      ∀ n k : ℕ,
        (stretchBound m p q n < k → k ≤ stretchBound m p q n + p n →
          IsProgressivelyOverlappingAt ω k) ∧
        (stretchBound m p q n + p n < k → k ≤ stretchBound m p q n + p n + q n →
          IsTotallyDistinctAt ω k) := Iff.rfl

/-- Every sequence in `MovingHole.alternatingStretchSet b m p q` is progressively overlapping on the
`n`-th first stretch `stretchBound m p q n < k ≤ stretchBound m p q n + p n`. -/
theorem isProgressivelyOverlappingAt_of_mem_alternatingStretchSet {b m : ℕ} {p q : ℕ → ℕ}
    {ω : ℕ → Fin m → Fin b} (hω : ω ∈ alternatingStretchSet b m p q) {n k : ℕ}
    (hk₁ : stretchBound m p q n < k) (hk₂ : k ≤ stretchBound m p q n + p n) :
    IsProgressivelyOverlappingAt ω k :=
  (hω n k).1 hk₁ hk₂

/-- Every sequence in `MovingHole.alternatingStretchSet b m p q` is totally distinct on the `n`-th
second stretch `stretchBound m p q n + p n < k ≤ stretchBound m p q n + p n + q n`. -/
theorem isTotallyDistinctAt_of_mem_alternatingStretchSet {b m : ℕ} {p q : ℕ → ℕ}
    {ω : ℕ → Fin m → Fin b} (hω : ω ∈ alternatingStretchSet b m p q) {n k : ℕ}
    (hk₁ : stretchBound m p q n + p n < k) (hk₂ : k ≤ stretchBound m p q n + p n + q n) :
    IsTotallyDistinctAt ω k :=
  (hω n k).2 hk₁ hk₂

private lemma isClosed_isProgressivelyOverlappingAt (b m k : ℕ) :
    IsClosed {ω : ℕ → Fin m → Fin b | IsProgressivelyOverlappingAt ω k} := by
  have hEq : {ω : ℕ → Fin m → Fin b | IsProgressivelyOverlappingAt ω k} =
      ⋂ (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ min k (m - 1)) (idx : Fin (m - j)),
        {ω | ω k ⟨idx.1, by omega⟩ = ω (k - j) ⟨j + idx.1, by omega⟩} := by
    ext ω
    simp only [Set.mem_ofPred_eq, isProgressivelyOverlappingAt_iff, Set.mem_iInter, Fin.forall_iff]
  rw [hEq]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun idx ↦ isClosed_eq
      ((continuous_apply (⟨idx.1, by omega⟩ : Fin m)).comp (continuous_apply k))
      ((continuous_apply (⟨j + idx.1, by omega⟩ : Fin m)).comp (continuous_apply (k - j)))

private lemma isClosed_ne_fin {X : Type*} [TopologicalSpace X] {b : ℕ}
    {f g : X → Fin b} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | f x ≠ g x} := by
  have hEq : {x | f x ≠ g x} =
      ⋃ (a : Fin b) (c : Fin b), if a ≠ c then {x | f x = a} ∩ {x | g x = c} else ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun h ↦ ⟨f x, g x, by simp [h]⟩, fun ⟨a, c, hx⟩ ↦ ?_⟩
    split_ifs at hx with hac
    · rcases hx with ⟨rfl, rfl⟩; exact hac
    · simp at hx
  rw [hEq]
  refine isClosed_iUnion_of_finite fun a ↦ isClosed_iUnion_of_finite fun c ↦ ?_
  split_ifs
  · exact (isClosed_eq hf continuous_const).inter (isClosed_eq hg continuous_const)
  · exact isClosed_empty

private lemma isClosed_isTotallyDistinctAt (b m k : ℕ) :
    IsClosed {ω : ℕ → Fin m → Fin b | IsTotallyDistinctAt ω k} := by
  have hEq : {ω : ℕ → Fin m → Fin b | IsTotallyDistinctAt ω k} =
      ⋂ (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ min k (m - 1)),
        ⋃ idx : Fin (m - j),
          {ω | ω k ⟨idx.1, by omega⟩ ≠ ω (k - j) ⟨j + idx.1, by omega⟩} := by
    ext ω
    simp only [Set.mem_ofPred_eq, isTotallyDistinctAt_iff, Set.mem_iInter, Set.mem_iUnion,
      Fin.exists_iff]
  rw [hEq]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iUnion_of_finite fun idx ↦ isClosed_ne_fin
      ((continuous_apply (⟨idx.1, by omega⟩ : Fin m)).comp (continuous_apply k))
      ((continuous_apply (⟨j + idx.1, by omega⟩ : Fin m)).comp (continuous_apply (k - j)))

/-- `MovingHole.alternatingStretchSet b m p q` is closed in the product topology on
`ℕ → Fin m → Fin b`. -/
theorem isClosed_alternatingStretchSet (b m : ℕ) (p q : ℕ → ℕ) :
    IsClosed (alternatingStretchSet b m p q) := by
  have hEq : alternatingStretchSet b m p q =
      ⋂ (n : ℕ) (k : ℕ),
        ({ω | stretchBound m p q n < k → k ≤ stretchBound m p q n + p n →
            IsProgressivelyOverlappingAt ω k} ∩
         {ω | stretchBound m p q n + p n < k → k ≤ stretchBound m p q n + p n + q n →
            IsTotallyDistinctAt ω k}) := by
    ext ω
    simp only [mem_alternatingStretchSet_iff, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [hEq]
  refine isClosed_iInter fun n ↦ isClosed_iInter fun k ↦ IsClosed.inter ?_ ?_
  · by_cases hk : stretchBound m p q n < k ∧ k ≤ stretchBound m p q n + p n
    · convert isClosed_isProgressivelyOverlappingAt b m k using 1
      ext ω; simp [hk.1, hk.2]
    · convert isClosed_univ using 1
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro h₁ h₂; exact absurd ⟨h₁, h₂⟩ hk
  · by_cases hk : stretchBound m p q n + p n < k ∧ k ≤ stretchBound m p q n + p n + q n
    · convert isClosed_isTotallyDistinctAt b m k using 1
      ext ω; simp [hk.1, hk.2]
    · convert isClosed_univ using 1
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro h₁ h₂; exact absurd ⟨h₁, h₂⟩ hk

/-- `MovingHole.alternatingStretchSet b m p q` is compact in the product topology on
`ℕ → Fin m → Fin b`. -/
theorem isCompact_alternatingStretchSet (b m : ℕ) (p q : ℕ → ℕ) :
    IsCompact (alternatingStretchSet b m p q) :=
  (isClosed_alternatingStretchSet b m p q).isCompact

/-- Non-tautology witness on `[Nontrivial]` alphabets (`2 ≤ b`, `2 ≤ m`): whenever at least one
stretch length `p n` or `q n` is positive, there exists a sequence `ω : ℕ → Fin m → Fin b` outside
`MovingHole.alternatingStretchSet b m p q`. -/
theorem exists_notMem_alternatingStretchSet {b m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m)
    {p q : ℕ → ℕ} (hpq : ∃ n, 1 ≤ p n ∨ 1 ≤ q n) :
    ∃ ω, ω ∉ alternatingStretchSet b m p q := by
  rcases hpq with ⟨n, hp | hq⟩
  · let k₀ : ℕ := stretchBound m p q n + 1
    let ω : ℕ → Fin m → Fin b := fun k _ ↦ if k = k₀ then ⟨1, hb⟩ else ⟨0, by omega⟩
    refine ⟨ω, fun hmem ↦ ?_⟩
    have hpo := isProgressivelyOverlappingAt_of_mem_alternatingStretchSet hmem
      (n := n) (k := k₀) (by omega) (by omega)
    have hEq := (isProgressivelyOverlappingAt_iff ω k₀).mp hpo 1 le_rfl (by omega) 0 (by omega)
    have hv := congrArg Fin.val hEq
    simp [ω, show k₀ - 1 ≠ k₀ by omega] at hv
  · let k₀ : ℕ := stretchBound m p q n + p n + 1
    let ω : ℕ → Fin m → Fin b := fun _ _ ↦ ⟨0, by omega⟩
    refine ⟨ω, fun hmem ↦ ?_⟩
    have htd := isTotallyDistinctAt_of_mem_alternatingStretchSet hmem
      (n := n) (k := k₀) (by omega) (by omega)
    obtain ⟨i, hi, hne⟩ := (isTotallyDistinctAt_iff ω k₀).mp htd 1 le_rfl (by omega)
    exact hne rfl

end AlternatingStretch

/-! ### Part 3: Last-Digit Projection, Right-Digit Section, and Dimension Lower Bound -/

section DimensionLowerBound

/-- Projection extracting the rightmost digit `ω k (m - 1)` of the hole block at each step `k`. -/
def lastDigitProj {b m : ℕ} (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) : ℕ → Fin b :=
  fun k ↦ ω k ⟨m - 1, by omega⟩

/-- Definitional unfolding of `MovingHole.lastDigitProj`. -/
theorem lastDigitProj_def {b m : ℕ} (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) :
    lastDigitProj hm ω = fun k ↦ ω k ⟨m - 1, by omega⟩ := rfl

@[simp, grind =]
theorem lastDigitProj_apply {b m : ℕ} (hm : 1 ≤ m) (ω : ℕ → Fin m → Fin b) (k : ℕ) :
    lastDigitProj hm ω k = ω k ⟨m - 1, by omega⟩ := rfl

/-- `MovingHole.lastDigitProj` is `(1 / m)`-Hölder continuous with constant `1` from
`MovingHole.holeSeqMetricSpace` to `MovingHole.digitSeqMetricSpace`. -/
theorem holderWith_lastDigitProj {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    @HolderWith (ℕ → Fin m → Fin b) (ℕ → Fin b)
      (holeSeqMetricSpace hb hm).toPseudoEMetricSpace
      (digitSeqMetricSpace hb).toPseudoEMetricSpace
      1 (m : ℝ≥0)⁻¹ (lastDigitProj hm) := by
  intro ω τ
  let m₁ : MetricSpace (ℕ → Fin m → Fin b) := holeSeqMetricSpace hb hm
  let m₂ : MetricSpace (ℕ → Fin b) := digitSeqMetricSpace hb
  simp only [ENNReal.coe_one, one_mul, NNReal.coe_inv, NNReal.coe_natCast]
  rw [@edist_dist _ m₂.toPseudoMetricSpace, @edist_dist _ m₁.toPseudoMetricSpace,
    digitSeqMetricSpace_dist_eq, holeSeqMetricSpace_dist_eq,
    ENNReal.ofReal_rpow_of_nonneg (holeSeqDist_nonneg b m ω τ)
      (inv_nonneg.mpr (Nat.cast_nonneg m))]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_ne (lastDigitProj hm ω) (lastDigitProj hm τ) with hEq | hne_d
  · rw [hEq, digitSeqDist_self]
    exact Real.rpow_nonneg (holeSeqDist_nonneg b m ω τ) _
  · have hne_ω : ω ≠ τ := fun h ↦ hne_d (congrArg (lastDigitProj hm) h)
    have hfd_le : PiNat.firstDiff ω τ ≤ PiNat.firstDiff (lastDigitProj hm ω) (lastDigitProj hm τ) :=
      by_contra fun hlt ↦ by
        have hEq_k := PiNat.apply_eq_of_lt_firstDiff (Nat.lt_of_not_ge hlt)
        exact PiNat.apply_firstDiff_ne hne_d (by simp [hEq_k])
    rw [digitSeqDist_of_ne hne_d, holeSeqDist_of_ne hne_ω]
    have hpow : (((b : ℝ) ^ (m * PiNat.firstDiff ω τ))⁻¹) ^ (m : ℝ)⁻¹ =
        ((b : ℝ) ^ PiNat.firstDiff ω τ)⁻¹ := by
      have hbase : ((b : ℝ) ^ (m * PiNat.firstDiff ω τ))⁻¹ =
          (((b : ℝ) ^ PiNat.firstDiff ω τ)⁻¹) ^ m := by
        rw [inv_pow, ← pow_mul, mul_comm]
      rw [hbase, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rw [hpow]
    exact inv_anti₀ (pow_pos (Nat.cast_pos.mpr (by omega)) _)
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega)) hfd_le)

/-- Any subset `S ⊆ ℕ → Fin m → Fin b` whose `lastDigitProj` image covers `ℕ → Fin b` has Hausdorff
dimension at least `1 / m` in `MovingHole.holeSeqMetricSpace`. -/
theorem dimH_ge_inv_of_surjOn_lastDigitProj {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    {S : Set (ℕ → Fin m → Fin b)} (hS : Set.univ ⊆ lastDigitProj hm '' S) :
    (1 : ℝ≥0∞) / m ≤ @dimH (ℕ → Fin m → Fin b) (holeSeqMetricSpace hb hm).toEMetricSpace S := by
  have hr_pos : (0 : ℝ≥0) < (m : ℝ≥0)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have himg := @HolderWith.dimH_image_le (ℕ → Fin m → Fin b) (ℕ → Fin b)
    (holeSeqMetricSpace hb hm).toEMetricSpace (digitSeqMetricSpace hb).toEMetricSpace
    1 (m : ℝ≥0)⁻¹ (lastDigitProj hm) (holderWith_lastDigitProj hb hm) hr_pos S
  have h1 : (1 : ℝ≥0∞) ≤
      @dimH (ℕ → Fin b) (digitSeqMetricSpace hb).toEMetricSpace (lastDigitProj hm '' S) := by
    rw [← dimH_univ_digitSeqMetricSpace hb]
    exact @dimH_mono (ℕ → Fin b) (digitSeqMetricSpace hb).toEMetricSpace _ _ hS
  have hdiv := h1.trans himg
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.mpr hr_pos.ne'))
    (Or.inl ENNReal.coe_ne_top), one_mul, ENNReal.coe_inv (Nat.cast_ne_zero.mpr (by omega)),
    ENNReal.coe_natCast, ← one_div] at hdiv
  exact hdiv

/-- Explicit causal right-digit section mapping any digit sequence `d : ℕ → Fin b` (`2 ≤ b`,
`2 ≤ m`) to a hole sequence in `MovingHole.alternatingStretchSet b m p q` whose rightmost digit at
every step `k` equals `d k`. -/
def rightDigitSection {b m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m) (p q : ℕ → ℕ)
    (d : ℕ → Fin b) : ℕ → Fin m → Fin b :=
  fun k i ↦
    if (∃ n ≤ k, stretchBound m p q n + p n < k ∧ k ≤ stretchBound m p q n + p n + q n) ∧
        i < (⟨m - 1, by omega⟩ : Fin m) then
      if m - 1 - i.1 ≤ k then
        ⟨((d (k - (m - 1 - i.1))).1 + 1) % b, Nat.mod_lt _ (by omega)⟩
      else
        ⟨0, by omega⟩
    else
      if k + 1 + i.1 < m then ⟨0, by omega⟩ else d (k + 1 + i.1 - m)

/-- Definitional unfolding of `MovingHole.rightDigitSection`. -/
theorem rightDigitSection_def {b m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m) (p q : ℕ → ℕ)
    (d : ℕ → Fin b) (k : ℕ) (i : Fin m) :
    rightDigitSection hb hm p q d k i =
      if (∃ n ≤ k, stretchBound m p q n + p n < k ∧ k ≤ stretchBound m p q n + p n + q n) ∧
          i.1 < m - 1 then
        if m - 1 - i.1 ≤ k then
          ⟨((d (k - (m - 1 - i.1))).1 + 1) % b, Nat.mod_lt _ (by omega)⟩
        else
          ⟨0, by omega⟩
      else
        if k + 1 + i.1 < m then ⟨0, by omega⟩ else d (k + 1 + i.1 - m) := rfl

@[simp]
theorem lastDigitProj_rightDigitSection {b m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m) (hm₁ : 1 ≤ m)
    (p q : ℕ → ℕ) (d : ℕ → Fin b) :
    lastDigitProj hm₁ (rightDigitSection hb hm p q d) = d := by
  ext k
  rw [lastDigitProj_apply, rightDigitSection_def]
  simp only [lt_self_iff_false, and_false, ↓reduceIte, show ¬ (k + 1 + (m - 1) < m) by omega,
    show k + 1 + (m - 1) - m = k by omega]

private lemma not_mem_tdRange_of_poRange {m : ℕ} (hm : 2 ≤ m) {p q : ℕ → ℕ} {n k t : ℕ}
    (hk₁ : stretchBound m p q n < k) (hk₂ : k ≤ stretchBound m p q n + p n)
    (ht₁ : k - (m - 1) ≤ t) (ht₂ : t ≤ k) :
    ¬ ∃ n' ≤ t, stretchBound m p q n' + p n' < t ∧ t ≤ stretchBound m p q n' + p n' + q n' := by
  rintro ⟨n', _, htn₁, htn₂⟩
  rcases lt_trichotomy n' n with hlt | rfl | hgt
  · have hle : stretchBound m p q (n' + 1) ≤ stretchBound m p q n :=
      stretchBound_mono m p q hlt
    rw [stretchBound_succ] at hle
    omega
  · omega
  · have hle : stretchBound m p q (n + 1) ≤ stretchBound m p q n' :=
      stretchBound_mono m p q hgt
    rw [stretchBound_succ] at hle
    omega

/-- For any `2 ≤ b`, `2 ≤ m`, `p q : ℕ → ℕ`, and `d : ℕ → Fin b`,
`MovingHole.rightDigitSection hb hm p q d` belongs to `MovingHole.alternatingStretchSet b m p q`. -/
theorem rightDigitSection_mem_alternatingStretchSet {b m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m)
    (p q : ℕ → ℕ) (d : ℕ → Fin b) :
    rightDigitSection hb hm p q d ∈ alternatingStretchSet b m p q := by
  rw [mem_alternatingStretchSet_iff]
  intro n k
  constructor
  · intro hk₁ hk₂
    rw [isProgressivelyOverlappingAt_iff]
    intro j hj₁ hj₂ i hi
    have hnot_k :
        ¬ ((∃ n' ≤ k, stretchBound m p q n' + p n' < k ∧
              k ≤ stretchBound m p q n' + p n' + q n') ∧ i < m - 1) :=
      fun h ↦ not_mem_tdRange_of_poRange hm hk₁ hk₂ (by omega) le_rfl h.1
    have hnot_kj :
        ¬ ((∃ n' ≤ k - j, stretchBound m p q n' + p n' < k - j ∧
              k - j ≤ stretchBound m p q n' + p n' + q n') ∧ j + i < m - 1) :=
      fun h ↦ not_mem_tdRange_of_poRange hm hk₁ hk₂ (t := k - j) (by omega) (by omega) h.1
    simp only [rightDigitSection_def, hnot_k, hnot_kj, ↓reduceIte]
    have hsum : k - j + 1 + (j + i) = k + 1 + i := by omega
    simp only [hsum]
  · intro hk₁ hk₂
    rw [isTotallyDistinctAt_iff]
    intro j hj₁ hj₂
    refine ⟨m - 1 - j, by omega, ?_⟩
    have hn_le_k : n ≤ k := by
      have hmn : m * n ≤ stretchBound m p q n := by rw [stretchBound_def]; omega
      have h2n : 2 * n ≤ m * n := Nat.mul_le_mul_right n hm
      omega
    have htd_k :
        (∃ n' ≤ k, stretchBound m p q n' + p n' < k ∧ k ≤ stretchBound m p q n' + p n' + q n') ∧
          m - 1 - j < m - 1 :=
      ⟨⟨n, hn_le_k, hk₁, hk₂⟩, by omega⟩
    have hright :
        rightDigitSection hb hm p q d (k - j) ⟨j + (m - 1 - j), by omega⟩ = d (k - j) := by
      have hfin : (⟨j + (m - 1 - j), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hfin]
      exact congrFun (lastDigitProj_rightDigitSection hb hm (by omega) p q d) (k - j)
    rw [hright]
    simp only [rightDigitSection_def, htd_k, and_self, ↓reduceIte,
      show m - 1 - (m - 1 - j) ≤ k by omega]
    have hsub : k - (m - 1 - (m - 1 - j)) = k - j := by omega
    rw [hsub]
    intro hEq
    have hv : ((d (k - j)).1 + 1) % b = (d (k - j)).1 := congrArg Fin.val hEq
    have hlt_b : (d (k - j)).1 < b := (d (k - j)).2
    by_cases hlt : (d (k - j)).1 + 1 < b
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hb_eq : (d (k - j)).1 + 1 = b := by omega
      rw [hb_eq, Nat.mod_self] at hv; omega

/-- Non-vacuity witness on `[Nontrivial]` alphabets (`2 ≤ b`, `2 ≤ m`): for all stretch sequences
`p q : ℕ → ℕ`, `MovingHole.alternatingStretchSet b m p q` is nonempty. -/
theorem exists_mem_alternatingStretchSet {b m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m) (p q : ℕ → ℕ) :
    ∃ ω, ω ∈ alternatingStretchSet b m p q :=
  ⟨rightDigitSection hb hm p q (fun _ ↦ ⟨0, by omega⟩),
    rightDigitSection_mem_alternatingStretchSet hb hm p q _⟩

/-- Exact power-`m` metric identity for `MovingHole.rightDigitSection`: the hole-sequence distance
between `rightDigitSection hb hm p q d` and `rightDigitSection hb hm p q d'` equals the `m`-th power
of `digitSeqDist b d d'`. -/
theorem holeSeqDist_rightDigitSection_eq {b m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m)
    (p q : ℕ → ℕ) (d d' : ℕ → Fin b) :
    holeSeqDist b m (rightDigitSection hb hm p q d) (rightDigitSection hb hm p q d') =
      digitSeqDist b d d' ^ m := by
  rcases eq_or_ne d d' with rfl | hne
  · rw [holeSeqDist_self, digitSeqDist_self, zero_pow (by omega)]
  · set ω := rightDigitSection hb hm p q d
    set ω' := rightDigitSection hb hm p q d'
    have hne_ω : ω ≠ ω' := fun hEq ↦ hne <| by
      have hproj := congrArg (lastDigitProj (by omega : 1 ≤ m)) hEq
      simpa [ω, ω'] using hproj
    have hagree : ∀ k < PiNat.firstDiff d d', ω k = ω' k := fun k hk ↦ by
      ext i
      simp only [ω, ω', rightDigitSection_def]
      split_ifs with htd hle hlt
      · have hidx : k - (m - 1 - i.1) < PiNat.firstDiff d d' := by omega
        rw [PiNat.apply_eq_of_lt_firstDiff hidx]
      · rfl
      · rfl
      · have hidx : k + 1 + i.1 - m < PiNat.firstDiff d d' := by have := i.2; omega
        rw [PiNat.apply_eq_of_lt_firstDiff hidx]
    have hfd_eq : PiNat.firstDiff ω ω' = PiNat.firstDiff d d' := by
      refine le_antisymm ?_ ?_
      · by_contra hgt
        have hEq_k := PiNat.apply_eq_of_lt_firstDiff (Nat.lt_of_not_ge hgt)
        have hEq_last : lastDigitProj (by omega) ω (PiNat.firstDiff d d') =
            lastDigitProj (by omega) ω' (PiNat.firstDiff d d') := by
          simp [lastDigitProj_apply, hEq_k]
        rw [lastDigitProj_rightDigitSection, lastDigitProj_rightDigitSection] at hEq_last
        exact PiNat.apply_firstDiff_ne hne hEq_last
      · by_contra hlt
        exact PiNat.apply_firstDiff_ne hne_ω (hagree _ (Nat.lt_of_not_ge hlt))
    rw [holeSeqDist_of_ne hne_ω, digitSeqDist_of_ne hne, hfd_eq, inv_pow, ← pow_mul, mul_comm]

/-- Lower-bound corollary `digitSeqDist b d d' ^ m ≤ holeSeqDist b m (rightDigitSection ... d)
(rightDigitSection ... d')`. -/
theorem pow_digitSeqDist_le_holeSeqDist_rightDigitSection {b m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m)
    (p q : ℕ → ℕ) (d d' : ℕ → Fin b) :
    digitSeqDist b d d' ^ m ≤
      holeSeqDist b m (rightDigitSection hb hm p q d) (rightDigitSection hb hm p q d') :=
  (holeSeqDist_rightDigitSection_eq hb hm p q d d').ge

/-- For all `2 ≤ b`, `2 ≤ m`, and stretch sequences `p q : ℕ → ℕ`, the alternating stretch class
`MovingHole.alternatingStretchSet b m p q` has Hausdorff dimension at least `1 / m` under
`MovingHole.holeSeqMetricSpace`. -/
theorem dimH_alternatingStretchSet_ge {b m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m) (p q : ℕ → ℕ) :
    (1 : ℝ≥0∞) / m ≤
      @dimH (ℕ → Fin m → Fin b) (holeSeqMetricSpace hb (by omega)).toEMetricSpace
        (alternatingStretchSet b m p q) :=
  dimH_ge_inv_of_surjOn_lastDigitProj hb (by omega) fun d _ ↦
    ⟨rightDigitSection hb hm p q d, rightDigitSection_mem_alternatingStretchSet hb hm p q d,
      lastDigitProj_rightDigitSection hb hm (by omega) p q d⟩

/-- For all `2 ≤ b`, `2 ≤ m`, and stretch sequences `p q : ℕ → ℕ`, the alternating stretch class
`MovingHole.alternatingStretchSet b m p q` is uncountable. -/
theorem uncountable_alternatingStretchSet {b m : ℕ} (hb : 2 ≤ b) (hm : 2 ≤ m) (p q : ℕ → ℕ) :
    ¬ (alternatingStretchSet b m p q).Countable := by
  intro hcnt
  let _ : MetricSpace (ℕ → Fin m → Fin b) := holeSeqMetricSpace hb (by omega)
  have hzero : dimH (alternatingStretchSet b m p q) = 0 := hcnt.dimH_zero
  have hge := dimH_alternatingStretchSet_ge hb hm p q
  rw [hzero] at hge
  exact (ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.natCast_ne_top m⟩)
    (nonpos_iff_eq_zero.mp hge)

end DimensionLowerBound

end MovingHole
