module

public import PaperLib.MeasureTheory.Measure.DiscreteComplex
public import Papers.arxiv_2510_11061.FourierQuasicrystal

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Formalization Notes Counterexamples and Intended-Domain Non-Vacuity Witnesses

Compiling disproofs under standard Lean axioms of the literal un-repaired source statements in
A. Dudko and S. Favorov, *A new description of uniformly spread discrete sets*
(`arXiv:2510.11061`, `PPF63.tex`), backing
`README.md#formalization-notes`, together with non-trivial positive benchmark witnesses on
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) demonstrating joint satisfiability of all main theorems on
lattices, non-lattice perturbations, and higher-multiplicity discrete multisets.

## Main declarations

- **Non-uniform shift bounds on discrete sets (Definition 1 discrepancy)**:
  `Papers.arxiv_2510_11061.nonuniform_shift_singleton_zero`,
  `Papers.arxiv_2510_11061.not_isRoughlyShiftInvariant_singleton_zero`,
  `Papers.arxiv_2510_11061.not_exists_pos_ball_density_singleton_zero`,
  `Papers.arxiv_2510_11061.not_exists_isUniformlySpread_singleton_zero`,
  `Papers.arxiv_2510_11061.erratum_1a_singleton_nonuniform_shift`.
- **Non-uniform shift bounds on discrete multisets (Definition 2 discrepancy)**:
  `Papers.arxiv_2510_11061.nonuniform_shift_multiset_trivial`,
  `Papers.arxiv_2510_11061.sparseQuadMultiset`,
  `Papers.arxiv_2510_11061.sparseQuadMultiset_def`,
  `Papers.arxiv_2510_11061.norm_sparseQuadMultiset`,
  `Papers.arxiv_2510_11061.isDiscreteMultiset_sparseQuadMultiset`,
  `Papers.arxiv_2510_11061.tendsto_ball_density_zero_sparseQuadMultiset`,
  `Papers.arxiv_2510_11061.not_exists_pos_ball_density_sparseQuadMultiset`,
  `Papers.arxiv_2510_11061.not_isRoughlyShiftInvariantMultiset_sparseQuadMultiset`,
  `Papers.arxiv_2510_11061.not_exists_isUniformlySpreadMultiset_sparseQuadMultiset`,
  `Papers.arxiv_2510_11061.erratum_1b_multiset_nonuniform_shift`.
- **Empty set and zero Fourier quasicrystal counterexamples (nonemptiness discrepancies)**:
  `Papers.arxiv_2510_11061.isRoughlyShiftInvariant_empty`,
  `Papers.arxiv_2510_11061.not_nonempty_empty_inter_halfClosedCube`,
  `Papers.arxiv_2510_11061.not_exists_pos_cube_density_empty`,
  `Papers.arxiv_2510_11061.not_exists_pos_ball_density_empty`,
  `Papers.arxiv_2510_11061.not_exists_isUniformlySpread_empty`,
  `Papers.arxiv_2510_11061.not_ball_asymptotic_empty`,
  `Papers.arxiv_2510_11061.erratum_2a_empty_set_disproofs`,
  `Papers.arxiv_2510_11061.erratum_2b_zero_fourier_quasicrystal_unit_mass`,
  `Papers.arxiv_2510_11061.erratum_3a_zero_fourier_quasicrystal_pos_int_mass`,
  `Papers.arxiv_2510_11061.erratum_3b_zero_fourier_quasicrystal_uniformly_discrete`.
- **Intended-domain positive benchmark witnesses in `ℝ^d` (`d ≥ 1`)**:
  `Papers.arxiv_2510_11061.witness_intLattice_all_theorems`,
  `Papers.arxiv_2510_11061.perturbedIntLattice`,
  `Papers.arxiv_2510_11061.perturbedIntLattice_def`,
  `Papers.arxiv_2510_11061.mem_perturbedIntLattice_iff`,
  `Papers.arxiv_2510_11061.not_add_closed_perturbedIntLattice`,
  `Papers.arxiv_2510_11061.isUniformlySpread_perturbedIntLattice`,
  `Papers.arxiv_2510_11061.witness_perturbed_lattice_roughlyShiftInvariant`,
  `Papers.arxiv_2510_11061.intLatticeEnum`,
  `Papers.arxiv_2510_11061.doubledLatticeMultiset`,
  `Papers.arxiv_2510_11061.doubledLatticeMultiset_def`,
  `Papers.arxiv_2510_11061.not_injective_doubledLatticeMultiset`,
  `Papers.arxiv_2510_11061.multisetCard_doubledLatticeMultiset`,
  `Papers.arxiv_2510_11061.isAlmostPeriodicMultiset_doubledLatticeMultiset`,
  `Papers.arxiv_2510_11061.witness_doubled_lattice_multiset`.

## Source correspondence

Corresponds to `PPF63.tex` (`arXiv:2510.11061`):
- Section 2, Definition 1 (`\label{D1}`, `lines 145–150`) vs Section 3
  (`\label{d}`, `line 204`): `Papers.arxiv_2510_11061.erratum_1a_singleton_nonuniform_shift`.
- Section 5, Definition 2 (`\label{D2}`, `lines 558–563`) and Theorems 4–5 (`\label{T4}`, `lines
  566–578`): `erratum_1b_multiset_nonuniform_shift`.
- Section 2 & Section 3, Propositions 3–4 (`\label{P3}`, `lines 254–265`),
  Theorems 1–2 (`\label{T1}`, `lines 164–176`), and Corollary (`lines 185–190`):
  `Papers.arxiv_2510_11061.erratum_2a_empty_set_disproofs`,
  `Papers.arxiv_2510_11061.witness_intLattice_all_theorems`,
  `Papers.arxiv_2510_11061.witness_perturbed_lattice_roughlyShiftInvariant`.
- Section 5, Definition 3 (`\label{D3}`, `lines 591–598`) and Theorems 4–5:
  `Papers.arxiv_2510_11061.witness_doubled_lattice_multiset`.
- Section 5, Theorem 6 (`\label{T6}`, `lines 611–645`):
  `Papers.arxiv_2510_11061.erratum_2b_zero_fourier_quasicrystal_unit_mass`,
  `Papers.arxiv_2510_11061.erratum_3a_zero_fourier_quasicrystal_pos_int_mass`,
  `Papers.arxiv_2510_11061.erratum_3b_zero_fourier_quasicrystal_uniformly_discrete`.

## Formalization Notes

Documents and proves compiling counterexamples for the statement discrepancies in
`PPF63.tex` (`arXiv:2510.11061`; see
`README.md#formalization-notes`):
1. **Non-uniform `< ∞` in Definitions 1–2**: replacing `< L` with an `x`-dependent bound `< M_x`
   admits `{0} ⊂ ℝ^d` (`erratum_1a_singleton_nonuniform_shift`) and every discrete multiset such as
   `a_n = n^2 e_0` (`erratum_1b_multiset_nonuniform_shift`), refuting Theorems 1–2 and 4–5.
2. **Omitted `A.Nonempty` and `Λ.Nonempty` hypotheses**: `A = ∅` is roughly shift-invariant
   (`erratum_2a_empty_set_disproofs`) and `μ = 0` (`Λ = ∅`, `m = 0`, `a = 0`) is a self-dual Fourier
   quasicrystal (`erratum_2b_zero_fourier_quasicrystal_unit_mass`,
   `erratum_3a_zero_fourier_quasicrystal_pos_int_mass`,
   `erratum_3b_zero_fourier_quasicrystal_uniformly_discrete`), refuting Propositions 3–4,
   Theorems 1–2, 6, and the ball-asymptotic Corollary.
-/

@[expose] public section

namespace Papers.arxiv_2510_11061

open Filter MeasureTheory
open scoped BigOperators FourierTransform

/-! ### Private measure and finite-set helpers -/

private lemma unit_ball_volume_pos (d : ℕ) :
    0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
  ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
    MeasureTheory.measure_ball_lt_top.ne

private lemma volume_ball_toReal {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    (volume (Metric.ball x R)).toReal =
      R ^ d * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
  have hhaar := Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) x hR
  rw [finrank_euclideanSpace_fin] at hhaar
  rw [hhaar, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le d)]

private lemma tendsto_ball_density_zero_of_finite {d : ℕ} [NeZero d]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : A.Finite) :
    Tendsto (fun T : ℝ ↦
        ((A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) T).ncard : ℝ) /
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) T)).toReal)
      atTop (nhds 0) := by
  let ω : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hω_pos : 0 < ω := unit_ball_volume_pos d
  have hden_top : Tendsto (fun T : ℝ ↦ T ^ d * ω) atTop atTop :=
    (tendsto_pow_atTop (NeZero.ne d)).atTop_mul_const hω_pos
  have hup : Tendsto (fun T : ℝ ↦ (A.ncard : ℝ) / (T ^ d * ω)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [volume_ball_toReal 0 hT]
    have hle : (A ∩ Metric.ball 0 T).ncard ≤ A.ncard :=
      Set.ncard_le_ncard Set.inter_subset_left hA
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)

/-! ### Erratum 1a: Non-uniform `< ∞` shift bound on discrete sets (`A = {0} ⊂ ℝ^d`) -/

/-- The singleton `{0} ⊂ ℝ^d` satisfies the non-uniform shift-bijection bound: for every shift
`x ∈ ℝ^d`, there exist a bijection `σ : {0} ≃ {0}` and a finite bound `M : ℝ` such that
`‖a + x - σ a‖ < M` for all `a ∈ {0}`. -/
theorem nonuniform_shift_singleton_zero {d : ℕ} :
    ∀ x : EuclideanSpace ℝ (Fin d),
      ∃ σ : ({(0 : EuclideanSpace ℝ (Fin d))} : Set (EuclideanSpace ℝ (Fin d))) ≃
          ({(0 : EuclideanSpace ℝ (Fin d))} : Set (EuclideanSpace ℝ (Fin d))),
        ∃ M : ℝ, ∀ a : ({(0 : EuclideanSpace ℝ (Fin d))} : Set (EuclideanSpace ℝ (Fin d))),
          ‖(a : EuclideanSpace ℝ (Fin d)) + x - (σ a : EuclideanSpace ℝ (Fin d))‖ < M := by
  refine fun x ↦ ⟨Equiv.refl _, ‖x‖ + 1, fun a ↦ ?_⟩
  have ha : (a : EuclideanSpace ℝ (Fin d)) = 0 := a.property
  change ‖(a : EuclideanSpace ℝ (Fin d)) + x - (a : EuclideanSpace ℝ (Fin d))‖ < ‖x‖ + 1
  rw [ha, zero_add, sub_zero]
  linarith

/-- In positive dimension `d ≥ 1`, the singleton `{0} ⊂ ℝ^d` is not roughly shift-invariant under
any uniform shift bound `L`. -/
theorem not_isRoughlyShiftInvariant_singleton_zero {d : ℕ} [NeZero d] :
    ¬ IsRoughlyShiftInvariant
        ({(0 : EuclideanSpace ℝ (Fin d))} : Set (EuclideanSpace ℝ (Fin d))) := by
  intro h
  obtain ⟨_, L, hL⟩ := isRoughlyShiftInvariant_iff.mp h
  let x : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ (max L 0 + 1)
  obtain ⟨σ, hσ⟩ := hL x
  let a₀ : ({(0 : EuclideanSpace ℝ (Fin d))} : Set (EuclideanSpace ℝ (Fin d))) := ⟨0, rfl⟩
  have hlt := hσ a₀
  have hσa₀ : (σ a₀ : EuclideanSpace ℝ (Fin d)) = 0 := (σ a₀).property
  rw [show (a₀ : EuclideanSpace ℝ (Fin d)) = 0 from rfl, hσa₀, zero_add, sub_zero] at hlt
  have hxnorm : ‖x‖ = max L 0 + 1 := by
    simp only [x, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < max L 0 + 1)]
  linarith [le_max_left L 0]

/-- In positive dimension `d ≥ 1`, the singleton `{0} ⊂ ℝ^d` has no positive uniform asymptotic
Euclidean ball density. -/
theorem not_exists_pos_ball_density_singleton_zero {d : ℕ} [NeZero d] :
    ¬ ∃ D : ℝ, 0 < D ∧ TendstoUniformly
        (fun T : ℝ ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          ((({(0 : EuclideanSpace ℝ (Fin d))} : Set (EuclideanSpace ℝ (Fin d))) ∩
            Metric.ball x T).ncard : ℝ) / (volume (Metric.ball x T)).toReal)
        (fun _ ↦ D) atTop := by
  rintro ⟨D, hD_pos, hlim⟩
  have h0 := tendsto_ball_density_zero_of_finite (d := d)
    (Set.finite_singleton (0 : EuclideanSpace ℝ (Fin d)))
  linarith [tendsto_nhds_unique (hlim.tendsto_at 0) h0]

/-- In positive dimension `d ≥ 1`, the singleton `{0} ⊂ ℝ^d` is not uniformly spread for any
density `D`. -/
theorem not_exists_isUniformlySpread_singleton_zero {d : ℕ} [NeZero d] :
    ¬ ∃ D : ℝ,
        IsUniformlySpread ({(0 : EuclideanSpace ℝ (Fin d))} : Set (EuclideanSpace ℝ (Fin d))) D :=
  fun ⟨_, h⟩ ↦ not_isRoughlyShiftInvariant_singleton_zero h.isRoughlyShiftInvariant

/-- Joint disproof for the non-uniform `< ∞` misprint on discrete sets (`d ≥ 1`): the singleton
`A = {0} ⊂ ℝ^d` is locally finite, nonempty, and satisfies the `x`-dependent finite shift bound,
yet fails `IsRoughlyShiftInvariant`, has no positive uniform ball density, and is not uniformly
spread for any density `D`. -/
theorem erratum_1a_singleton_nonuniform_shift {d : ℕ} [NeZero d] :
    let A : Set (EuclideanSpace ℝ (Fin d)) := {(0 : EuclideanSpace ℝ (Fin d))}
    ProbabilityTheory.IsLocallyFiniteSet A ∧ A.Nonempty ∧
    (∀ x : EuclideanSpace ℝ (Fin d), ∃ σ : A ≃ A, ∃ M : ℝ,
      ∀ a : A, ‖(a : EuclideanSpace ℝ (Fin d)) + x - (σ a : EuclideanSpace ℝ (Fin d))‖ < M) ∧
    ¬ IsRoughlyShiftInvariant A ∧
    (¬ ∃ D : ℝ, 0 < D ∧ TendstoUniformly
      (fun T : ℝ ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
        ((A ∩ Metric.ball x T).ncard : ℝ) / (volume (Metric.ball x T)).toReal)
      (fun _ ↦ D) atTop) ∧
    ¬ ∃ D : ℝ, IsUniformlySpread A D :=
  ⟨ProbabilityTheory.isLocallyFiniteSet_singleton 0, Set.singleton_nonempty 0,
   nonuniform_shift_singleton_zero,
   not_isRoughlyShiftInvariant_singleton_zero, not_exists_pos_ball_density_singleton_zero,
   not_exists_isUniformlySpread_singleton_zero⟩

/-! ### Erratum 1b: Non-uniform `< ∞` shift bound on discrete multisets (`a_n = n^2 • e_0`) -/

/-- Every sequence `a : ℕ → ℝ^d` satisfies the non-uniform `< ∞` shift condition
`∀ x, ∃ σ : ℕ ≃ ℕ, ∃ M, ∀ n, ‖a n + x - a (σ n)‖ < M` by taking `σ = Equiv.refl ℕ` and
`M = ‖x‖ + 1`. -/
theorem nonuniform_shift_multiset_trivial {d : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin d)) :
    ∀ x : EuclideanSpace ℝ (Fin d), ∃ σ : ℕ ≃ ℕ, ∃ M : ℝ,
      ∀ n : ℕ, ‖a n + x - a (σ n)‖ < M := by
  intro x
  refine ⟨Equiv.refl ℕ, ‖x‖ + 1, fun n ↦ ?_⟩
  change ‖a n + x - a n‖ < ‖x‖ + 1
  rw [add_sub_cancel_left]
  linarith

/-- The sparse quadratic sequence `n ↦ n^2 • e_0` in `ℝ^d` (`d ≥ 1`). -/
noncomputable def sparseQuadMultiset (d : ℕ) [NeZero d] (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨0, NeZero.pos d⟩ ((n : ℝ) ^ 2)

/-- Definitional equality for `sparseQuadMultiset`. -/
theorem sparseQuadMultiset_def (d : ℕ) [NeZero d] (n : ℕ) :
    sparseQuadMultiset d n = EuclideanSpace.single ⟨0, NeZero.pos d⟩ ((n : ℝ) ^ 2) :=
  rfl

/-- Euclidean norm of `sparseQuadMultiset d n`. -/
@[simp, grind =]
theorem norm_sparseQuadMultiset {d : ℕ} [NeZero d] (n : ℕ) :
    ‖sparseQuadMultiset d n‖ = (n : ℝ) ^ 2 := by
  simp only [sparseQuadMultiset_def, PiLp.norm_single, Real.norm_eq_abs]
  exact abs_of_nonneg (sq_nonneg (n : ℝ))

/-- For every `d ≥ 1`, `sparseQuadMultiset d` is a discrete multiset in `ℝ^d`. -/
theorem isDiscreteMultiset_sparseQuadMultiset (d : ℕ) [NeZero d] :
    IsDiscreteMultiset (sparseQuadMultiset d) := by
  rw [isDiscreteMultiset_iff_tendsto_norm]
  refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
  rw [norm_sparseQuadMultiset, sq]
  exact_mod_cast Nat.le_mul_self n

/-- For every `d ≥ 1`, the Euclidean ball density of `sparseQuadMultiset d` centered at the origin
converges to `0` as `T → ∞`. -/
theorem tendsto_ball_density_zero_sparseQuadMultiset {d : ℕ} [NeZero d] :
    Tendsto
      (fun T : ℝ ↦
        (multisetCard (sparseQuadMultiset d)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) T) : ℝ) /
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) T)).toReal)
      atTop (nhds 0) := by
  let ω : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hω_pos : 0 < ω := unit_ball_volume_pos d
  have hsqrt_top : Tendsto Real.sqrt atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨(max b 0) ^ 2, fun T hT ↦ ?_⟩
    have h := Real.sqrt_le_sqrt hT
    rw [Real.sqrt_sq (le_max_right b 0)] at h
    exact le_trans (le_max_left b 0) h
  have hup_lim : Tendsto (fun T : ℝ ↦ (2 / ω) / Real.sqrt T) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T _
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    let N : ℕ := Nat.floor (Real.sqrt T)
    have hsub : sparseQuadMultiset d ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) T ⊆
        (Finset.range (N + 1) : Set ℕ) := by
      intro n hn
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right,
        norm_sparseQuadMultiset] at hn
      simp only [Finset.mem_coe, Finset.mem_range]
      have hn_le_sqrt : (n : ℝ) ≤ Real.sqrt T := by
        have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT_pos.le
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [Real.sqrt_nonneg T]
      exact Nat.lt_succ_of_le (Nat.le_floor hn_le_sqrt)
    have hcard_le :
        multisetCard (sparseQuadMultiset d) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) T) ≤
          N + 1 := by
      rw [multisetCard_def]
      refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
      rw [Set.ncard_coe_finset, Finset.card_range]
    have h1_le_sqrt : 1 ≤ Real.sqrt T := by
      simpa using Real.sqrt_le_sqrt hT
    have hN_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt T := by
      have hfl : (N : ℝ) ≤ Real.sqrt T := Nat.floor_le (Real.sqrt_nonneg T)
      push_cast
      linarith
    have hpow_ge : T ≤ T ^ d := by
      simpa using pow_le_pow_right₀ hT (NeZero.pos d)
    have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
    rw [volume_ball_toReal 0 hT_pos]
    calc (multisetCard (sparseQuadMultiset d)
            (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) T) : ℝ) / (T ^ d * ω)
        ≤ ((N + 1 : ℕ) : ℝ) / (T ^ d * ω) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)
      _ ≤ (2 * Real.sqrt T) / (T ^ d * ω) :=
          div_le_div_of_nonneg_right hN_le (by positivity)
      _ ≤ (2 * Real.sqrt T) / (T * ω) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right hpow_ge hω_pos.le)
      _ = (2 / ω) / Real.sqrt T := by
          have hsq : T * ω = Real.sqrt T * (Real.sqrt T * ω) := by
            rw [← mul_assoc, Real.mul_self_sqrt hT_pos.le]
          rw [hsq]
          field_simp [hω_pos.ne', hsqrt_pos.ne']

/-- For every `d ≥ 1`, `sparseQuadMultiset d` has no positive uniform asymptotic ball density. -/
theorem not_exists_pos_ball_density_sparseQuadMultiset {d : ℕ} [NeZero d] :
    ¬ ∃ D : ℝ, 0 < D ∧ TendstoUniformly
        (fun T : ℝ ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          (multisetCard (sparseQuadMultiset d) (Metric.ball x T) : ℝ) /
            (volume (Metric.ball x T)).toReal)
        (fun _ ↦ D) atTop := by
  rintro ⟨D, hD_pos, hlim⟩
  linarith [tendsto_nhds_unique (hlim.tendsto_at 0) tendsto_ball_density_zero_sparseQuadMultiset]

/-- For every `d ≥ 1`, `sparseQuadMultiset d` is not roughly shift-invariant under any uniform
bound `L`. -/
theorem not_isRoughlyShiftInvariantMultiset_sparseQuadMultiset {d : ℕ} [NeZero d] :
    ¬ IsRoughlyShiftInvariantMultiset (sparseQuadMultiset d) :=
  fun ha ↦ not_exists_pos_ball_density_sparseQuadMultiset (theorem_4 ha)

/-- For every `d ≥ 1`, `sparseQuadMultiset d` is not uniformly spread for any density `D`. -/
theorem not_exists_isUniformlySpreadMultiset_sparseQuadMultiset {d : ℕ} [NeZero d] :
    ¬ ∃ D : ℝ, IsUniformlySpreadMultiset (sparseQuadMultiset d) D :=
  fun ⟨_, h⟩ ↦
    not_isRoughlyShiftInvariantMultiset_sparseQuadMultiset h.isRoughlyShiftInvariantMultiset

/-- Joint disproof for the non-uniform `< ∞` misprint on discrete multisets (`d ≥ 1`):
`a = sparseQuadMultiset d` is a discrete multiset satisfying the `x`-dependent finite shift bound,
yet fails `IsRoughlyShiftInvariantMultiset`, has no positive uniform ball density, and is not
uniformly spread for any density `D`. -/
theorem erratum_1b_multiset_nonuniform_shift {d : ℕ} [NeZero d] :
    let a : ℕ → EuclideanSpace ℝ (Fin d) := sparseQuadMultiset d
    IsDiscreteMultiset a ∧
    (∀ x : EuclideanSpace ℝ (Fin d), ∃ σ : ℕ ≃ ℕ, ∃ M : ℝ, ∀ n : ℕ, ‖a n + x - a (σ n)‖ < M) ∧
    ¬ IsRoughlyShiftInvariantMultiset a ∧
    (¬ ∃ D : ℝ, 0 < D ∧ TendstoUniformly
      (fun T : ℝ ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
        (multisetCard a (Metric.ball x T) : ℝ) / (volume (Metric.ball x T)).toReal)
      (fun _ ↦ D) atTop) ∧
    ¬ ∃ D : ℝ, IsUniformlySpreadMultiset a D :=
  ⟨isDiscreteMultiset_sparseQuadMultiset d,
   nonuniform_shift_multiset_trivial (sparseQuadMultiset d),
   not_isRoughlyShiftInvariantMultiset_sparseQuadMultiset,
   not_exists_pos_ball_density_sparseQuadMultiset,
   not_exists_isUniformlySpreadMultiset_sparseQuadMultiset⟩

/-! ### Erratum 2a: Empty set `A = ∅ ⊂ ℝ^d` disproofs when `A.Nonempty` is omitted -/

/-- The empty subset `∅ ⊆ ℝ^d` is roughly shift-invariant. -/
theorem isRoughlyShiftInvariant_empty {d : ℕ} :
    IsRoughlyShiftInvariant (∅ : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [isRoughlyShiftInvariant_iff]
  exact ⟨ProbabilityTheory.isLocallyFiniteSet_empty (EuclideanSpace ℝ (Fin d)), 1,
    fun _ ↦ ⟨Equiv.refl _, fun a ↦ False.elim a.property⟩⟩

/-- For the empty set `∅ ⊆ ℝ^d`, every half-closed cube intersection `∅ ∩ Q(x, r)` is empty, and
for every `L > 0` the cube-count lower bound `(N / (2 L)) ^ d ≤ #(∅ ∩ Q(0, N))` fails at
`N = 2 * L`. -/
theorem not_nonempty_empty_inter_halfClosedCube {d : ℕ} :
    (∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ),
      ¬ ((∅ : Set (EuclideanSpace ℝ (Fin d))) ∩ halfClosedCube x r).Nonempty) ∧
    ∀ L : ℕ, 0 < L →
      2 * L ∣ 2 * L ∧
      ¬ (((2 * L : ℕ) : ℝ) / (2 * (L : ℝ))) ^ d ≤
          (((∅ : Set (EuclideanSpace ℝ (Fin d))) ∩
            halfClosedCube (0 : EuclideanSpace ℝ (Fin d)) (2 * L : ℕ)).ncard : ℝ) := by
  refine ⟨fun _ _ h ↦ by simp at h, fun L hL ↦ ⟨dvd_rfl, ?_⟩⟩
  have h2L_ne : (2 * (L : ℝ)) ≠ 0 := by positivity
  have hcast : ((2 * L : ℕ) : ℝ) = 2 * (L : ℝ) := by push_cast; ring
  rw [hcast, div_self h2L_ne, one_pow]
  simp

/-- The empty set `∅ ⊆ ℝ^d` admits no positive uniform asymptotic cube density. -/
theorem not_exists_pos_cube_density_empty {d : ℕ} :
    ¬ ∃ D : ℝ, 0 < D ∧ TendstoUniformly
        (fun T : ℝ ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          T ^ (-(d : ℝ)) *
            (((∅ : Set (EuclideanSpace ℝ (Fin d))) ∩ halfClosedCube x T).ncard : ℝ))
        (fun _ ↦ D) atTop := by
  rintro ⟨D, hD_pos, hlim⟩
  have h0 : Tendsto (fun T : ℝ ↦ T ^ (-(d : ℝ)) *
      ((((∅ : Set (EuclideanSpace ℝ (Fin d))) ∩ halfClosedCube 0 T).ncard : ℝ))) atTop (nhds 0) :=
    by simp
  linarith [tendsto_nhds_unique (hlim.tendsto_at 0) h0]

/-- The empty set `∅ ⊆ ℝ^d` admits no positive uniform asymptotic Euclidean ball density. -/
theorem not_exists_pos_ball_density_empty {d : ℕ} :
    ¬ ∃ D : ℝ, 0 < D ∧ TendstoUniformly
        (fun T : ℝ ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          ((((∅ : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.ball x T).ncard : ℝ)) /
            (volume (Metric.ball x T)).toReal)
        (fun _ ↦ D) atTop := by
  rintro ⟨D, hD_pos, hlim⟩
  have h0 : Tendsto (fun T : ℝ ↦ ((((∅ : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.ball 0 T).ncard :
      ℝ)) / (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) T)).toReal) atTop (nhds 0) :=
    by simp
  linarith [tendsto_nhds_unique (hlim.tendsto_at 0) h0]

/-- The empty set `∅ ⊆ ℝ^d` is not uniformly spread for any density `D`. -/
theorem not_exists_isUniformlySpread_empty {d : ℕ} :
    ¬ ∃ D : ℝ, IsUniformlySpread (∅ : Set (EuclideanSpace ℝ (Fin d))) D :=
  fun ⟨_, h⟩ ↦ Set.not_nonempty_empty h.nonempty

/-- In positive dimension `d ≥ 1`, for every `D > 0`, the empty set `∅ ⊆ ℝ^d` fails the
`O(R ^ (d - 1))` Euclidean ball counting asymptotic. -/
theorem not_ball_asymptotic_empty {d : ℕ} [NeZero d] {D : ℝ} (hD : 0 < D) :
    ¬ ∃ K R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ x : EuclideanSpace ℝ (Fin d),
        |(((∅ : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.ball x R).ncard : ℝ) -
          D * (volume (Metric.ball x R)).toReal| ≤ K * R ^ (d - 1) := by
  rintro ⟨K, R₀, hR₀_pos, hbound⟩
  let ω : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hω_pos : 0 < ω := unit_ball_volume_pos d
  let R : ℝ := max R₀ (max K 0 / (D * ω) + 1)
  have hR_ge : R₀ ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos hR_ge
  have hK_lt : max K 0 < D * ω * R := by
    linarith [(div_lt_iff₀ (mul_pos hD hω_pos)).mp
      (lt_of_lt_of_le (lt_add_one _) (le_max_right R₀ (max K 0 / (D * ω) + 1)))]
  have hstep := hbound R hR_ge 0
  simp only [Set.empty_inter, Set.ncard_empty, Nat.cast_zero, zero_sub, abs_neg] at hstep
  rw [volume_ball_toReal 0 hR_pos, abs_of_pos (by positivity)] at hstep
  have hpow : R ^ d = R * R ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (NeZero.pos d), pow_succ']
  rw [show D * (R ^ d * ω) = (D * ω * R) * R ^ (d - 1) by rw [hpow]; ring] at hstep
  have hRpow_pos : 0 < R ^ (d - 1) := pow_pos hR_pos (d - 1)
  have hKle : K * R ^ (d - 1) ≤ max K 0 * R ^ (d - 1) :=
    mul_le_mul_of_nonneg_right (le_max_left K 0) hRpow_pos.le
  linarith [mul_lt_mul_of_pos_right hK_lt hRpow_pos]

/-- Joint disproof showing necessity of `A.Nonempty` across the discrete-set theorems (`d ≥ 1`):
`∅ ⊂ ℝ^d` satisfies `IsRoughlyShiftInvariant`, yet fails cube nonemptiness, positive cube density,
positive ball density, uniform spreadness, and the `O(R ^ (d - 1))` ball asymptotic for every
`D > 0`. -/
theorem erratum_2a_empty_set_disproofs {d : ℕ} [NeZero d] :
    let E : Set (EuclideanSpace ℝ (Fin d)) := ∅
    IsRoughlyShiftInvariant E ∧
    (∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), ¬ (E ∩ halfClosedCube x r).Nonempty) ∧
    (¬ ∃ D : ℝ, 0 < D ∧ TendstoUniformly (fun T : ℝ ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
      T ^ (-(d : ℝ)) * ((E ∩ halfClosedCube x T).ncard : ℝ)) (fun _ ↦ D) atTop) ∧
    (¬ ∃ D : ℝ, 0 < D ∧ TendstoUniformly (fun T : ℝ ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
      ((E ∩ Metric.ball x T).ncard : ℝ) / (volume (Metric.ball x T)).toReal) (fun _ ↦ D) atTop) ∧
    (¬ ∃ D : ℝ, IsUniformlySpread E D) ∧
    ∀ D : ℝ, 0 < D → ¬ ∃ K R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ x : EuclideanSpace ℝ (Fin d),
      |((E ∩ Metric.ball x R).ncard : ℝ) - D * (volume (Metric.ball x R)).toReal| ≤
        K * R ^ (d - 1) :=
  ⟨isRoughlyShiftInvariant_empty, not_nonempty_empty_inter_halfClosedCube.1,
   not_exists_pos_cube_density_empty, not_exists_pos_ball_density_empty,
   not_exists_isUniformlySpread_empty, fun _ hD ↦ not_ball_asymptotic_empty hD⟩

/-! ### Erratum 2b & 3: Zero Fourier quasicrystal counterexamples (`Λ = ∅`, `a = 0`) -/

/-- Joint disproof for unit-mass Fourier quasicrystals with empty support (`d ≥ 1`): the indicator
mass of `Λ = ∅` is `0`, which has discrete support, temperate variation measure, and self-dual
distributional Fourier transform `𝓕 0 = 0`, yet `Λ = ∅` admits no bijection onto any scaled
integer lattice `c · ℤ^d` (in particular no `O(1)`-displacement bijection from
`D ^ (-1 / d) · ℤ^d`) and fails the `O(R ^ (d - 1))` ball counting asymptotic for every `D > 0`. -/
theorem erratum_2b_zero_fourier_quasicrystal_unit_mass {d : ℕ} [NeZero d] :
    let Λ : Set (EuclideanSpace ℝ (Fin d)) := ∅
    let a : EuclideanSpace ℝ (Fin d) → ℂ := 0
    Λ.indicator (fun _ ↦ (1 : ℂ)) = a ∧ Function.support a = Λ ∧
    IsFourierQuasicrystal (Λ.indicator fun _ ↦ (1 : ℂ)) ∧
    MeasureTheory.HasDiscreteSupport a ∧
    (MeasureTheory.discreteVariationMeasure a).HasTemperateGrowth ∧
    𝓕 (MeasureTheory.discreteToTemperedDistribution a) =
      MeasureTheory.discreteToTemperedDistribution a ∧
    (∀ c : ℝ, IsEmpty (scaledIntLattice (d := d) c ≃ Λ)) ∧
    (¬ ∃ D > 0, ∃ C : ℝ, ∃ σ : scaledIntLattice (d := d) (D ^ (-(1 / (d : ℝ)))) ≃ Λ,
      ∀ h : scaledIntLattice (d := d) (D ^ (-(1 / (d : ℝ)))),
        ‖(σ h : EuclideanSpace ℝ (Fin d)) - (h : EuclideanSpace ℝ (Fin d))‖ < C) ∧
    ¬ ∃ D > 0, ∃ K R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ x : EuclideanSpace ℝ (Fin d),
      |((Λ ∩ Metric.ball x R).ncard : ℝ) - D * (volume (Metric.ball x R)).toReal| ≤
        K * R ^ (d - 1) := by
  refine ⟨Set.indicator_empty _, Function.support_zero,
    by rw [Set.indicator_empty]; exact isFourierQuasicrystal_zero,
    MeasureTheory.hasDiscreteSupport_zero, inferInstance, by simp, ?_, ?_,
    fun ⟨_, hD, hbound⟩ ↦ not_ball_asymptotic_empty hD hbound⟩
  · exact fun c ↦ ⟨fun σ ↦ let ⟨y, hy⟩ := scaledIntLattice_nonempty (d := d) c; (σ ⟨y, hy⟩).2⟩
  · rintro ⟨D, _, _, σ, _⟩
    obtain ⟨y, hy⟩ := scaledIntLattice_nonempty (d := d) (D ^ (-(1 / (d : ℝ))))
    exact (σ ⟨y, hy⟩).property

/-- Necessity of `(Function.support m).Nonempty` for Fourier quasicrystals with integer masses
(`d ≥ 1`): the zero multiplicity function `m = 0` vacuously has strictly positive masses on its
support `Function.support m = ∅` and defines a self-dual Fourier quasicrystal, yet admits no
`ℕ`-indexed discrete multiset enumeration matching its ball counts and fails the `O(R ^ (d - 1))`
ball counting asymptotic for every `D > 0`. -/
theorem erratum_3a_zero_fourier_quasicrystal_pos_int_mass {d : ℕ} [NeZero d] :
    let m : EuclideanSpace ℝ (Fin d) → ℕ := 0
    let a : EuclideanSpace ℝ (Fin d) → ℂ := 0
    (∀ x : EuclideanSpace ℝ (Fin d), a x = (m x : ℂ)) ∧
    (∀ x ∈ Function.support m, 0 < m x) ∧ IsFourierQuasicrystal (fun x ↦ (m x : ℂ)) ∧
    MeasureTheory.HasDiscreteSupport a ∧
    (MeasureTheory.discreteVariationMeasure a).HasTemperateGrowth ∧
    𝓕 (MeasureTheory.discreteToTemperedDistribution a) =
      MeasureTheory.discreteToTemperedDistribution a ∧
    (¬ ∃ seq : ℕ → EuclideanSpace ℝ (Fin d),
      IsDiscreteMultiset seq ∧
      ∀ x : EuclideanSpace ℝ (Fin d), multisetCard seq (Metric.ball x 1) = 0) ∧
    ¬ ∃ D > 0, ∃ K R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ x : EuclideanSpace ℝ (Fin d),
      |((Function.support m ∩ Metric.ball x R).ncard : ℝ) -
        D * (volume (Metric.ball x R)).toReal| ≤ K * R ^ (d - 1) := by
  refine ⟨fun _ ↦ by simp, fun _ hx ↦ by simp at hx,
    by rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦
        (((0 : EuclideanSpace ℝ (Fin d) → ℕ) x : ℂ))) = 0 from funext fun _ ↦ by simp]
       exact isFourierQuasicrystal_zero,
    MeasureTheory.hasDiscreteSupport_zero, inferInstance, by simp, ?_, ?_⟩
  · rintro ⟨seq, hseq, hcard⟩
    have hpos : 0 < multisetCard seq (Metric.ball (seq 0) 1) :=
      multisetCard_def seq (Metric.ball (seq 0) 1) ▸
        (Set.ncard_pos (hseq (seq 0) 1)).mpr ⟨0, Metric.mem_ball_self zero_lt_one⟩
    have hzero := hcard (seq 0)
    omega
  · rintro ⟨D, hD, hbound⟩
    rw [Function.support_zero] at hbound
    exact not_ball_asymptotic_empty hD hbound

/-- Necessity of `(Function.support a).Nonempty` for Fourier quasicrystals with uniformly discrete
support and complex masses bounded away from zero (`d ≥ 1`): `a = 0` has uniformly discrete
support, vacuously satisfies `∀ x ∈ Function.support a, 1 ≤ ‖a x‖`, and is its own distributional
Fourier transform, yet its support is not uniformly spread for any `D` and fails the
`O(R ^ (d - 1))` ball counting asymptotic for every `D > 0`. -/
theorem erratum_3b_zero_fourier_quasicrystal_uniformly_discrete {d : ℕ} [NeZero d] :
    let a : EuclideanSpace ℝ (Fin d) → ℂ := 0
    Metric.IsUniformlyDiscrete (Function.support a) ∧ (∀ x ∈ Function.support a, 1 ≤ ‖a x‖) ∧
    IsFourierQuasicrystal a ∧ MeasureTheory.HasDiscreteSupport a ∧
    (MeasureTheory.discreteVariationMeasure a).HasTemperateGrowth ∧
    𝓕 (MeasureTheory.discreteToTemperedDistribution a) =
      MeasureTheory.discreteToTemperedDistribution a ∧
    (¬ ∃ D : ℝ, IsUniformlySpread (Function.support a) D) ∧
    ¬ ∃ D > 0, ∃ K R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ x : EuclideanSpace ℝ (Fin d),
      |((Function.support a ∩ Metric.ball x R).ncard : ℝ) -
        D * (volume (Metric.ball x R)).toReal| ≤ K * R ^ (d - 1) := by
  refine ⟨by rw [Function.support_zero]; exact Metric.isUniformlyDiscrete_empty,
    fun _ hx ↦ by simp at hx, isFourierQuasicrystal_zero, MeasureTheory.hasDiscreteSupport_zero,
    inferInstance, by simp,
    by rw [Function.support_zero]; exact not_exists_isUniformlySpread_empty, ?_⟩
  rintro ⟨D, hD, hbound⟩
  rw [Function.support_zero] at hbound
  exact not_ball_asymptotic_empty hD hbound

/-! ### Non-Vacuity Benchmark Witnesses in `ℝ^d` (`d ≥ 1`) -/

private lemma isRelativelyDense_scaledIntLattice_one (d : ℕ) :
    Fourier.IsRelativelyDense (scaledIntLattice (d := d) 1) := by
  rw [Fourier.isRelativelyDense_iff]
  refine ⟨Real.sqrt d + 1, fun b ↦ ?_⟩
  let z : Fin d → ℤ := fun j ↦ ⌊b j⌋
  refine ⟨intLatticeVec z, ⟨z, one_smul ℝ (intLatticeVec z)⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin d, ‖(intLatticeVec z - b) j‖ ^ 2 ≤ (d : ℝ) := by
    calc ∑ j : Fin d, ‖(intLatticeVec z - b) j‖ ^ 2
        ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          simp only [PiLp.sub_apply, intLatticeVec_apply, Real.norm_eq_abs, sq_abs]
          nlinarith [Int.floor_le (b j), Int.lt_floor_add_one (b j)]
      _ = (d : ℝ) := by simp
  exact (Real.sqrt_le_sqrt hsum).trans_lt (lt_add_one _)

private lemma isAlmostPeriodicSet_scaledIntLattice_one (d : ℕ) :
    IsAlmostPeriodicSet (scaledIntLattice (d := d) 1) := by
  rw [isAlmostPeriodicSet_iff]
  refine ⟨isLocallyFiniteSet_scaledIntLattice one_ne_zero, fun ε hε ↦ ?_⟩
  obtain ⟨R, hR⟩ := Fourier.isRelativelyDense_iff.mp (isRelativelyDense_scaledIntLattice_one d)
  rw [Fourier.isRelativelyDense_iff]
  refine ⟨R, fun b ↦ ?_⟩
  obtain ⟨x, hxL, hxB⟩ := hR b
  obtain ⟨w, hw⟩ := mem_scaledIntLattice_iff.mp hxL
  rw [one_smul] at hw
  subst hw
  have hadd : ∀ a : scaledIntLattice (d := d) 1,
      (a : EuclideanSpace ℝ (Fin d)) + intLatticeVec w ∈ scaledIntLattice (d := d) 1 := fun a ↦ by
    obtain ⟨z, hz⟩ := mem_scaledIntLattice_iff.mp a.property
    exact mem_scaledIntLattice_iff.mpr ⟨z + w, by rw [one_smul] at hz ⊢; rw [intLatticeVec_add, hz]⟩
  have hsub : ∀ a : scaledIntLattice (d := d) 1,
      (a : EuclideanSpace ℝ (Fin d)) - intLatticeVec w ∈ scaledIntLattice (d := d) 1 := fun a ↦ by
    obtain ⟨z, hz⟩ := mem_scaledIntLattice_iff.mp a.property
    exact mem_scaledIntLattice_iff.mpr ⟨z - w, by rw [one_smul] at hz ⊢; rw [intLatticeVec_sub, hz]⟩
  let σ : scaledIntLattice (d := d) 1 ≃ scaledIntLattice (d := d) 1 :=
    { toFun := fun a ↦ ⟨(a : EuclideanSpace ℝ (Fin d)) + intLatticeVec w, hadd a⟩
      invFun := fun a ↦ ⟨(a : EuclideanSpace ℝ (Fin d)) - intLatticeVec w, hsub a⟩
      left_inv := fun a ↦ Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun a ↦ Subtype.ext (sub_add_cancel _ _) }
  refine ⟨intLatticeVec w, ⟨σ, fun a ↦ ?_⟩, hxB⟩
  have hval : (σ a : EuclideanSpace ℝ (Fin d)) = (a : EuclideanSpace ℝ (Fin d)) + intLatticeVec w :=
    rfl
  rw [hval, sub_self, norm_zero]
  exact hε

/-- **Joint positive benchmark witness 1 (`ℤ^d` in `ℝ^d`, `d ≥ 1`).**
The unit integer lattice `scaledIntLattice 1` simultaneously satisfies nonemptiness, almost
periodicity, rough shift-invariance with asymptotic density `1`, uniform spreadness of density `1`,
uniform convergence of Euclidean ball densities to `1`, the `O(R ^ (d - 1))` ball counting
asymptotic, and self-duality of its Dirac comb `MeasureTheory.intLatticeMass d` as a unit-mass
Fourier quasicrystal. -/
theorem witness_intLattice_all_theorems {d : ℕ} [NeZero d] :
    let A : Set (EuclideanSpace ℝ (Fin d)) := scaledIntLattice 1
    let hA_rsi : IsRoughlyShiftInvariant A := isRoughlyShiftInvariant_scaledIntLattice one_ne_zero
    let hA_ne : A.Nonempty := scaledIntLattice_nonempty 1
    IsAlmostPeriodicSet A ∧ density hA_rsi hA_ne = 1 ∧ IsUniformlySpread A 1 ∧
    TendstoUniformly (fun T : ℝ ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
      ((A ∩ Metric.ball x T).ncard : ℝ) / (volume (Metric.ball x T)).toReal) (fun _ ↦ 1) atTop ∧
    (∃ K R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ x : EuclideanSpace ℝ (Fin d),
      |((A ∩ Metric.ball x R).ncard : ℝ) - (volume (Metric.ball x R)).toReal| ≤ K * R ^ (d - 1)) ∧
    Function.support (MeasureTheory.intLatticeMass d) = A ∧
    MeasureTheory.HasDiscreteSupport (MeasureTheory.intLatticeMass d) ∧
    𝓕 (MeasureTheory.discreteToTemperedDistribution (MeasureTheory.intLatticeMass d)) =
      MeasureTheory.discreteToTemperedDistribution (MeasureTheory.intLatticeMass d) := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := scaledIntLattice 1
  let hA_rsi : IsRoughlyShiftInvariant A := isRoughlyShiftInvariant_scaledIntLattice one_ne_zero
  let hA_ne : A.Nonempty := scaledIntLattice_nonempty 1
  have hD : density hA_rsi hA_ne = 1 := density_scaledIntLattice_one d hA_rsi hA_ne
  have hUS : IsUniformlySpread A 1 := hD ▸ hA_rsi.isUniformlySpread hA_ne
  have hBall := hD ▸ tendstoUniformly_ball_density hA_rsi hA_ne
  obtain ⟨K, R₀, hR₀, hbound⟩ := corollary_ball_asymptotic hA_rsi hA_ne
  rw [hD] at hbound
  have hSupp : Function.support (MeasureTheory.intLatticeMass d) = A := by
    rw [MeasureTheory.support_intLatticeMass]
    ext x
    simp [A, mem_scaledIntLattice_iff, intLatticeVec_def]
  exact ⟨isAlmostPeriodicSet_scaledIntLattice_one d, hD, hUS, hBall,
    ⟨K, R₀, hR₀, fun R hR x ↦ by simpa only [one_mul] using hbound R hR x⟩, hSupp,
    MeasureTheory.hasDiscreteSupport_intLatticeMass d,
    MeasureTheory.fourier_discreteToTemperedDistribution_intLatticeMass d⟩

/-! ### Non-lattice perturbed integer set witness -/

/-- The single-point-perturbed integer lattice in `ℝ^d` (`d ≥ 1`), obtained from `ℤ^d` by shifting
the origin `0` to `(1 / 4) • e_0` while leaving all nonzero integer lattice points fixed. -/
noncomputable def perturbedIntLattice (d : ℕ) [NeZero d] : Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range fun z : Fin d → ℤ ↦
    if z = 0 then EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 / 4 : ℝ) else intLatticeVec z

/-- Definitional equality for `perturbedIntLattice`. -/
theorem perturbedIntLattice_def (d : ℕ) [NeZero d] :
    perturbedIntLattice d =
      Set.range fun z : Fin d → ℤ ↦
        if z = 0 then EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 / 4 : ℝ) else intLatticeVec z :=
  rfl

/-- Membership characterization for `perturbedIntLattice`. -/
@[simp, grind =]
theorem mem_perturbedIntLattice_iff {d : ℕ} [NeZero d] {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ perturbedIntLattice d ↔
      ∃ z : Fin d → ℤ,
        (if z = 0 then EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 / 4 : ℝ)
          else intLatticeVec z) = x :=
  Iff.rfl

private lemma quarter_single_ne_intLatticeVec {d : ℕ} [NeZero d] (z : Fin d → ℤ) :
    EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 / 4 : ℝ) ≠ intLatticeVec z := by
  intro hEq
  let e₀ : Fin d := ⟨0, NeZero.pos d⟩
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v e₀) hEq
  simp only [e₀, PiLp.single_apply, ite_true, intLatticeVec_apply] at hcoord
  have hmul : ((4 * z e₀ : ℤ) : ℝ) = (1 : ℝ) := by
    push_cast
    linarith
  have hZ : 4 * z e₀ = 1 := by exact_mod_cast hmul
  omega

/-- For every `d ≥ 1`, `perturbedIntLattice d` is neither closed under addition nor an affine
translate of any additive subgroup of `ℝ^d`. -/
theorem not_add_closed_perturbedIntLattice {d : ℕ} [NeZero d] :
    (¬ ∀ x ∈ perturbedIntLattice d, ∀ y ∈ perturbedIntLattice d,
        x + y ∈ perturbedIntLattice d) ∧
    ¬ ∀ x ∈ perturbedIntLattice d, ∀ y ∈ perturbedIntLattice d, ∀ w ∈ perturbedIntLattice d,
        x - y + w ∈ perturbedIntLattice d := by
  let e₀ : Fin d := ⟨0, NeZero.pos d⟩
  let p₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single e₀ (1 / 4 : ℝ)
  have hp₀ : p₀ ∈ perturbedIntLattice d := ⟨0, by simp [p₀, e₀]⟩
  constructor
  · intro hclosed
    obtain ⟨z, hz⟩ := mem_perturbedIntLattice_iff.mp (hclosed p₀ hp₀ p₀ hp₀)
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v e₀) hz
    by_cases hz0 : z = 0
    · simp only [hz0, ↓reduceIte, p₀, e₀, PiLp.add_apply, PiLp.single_apply] at hcoord
      linarith
    · simp only [hz0, ↓reduceIte, p₀, e₀, PiLp.add_apply, PiLp.single_apply,
        intLatticeVec_apply] at hcoord
      have hmul : ((2 * z e₀ : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
      have hZ : 2 * z e₀ = 1 := by exact_mod_cast hmul
      omega
  · intro hcoset
    let z₁ : Fin d → ℤ := Pi.single e₀ 1
    let z₂ : Fin d → ℤ := Pi.single e₀ 2
    have hz₁_ne : z₁ ≠ 0 := fun h0 ↦ by simpa [z₁] using congrFun h0 e₀
    have hz₂_ne : z₂ ≠ 0 := fun h0 ↦ by simpa [z₂] using congrFun h0 e₀
    have hx : intLatticeVec z₂ ∈ perturbedIntLattice d := ⟨z₂, by simp [hz₂_ne]⟩
    have hy : intLatticeVec z₁ ∈ perturbedIntLattice d := ⟨z₁, by simp [hz₁_ne]⟩
    obtain ⟨z, hz⟩ := mem_perturbedIntLattice_iff.mp (hcoset _ hx _ hy p₀ hp₀)
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v e₀) hz
    by_cases hz0 : z = 0
    · simp only [hz0, ↓reduceIte, p₀, z₁, z₂, e₀, PiLp.add_apply, PiLp.sub_apply,
        PiLp.single_apply, intLatticeVec_apply, Pi.single_eq_same] at hcoord
      norm_num at hcoord
    · simp only [hz0, ↓reduceIte, p₀, z₁, z₂, e₀, PiLp.add_apply, PiLp.sub_apply,
        PiLp.single_apply, intLatticeVec_apply, Pi.single_eq_same] at hcoord
      have hmul : ((4 * z e₀ : ℤ) : ℝ) = (5 : ℝ) := by push_cast; linarith
      have hZ : 4 * z e₀ = 5 := by exact_mod_cast hmul
      omega

/-- For every `d ≥ 1`, `perturbedIntLattice d` is uniformly spread of density `1`. -/
theorem isUniformlySpread_perturbedIntLattice {d : ℕ} [NeZero d] :
    IsUniformlySpread (perturbedIntLattice d) 1 := by
  let e₀ : Fin d := ⟨0, NeZero.pos d⟩
  let p₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single e₀ (1 / 4 : ℝ)
  let f : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun z ↦ if z = 0 then p₀ else intLatticeVec z
  have hf_inj : Function.Injective f := fun z₁ z₂ hEq ↦ by
    by_cases h₁ : z₁ = 0 <;> by_cases h₂ : z₂ = 0
    · rw [h₁, h₂]
    · simp only [f, h₁, h₂, ↓reduceIte] at hEq
      exact False.elim (quarter_single_ne_intLatticeVec z₂ hEq)
    · simp only [f, h₁, h₂, ↓reduceIte] at hEq
      exact False.elim (quarter_single_ne_intLatticeVec z₁ hEq.symm)
    · simp only [f, h₁, h₂, ↓reduceIte] at hEq
      exact intLatticeVec_injective hEq
  let g : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ ((1 : ℝ) ^ (-(1 / (d : ℝ)))) • intLatticeVec z
  have hg_inj : Function.Injective g := by
    intro z₁ z₂ hEq
    simp only [g, Real.one_rpow, one_smul] at hEq
    exact intLatticeVec_injective hEq
  have hloc : ProbabilityTheory.IsLocallyFiniteSet (perturbedIntLattice d) := by
    rw [isLocallyFiniteSet_iff_forall_ball_finite]
    intro x r
    have hsub : perturbedIntLattice d ⊆ {p₀} ∪ scaledIntLattice (d := d) 1 := by
      rintro y ⟨z, rfl⟩
      by_cases hz : z = 0
      · exact Or.inl (by simp [hz, p₀, e₀])
      · exact Or.inr (by simp [hz])
    have hunion : (({p₀} ∪ scaledIntLattice (d := d) 1) ∩ Metric.ball x r).Finite := by
      rw [Set.union_inter_distrib_right]
      exact (inter_ball_finite_of_isLocallyFiniteSet
          (ProbabilityTheory.isLocallyFiniteSet_singleton p₀) x r).union
        (inter_ball_finite_of_isLocallyFiniteSet
          (isLocallyFiniteSet_scaledIntLattice one_ne_zero) x r)
    exact hunion.subset (Set.inter_subset_inter_left _ hsub)
  let eP : (Fin d → ℤ) ≃ perturbedIntLattice d := Equiv.ofInjective f hf_inj
  let eL : (Fin d → ℤ) ≃ scaledIntLattice (d := d) ((1 : ℝ) ^ (-(1 / (d : ℝ)))) :=
    Equiv.ofInjective g hg_inj
  rw [isUniformlySpread_iff]
  refine ⟨zero_lt_one, hloc, 1, eP.symm.trans eL, fun a ↦ ?_⟩
  let z : Fin d → ℤ := eP.symm a
  have ha_eq : (a : EuclideanSpace ℝ (Fin d)) = f z :=
    (congrArg Subtype.val (eP.apply_symm_apply a)).symm
  have hσ_eq : ((eP.symm.trans eL) a : EuclideanSpace ℝ (Fin d)) = g z := rfl
  rw [hσ_eq, ha_eq]
  simp only [g, Real.one_rpow, one_smul, f]
  by_cases hz : z = 0
  · rw [hz]
    simp only [↓reduceIte, intLatticeVec_zero, zero_sub, norm_neg, p₀, PiLp.norm_single,
      Real.norm_eq_abs]
    norm_num
  · simp [hz]

/-- **Joint positive benchmark witness 2 (non-lattice perturbed set in `ℝ^d`, `d ≥ 1`).**
`perturbedIntLattice d` is nonempty, is neither closed under addition nor an affine coset of any
additive subgroup, yet satisfies `IsRoughlyShiftInvariant` with asymptotic density `1` and
`IsUniformlySpread` of density `1`. -/
theorem witness_perturbed_lattice_roughlyShiftInvariant {d : ℕ} [NeZero d] :
    let A : Set (EuclideanSpace ℝ (Fin d)) := perturbedIntLattice d
    let hA_us : IsUniformlySpread A 1 := isUniformlySpread_perturbedIntLattice
    let hA_rsi : IsRoughlyShiftInvariant A := hA_us.isRoughlyShiftInvariant
    let hA_ne : A.Nonempty := hA_us.nonempty
    (¬ ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A) ∧
    (¬ ∀ x ∈ A, ∀ y ∈ A, ∀ w ∈ A, x - y + w ∈ A) ∧
    density hA_rsi hA_ne = 1 := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := perturbedIntLattice d
  let hA_us : IsUniformlySpread A 1 := isUniformlySpread_perturbedIntLattice
  let hA_rsi : IsRoughlyShiftInvariant A := hA_us.isRoughlyShiftInvariant
  let hA_ne : A.Nonempty := hA_us.nonempty
  refine ⟨not_add_closed_perturbedIntLattice.1, not_add_closed_perturbedIntLattice.2, ?_⟩
  obtain ⟨K, R₀, hR₀_pos, hdisc⟩ := isUniformlySpread_ball_discrepancy hA_us
  let ω : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hω_pos : 0 < ω := unit_ball_volume_pos d
  have hlim1 : Tendsto (fun T : ℝ ↦ ((A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) T).ncard : ℝ) /
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) T)).toReal) atTop (nhds 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hinv : Tendsto (fun R : ℝ ↦ (max K 0 / ω) * R⁻¹) atTop (nhds 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (max K 0 / ω)
    filter_upwards [eventually_ge_atTop (max R₀ 1), hinv.eventually (gt_mem_nhds hε)]
      with R hR hlt
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hR)
    have hb := hdisc R (le_trans (le_max_left _ _) hR) 0
    rw [one_mul] at hb
    rw [volume_ball_toReal 0 hR_pos] at hb ⊢
    have hpow : R ^ d = R * R ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (NeZero.pos d), pow_succ']
    have hden_pos : 0 < R ^ d * ω := mul_pos (pow_pos hR_pos d) hω_pos
    have hdiff : ((A ∩ Metric.ball 0 R).ncard : ℝ) / (R ^ d * ω) - 1 =
        (((A ∩ Metric.ball 0 R).ncard : ℝ) - R ^ d * ω) / (R ^ d * ω) := by
      field_simp [hden_pos.ne']
    rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hden_pos]
    calc |((A ∩ Metric.ball 0 R).ncard : ℝ) - R ^ d * ω| / (R ^ d * ω)
        ≤ (K * R ^ (d - 1)) / (R ^ d * ω) := div_le_div_of_nonneg_right hb hden_pos.le
      _ ≤ (max K 0 * R ^ (d - 1)) / (R ^ d * ω) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left K 0) (pow_nonneg hR_pos.le _)) hden_pos.le
      _ = (max K 0 / ω) * R⁻¹ := by
          rw [hpow]
          field_simp [hω_pos.ne', hR_pos.ne', (pow_pos hR_pos (d - 1)).ne']
      _ < ε := hlt
  exact tendsto_nhds_unique ((tendstoUniformly_ball_density hA_rsi hA_ne).tendsto_at 0) hlim1

/-! ### Non-injective doubled integer-lattice multiset witness -/

/-- Canonical enumeration `ℕ ≃ (Fin d → ℤ)` of the `d`-dimensional integer coordinate lattice in
positive dimension `d ≥ 1`. -/
noncomputable def intLatticeEnum (d : ℕ) [NeZero d] : ℕ ≃ (Fin d → ℤ) :=
  Classical.choice (by
    have : Infinite (Fin d → ℤ) :=
      Infinite.of_injective (fun n : ℕ ↦ fun _ : Fin d ↦ (n : ℤ)) fun m n h ↦ by
        have h0 : (m : ℤ) = (n : ℤ) := congrFun h ⟨0, NeZero.pos d⟩
        exact Int.ofNat.inj h0
    exact nonempty_equiv_of_countable)

/-- Discrete multiset in `ℝ^d` (`d ≥ 1`) enumerating every point of the unit integer lattice `ℤ^d`
with exact multiplicity `2`. -/
noncomputable def doubledLatticeMultiset (d : ℕ) [NeZero d] (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  intLatticeVec (intLatticeEnum d (n / 2))

/-- Definitional equality for `doubledLatticeMultiset`. -/
theorem doubledLatticeMultiset_def (d : ℕ) [NeZero d] (n : ℕ) :
    doubledLatticeMultiset d n = intLatticeVec (intLatticeEnum d (n / 2)) := rfl

private def natDivModTwoEquiv : ℕ ≃ ℕ × Fin 2 where
  toFun n := (n / 2, ⟨n % 2, Nat.mod_lt n Nat.zero_lt_two⟩)
  invFun p := 2 * p.1 + p.2.1
  left_inv n := by dsimp; omega
  right_inv p := by rcases p with ⟨k, ⟨r, hr⟩⟩; ext <;> dsimp <;> omega

/-- For every `d ≥ 1`, `doubledLatticeMultiset d` is not injective (every lattice point appears
twice). -/
theorem not_injective_doubledLatticeMultiset {d : ℕ} [NeZero d] :
    ¬ Function.Injective (doubledLatticeMultiset d) := fun hinj ↦
  Nat.zero_ne_one (hinj (by simp [doubledLatticeMultiset_def]))

private lemma doubledLatticeMultiset_preimage_eq {d : ℕ} [NeZero d]
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    doubledLatticeMultiset d ⁻¹' S =
      natDivModTwoEquiv.symm ''
        (((fun k ↦ intLatticeVec (intLatticeEnum d k)) ⁻¹' S) ×ˢ (Set.univ : Set (Fin 2))) := by
  ext n
  simp only [Set.mem_preimage, doubledLatticeMultiset_def, Set.mem_image, Set.mem_prod,
    Set.mem_univ, and_true]
  refine ⟨fun hn ↦ ⟨natDivModTwoEquiv n, hn, natDivModTwoEquiv.symm_apply_apply n⟩, ?_⟩
  rintro ⟨⟨k, r⟩, hk, rfl⟩
  have hdiv : (natDivModTwoEquiv.symm (k, r)) / 2 = k := by change (2 * k + r.1) / 2 = k; omega
  rwa [hdiv]

private lemma doubledLatticeMultiset_preimage_finite {d : ℕ} [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S) :
    (doubledLatticeMultiset d ⁻¹' S).Finite := by
  rw [doubledLatticeMultiset_preimage_eq]
  have hbase_inj : Function.Injective (fun k ↦ intLatticeVec (intLatticeEnum d k)) :=
    intLatticeVec_injective.comp (intLatticeEnum d).injective
  have hlat_fin : (scaledIntLattice (d := d) 1 ∩ S).Finite :=
    ProbabilityTheory.isLocallyFiniteSet_iff.mp
      (isLocallyFiniteSet_scaledIntLattice (d := d) one_ne_zero) hS
  have hbase_fin : ((fun k ↦ intLatticeVec (intLatticeEnum d k)) ⁻¹' S).Finite :=
    (hlat_fin.preimage hbase_inj.injOn).subset fun k hk ↦
      ⟨⟨intLatticeEnum d k, one_smul ℝ _⟩, hk⟩
  exact (hbase_fin.prod Set.finite_univ).image natDivModTwoEquiv.symm

/-- On every bounded set `S ⊆ ℝ^d` (`d ≥ 1`), the multiplicity-counted cardinality of
`doubledLatticeMultiset d` equals `2 * #(ℤ^d ∩ S)`. -/
theorem multisetCard_doubledLatticeMultiset {d : ℕ} [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S) :
    multisetCard (doubledLatticeMultiset d) S = 2 * (scaledIntLattice (d := d) 1 ∩ S).ncard := by
  classical
  let base : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ intLatticeVec (intLatticeEnum d k)
  have hbase_inj : Function.Injective base :=
    intLatticeVec_injective.comp (intLatticeEnum d).injective
  have hbase_img : base '' (base ⁻¹' S) = scaledIntLattice (d := d) 1 ∩ S := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, mem_scaledIntLattice_iff,
      one_smul, base]
    exact ⟨fun ⟨k, hkS, h⟩ ↦ h ▸ ⟨⟨intLatticeEnum d k, rfl⟩, hkS⟩,
      fun ⟨⟨z, hz⟩, hyS⟩ ↦ ⟨(intLatticeEnum d).symm z, by simpa [hz] using hyS, by simp [hz]⟩⟩
  have hlat_fin : (scaledIntLattice (d := d) 1 ∩ S).Finite :=
    ProbabilityTheory.isLocallyFiniteSet_iff.mp
      (isLocallyFiniteSet_scaledIntLattice (d := d) one_ne_zero) hS
  have hbase_fin : (base ⁻¹' S).Finite :=
    (hbase_img ▸ hlat_fin).of_finite_image hbase_inj.injOn
  have hbase_ncard : (base ⁻¹' S).ncard = (scaledIntLattice (d := d) 1 ∩ S).ncard := by
    rw [← hbase_img, Set.ncard_image_of_injective _ hbase_inj]
  rw [multisetCard_def, doubledLatticeMultiset_preimage_eq,
    Set.ncard_image_of_injective _ natDivModTwoEquiv.symm.injective]
  let Fprod : Finset (ℕ × Fin 2) := hbase_fin.toFinset ×ˢ Finset.univ
  have hprod_eq : (base ⁻¹' S) ×ˢ (Set.univ : Set (Fin 2)) = (Fprod : Set (ℕ × Fin 2)) := by
    ext ⟨k, r⟩; simp [Fprod]
  rw [hprod_eq, Set.ncard_coe_finset]
  simp only [Fprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  rw [← Set.ncard_eq_toFinset_card _ hbase_fin, hbase_ncard]

/-- For every `d ≥ 1`, `doubledLatticeMultiset d` is an almost periodic discrete multiset. -/
theorem isAlmostPeriodicMultiset_doubledLatticeMultiset {d : ℕ} [NeZero d] :
    IsAlmostPeriodicMultiset (doubledLatticeMultiset d) := by
  have hdisc : IsDiscreteMultiset (doubledLatticeMultiset d) :=
    isDiscreteMultiset_iff.mpr fun _ _ ↦
      doubledLatticeMultiset_preimage_finite Metric.isBounded_ball
  rw [isAlmostPeriodicMultiset_iff]
  refine ⟨hdisc, fun ε hε ↦ ?_⟩
  obtain ⟨R, hR⟩ := Fourier.isRelativelyDense_iff.mp (isRelativelyDense_scaledIntLattice_one d)
  rw [Fourier.isRelativelyDense_iff]
  refine ⟨R, fun b ↦ ?_⟩
  obtain ⟨x, hxL, hxB⟩ := hR b
  obtain ⟨w, hw⟩ := mem_scaledIntLattice_iff.mp hxL
  rw [one_smul] at hw
  subst hw
  let τ : ℕ ≃ ℕ := (intLatticeEnum d).trans ((Equiv.addRight w).trans (intLatticeEnum d).symm)
  let σ : ℕ ≃ ℕ :=
    natDivModTwoEquiv.trans ((Equiv.prodCongr τ (Equiv.refl (Fin 2))).trans natDivModTwoEquiv.symm)
  refine ⟨intLatticeVec w, ⟨σ, fun n ↦ ?_⟩, hxB⟩
  have hdiv : (σ n) / 2 = τ (n / 2) :=
    congrArg Prod.fst
      (natDivModTwoEquiv.apply_symm_apply (τ (n / 2), ⟨n % 2, Nat.mod_lt n Nat.zero_lt_two⟩))
  have henum : intLatticeEnum d (τ (n / 2)) = intLatticeEnum d (n / 2) + w := by simp [τ]
  have hshift : doubledLatticeMultiset d (σ n) = doubledLatticeMultiset d n + intLatticeVec w := by
    rw [doubledLatticeMultiset_def, doubledLatticeMultiset_def, hdiv, henum, intLatticeVec_add]
  rw [hshift, sub_self, norm_zero]
  exact hε

/-- **Joint positive benchmark witness 3 (non-injective multiplicity-`2` multiset in `ℝ^d`).**
`doubledLatticeMultiset d` (`d ≥ 1`) is not injective, yet is almost periodic, roughly
shift-invariant with `multisetDensity = 2`, uniformly spread of density `2`, and satisfies the
`O(R ^ (d - 1))` multiset Euclidean ball counting asymptotic with density `2`. -/
theorem witness_doubled_lattice_multiset {d : ℕ} [NeZero d] :
    let a : ℕ → EuclideanSpace ℝ (Fin d) := doubledLatticeMultiset d
    let ha_ap : IsAlmostPeriodicMultiset a := isAlmostPeriodicMultiset_doubledLatticeMultiset
    let ha_rsi : IsRoughlyShiftInvariantMultiset a := ha_ap.isRoughlyShiftInvariantMultiset
    ¬ Function.Injective a ∧ multisetDensity ha_rsi = 2 ∧ IsUniformlySpreadMultiset a 2 ∧
    ∃ K R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ x : EuclideanSpace ℝ (Fin d),
      |(multisetCard a (Metric.ball x R) : ℝ) - 2 * (volume (Metric.ball x R)).toReal| ≤
        K * R ^ (d - 1) := by
  let a : ℕ → EuclideanSpace ℝ (Fin d) := doubledLatticeMultiset d
  let ha_ap : IsAlmostPeriodicMultiset a := isAlmostPeriodicMultiset_doubledLatticeMultiset
  let ha_rsi : IsRoughlyShiftInvariantMultiset a := ha_ap.isRoughlyShiftInvariantMultiset
  have hD2 : multisetDensity ha_rsi = 2 := by
    refine multisetDensity_eq_of_tendsto_ball ha_rsi ?_
    have hlat1 := (witness_intLattice_all_theorems (d := d)).2.2.2.1.tendsto_at 0
    have hmul2 : Tendsto (fun T : ℝ ↦ 2 * (((scaledIntLattice (d := d) 1 ∩
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) T).ncard : ℝ) /
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) T)).toReal)) atTop (nhds 2) := by
      simpa using hlat1.const_mul 2
    refine hmul2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
    rw [multisetCard_doubledLatticeMultiset Metric.isBounded_ball]; push_cast; ring
  have hUS : IsUniformlySpreadMultiset a 2 := hD2 ▸ ha_rsi.isUniformlySpreadMultiset
  obtain ⟨K, R₀, hR₀, hcor⟩ := corollary_multiset_ball_asymptotic ha_rsi
  exact ⟨not_injective_doubledLatticeMultiset, hD2, hUS, K, R₀, hR₀, hD2 ▸ hcor⟩

end Papers.arxiv_2510_11061
end
