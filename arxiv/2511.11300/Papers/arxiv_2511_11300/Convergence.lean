module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abrar Ahmed Naqash, Fardeen Ahmad Sofi,
   Mohammad Haris Khan, Sundus Abdi, "Solving a Nonlinear Eigenvalue Equation in Quantum
   Information Theory: A Hybrid Approach to Entanglement Quantification", arXiv:2511.11300 (v1),
   https://arxiv.org/abs/2511.11300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11300.Benchmarks
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Sequences

/-!
# Iterative Refinement, Monotone Gauss--Seidel Block Ascent, and Hybrid GME Solver

Local phase-slice Banach contraction of `fixedPointMap`, cyclic Gauss--Seidel block-coordinate
ascent, and the hybrid perturbative--iterative GME solver for multipartite pure states, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_11300.reducedOp_unit_smul`,
  `Papers.arxiv_2511_11300.fixedPointMap_unit_smul`,
  `Papers.arxiv_2511_11300.not_fixedPointMap_contractive_closedBall`: local $U(1)^N$ phase
  equivariance of `fixedPointMap` and impossibility of raw-norm contraction with $\kappa < 1$ on an
  unrestricted complex ball (`r > 0`).
* `Papers.arxiv_2511_11300.tendsto_iterate_fixedPointMap`,
  `Papers.arxiv_2511_11300.tendsto_iterate_fixedPointMap_ghz3State_perturbed`: repaired local
  Banach contraction convergence of `fixedPointMap` on an invariant phase-gauge slice
  `S ∩ Metric.closedBall φStar r`, instantiated non-vacuously on `ghz3State` (`r = 1/3`,
  `κ = 3/4`).
* `Papers.arxiv_2511_11300.gaussSeidelBlockUpdate`,
  `Papers.arxiv_2511_11300.gaussSeidelBlockStep`: single-block Gauss--Seidel coordinate ascent.
* `Papers.arxiv_2511_11300.gaussSeidelSweep`, `Papers.arxiv_2511_11300.gaussSeidelIter`,
  `Papers.arxiv_2511_11300.isStationaryProductState_of_tendsto_subseq`,
  `Papers.arxiv_2511_11300.monotone_block_ascent_and_stationarity`,
  `Papers.arxiv_2511_11300.monotone_block_ascent_ghz3State_witness`: cyclic sweep monotonicity,
  stationarity of every subsequential limit and cluster point, packaged convergence theorem, and
  concrete `GHZ₃` benchmark witness.
* `Papers.arxiv_2511_11300.HybridGMEResult`, `Papers.arxiv_2511_11300.hybridGMESolver`: hybrid
  perturbative--iterative GME solver and termination/monotonicity guarantees.

## Source correspondence

* `arXiv:2511.11300v1` (`main.tex`): Sec. 3.2 Eq. (21)
  (`\label{eq:iteration}`, lines 325--341), Sec. 3.3 Eq. (22) & Lemma 3.1 (lines 343--417), and
  Sec. 3.6 Algorithm 1 (`\label{alg:hybrid_gme}`, lines 485--511).

## Formalization notes

* Section 3.3, lines 348--358, Eq. (22): over complex Hilbert spaces, `fixedPointMap` is locally
  $U(1)^N$-equivariant (`fixedPointMap_unit_smul`), so no nonzero fixed point is isolated on
  `{φ | IsUnitFactorTuple φ} ∩ Metric.closedBall φStar r` or `Metric.closedBall φStar r` (`0 < r`)
  and raw-ball contraction with `κ < 1` has no witnesses when `∃ i₀, Nontrivial (H i₀)`
  (`not_fixedPointMap_contractive_closedBall`, `not_fixedPointMap_contractive_ghz3State`).
  Restricting to an invariant phase-gauge slice `S ∩ Metric.closedBall φStar r` restores Banach
  contraction (`tendsto_iterate_fixedPointMap`, instantiated on `ghz3State` in
  `tendsto_iterate_fixedPointMap_ghz3State_perturbed`). See `README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2511_11300

open Filter QuantumInformation InnerProductSpace
open scoped InnerProductSpace Topology TensorProduct PiTensorProduct

/-! ### Phase equivariance and invariant-slice contraction convergence of `fixedPointMap` -/

section FixedPointContraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

private lemma partialContraction_unit_smul_gen (ψ : ⨂[ℂ] j, H j) (i : ι) {u : ι → ℂ}
    (hu : ∀ j, ‖u j‖ = 1) (φ : ∀ j, H j) : ∃ U : ℂ, ‖U‖ = 1 ∧
      partialContraction ψ i (fun j ↦ u j • φ j) = U • partialContraction ψ i φ := by
  refine ⟨∏ j : ({i}ᶜ : Set ι), star (u j.1), ?_, ?_⟩
  · rw [norm_prod]; exact Finset.prod_eq_one fun j _ ↦ by rw [norm_star, hu j.1]
  · induction ψ using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      simp only [partialContraction_def, map_smul, PiTensorProduct.slotContract_tprod,
        inner_smul_left, starRingEnd_apply, Finset.prod_mul_distrib, mul_smul, smul_comm c]
    | add ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [partialContraction_def, map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂, smul_add]

/-- Each reduced operator `reducedOp ψ i` is invariant under local unit-modulus phase twists
`u : ι → ℂ` (`∀ j, ‖u j‖ = 1`). -/
theorem reducedOp_unit_smul (ψ : ⨂[ℂ] j, H j) (i : ι) (φ : ∀ j, H j) {u : ι → ℂ}
    (hu : ∀ j, ‖u j‖ = 1) :
    reducedOp ψ i (fun j ↦ u j • φ j) = reducedOp ψ i φ := by
  obtain ⟨U, hU, hpc⟩ := partialContraction_unit_smul_gen ψ i hu φ
  ext ξ
  rw [reducedOp_apply, reducedOp_apply, hpc, inner_smul_left, smul_smul,
    mul_comm (starRingEnd ℂ U), mul_assoc, RCLike.conj_mul, hU]
  simp

/-- Local `U(1)^N` phase equivariance of `fixedPointMap`: scaling each slot `j` by a unit-modulus
complex phase `u j` (`‖u j‖ = 1`) scales the `i`-th output slot by `u i`. -/
theorem fixedPointMap_unit_smul (ψ : ⨂[ℂ] j, H j) (φ : ∀ j, H j) {u : ι → ℂ}
    (hu : ∀ j, ‖u j‖ = 1) :
    fixedPointMap ψ (fun j ↦ u j • φ j) = fun i ↦ u i • fixedPointMap ψ φ i := by
  ext i
  have hred : reducedOp ψ i (fun j ↦ u j • φ j) (u i • φ i) = u i • reducedOp ψ i φ (φ i) := by
    rw [reducedOp_unit_smul ψ i φ hu, map_smul]
  have hui_ne : u i ≠ 0 := norm_ne_zero_iff.mp (by rw [hu i]; exact one_ne_zero)
  by_cases hw : reducedOp ψ i φ (φ i) = 0
  · have hw' : reducedOp ψ i (fun j ↦ u j • φ j) (u i • φ i) = 0 := by rw [hred, hw, smul_zero]
    rw [fixedPointMap_apply_of_eq_zero hw', fixedPointMap_apply_of_eq_zero hw]
  · have hw' : reducedOp ψ i (fun j ↦ u j • φ j) (u i • φ i) ≠ 0 := by
      rw [hred]; exact smul_ne_zero hui_ne hw
    rw [fixedPointMap_apply_of_ne_zero hw', fixedPointMap_apply_of_ne_zero hw, hred, norm_smul,
      hu i, one_mul, smul_comm]

/-- Every fixed point `φStar` of `fixedPointMap ψ` with a nonzero coordinate `φStar i₀ ≠ 0` admits
distinct fixed points arbitrarily close in `Metric.closedBall φStar r` (`0 < r`), preserving
`IsUnitFactorTuple`. -/
theorem exists_unit_phase_fixedPoint_in_closedBall {ψ : ⨂[ℂ] i, H i} {φStar : ∀ i, H i} {i₀ : ι}
    {r : ℝ} (hfix : fixedPointMap ψ φStar = φStar) (hφi : φStar i₀ ≠ 0) (hr : 0 < r) :
    ∃ φ : ∀ i, H i, (IsUnitFactorTuple φStar → IsUnitFactorTuple φ) ∧
      φ ∈ Metric.closedBall φStar r ∧ φ ≠ φStar ∧ fixedPointMap ψ φ = φ := by
  have hn_pos : 0 < ‖φStar i₀‖ := norm_pos_iff.mpr hφi
  let t : ℝ := min 1 (r / (4 * ‖φStar i₀‖))
  have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
  have ht_le : t ≤ r / (4 * ‖φStar i₀‖) := min_le_right _ _
  have hden : 0 < 1 + t ^ 2 := by positivity
  let c : ℂ := ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩
  have hc_nsq : Complex.normSq c = 1 := by
    rw [Complex.normSq_mk]; field_simp; ring
  have hc_norm : ‖c‖ = 1 := by rw [Complex.norm_def, hc_nsq, Real.sqrt_one]
  have hc_ne : c ≠ 1 := fun h ↦ by
    have him : c.im = (1 : ℂ).im := congrArg Complex.im h
    dsimp [c] at him; linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ht_pos) hden]
  have hc_sub : ‖c - 1‖ ≤ 2 * t := by
    have hnsq : Complex.normSq (c - 1) ≤ (2 * t) ^ 2 := by
      have h1 : c - 1 = ⟨-2 * t ^ 2 / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩ :=
        Complex.ext (by dsimp [c]; field_simp; ring) (by dsimp [c]; simp)
      rw [h1, Complex.normSq_mk]
      have h2 : (-2 * t ^ 2 / (1 + t ^ 2)) * (-2 * t ^ 2 / (1 + t ^ 2)) +
          2 * t / (1 + t ^ 2) * (2 * t / (1 + t ^ 2)) = 4 * t ^ 2 / (1 + t ^ 2) := by
        field_simp; ring
      rw [h2, div_le_iff₀ hden]; nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
    rw [Complex.norm_def]
    exact (Real.sqrt_le_sqrt hnsq).trans_eq (Real.sqrt_sq (by positivity))
  let u : ι → ℂ := Function.update (fun _ ↦ (1 : ℂ)) i₀ c
  have hu : ∀ j, ‖u j‖ = 1 := fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; simpa [u] using hc_norm
    · simp [u, hj]
  refine ⟨fun j ↦ u j • φStar j, ?_, ?_, ?_, ?_⟩
  · intro hunit; rw [isUnitFactorTuple_iff] at hunit ⊢
    intro j; rw [norm_smul, hu j, hunit j, mul_one]
  · rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]
    intro j
    by_cases hj : j = i₀
    · subst hj
      have hdiff : (u j • φStar j) - φStar j = (c - 1) • φStar j := by
        simp [u, sub_smul]
      change ‖u j • φStar j - φStar j‖ ≤ r
      rw [hdiff, norm_smul]
      have hbound : (2 * t) * ‖φStar j‖ ≤ r / 2 := by
        calc (2 * t) * ‖φStar j‖ ≤ (2 * (r / (4 * ‖φStar j‖))) * ‖φStar j‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le (by positivity)) hn_pos.le
          _ = r / 2 := by field_simp; ring
      linarith [mul_le_mul_of_nonneg_right hc_sub hn_pos.le]
    · change ‖u j • φStar j - φStar j‖ ≤ r
      simp [u, hj, hr.le]
  · intro heq
    have hi := congrFun heq i₀
    have hsub : (c - 1) • φStar i₀ = 0 := by
      have h1 : c • φStar i₀ - (1 : ℂ) • φStar i₀ = 0 := by
        rw [one_smul]; simpa [u] using sub_eq_zero.mpr hi
      rwa [← sub_smul] at h1
    exact (smul_eq_zero.mp hsub).elim (sub_ne_zero.mpr hc_ne) hφi
  · rw [fixedPointMap_unit_smul ψ φStar hu, hfix]

/-- Over a nonempty subsystem index set, no normalized fixed point `φStar` of `fixedPointMap ψ` is
`κ`-contractive with `κ < 1` on `{φ | IsUnitFactorTuple φ} ∩ Metric.closedBall φStar r` for any
`0 < r`. -/
theorem not_fixedPointMap_contractive_unitFactorTuple [Nonempty ι] {ψ : ⨂[ℂ] i, H i}
    {φStar : ∀ i, H i} {r κ : ℝ} (hunit : IsUnitFactorTuple φStar)
    (hfix : fixedPointMap ψ φStar = φStar) (hr : 0 < r) (hκ : κ < 1) :
    ¬ ∀ φ ∈ {ξ : ∀ i, H i | IsUnitFactorTuple ξ} ∩ Metric.closedBall φStar r,
      ‖fixedPointMap ψ φ - fixedPointMap ψ φStar‖ ≤ κ * ‖φ - φStar‖ := by
  intro hcontr
  let i₀ : ι := Classical.arbitrary ι
  have hne : φStar i₀ ≠ 0 := ((isUnitFactorTuple_def φStar).mp hunit i₀).ne_zero
  obtain ⟨φ, hφu, hφB, hφne, hφfix⟩ := exists_unit_phase_fixedPoint_in_closedBall hfix hne hr
  have hle := hcontr φ ⟨hφu hunit, hφB⟩
  rw [hφfix, hfix] at hle
  have hpos : 0 < ‖φ - φStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hφne)
  nlinarith

/-- On complex Hilbert spaces with `∃ i₀, Nontrivial (H i₀)`, raw-ball contraction
`∀ φ ∈ Metric.closedBall φStar r, ‖fixedPointMap ψ φ - fixedPointMap ψ φStar‖ ≤ κ * ‖φ - φStar‖`
is unsatisfiable for every fixed point `φStar`, radius `0 < r`, and factor `κ < 1`. -/
theorem not_fixedPointMap_contractive_closedBall (hnt : ∃ i₀, Nontrivial (H i₀))
    {ψ : ⨂[ℂ] i, H i} {φStar : ∀ i, H i} {r κ : ℝ} (hfix : fixedPointMap ψ φStar = φStar)
    (hr : 0 < r) (hκ : κ < 1) :
    ¬ ∀ φ ∈ Metric.closedBall φStar r,
      ‖fixedPointMap ψ φ - fixedPointMap ψ φStar‖ ≤ κ * ‖φ - φStar‖ := by
  intro hcontr
  by_cases hex : ∃ i, φStar i ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hex
    obtain ⟨φ, -, hφB, hφne, hφfix⟩ := exists_unit_phase_fixedPoint_in_closedBall hfix hi₀ hr
    have hle := hcontr φ hφB
    rw [hφfix, hfix] at hle
    have hpos : 0 < ‖φ - φStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hφne)
    nlinarith
  · push Not at hex
    have hstar0 : φStar = 0 := funext hex
    subst hstar0
    obtain ⟨i₀, hi₀⟩ := hnt
    let v := partialContraction ψ i₀ 0
    by_cases hv : v = 0
    · obtain ⟨w, hw⟩ := exists_ne (0 : H i₀)
      let e : H i₀ := (‖w‖⁻¹ : ℂ) • w
      have he : ‖e‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
      let φ : ∀ i, H i := Function.update 0 i₀ (((r / 2 : ℝ) : ℂ) • e)
      have hnormφ : ‖φ‖ = r / 2 := by
        refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_) ?_
        · by_cases hj : j = i₀
          · subst hj; simp [φ, norm_smul, he, abs_of_pos hr]
          · rw [show φ j = 0 by simp [φ, hj], norm_zero]; positivity
        · simpa [φ, norm_smul, he, abs_of_pos hr] using norm_le_pi_norm φ i₀
      have hφB : φ ∈ Metric.closedBall (0 : ∀ i, H i) r := by
        rw [Metric.mem_closedBall, dist_zero_right, hnormφ]; linarith
      have hred0 : reducedOp ψ i₀ φ (φ i₀) = 0 := by
        rw [reducedOp_apply, show partialContraction ψ i₀ φ = v by simp [v, φ], hv, smul_zero]
      have hfp_i : fixedPointMap ψ φ i₀ = φ i₀ := fixedPointMap_apply_of_eq_zero hred0
      have hlow : r / 2 ≤ ‖fixedPointMap ψ φ - fixedPointMap ψ 0‖ := by
        rw [hfix, sub_zero]
        calc r / 2 = ‖φ i₀‖ := by simp [φ, norm_smul, he, abs_of_pos hr]
          _ = ‖fixedPointMap ψ φ i₀‖ := by rw [hfp_i]
          _ ≤ ‖fixedPointMap ψ φ‖ := norm_le_pi_norm (fixedPointMap ψ φ) i₀
      have hup := hcontr φ hφB
      rw [sub_zero, hnormφ] at hup
      nlinarith
    · let e : H i₀ := (‖v‖⁻¹ : ℂ) • v
      have he : ‖e‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      let t : ℝ := min (r / 2) (1 / 2)
      have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
      let φ : ∀ i, H i := Function.update 0 i₀ ((t : ℂ) • e)
      have hnormφ : ‖φ‖ = t := by
        refine le_antisymm ((pi_norm_le_iff_of_nonneg ht_pos.le).mpr fun j ↦ ?_) ?_
        · by_cases hj : j = i₀
          · subst hj; simp [φ, norm_smul, he, abs_of_pos ht_pos]
          · simp [φ, hj, ht_pos.le]
        · simpa [φ, norm_smul, he, abs_of_pos ht_pos] using norm_le_pi_norm φ i₀
      have hφB : φ ∈ Metric.closedBall (0 : ∀ i, H i) r := by
        rw [Metric.mem_closedBall, dist_zero_right, hnormφ]
        linarith [min_le_left (r / 2) (1 / 2)]
      have hpc : partialContraction ψ i₀ φ = v := by simp [v, φ]
      have hred_ne : reducedOp ψ i₀ φ (φ i₀) ≠ 0 := by
        rw [reducedOp_apply, hpc]
        have hφi : φ i₀ = ((t * ‖v‖⁻¹ : ℝ) : ℂ) • v := by
          simp [φ, e, smul_smul, Complex.ofReal_mul]
        rw [hφi, inner_smul_right, inner_self_eq_norm_sq_to_K]
        refine smul_ne_zero (mul_ne_zero ?_ (pow_ne_zero 2 ?_)) hv
        · exact Complex.ofReal_ne_zero.mpr
            (mul_ne_zero ht_pos.ne' (inv_ne_zero (norm_ne_zero_iff.mpr hv)))
        · exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
      have hfp_norm : ‖fixedPointMap ψ φ i₀‖ = 1 := by
        rw [fixedPointMap_apply_of_ne_zero hred_ne, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hred_ne)]
      have hlow : 1 ≤ ‖fixedPointMap ψ φ - fixedPointMap ψ 0‖ := by
        rw [hfix, sub_zero, ← hfp_norm]
        exact norm_le_pi_norm (fixedPointMap ψ φ) i₀
      have hup := hcontr φ hφB
      rw [sub_zero, hnormφ] at hup
      have ht_half : t ≤ 1 / 2 := min_le_right _ _
      nlinarith

/-- Under local contractivity on an invariant phase-gauge slice `S ∩ Metric.closedBall φStar r`
with `κ < 1`, `fixedPointMap ψ` maps `S ∩ Metric.closedBall φStar r` into itself. -/
theorem fixedPointMap_mapsTo_closedBall {ψ : ⨂[ℂ] i, H i} {S : Set (∀ i, H i)}
    {φStar : ∀ i, H i} {r κ : ℝ} (hfix : fixedPointMap ψ φStar = φStar)
    (hmaps : Set.MapsTo (fixedPointMap ψ) (S ∩ Metric.closedBall φStar r) S) (hκ₁ : κ < 1)
    (hcontr : ∀ φ ∈ S ∩ Metric.closedBall φStar r,
      ‖fixedPointMap ψ φ - fixedPointMap ψ φStar‖ ≤ κ * ‖φ - φStar‖) :
    Set.MapsTo (fixedPointMap ψ)
      (S ∩ Metric.closedBall φStar r) (S ∩ Metric.closedBall φStar r) := by
  rintro φ ⟨hφS, hφB⟩
  refine ⟨hmaps ⟨hφS, hφB⟩, ?_⟩
  have h1 := hcontr φ ⟨hφS, hφB⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hφB ⊢
  rw [hfix] at h1
  nlinarith [norm_nonneg (φ - φStar)]

/-- Uniqueness (isolation) of a locally contractive fixed point within an invariant phase-gauge
slice neighborhood `S ∩ Metric.closedBall φStar r` when `κ < 1`. -/
theorem fixedPointMap_unique_in_closedBall {ψ : ⨂[ℂ] i, H i} {S : Set (∀ i, H i)}
    {φStar φ : ∀ i, H i} {r κ : ℝ} (hfix : fixedPointMap ψ φStar = φStar) (hκ₁ : κ < 1)
    (hcontr : ∀ ξ ∈ S ∩ Metric.closedBall φStar r,
      ‖fixedPointMap ψ ξ - fixedPointMap ψ φStar‖ ≤ κ * ‖ξ - φStar‖)
    (hφ_mem : φ ∈ S ∩ Metric.closedBall φStar r) (hφ_fix : fixedPointMap ψ φ = φ) :
    φ = φStar := by
  have hle : ‖φ - φStar‖ ≤ κ * ‖φ - φStar‖ := by simpa [hφ_fix, hfix] using hcontr φ hφ_mem
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (φ - φStar)]))

/-- Geometric error bound `‖(fixedPointMap ψ)^[k] φ₀ - φStar‖ ≤ κ ^ k * ‖φ₀ - φStar‖` on an
invariant phase-gauge slice neighborhood `S ∩ Metric.closedBall φStar r`. -/
theorem norm_iterate_fixedPointMap_sub_le {ψ : ⨂[ℂ] i, H i} {S : Set (∀ i, H i)}
    {φStar φ₀ : ∀ i, H i} {r κ : ℝ} (hfix : fixedPointMap ψ φStar = φStar)
    (hmaps : Set.MapsTo (fixedPointMap ψ) (S ∩ Metric.closedBall φStar r) S)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ < 1)
    (hcontr : ∀ φ ∈ S ∩ Metric.closedBall φStar r,
      ‖fixedPointMap ψ φ - fixedPointMap ψ φStar‖ ≤ κ * ‖φ - φStar‖)
    (hφ₀ : φ₀ ∈ S ∩ Metric.closedBall φStar r) (k : ℕ) :
    ‖(fixedPointMap ψ)^[k] φ₀ - φStar‖ ≤ κ ^ k * ‖φ₀ - φStar‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := hcontr _ ((fixedPointMap_mapsTo_closedBall hfix hmaps hκ₁ hcontr).iterate k hφ₀)
    rw [hfix] at hstep; rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_left ih hκ₀)

/-- Iterates of `fixedPointMap ψ` preserve `IsUnitFactorTuple` for all `k : ℕ`. -/
theorem IsUnitFactorTuple.iterate_fixedPointMap (ψ : ⨂[ℂ] i, H i) {φ₀ : ∀ i, H i}
    (hφ₀ : IsUnitFactorTuple φ₀) (k : ℕ) : IsUnitFactorTuple ((fixedPointMap ψ)^[k] φ₀) := by
  induction k with
  | zero => simpa using hφ₀
  | succ k ih => rw [Function.iterate_succ_apply']; exact fixedPointMap_isUnitFactorTuple ψ ih

/-- Local Banach contraction convergence of `(fixedPointMap ψ)^[k] φ₀` to `φStar` for `0 ≤ κ < 1`
on an invariant phase-gauge slice neighborhood `S ∩ Metric.closedBall φStar r`. -/
theorem tendsto_iterate_fixedPointMap {ψ : ⨂[ℂ] i, H i} {S : Set (∀ i, H i)}
    {φStar φ₀ : ∀ i, H i} {r κ : ℝ} (hfix : fixedPointMap ψ φStar = φStar)
    (hmaps : Set.MapsTo (fixedPointMap ψ) (S ∩ Metric.closedBall φStar r) S)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ < 1)
    (hcontr : ∀ φ ∈ S ∩ Metric.closedBall φStar r,
      ‖fixedPointMap ψ φ - fixedPointMap ψ φStar‖ ≤ κ * ‖φ - φStar‖)
    (hφ₀ : φ₀ ∈ S ∩ Metric.closedBall φStar r) :
    Tendsto (fun k ↦ (fixedPointMap ψ)^[k] φ₀) atTop (𝓝 φStar) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun k ↦ norm_nonneg ((fixedPointMap ψ)^[k] φ₀ - φStar))
      (norm_iterate_fixedPointMap_sub_le hfix hmaps hκ₀ hκ₁ hcontr hφ₀) <| by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ₀ hκ₁).mul_const ‖φ₀ - φStar‖

end FixedPointContraction

/-! ### Single-block Gauss--Seidel update and Cauchy--Schwarz optimality -/

section SingleBlockGaussSeidel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

/-- Single-block Gauss--Seidel factor update `v_i / ‖v_i‖` with unit-preserving fallback `φ i`. -/
def gaussSeidelBlockUpdate (ψ : ⨂[ℂ] j, H j) (i : ι) (φ : ∀ j, H j) : H i := by
  classical exact if partialContraction ψ i φ = 0 then φ i
    else (‖partialContraction ψ i φ‖⁻¹ : ℂ) • partialContraction ψ i φ

/-- Normalization branch of `gaussSeidelBlockUpdate` when `partialContraction ψ i φ ≠ 0`. -/
theorem gaussSeidelBlockUpdate_of_ne_zero {ψ : ⨂[ℂ] j, H j} {i : ι} {φ : ∀ j, H j}
    (h : partialContraction ψ i φ ≠ 0) : gaussSeidelBlockUpdate ψ i φ =
      (‖partialContraction ψ i φ‖⁻¹ : ℂ) • partialContraction ψ i φ := by
  classical exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h

/-- Safe fallback branch of `gaussSeidelBlockUpdate` when `partialContraction ψ i φ = 0`. -/
theorem gaussSeidelBlockUpdate_of_eq_zero {ψ : ⨂[ℂ] j, H j} {i : ι} {φ : ∀ j, H j}
    (h : partialContraction ψ i φ = 0) : gaussSeidelBlockUpdate ψ i φ = φ i := by
  classical exact ite_eq_left_iff.mpr fun hne ↦ absurd h hne

/-- Single-block Gauss--Seidel tuple step updating coordinate `i` by `gaussSeidelBlockUpdate`. -/
def gaussSeidelBlockStep (ψ : ⨂[ℂ] j, H j) (i : ι) (φ : ∀ j, H j) : ∀ j, H j :=
  Function.update φ i (gaussSeidelBlockUpdate ψ i φ)

theorem gaussSeidelBlockStep_def (ψ : ⨂[ℂ] j, H j) (i : ι) (φ : ∀ j, H j) :
    gaussSeidelBlockStep ψ i φ = Function.update φ i (gaussSeidelBlockUpdate ψ i φ) := by rfl

/-- `gaussSeidelBlockStep` preserves `IsUnitFactorTuple`. -/
theorem IsUnitFactorTuple.gaussSeidelBlockStep {φ : ∀ j, H j} (hφ : IsUnitFactorTuple φ)
    (ψ : ⨂[ℂ] j, H j) (i : ι) :
    IsUnitFactorTuple (Papers.arxiv_2511_11300.gaussSeidelBlockStep ψ i φ) := by
  rw [gaussSeidelBlockStep_def]; refine hφ.update i ?_; by_cases h : partialContraction ψ i φ = 0
  · rw [gaussSeidelBlockUpdate_of_eq_zero h]; rw [isUnitFactorTuple_def] at hφ; exact hφ i
  · rw [gaussSeidelBlockUpdate_of_ne_zero h, isNormalizedState_iff, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Exact block value `sqProductOverlap ψ (gaussSeidelBlockStep ψ i φ) = ‖v_i‖ ^ 2`. -/
theorem sqProductOverlap_gaussSeidelBlockStep (ψ : ⨂[ℂ] j, H j) (i : ι) (φ : ∀ j, H j) :
    sqProductOverlap ψ (gaussSeidelBlockStep ψ i φ) = ‖partialContraction ψ i φ‖ ^ 2 := by
  rw [gaussSeidelBlockStep_def, sqProductOverlap_def, ← inner_partialContraction]
  set v := partialContraction ψ i φ; by_cases hv : v = 0
  · simp [gaussSeidelBlockUpdate_of_eq_zero hv, hv]
  · rw [gaussSeidelBlockUpdate_of_ne_zero hv, inner_smul_left, norm_mul, starRingEnd_apply,
      norm_star, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
    have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv; field_simp [hvn]; rfl

private lemma norm_partialContraction_sub_proj_sq (ψ : ⨂[ℂ] j, H j) (i : ι) (φ : ∀ j, H j)
    {ξ : H i} (hξ : IsNormalizedState ξ) :
    ‖partialContraction ψ i φ - ⟪ξ, partialContraction ψ i φ⟫_ℂ • ξ‖ ^ 2 =
      ‖partialContraction ψ i φ‖ ^ 2 - sqProductOverlap ψ (Function.update φ i ξ) := by
  rw [sqProductOverlap_def, ← inner_partialContraction]
  set v := partialContraction ψ i φ; set c : ℂ := ⟪ξ, v⟫_ℂ
  have hcalc : ⟪v - c • ξ, v - c • ξ⟫_ℂ = ⟪v, v⟫_ℂ - starRingEnd ℂ c * c := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, (inner_conj_symm v ξ).symm, hξ.inner_self_eq_one]; ring
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, RCLike.conj_mul] at hcalc
  norm_cast at hcalc

/-- Cauchy--Schwarz block upper bound over all normalized vectors `ξ : H i`. -/
theorem sqProductOverlap_update_le_norm_partialContraction_sq (ψ : ⨂[ℂ] j, H j) (i : ι)
    (φ : ∀ j, H j) {ξ : H i} (hξ : IsNormalizedState ξ) :
    sqProductOverlap ψ (Function.update φ i ξ) ≤ ‖partialContraction ψ i φ‖ ^ 2 := by
  linarith [norm_partialContraction_sub_proj_sq ψ i φ hξ,
    sq_nonneg ‖partialContraction ψ i φ - ⟪ξ, partialContraction ψ i φ⟫_ℂ • ξ‖]

/-- Monotone single-block ascent for any unit-norm factor tuple `φ`. -/
theorem sqProductOverlap_le_gaussSeidelBlockStep (ψ : ⨂[ℂ] j, H j) (i : ι) {φ : ∀ j, H j}
    (hφ : IsUnitFactorTuple φ) :
    sqProductOverlap ψ φ ≤ sqProductOverlap ψ (gaussSeidelBlockStep ψ i φ) := by
  rw [sqProductOverlap_gaussSeidelBlockStep]; rw [isUnitFactorTuple_def] at hφ
  simpa using sqProductOverlap_update_le_norm_partialContraction_sq ψ i φ (hφ i)

/-- Cauchy--Schwarz equality characterization: normalized `ξ` attains `‖v_i‖ ^ 2` iff collinear. -/
theorem sqProductOverlap_update_eq_norm_partialContraction_sq_iff (ψ : ⨂[ℂ] j, H j) (i : ι)
    (φ : ∀ j, H j) {ξ : H i} (hξ : IsNormalizedState ξ) :
    sqProductOverlap ψ (Function.update φ i ξ) = ‖partialContraction ψ i φ‖ ^ 2 ↔
      partialContraction ψ i φ = ⟪ξ, partialContraction ψ i φ⟫_ℂ • ξ := by
  have hp := norm_partialContraction_sub_proj_sq ψ i φ hξ
  refine ⟨fun heq ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))), fun h ↦ ?_⟩
  rw [sub_eq_zero.mpr h, norm_zero, zero_pow two_ne_zero] at hp; linarith

/-- Collinearity `v_i = ⟪ξ, v_i⟫_ℂ • ξ` implies the block nonlinear eigenvalue equation. -/
theorem reducedOp_apply_eq_of_partialContraction_eq_smul {ψ : ⨂[ℂ] j, H j} {i : ι} {φ : ∀ j, H j}
    {ξ : H i} (hcol : partialContraction ψ i φ = ⟪ξ, partialContraction ψ i φ⟫_ℂ • ξ) :
    reducedOp ψ i φ ξ = (sqProductOverlap ψ (Function.update φ i ξ) : ℂ) • ξ := by
  rw [reducedOp_apply, sqProductOverlap_def, ← inner_partialContraction]
  have hm : ⟪partialContraction ψ i φ, ξ⟫_ℂ * ⟪ξ, partialContraction ψ i φ⟫_ℂ =
      ((‖⟪ξ, partialContraction ψ i φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm _ ξ, RCLike.conj_mul]; norm_cast
  rw [← hm, mul_smul, ← hcol]

/-- Equivalence of the block nonlinear eigenvalue equation and collinearity when overlap `> 0`. -/
theorem reducedOp_apply_eq_smul_iff_partialContraction_eq_smul {ψ : ⨂[ℂ] j, H j} {i : ι}
    {φ : ∀ j, H j} {ξ : H i} (hpos : 0 < sqProductOverlap ψ (Function.update φ i ξ)) :
    reducedOp ψ i φ ξ = (sqProductOverlap ψ (Function.update φ i ξ) : ℂ) • ξ ↔
      partialContraction ψ i φ = ⟪ξ, partialContraction ψ i φ⟫_ℂ • ξ := by
  refine ⟨fun heig ↦ ?_, reducedOp_apply_eq_of_partialContraction_eq_smul⟩
  rw [sqProductOverlap_def, ← inner_partialContraction] at hpos heig
  set v := partialContraction ψ i φ
  have hvc : ⟪v, ξ⟫_ℂ ≠ 0 := by
    rw [← inner_conj_symm v ξ]; refine star_ne_zero.mpr fun h0 ↦ ?_
    rw [h0, norm_zero, zero_pow two_ne_zero] at hpos; exact lt_irrefl 0 hpos
  have hm : ((‖⟪ξ, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ⟪v, ξ⟫_ℂ * ⟪ξ, v⟫_ℂ := by
    rw [← inner_conj_symm v ξ, RCLike.conj_mul]; norm_cast
  rw [reducedOp_apply, hm, mul_smul] at heig; exact smul_right_injective _ hvc heig

/-- Positive squared overlap `0 < sqProductOverlap ψ φ` implies `partialContraction ψ i φ ≠ 0`. -/
theorem partialContraction_ne_zero_of_sqProductOverlap_pos {ψ : ⨂[ℂ] j, H j} {φ : ∀ j, H j}
    (hpos : 0 < sqProductOverlap ψ φ) (i : ι) : partialContraction ψ i φ ≠ 0 := fun h0 ↦ by
  rw [sqProductOverlap_def, ← inner_self_partialContraction ψ i φ, h0, inner_zero_right,
    norm_zero, zero_pow two_ne_zero] at hpos; exact lt_irrefl 0 hpos

/-- Positive squared overlap `0 < sqProductOverlap ψ φ` implies `reducedOp ψ i φ (φ i) ≠ 0`. -/
theorem reducedOp_self_ne_zero_of_sqProductOverlap_pos {ψ : ⨂[ℂ] j, H j} {φ : ∀ j, H j}
    (hpos : 0 < sqProductOverlap ψ φ) (i : ι) : reducedOp ψ i φ (φ i) ≠ 0 := by
  have hv := partialContraction_ne_zero_of_sqProductOverlap_pos hpos i
  rw [sqProductOverlap_eq_sq_productOverlap] at hpos; refine norm_ne_zero_iff.mp (ne_of_gt ?_)
  rw [norm_reducedOp_self]
  exact mul_pos (by nlinarith [productOverlap_nonneg ψ φ]) (norm_pos_iff.mpr hv)

/-- Unit-phase relation between `fixedPointMap` and `gaussSeidelBlockUpdate` when overlap `> 0`. -/
theorem fixedPointMap_eq_unitPhase_smul_gaussSeidelBlockUpdate {ψ : ⨂[ℂ] j, H j} {φ : ∀ j, H j}
    (hpos : 0 < sqProductOverlap ψ φ) (i : ι) : fixedPointMap ψ φ i =
      (⟪partialContraction ψ i φ, φ i⟫_ℂ / (‖⟪partialContraction ψ i φ, φ i⟫_ℂ‖ : ℂ)) •
        gaussSeidelBlockUpdate ψ i φ := by
  have hv := partialContraction_ne_zero_of_sqProductOverlap_pos hpos i
  have hM := reducedOp_self_ne_zero_of_sqProductOverlap_pos hpos i
  have hnorm : ‖⟪partialContraction ψ i φ, φ i⟫_ℂ‖ = productOverlap ψ φ := by
    rw [← inner_conj_symm _ (φ i), inner_self_partialContraction, starRingEnd_apply, norm_star,
      productOverlap_def]
  have hp : (productOverlap ψ φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <| ne_of_gt <| by
    rw [sqProductOverlap_eq_sq_productOverlap] at hpos; nlinarith [productOverlap_nonneg ψ φ]
  have hvn : (‖partialContraction ψ i φ‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  rw [fixedPointMap_apply_of_ne_zero hM, gaussSeidelBlockUpdate_of_ne_zero hv,
    norm_reducedOp_self, reducedOp_apply, hnorm, smul_smul, smul_smul]
  congr 1; push_cast; field_simp [hp, hvn]

end SingleBlockGaussSeidel

/-! ### Cyclic Gauss--Seidel sweep, monotone ascent, and stationarity -/

section CyclicGaussSeidel

private lemma isClosed_setOf_isUnitFactorTuple {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] : IsClosed {φ : ∀ i, H i | IsUnitFactorTuple φ} := by
  simpa only [isUnitFactorTuple_iff, Set.ofPred_forall] using
    isClosed_iInter fun i ↦ isClosed_eq (continuous_apply i).norm continuous_const

private lemma isCompact_setOf_isUnitFactorTuple {ι : Type*} {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, FiniteDimensional ℂ (H i)] : IsCompact {φ : ∀ i, H i | IsUnitFactorTuple φ} := by
  rw [show {φ : ∀ i, H i | IsUnitFactorTuple φ} = Set.univ.pi fun i ↦ Metric.sphere (0 : H i) 1
    by ext; simp [isUnitFactorTuple_iff]]
  refine isCompact_univ_pi fun i ↦ ?_
  let _ : ProperSpace (H i) := FiniteDimensional.proper (𝕜 := ℂ) (E := H i)
  exact isCompact_sphere (0 : H i) 1

variable {N : ℕ} {H : Fin N → Type*}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

private def gaussSeidelPartialSweep (ψ : ⨂[ℂ] i : Fin N, H i) (φ : ∀ i, H i) : ℕ → ∀ i, H i
  | 0 => φ
  | m + 1 => if hm : m < N then gaussSeidelBlockStep ψ ⟨m, hm⟩ (gaussSeidelPartialSweep ψ φ m)
    else gaussSeidelPartialSweep ψ φ m

/-- Indexed substep `r : Fin (N + 1)` within one cyclic Gauss--Seidel sweep starting at `φ`. -/
def gaussSeidelSubstep (ψ : ⨂[ℂ] i : Fin N, H i) (φ : ∀ i, H i) (r : Fin (N + 1)) : ∀ i, H i :=
  gaussSeidelPartialSweep ψ φ r.val

/-- One full cyclic Gauss--Seidel sweep across all subsystems `i : Fin N`. -/
def gaussSeidelSweep (ψ : ⨂[ℂ] i : Fin N, H i) (φ : ∀ i, H i) : ∀ i, H i :=
  gaussSeidelSubstep ψ φ (Fin.last N)

/-- `k`-th cyclic Gauss--Seidel iterate starting from `φ₀`. -/
def gaussSeidelIter (ψ : ⨂[ℂ] i : Fin N, H i) (φ₀ : ∀ i, H i) (k : ℕ) : ∀ i, H i :=
  (gaussSeidelSweep ψ)^[k] φ₀

private lemma isUnitFactorTuple_partialSweep {φ : ∀ i, H i} (hφ : IsUnitFactorTuple φ)
    (ψ : ⨂[ℂ] i : Fin N, H i) : ∀ m, IsUnitFactorTuple (gaussSeidelPartialSweep ψ φ m)
  | 0 => hφ
  | m + 1 => by
    simp only [gaussSeidelPartialSweep]; split_ifs with hm
    · exact (isUnitFactorTuple_partialSweep hφ ψ m).gaussSeidelBlockStep ψ ⟨m, hm⟩
    · exact isUnitFactorTuple_partialSweep hφ ψ m

/-- Every cyclic Gauss--Seidel iterate preserves `IsUnitFactorTuple`. -/
theorem IsUnitFactorTuple.gaussSeidelIter {φ₀ : ∀ i, H i} (hφ₀ : IsUnitFactorTuple φ₀)
    (ψ : ⨂[ℂ] i : Fin N, H i) (k : ℕ) :
    IsUnitFactorTuple (Papers.arxiv_2511_11300.gaussSeidelIter ψ φ₀ k) := by
  induction k with
  | zero => exact hφ₀
  | succ k ih =>
    change IsUnitFactorTuple ((Papers.arxiv_2511_11300.gaussSeidelSweep ψ)^[k + 1] φ₀)
    rw [Function.iterate_succ_apply']; exact isUnitFactorTuple_partialSweep ih ψ N

private lemma fin_sum_succ_sub_castSucc : ∀ {M : ℕ} (g : Fin (M + 1) → ℝ),
    (∑ i : Fin M, (g i.succ - g i.castSucc)) = g (Fin.last M) - g 0
  | 0, _ => by simp
  | M + 1, g => by
    have ih := fin_sum_succ_sub_castSucc (fun r : Fin (M + 1) ↦ g r.castSucc)
    rw [Fin.castSucc_zero] at ih; rw [Fin.sum_univ_castSucc, Fin.succ_last]
    simp only [Fin.succ_castSucc]; linarith

section ExplicitPsi

variable (ψ : ⨂[ℂ] i : Fin N, H i)

@[simp] theorem gaussSeidelSubstep_zero (φ : ∀ i, H i) : gaussSeidelSubstep ψ φ 0 = φ := by rfl
@[simp] theorem gaussSeidelSubstep_succ (φ : ∀ i, H i) (i : Fin N) :
    gaussSeidelSubstep ψ φ i.succ = gaussSeidelBlockStep ψ i (gaussSeidelSubstep ψ φ i.castSucc) :=
  by simp [gaussSeidelSubstep, gaussSeidelPartialSweep, i.isLt]
theorem gaussSeidelSweep_def (φ : ∀ i, H i) :
    gaussSeidelSweep ψ φ = gaussSeidelSubstep ψ φ (Fin.last N) := by rfl
@[simp] theorem gaussSeidelIter_zero (φ₀ : ∀ i, H i) : gaussSeidelIter ψ φ₀ 0 = φ₀ := by rfl
@[simp] theorem gaussSeidelIter_succ (φ₀ : ∀ i, H i) (k : ℕ) :
    gaussSeidelIter ψ φ₀ (k + 1) = gaussSeidelSweep ψ (gaussSeidelIter ψ φ₀ k) :=
  Function.iterate_succ_apply' (gaussSeidelSweep ψ) k φ₀

private lemma continuous_partialContraction (i : Fin N) :
    Continuous fun φ : ∀ j, H j ↦ partialContraction ψ i φ := by
  have hp (s : Finset ({i}ᶜ : Set (Fin N))) (x : ∀ j, H j) :
      Continuous fun φ : ∀ j, H j ↦ ∏ j ∈ s, ⟪φ j.1, x j.1⟫_ℂ := by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact ((continuous_apply a.1).inner continuous_const).mul ih
  induction ψ using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp_rw [partialContraction_def, map_smul, PiTensorProduct.slotContract_tprod]
    exact continuous_const.smul ((hp Finset.univ x).smul continuous_const)
  | add ψ₁ ψ₂ ih₁ ih₂ =>
    simp_rw [partialContraction_def, map_add, ← partialContraction_def]; exact ih₁.add ih₂

private lemma continuous_sqProductOverlap : Continuous (sqProductOverlap ψ) := by
  by_cases hN : N = 0
  · subst hN; exact continuous_of_discreteTopology
  · let i₀ : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
    rw [show sqProductOverlap ψ = fun φ ↦ ‖⟪φ i₀, partialContraction ψ i₀ φ⟫_ℂ‖ ^ 2 by
      ext; rw [sqProductOverlap_def, ← inner_self_partialContraction]]
    exact (((continuous_apply i₀).inner (continuous_partialContraction ψ i₀)).norm).pow 2

private lemma partialContraction_smul_unit (i : Fin N) {d : Fin N → ℂ} (hd : ∀ j, ‖d j‖ = 1)
    (φ : ∀ j, H j) : ∃ U : ℂ, ‖U‖ = 1 ∧
      partialContraction ψ i (fun j ↦ d j • φ j) = U • partialContraction ψ i φ := by
  refine ⟨∏ j : ({i}ᶜ : Set (Fin N)), star (d j.1), ?_, ?_⟩
  · rw [norm_prod]; exact Finset.prod_eq_one fun j _ ↦ by rw [norm_star, hd j.1]
  · induction ψ using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      simp only [partialContraction_def, map_smul, PiTensorProduct.slotContract_tprod,
        inner_smul_left, starRingEnd_apply, Finset.prod_mul_distrib, mul_smul, smul_comm c]
    | add ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [partialContraction_def, map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂, smul_add]

/-- Telescoping decomposition of the squared-overlap improvement over one cyclic sweep. -/
theorem sqProductOverlap_gaussSeidelSweep_sub (φ : ∀ i, H i) :
    sqProductOverlap ψ (gaussSeidelSweep ψ φ) - sqProductOverlap ψ φ =
      ∑ i : Fin N, (sqProductOverlap ψ (gaussSeidelSubstep ψ φ i.succ) -
        sqProductOverlap ψ (gaussSeidelSubstep ψ φ i.castSucc)) :=
  (fin_sum_succ_sub_castSucc fun r ↦ sqProductOverlap ψ (gaussSeidelSubstep ψ φ r)).symm

/-- Each substep within a cyclic sweep monotonically increases `sqProductOverlap`. -/
theorem monotone_sqProductOverlap_gaussSeidelSubstep {φ : ∀ i, H i} (hφ : IsUnitFactorTuple φ) :
    Monotone fun r : Fin (N + 1) ↦ sqProductOverlap ψ (gaussSeidelSubstep ψ φ r) := by
  have hnat : Monotone fun m : ℕ ↦ sqProductOverlap ψ (gaussSeidelPartialSweep ψ φ m) :=
    monotone_nat_of_le_succ fun m ↦ by
      simp only [gaussSeidelPartialSweep]; split_ifs with hm
      · exact sqProductOverlap_le_gaussSeidelBlockStep ψ ⟨m, hm⟩
          (isUnitFactorTuple_partialSweep hφ ψ m)
      · exact le_rfl
  exact fun a b hr ↦ hnat hr

/-- `k ↦ sqProductOverlap ψ (gaussSeidelIter ψ φ₀ k)` is monotonically nondecreasing. -/
theorem monotone_sqProductOverlap_gaussSeidelIter {φ₀ : ∀ i, H i} (hφ₀ : IsUnitFactorTuple φ₀) :
    Monotone fun k : ℕ ↦ sqProductOverlap ψ (gaussSeidelIter ψ φ₀ k) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [gaussSeidelIter_succ]
    exact monotone_sqProductOverlap_gaussSeidelSubstep ψ (hφ₀.gaussSeidelIter ψ k)
      (Fin.zero_le (Fin.last N))

/-- Positive-overlap invariance: `partialContraction ψ i ≠ 0` at every sweep `k` and block `i`. -/
theorem partialContraction_gaussSeidelSubstep_ne_zero {φ₀ : ∀ i, H i}
    (hφ₀ : IsUnitFactorTuple φ₀) (hpos : 0 < sqProductOverlap ψ φ₀) (k : ℕ) (i : Fin N) :
    partialContraction ψ i (gaussSeidelSubstep ψ (gaussSeidelIter ψ φ₀ k) i.castSucc) ≠ 0 :=
  partialContraction_ne_zero_of_sqProductOverlap_pos (lt_of_lt_of_le hpos <|
    (monotone_sqProductOverlap_gaussSeidelIter ψ hφ₀ (Nat.zero_le k)).trans <|
      monotone_sqProductOverlap_gaussSeidelSubstep ψ (hφ₀.gaussSeidelIter ψ k)
        (Fin.zero_le i.castSucc)) i

private lemma bddAbove_range_sqProductOverlap_gaussSeidelIter {φ₀ : ∀ i, H i}
    (hφ₀ : IsUnitFactorTuple φ₀) :
    BddAbove (Set.range fun k : ℕ ↦ sqProductOverlap ψ (gaussSeidelIter ψ φ₀ k)) := by
  refine ⟨‖ψ‖ ^ 2, ?_⟩; rintro _ ⟨k, rfl⟩; dsimp only; rw [sqProductOverlap_eq_sq_productOverlap]
  nlinarith [productOverlap_le_norm ψ (hφ₀.gaussSeidelIter ψ k),
    productOverlap_nonneg ψ (gaussSeidelIter ψ φ₀ k)]

/-- Compactness on finite-dimensional subsystem spaces yields a convergent subsequence and cluster
point of `gaussSeidelIter ψ φ₀`. -/
theorem exists_tendsto_subseq_gaussSeidelIter [∀ i, FiniteDimensional ℂ (H i)] {φ₀ : ∀ i, H i}
    (hφ₀ : IsUnitFactorTuple φ₀) : ∃ φStar : ∀ i, H i, IsUnitFactorTuple φStar ∧
      MapClusterPt φStar atTop (gaussSeidelIter ψ φ₀) ∧ ∃ subseq : ℕ → ℕ, StrictMono subseq ∧
        Tendsto (fun m ↦ gaussSeidelIter ψ φ₀ (subseq m)) atTop (𝓝 φStar) := by
  obtain ⟨φStar, hφStar, subseq, hsub, htend⟩ :=
    isCompact_setOf_isUnitFactorTuple.tendsto_subseq fun k ↦ hφ₀.gaussSeidelIter ψ k
  exact ⟨φStar, hφStar, MapClusterPt.of_comp hsub.tendsto_atTop htend.mapClusterPt,
    subseq, hsub, htend⟩

/-- Every subsequential limit `φStar` of `gaussSeidelIter ψ φ₀` is a stationary product state. -/
theorem isStationaryProductState_of_tendsto_subseq {φ₀ φStar : ∀ i, H i}
    (hφ₀ : IsUnitFactorTuple φ₀) {subseq : ℕ → ℕ} (hsub : StrictMono subseq)
    (htend : Tendsto (fun t ↦ gaussSeidelIter ψ φ₀ (subseq t)) atTop (𝓝 φStar)) :
    IsStationaryProductState ψ φStar := by
  have hφStar_unit : IsUnitFactorTuple φStar := isClosed_setOf_isUnitFactorTuple.mem_of_tendsto
    htend (Eventually.of_forall fun t ↦ hφ₀.gaussSeidelIter ψ (subseq t))
  rw [isStationaryProductState_iff]; refine ⟨hφStar_unit, ?_⟩
  have hmono := monotone_sqProductOverlap_gaussSeidelIter ψ hφ₀
  have hfull_L := tendsto_atTop_ciSup hmono (bddAbove_range_sqProductOverlap_gaussSeidelIter ψ hφ₀)
  have hsub_obj := (continuous_sqProductOverlap ψ).continuousAt.tendsto.comp htend
  have hfull : Tendsto (fun k ↦ sqProductOverlap ψ (gaussSeidelIter ψ φ₀ k))
      atTop (𝓝 (sqProductOverlap ψ φStar)) :=
    (tendsto_nhds_unique (hfull_L.comp hsub.tendsto_atTop) hsub_obj) ▸ hfull_L
  by_cases hzero : sqProductOverlap ψ φStar = 0
  · have hf1 : sqProductOverlap ψ (gaussSeidelSweep ψ φ₀) = 0 :=
      le_antisymm (hzero ▸ hmono.ge_of_tendsto hfull 1) (sqProductOverlap_nonneg ψ _)
    have hv_zero (idx : Fin N) (hsw : gaussSeidelPartialSweep ψ φ₀ idx.val = φ₀) :
        partialContraction ψ idx φ₀ = 0 := by
      have hle := monotone_sqProductOverlap_gaussSeidelSubstep ψ hφ₀ (Fin.le_last idx.succ)
      dsimp only at hle; rw [← gaussSeidelSweep_def, hf1, gaussSeidelSubstep_succ,
        show gaussSeidelSubstep ψ φ₀ idx.castSucc = φ₀ from hsw,
        sqProductOverlap_gaussSeidelBlockStep] at hle
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    have hconst (m : ℕ) : gaussSeidelPartialSweep ψ φ₀ m = φ₀ := by
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [gaussSeidelPartialSweep]; split_ifs with hm
        · rw [ih, gaussSeidelBlockStep_def, gaussSeidelBlockUpdate_of_eq_zero (hv_zero ⟨m, hm⟩ ih),
            Function.update_eq_self]
        · exact ih
    have hiter_eq (k : ℕ) : gaussSeidelIter ψ φ₀ k = φ₀ := by
      induction k with
      | zero => rfl
      | succ k ih => rw [gaussSeidelIter_succ, ih]; exact hconst N
    have hφStar_eq : φStar = φ₀ := tendsto_nhds_unique htend (by simp [hiter_eq])
    intro i; rw [hzero, hφStar_eq, reducedOp_apply, hv_zero i (hconst i.val), smul_zero,
      Complex.ofReal_zero, zero_smul]
  · have hpos := lt_of_le_of_ne (sqProductOverlap_nonneg ψ φStar) (Ne.symm hzero)
    let s (t : ℕ) (r : Fin (N + 1)) := gaussSeidelSubstep ψ (gaussSeidelIter ψ φ₀ (subseq t)) r
    have hΔ_sweep : Tendsto (fun t ↦ sqProductOverlap ψ (gaussSeidelSweep ψ
        (gaussSeidelIter ψ φ₀ (subseq t))) -
        sqProductOverlap ψ (gaussSeidelIter ψ φ₀ (subseq t))) atTop (𝓝 0) := by
      simpa [sub_self] using
        (hfull.comp (tendsto_atTop_mono (fun t ↦ (subseq t).le_succ) hsub.tendsto_atTop)).sub
          hsub_obj
    have hδ_zero (i : Fin N) : Tendsto
        (fun t ↦ sqProductOverlap ψ (s t i.succ) - sqProductOverlap ψ (s t i.castSucc))
        atTop (𝓝 0) :=
      squeeze_zero (fun t ↦ sub_nonneg.mpr <| monotone_sqProductOverlap_gaussSeidelSubstep ψ
          (hφ₀.gaussSeidelIter ψ (subseq t)) i.castSucc_le_succ)
        (fun t ↦ by
          rw [sqProductOverlap_gaussSeidelSweep_sub]
          exact Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr <|
            monotone_sqProductOverlap_gaussSeidelSubstep ψ (hφ₀.gaussSeidelIter ψ (subseq t))
              j.castSucc_le_succ) (Finset.mem_univ i)) hΔ_sweep
    have hind : ∀ m (hm : m ≤ N), ∃ d : Fin N → ℂ, (∀ j, ‖d j‖ = 1) ∧
        Tendsto (fun t ↦ s t ⟨m, Nat.lt_succ_of_le hm⟩) atTop (𝓝 fun j ↦ d j • φStar j) ∧
        ∀ i : Fin N, i.val < m →
          partialContraction ψ i φStar = ⟪φStar i, partialContraction ψ i φStar⟫_ℂ • φStar i := by
      intro m; induction m with
      | zero =>
        intro hm; refine ⟨fun _ ↦ 1, fun _ ↦ norm_one, ?_, fun i hi ↦ absurd hi i.val.not_lt_zero⟩
        rwa [show (fun j ↦ (1 : ℂ) • φStar j) = φStar from funext fun j ↦ one_smul ℂ (φStar j)]
      | succ m ih =>
        intro hm1; obtain ⟨d, hd_norm, htend_m, hcol_prev⟩ := ih (Nat.le_of_succ_le hm1)
        let idx : Fin N := ⟨m, hm1⟩; let φLim : ∀ j, H j := fun j ↦ d j • φStar j
        change Tendsto (fun t ↦ s t idx.castSucc) atTop (𝓝 φLim) at htend_m
        have hcont_v := (continuous_partialContraction ψ idx).continuousAt.tendsto.comp htend_m
        have hδ_lim : Tendsto
            (fun t ↦ sqProductOverlap ψ (s t idx.succ) - sqProductOverlap ψ (s t idx.castSucc))
            atTop (𝓝 (‖partialContraction ψ idx φLim‖ ^ 2 - sqProductOverlap ψ φLim)) := by
          simp only [s, gaussSeidelSubstep_succ, sqProductOverlap_gaussSeidelBlockStep]
          exact ((continuous_norm.pow 2).continuousAt.tendsto.comp hcont_v).sub
            ((continuous_sqProductOverlap ψ).continuousAt.tendsto.comp htend_m)
        obtain ⟨U, hU, hpc⟩ := partialContraction_smul_unit ψ idx hd_norm φStar
        have hnorm_v : ‖partialContraction ψ idx φLim‖ = ‖partialContraction ψ idx φStar‖ := by
          change ‖partialContraction ψ idx (fun j ↦ d j • φStar j)‖ = _
          rw [hpc, norm_smul, hU, one_mul]
        have hlim_eq : ‖partialContraction ψ idx φStar‖ ^ 2 = sqProductOverlap ψ φStar := by
          have h0 := sub_eq_zero.mp (tendsto_nhds_unique hδ_lim (hδ_zero idx))
          rw [hnorm_v, sqProductOverlap_def, ← inner_self_partialContraction ψ idx φLim] at h0
          rw [sqProductOverlap_def, ← inner_self_partialContraction ψ idx φStar]
          simpa only [φLim, hpc, inner_smul_left, inner_smul_right, norm_mul, starRingEnd_apply,
            norm_star, hd_norm idx, hU, one_mul] using h0
        have hcol_idx : partialContraction ψ idx φStar =
            ⟪φStar idx, partialContraction ψ idx φStar⟫_ℂ • φStar idx := by
          rw [isUnitFactorTuple_def] at hφStar_unit
          exact (sqProductOverlap_update_eq_norm_partialContraction_sq_iff ψ idx φStar
            (hφStar_unit idx)).mp (by simpa using hlim_eq.symm)
        let w := partialContraction ψ idx φLim
        have hw_ne : w ≠ 0 := fun hw0 ↦ by
          rw [← hnorm_v, show partialContraction ψ idx φLim = w from rfl, hw0, norm_zero,
            zero_pow two_ne_zero] at hlim_eq
          linarith
        let c : ℂ := U * ⟪φStar idx, partialContraction ψ idx φStar⟫_ℂ
        have hw_smul : w = c • φStar idx := by
          change partialContraction ψ idx (fun j ↦ d j • φStar j) = _; rw [hpc, hcol_idx, smul_smul]
        let u_idx : ℂ := (‖w‖⁻¹ : ℂ) * c
        have hu_norm : ‖u_idx‖ = 1 := by
          have hwc : ‖w‖ = ‖c‖ := by
            rw [hw_smul, norm_smul, (isUnitFactorTuple_iff φStar).mp hφStar_unit idx, mul_one]
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), ← hwc,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
        have hupd_tend : Tendsto (fun t ↦ gaussSeidelBlockUpdate ψ idx (s t idx.castSucc))
            atTop (𝓝 (u_idx • φStar idx)) := by
          have hn := (Complex.continuous_ofReal.tendsto ‖w‖⁻¹).comp
            ((continuous_norm.continuousAt.tendsto.comp hcont_v).inv₀ (norm_ne_zero_iff.mpr hw_ne))
          have hraw : Tendsto (fun t ↦ (‖partialContraction ψ idx (s t idx.castSucc)‖⁻¹ : ℂ) •
              partialContraction ψ idx (s t idx.castSucc)) atTop (𝓝 ((‖w‖⁻¹ : ℂ) • w)) := by
            simpa using hn.smul hcont_v
          rw [(congrArg ((‖w‖⁻¹ : ℂ) • ·) hw_smul).trans (smul_smul (‖w‖⁻¹ : ℂ) c (φStar idx))]
            at hraw
          exact hraw.congr' <| by
            filter_upwards [hcont_v.eventually (isOpen_compl_singleton.mem_nhds hw_ne)] with t ht
            exact (gaussSeidelBlockUpdate_of_ne_zero ht).symm
        refine ⟨Function.update d idx u_idx, fun j ↦ ?_, tendsto_pi_nhds.mpr fun j ↦ ?_,
          fun i hi ↦ ?_⟩
        · by_cases hj : j = idx
          · subst hj; simpa using hu_norm
          · simpa [hj] using hd_norm j
        · change Tendsto (fun t ↦ s t idx.succ j) atTop _
          by_cases hj : j = idx
          · subst hj; simpa [s, gaussSeidelBlockStep_def] using hupd_tend
          · simp only [s, gaussSeidelSubstep_succ, gaussSeidelBlockStep_def,
              Function.update_of_ne hj]
            exact (continuous_apply j).continuousAt.tendsto.comp htend_m
        · obtain hlt | heq := lt_or_eq_of_le (Nat.lt_succ_iff.mp hi)
          · exact hcol_prev i hlt
          · have : i = idx := Fin.ext heq; exact this ▸ hcol_idx
    obtain ⟨_, _, _, hcol_all⟩ := hind N le_rfl
    intro i; simpa using reducedOp_apply_eq_of_partialContraction_eq_smul (hcol_all i i.isLt)

/-- Every cluster point `φStar` of `gaussSeidelIter ψ φ₀` is a stationary product state. -/
theorem isStationaryProductState_of_mapClusterPt {φ₀ φStar : ∀ i, H i} (hφ₀ : IsUnitFactorTuple φ₀)
    (hcl : MapClusterPt φStar atTop (gaussSeidelIter ψ φ₀)) : IsStationaryProductState ψ φStar := by
  obtain ⟨subseq, hsub, htend⟩ := Filter.subseq_tendsto_of_neBot (mapClusterPt_def.mp hcl).neBot
  exact isStationaryProductState_of_tendsto_subseq ψ hφ₀ hsub htend

end ExplicitPsi

/-- For normalized `ψ` and unit-norm `φ₀`, every Gauss--Seidel iterate has squared overlap `≤ 1`. -/
theorem sqProductOverlap_gaussSeidelIter_le_one {ψ : ⨂[ℂ] i : Fin N, H i}
    (hψ : IsNormalizedState ψ) {φ₀ : ∀ i, H i} (hφ₀ : IsUnitFactorTuple φ₀) (k : ℕ) :
    sqProductOverlap ψ (gaussSeidelIter ψ φ₀ k) ≤ 1 :=
  sqProductOverlap_le_one hψ (hφ₀.gaussSeidelIter ψ k)

/-- Convergence of `sqProductOverlap ψ (gaussSeidelIter ψ φ₀ k)` to a limit in `[f(φ₀), 1]`. -/
theorem exists_tendsto_sqProductOverlap_gaussSeidelIter {ψ : ⨂[ℂ] i : Fin N, H i}
    (hψ : IsNormalizedState ψ) {φ₀ : ∀ i, H i} (hφ₀ : IsUnitFactorTuple φ₀) :
    ∃ L ∈ Set.Icc (sqProductOverlap ψ φ₀) 1,
      Tendsto (fun k : ℕ ↦ sqProductOverlap ψ (gaussSeidelIter ψ φ₀ k)) atTop (𝓝 L) := by
  have hmono := monotone_sqProductOverlap_gaussSeidelIter ψ hφ₀
  have hbdd := bddAbove_range_sqProductOverlap_gaussSeidelIter ψ hφ₀
  exact ⟨⨆ k, sqProductOverlap ψ (gaussSeidelIter ψ φ₀ k),
    ⟨le_ciSup hbdd 0, ciSup_le (sqProductOverlap_gaussSeidelIter_le_one hψ hφ₀)⟩,
    tendsto_atTop_ciSup hmono hbdd⟩

/-- Monotone block ascent and convergence to stationarity: for a normalized pure state `ψ` on
finite-dimensional subsystem Hilbert spaces and any unit-norm initial tuple `φ₀`, the cyclic
Gauss--Seidel squared overlaps `k ↦ sqProductOverlap ψ (gaussSeidelIter ψ φ₀ k)` are monotonically
nondecreasing, bounded above by `1`, and converge to a limit `L ∈ [f(φ₀), 1]`; moreover, a
subsequential limit / cluster point exists and every subsequential limit and cluster point is a
stationary product state satisfying `M_i(φ*) φ*_i = Λ² φ*_i` for all `i`. -/
theorem monotone_block_ascent_and_stationarity [∀ i, FiniteDimensional ℂ (H i)]
    {ψ : ⨂[ℂ] i : Fin N, H i} (hψ : IsNormalizedState ψ)
    {φ₀ : ∀ i, H i} (hφ₀ : IsUnitFactorTuple φ₀) :
    Monotone (fun k : ℕ ↦ sqProductOverlap ψ (gaussSeidelIter ψ φ₀ k)) ∧
      (∀ k : ℕ, sqProductOverlap ψ (gaussSeidelIter ψ φ₀ k) ≤ 1) ∧
      (∃ L ∈ Set.Icc (sqProductOverlap ψ φ₀) 1,
        Tendsto (fun k : ℕ ↦ sqProductOverlap ψ (gaussSeidelIter ψ φ₀ k)) atTop (𝓝 L)) ∧
      (∃ φStar : ∀ i, H i, IsStationaryProductState ψ φStar ∧
        MapClusterPt φStar atTop (gaussSeidelIter ψ φ₀)) ∧
      (∀ φStar : ∀ i, H i, ∀ subseq : ℕ → ℕ, StrictMono subseq →
        Tendsto (fun m ↦ gaussSeidelIter ψ φ₀ (subseq m)) atTop (𝓝 φStar) →
        IsStationaryProductState ψ φStar) ∧
      (∀ φStar : ∀ i, H i, MapClusterPt φStar atTop (gaussSeidelIter ψ φ₀) →
        IsStationaryProductState ψ φStar) := by
  obtain ⟨φStar, _, hcl, _, _, _⟩ := exists_tendsto_subseq_gaussSeidelIter ψ hφ₀
  exact ⟨monotone_sqProductOverlap_gaussSeidelIter ψ hφ₀,
    sqProductOverlap_gaussSeidelIter_le_one hψ hφ₀,
    exists_tendsto_sqProductOverlap_gaussSeidelIter hψ hφ₀,
    ⟨φStar, isStationaryProductState_of_mapClusterPt ψ hφ₀ hcl, hcl⟩,
    fun _ _ hsub htend ↦ isStationaryProductState_of_tendsto_subseq ψ hφ₀ hsub htend,
    fun _ hcl' ↦ isStationaryProductState_of_mapClusterPt ψ hφ₀ hcl'⟩

end CyclicGaussSeidel

/-! ### Hybrid perturbative--iterative GME solver -/

section HybridGMESolver

/-- Output record of the hybrid perturbative--iterative GME solver. -/
structure HybridGMEResult {N : ℕ} (H : Fin N → Type*) where
  /-- Final product factor tuple returned by the solver. -/
  factors : ∀ i, H i
  /-- Squared product overlap `Λ_k^2 = sqProductOverlap ψ factors` at termination. -/
  lambdaSq : ℝ
  /-- Total number of Gauss--Seidel sweeps executed before termination. -/
  iterations : ℕ

variable {N : ℕ} {H : Fin N → Type*}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]

private def hybridGMELoop (ψ : ⨂[ℂ] i : Fin N, H i) (ε : ℝ) :
    ℕ → ℕ → (∀ i, H i) → ℝ → HybridGMEResult H
  | 0, k, cur, _ =>
    let next := gaussSeidelSweep ψ cur
    { factors := next, lambdaSq := sqProductOverlap ψ next, iterations := k + 1 }
  | rem + 1, k, cur, prev => by
    classical
    let next := gaussSeidelSweep ψ cur; let nextSq := sqProductOverlap ψ next
    exact if |nextSq - prev| ≤ ε then { factors := next, lambdaSq := nextSq, iterations := k + 1 }
      else hybridGMELoop ψ ε rem (k + 1) next nextSq

/-- Hybrid perturbative--iterative GME solver running Gauss--Seidel sweeps until tolerance `ε` or
`maxIter`. -/
def hybridGMESolver (ψ : ⨂[ℂ] i : Fin N, H i) (φ₀ : ∀ i, H i) (ε : ℝ) (maxIter : ℕ) :
    HybridGMEResult H :=
  hybridGMELoop ψ ε (maxIter - 1) 0 φ₀ (sqProductOverlap ψ φ₀)

private lemma hybridGMELoop_spec (ψ : ⨂[ℂ] i : Fin N, H i) (φ₀ : ∀ i, H i) (ε : ℝ) (maxIter : ℕ) :
    ∀ (rem k : ℕ) (res : HybridGMEResult H), maxIter ≤ k + rem + 1 →
      res = hybridGMELoop ψ ε rem k (gaussSeidelIter ψ φ₀ k)
        (sqProductOverlap ψ (gaussSeidelIter ψ φ₀ k)) →
      k + 1 ≤ res.iterations ∧ res.iterations ≤ k + rem + 1 ∧
        res.factors = gaussSeidelIter ψ φ₀ res.iterations ∧
        res.lambdaSq = sqProductOverlap ψ res.factors ∧
        (|res.lambdaSq - sqProductOverlap ψ (gaussSeidelIter ψ φ₀ (res.iterations - 1))| ≤ ε ∨
          maxIter ≤ res.iterations) := by
  intro rem; induction rem with
  | zero =>
    intro k res hmax hres; subst hres; dsimp only [hybridGMELoop]
    exact ⟨le_rfl, le_rfl, (gaussSeidelIter_succ ψ φ₀ k).symm, rfl, Or.inr (by omega)⟩
  | succ rem ih =>
    intro k res hmax hres; classical dsimp only [hybridGMELoop] at hres
    split_ifs at hres with hstop
    · subst hres; dsimp only; exact ⟨le_rfl, by omega, (gaussSeidelIter_succ ψ φ₀ k).symm, rfl,
        Or.inl (by simpa using hstop)⟩
    · have hrec := ih (k + 1) res (by omega) (by rwa [gaussSeidelIter_succ])
      exact ⟨by omega, by omega, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2⟩

/-- `hybridGMESolver` returns `gaussSeidelIter ψ φ₀` at the executed iteration count. -/
theorem hybridGMESolver_factors_eq_gaussSeidelIter (ψ : ⨂[ℂ] i : Fin N, H i) (φ₀ : ∀ i, H i)
    (ε : ℝ) (maxIter : ℕ) : (hybridGMESolver ψ φ₀ ε maxIter).factors =
      gaussSeidelIter ψ φ₀ (hybridGMESolver ψ φ₀ ε maxIter).iterations :=
  (hybridGMELoop_spec ψ φ₀ ε maxIter (maxIter - 1) 0 _ (by omega) rfl).2.2.1

/-- `hybridGMESolver` returns the exact squared overlap `sqProductOverlap ψ res.factors`. -/
@[simp] theorem hybridGMESolver_lambdaSq (ψ : ⨂[ℂ] i : Fin N, H i) (φ₀ : ∀ i, H i)
    (ε : ℝ) (maxIter : ℕ) : (hybridGMESolver ψ φ₀ ε maxIter).lambdaSq =
      sqProductOverlap ψ (hybridGMESolver ψ φ₀ ε maxIter).factors :=
  (hybridGMELoop_spec ψ φ₀ ε maxIter (maxIter - 1) 0 _ (by omega) rfl).2.2.2.1

/-- General iteration bound `(hybridGMESolver ψ φ₀ ε maxIter).iterations ≤ max maxIter 1`. -/
theorem hybridGMESolver_iterations_le_max (ψ : ⨂[ℂ] i : Fin N, H i) (φ₀ : ∀ i, H i)
    (ε : ℝ) (maxIter : ℕ) : (hybridGMESolver ψ φ₀ ε maxIter).iterations ≤ max maxIter 1 := by
  have h := (hybridGMELoop_spec ψ φ₀ ε maxIter (maxIter - 1) 0
    (hybridGMESolver ψ φ₀ ε maxIter) (by omega) rfl).2.1
  omega

/-- Iteration bound `(hybridGMESolver ψ φ₀ ε maxIter).iterations ≤ maxIter` when `1 ≤ maxIter`. -/
theorem hybridGMESolver_iterations_le (ψ : ⨂[ℂ] i : Fin N, H i) (φ₀ : ∀ i, H i)
    (ε : ℝ) {maxIter : ℕ} (hmax : 1 ≤ maxIter) :
    (hybridGMESolver ψ φ₀ ε maxIter).iterations ≤ maxIter := by
  have h := hybridGMESolver_iterations_le_max ψ φ₀ ε maxIter; omega

/-- Termination criterion `|Λ_k^2 - Λ_{k-1}^2| ≤ ε ∨ maxIter ≤ k` of `hybridGMESolver`. -/
theorem hybridGMESolver_stopping (ψ : ⨂[ℂ] i : Fin N, H i) (φ₀ : ∀ i, H i) (ε : ℝ) (maxIter : ℕ) :
    |(hybridGMESolver ψ φ₀ ε maxIter).lambdaSq - sqProductOverlap ψ
        (gaussSeidelIter ψ φ₀ ((hybridGMESolver ψ φ₀ ε maxIter).iterations - 1))| ≤ ε ∨
      maxIter ≤ (hybridGMESolver ψ φ₀ ε maxIter).iterations :=
  (hybridGMELoop_spec ψ φ₀ ε maxIter (maxIter - 1) 0 _ (by omega) rfl).2.2.2.2

/-- `hybridGMESolver` preserves `IsUnitFactorTuple` from any unit-norm initialization `φ₀`. -/
theorem IsUnitFactorTuple.hybridGMESolver_factors {φ₀ : ∀ i, H i} (hφ₀ : IsUnitFactorTuple φ₀)
    (ψ : ⨂[ℂ] i : Fin N, H i) (ε : ℝ) (maxIter : ℕ) :
    IsUnitFactorTuple (hybridGMESolver ψ φ₀ ε maxIter).factors := by
  rw [hybridGMESolver_factors_eq_gaussSeidelIter]; exact hφ₀.gaussSeidelIter ψ _

/-- Monotone improvement of `hybridGMESolver` over the initial guess `φ₀`. -/
theorem sqProductOverlap_le_hybridGMESolver_lambdaSq (ψ : ⨂[ℂ] i : Fin N, H i) {φ₀ : ∀ i, H i}
    (hφ₀ : IsUnitFactorTuple φ₀) (ε : ℝ) (maxIter : ℕ) :
    sqProductOverlap ψ φ₀ ≤ (hybridGMESolver ψ φ₀ ε maxIter).lambdaSq := by
  rw [hybridGMESolver_lambdaSq, hybridGMESolver_factors_eq_gaussSeidelIter]
  exact monotone_sqProductOverlap_gaussSeidelIter ψ hφ₀ (Nat.zero_le _)

/-- For normalized `ψ` and unit-norm `φ₀`, `hybridGMESolver` returns `lambdaSq ≤ 1`. -/
theorem hybridGMESolver_lambdaSq_le_one {ψ : ⨂[ℂ] i : Fin N, H i} (hψ : IsNormalizedState ψ)
    {φ₀ : ∀ i, H i} (hφ₀ : IsUnitFactorTuple φ₀) (ε : ℝ) (maxIter : ℕ) :
    (hybridGMESolver ψ φ₀ ε maxIter).lambdaSq ≤ 1 := by
  rw [hybridGMESolver_lambdaSq]
  exact sqProductOverlap_le_one hψ (hφ₀.hybridGMESolver_factors ψ ε maxIter)

end HybridGMESolver

/-! ### Concrete `GHZ₃` phase-gauge counterexample and real-slice contraction witness -/

section GHZ3ContractionAndErrata

/-- Concrete benchmark instantiation of the raw-ball contraction obstruction: although
`fun _ ↦ qubitKet0` is a closest product state and fixed point of `fixedPointMap ghz3State` for the
normalized entangled state `ghz3State`, it is neither isolated nor `κ`-contractive (`κ < 1`) on
`{φ | IsUnitFactorTuple φ} ∩ Metric.closedBall (fun _ ↦ qubitKet0) r` or
`Metric.closedBall (fun _ ↦ qubitKet0) r` for any `0 < r`. -/
theorem not_fixedPointMap_contractive_ghz3State {r κ : ℝ} (hr : 0 < r) (hκ : κ < 1) :
    IsNormalizedState ghz3State ∧
      IsClosestProductState ghz3State (fun _ ↦ qubitKet0) ∧
      fixedPointMap ghz3State (fun _ ↦ qubitKet0) = (fun _ ↦ qubitKet0) ∧
      (¬ ∀ φ ∈ {ξ : Fin 3 → SingleQubit | IsUnitFactorTuple ξ} ∩
          Metric.closedBall (fun _ : Fin 3 ↦ qubitKet0) r,
        ‖fixedPointMap ghz3State φ - fixedPointMap ghz3State (fun _ ↦ qubitKet0)‖ ≤
          κ * ‖φ - (fun _ ↦ qubitKet0)‖) ∧
      (¬ ∀ φ ∈ Metric.closedBall (fun _ : Fin 3 ↦ qubitKet0) r,
        ‖fixedPointMap ghz3State φ - fixedPointMap ghz3State (fun _ ↦ qubitKet0)‖ ≤
          κ * ‖φ - (fun _ ↦ qubitKet0)‖) := by
  have hclosest := ket0Tuple_isClosestProductState_ghzState (N := 3) (by decide)
  have hunit := ((isClosestProductState_iff _ _).mp hclosest).1
  have hfix := fixedPointMap_ghzState_ket0Tuple (N := 3) (by decide)
  have hnt : ∃ _ : Fin 3, Nontrivial SingleQubit := ⟨0, ⟨⟨qubitKet0, 0,
    norm_ne_zero_iff.mp (by rw [norm_qubitKet0]; exact one_ne_zero)⟩⟩⟩
  exact ⟨ghzState_isNormalizedState (by decide), hclosest, hfix,
    not_fixedPointMap_contractive_unitFactorTuple hunit hfix hr hκ,
    not_fixedPointMap_contractive_closedBall hnt hfix hr hκ⟩

/-- Real-amplitude gauge slice `{φ | ∀ i k, (φ i k).im = 0}` in `Fin 3 → SingleQubit`. -/
def realQubitSlice : Set (Fin 3 → SingleQubit) :=
  {φ | ∀ (i : Fin 3) (k : Fin 2), (φ i k).im = 0}

theorem realQubitSlice_def :
    realQubitSlice = {φ : Fin 3 → SingleQubit | ∀ (i : Fin 3) (k : Fin 2), (φ i k).im = 0} := by
  rfl

@[simp]
theorem mem_realQubitSlice (φ : Fin 3 → SingleQubit) :
    φ ∈ realQubitSlice ↔ ∀ (i : Fin 3) (k : Fin 2), (φ i k).im = 0 := by
  rfl

/-- Concrete perturbed unit-norm real factor tuple `((24/25)|0⟩ + (7/25)|1⟩)^{⊗ 3}` in the radius
`1 / 3` slice neighborhood of `|000⟩`. -/
def ghz3InitialPerturbed : Fin 3 → SingleQubit :=
  fun _ ↦ (24 / 25 : ℂ) • qubitKet0 + (7 / 25 : ℂ) • qubitKet1

theorem ghz3InitialPerturbed_def :
    ghz3InitialPerturbed =
      fun _ : Fin 3 ↦ (24 / 25 : ℂ) • qubitKet0 + (7 / 25 : ℂ) • qubitKet1 := by
  rfl

private lemma singleQubit_real_lin_norm_sq (p q : ℝ) :
    ‖((p : ℂ) • qubitKet0 + (q : ℂ) • qubitKet1)‖ ^ 2 = p ^ 2 + q ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [qubitKet0_def, qubitKet1_def, Complex.norm_real, sq_abs]

private lemma singleQubit_eq_of_im_zero {v : SingleQubit} (h : ∀ k : Fin 2, (v k).im = 0) :
    v = ((v 0).re : ℂ) • qubitKet0 + ((v 1).re : ℂ) • qubitKet1 := by
  ext k
  fin_cases k
  · exact Complex.ext (by simp [qubitKet0_def, qubitKet1_def])
      (by simpa [qubitKet0_def, qubitKet1_def] using h 0)
  · exact Complex.ext (by simp [qubitKet0_def, qubitKet1_def])
      (by simpa [qubitKet0_def, qubitKet1_def] using h 1)

private lemma partialContraction_ghz3State_real {φ : Fin 3 → SingleQubit}
    (hφ : φ ∈ realQubitSlice) (i : Fin 3) :
    partialContraction ghz3State i φ =
      (((Real.sqrt 2)⁻¹ * ∏ j ∈ Finset.univ.erase i, (φ j 0).re : ℝ) : ℂ) • qubitKet0 +
        (((Real.sqrt 2)⁻¹ * ∏ j ∈ Finset.univ.erase i, (φ j 1).re : ℝ) : ℂ) • qubitKet1 := by
  have hc0 : ∀ v : SingleQubit, ⟪qubitKet0, v⟫_ℂ = v 0 := fun v ↦ by
    rw [qubitKet0_def, EuclideanSpace.inner_single_left]; simp
  have hc1 : ∀ v : SingleQubit, ⟪qubitKet1, v⟫_ℂ = v 1 := fun v ↦ by
    rw [qubitKet1_def, EuclideanSpace.inner_single_left]; simp
  have hv0 : ∀ j : Fin 3, ⟪φ j, qubitKet0⟫_ℂ = ((φ j 0).re : ℂ) := fun j ↦ by
    rw [← inner_conj_symm (φ j) qubitKet0, hc0]
    exact Complex.ext (by simp) (by simp [hφ j 0])
  have hv1 : ∀ j : Fin 3, ⟪φ j, qubitKet1⟫_ℂ = ((φ j 1).re : ℂ) := fun j ↦ by
    rw [← inner_conj_symm (φ j) qubitKet1, hc1]
    exact Complex.ext (by simp) (by simp [hφ j 1])
  set w := partialContraction ghz3State i φ
  have hw_decomp : w = w 0 • qubitKet0 + w 1 • qubitKet1 := by
    ext k; fin_cases k <;> simp [qubitKet0_def, qubitKet1_def]
  have hw0 : w 0 = (((Real.sqrt 2)⁻¹ * ∏ j ∈ Finset.univ.erase i, (φ j 0).re : ℝ) : ℂ) := by
    rw [← hc0 w, inner_partialContraction (H := fun _ ↦ SingleQubit), ghz3State_def, ghzState_def,
      inner_smul_right, inner_add_right, PiTensorProduct.inner_tprod, PiTensorProduct.inner_tprod]
    have hp1 : (∏ j : Fin 3, ⟪Function.update φ i qubitKet0 j, qubitKet1⟫_ℂ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hp1, add_zero, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self, inner_qubitKet0_self, one_mul]
    have hp0 : (∏ j ∈ Finset.univ.erase i, ⟪Function.update φ i qubitKet0 j, qubitKet0⟫_ℂ) =
        ∏ j ∈ Finset.univ.erase i, ((φ j 0).re : ℂ) :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), hv0 j]
    rw [hp0]; push_cast; rfl
  have hw1 : w 1 = (((Real.sqrt 2)⁻¹ * ∏ j ∈ Finset.univ.erase i, (φ j 1).re : ℝ) : ℂ) := by
    rw [← hc1 w, inner_partialContraction (H := fun _ ↦ SingleQubit), ghz3State_def, ghzState_def,
      inner_smul_right, inner_add_right, PiTensorProduct.inner_tprod, PiTensorProduct.inner_tprod]
    have hp0 : (∏ j : Fin 3, ⟪Function.update φ i qubitKet1 j, qubitKet0⟫_ℂ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hp0, zero_add, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self, inner_qubitKet1_self, one_mul]
    have hp1 : (∏ j ∈ Finset.univ.erase i, ⟪Function.update φ i qubitKet1 j, qubitKet1⟫_ℂ) =
        ∏ j ∈ Finset.univ.erase i, ((φ j 1).re : ℂ) :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), hv1 j]
    rw [hp1]; push_cast; rfl
  rw [hw_decomp, hw0, hw1]

private lemma prod_erase_fin3 (f : Fin 3 → ℝ) (i : Fin 3) :
    ∃ j₁ j₂ : Fin 3, ∏ j ∈ Finset.univ.erase i, f j = f j₁ * f j₂ := by
  fin_cases i
  · refine ⟨1, 2, ?_⟩
    change ∏ j ∈ Finset.univ.erase 0, f j = f 1 * f 2
    rw [show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
      Finset.prod_pair (by decide)]
  · refine ⟨0, 2, ?_⟩
    change ∏ j ∈ Finset.univ.erase 1, f j = f 0 * f 2
    rw [show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
      Finset.prod_pair (by decide)]
  · refine ⟨0, 1, ?_⟩
    change ∏ j ∈ Finset.univ.erase 2, f j = f 0 * f 1
    rw [show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide,
      Finset.prod_pair (by decide)]

private lemma inner_real_lin_singleQubit (p₁ q₁ p₂ q₂ : ℝ) :
    ⟪((p₁ : ℂ) • qubitKet0 + (q₁ : ℂ) • qubitKet1),
      ((p₂ : ℂ) • qubitKet0 + (q₂ : ℂ) • qubitKet1)⟫_ℂ = ((p₁ * p₂ + q₁ * q₂ : ℝ) : ℂ) := by
  rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
    inner_smul_right, inner_qubitKet0_self, inner_qubitKet1_self, inner_qubitKet0_qubitKet1,
    inner_qubitKet1_qubitKet0]
  simp

private lemma fixedPointMap_ghz3State_real_eq {φ : Fin 3 → SingleQubit}
    (hS : φ ∈ realQubitSlice)
    (hB : φ ∈ Metric.closedBall (fun _ : Fin 3 ↦ qubitKet0) (1 / 3)) (i : Fin 3) :
    let α := ∏ j ∈ Finset.univ.erase i, (φ j 0).re
    let β := ∏ j ∈ Finset.univ.erase i, (φ j 1).re
    let R := Real.sqrt (α ^ 2 + β ^ 2)
    4 / 9 ≤ α ∧ |β| ≤ (1 / 3) * ‖φ - (fun _ : Fin 3 ↦ qubitKet0)‖ ∧
      fixedPointMap ghz3State φ i =
        ((α / R : ℝ) : ℂ) • qubitKet0 + ((β / R : ℝ) : ℂ) • qubitKet1 := by
  set δ := ‖φ - (fun _ : Fin 3 ↦ qubitKet0)‖
  have hδ_nn : 0 ≤ δ := norm_nonneg _
  have hδ_le : δ ≤ 1 / 3 := by simpa [Metric.mem_closedBall, dist_eq_norm, δ] using hB
  have hcoord : ∀ j : Fin 3, 2 / 3 ≤ (φ j 0).re ∧ |(φ j 1).re| ≤ δ := fun j ↦ by
    have hj_le : ‖φ j - qubitKet0‖ ≤ δ := norm_le_pi_norm (φ - fun _ : Fin 3 ↦ qubitKet0) j
    have hsub : φ j - qubitKet0 =
        (((φ j 0).re - 1 : ℝ) : ℂ) • qubitKet0 + ((φ j 1).re : ℂ) • qubitKet1 := by
      conv_lhs => rw [singleQubit_eq_of_im_zero (hS j)]
      push_cast; rw [sub_smul, one_smul]; abel
    have hsq : ((φ j 0).re - 1) ^ 2 + ((φ j 1).re) ^ 2 ≤ δ ^ 2 := by
      rw [← singleQubit_real_lin_norm_sq, ← hsub]
      exact pow_le_pow_left₀ (norm_nonneg _) hj_le 2
    refine ⟨by nlinarith [sq_nonneg ((φ j 1).re)], ?_⟩
    exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ((φ j 0).re - 1)]) hδ_nn)
  let α : ℝ := ∏ j ∈ Finset.univ.erase i, (φ j 0).re
  let β : ℝ := ∏ j ∈ Finset.univ.erase i, (φ j 1).re
  let R : ℝ := Real.sqrt (α ^ 2 + β ^ 2)
  have hα : 4 / 9 ≤ α := by
    obtain ⟨j₁, j₂, heq⟩ := prod_erase_fin3 (fun j ↦ (φ j 0).re) i
    change 4 / 9 ≤ ∏ j ∈ Finset.univ.erase i, (φ j 0).re
    rw [heq]; nlinarith [(hcoord j₁).1, (hcoord j₂).1]
  have hβ : |β| ≤ (1 / 3) * δ := by
    obtain ⟨j₁, j₂, heq⟩ := prod_erase_fin3 (fun j ↦ (φ j 1).re) i
    change |∏ j ∈ Finset.univ.erase i, (φ j 1).re| ≤ (1 / 3) * δ
    rw [heq, abs_mul]
    calc |(φ j₁ 1).re| * |(φ j₂ 1).re| ≤ δ * (1 / 3) :=
          mul_le_mul (hcoord j₁).2 ((hcoord j₂).2.trans hδ_le) (abs_nonneg _) hδ_nn
      _ = (1 / 3) * δ := mul_comm _ _
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg β])
  let u : SingleQubit := (α : ℂ) • qubitKet0 + (β : ℂ) • qubitKet1
  have hu_norm : ‖u‖ = R := by
    have hsq : ‖u‖ ^ 2 = α ^ 2 + β ^ 2 := singleQubit_real_lin_norm_sq α β
    rw [← Real.sqrt_sq (norm_nonneg u), hsq]
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact hR_pos.ne')
  let c : ℝ := (Real.sqrt 2)⁻¹ * (α * (φ i 0).re + β * (φ i 1).re) * (Real.sqrt 2)⁻¹
  have hc_pos : 0 < c := by
    have hbi := abs_le.mp ((hcoord i).2.trans hδ_le)
    have hβ_le : |β| ≤ 1 / 9 := hβ.trans (by linarith)
    have hβ_abs := abs_le.mp hβ_le
    have hdot : 0 < α * (φ i 0).re + β * (φ i 1).re := by
      nlinarith [(hcoord i).1, hα, hbi.1, hbi.2, hβ_abs.1, hβ_abs.2]
    dsimp only [c]; positivity
  have hred : reducedOp ghz3State i φ (φ i) = (c : ℂ) • u := by
    rw [reducedOp_apply, partialContraction_ghz3State_real hS i]
    have hφi := singleQubit_eq_of_im_zero (hS i)
    conv_lhs => rw [hφi]
    rw [inner_real_lin_singleQubit]
    have hlin : ((((Real.sqrt 2)⁻¹ * α * (φ i 0).re +
        (Real.sqrt 2)⁻¹ * β * (φ i 1).re : ℝ) : ℂ)) •
        ((((Real.sqrt 2)⁻¹ * α : ℝ) : ℂ) • qubitKet0 +
          (((Real.sqrt 2)⁻¹ * β : ℝ) : ℂ) • qubitKet1) = (c : ℂ) • u := by
      dsimp only [c, u]
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      push_cast; congr 2 <;> ring
    exact hlin
  have hred_ne : reducedOp ghz3State i φ (φ i) ≠ 0 := by
    rw [hred]; exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hc_pos.ne') hu_ne
  refine ⟨hα, hβ, ?_⟩
  rw [fixedPointMap_apply_of_ne_zero hred_ne, hred, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hc_pos.le, hu_norm, smul_smul]
  have hcr : ((c * R : ℝ) : ℂ)⁻¹ * (c : ℂ) = ((R : ℝ) : ℂ)⁻¹ := by
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    push_cast; field_simp
  rw [hcr]
  dsimp only [u]
  rw [smul_add, smul_smul, smul_smul]
  congr 2 <;> (rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]; congr 1; ring)

/-- `fixedPointMap ghz3State` preserves `realQubitSlice` on
`realQubitSlice ∩ Metric.closedBall (fun _ ↦ qubitKet0) (1 / 3)`. -/
theorem fixedPointMap_mapsTo_realQubitSlice_ghz3State :
    Set.MapsTo (fixedPointMap ghz3State)
      (realQubitSlice ∩ Metric.closedBall (fun _ ↦ qubitKet0) (1 / 3)) realQubitSlice := by
  rintro φ ⟨hS, hB⟩ i k
  obtain ⟨-, -, hfp⟩ := fixedPointMap_ghz3State_real_eq hS hB i
  have hreal : ∀ (p q : ℝ) (m : Fin 2), ((((p : ℂ) • qubitKet0 + (q : ℂ) • qubitKet1) :
      SingleQubit) m).im = 0 := fun p q m ↦ by
    fin_cases m <;> simp [qubitKet0_def, qubitKet1_def]
  rw [hfp]; exact hreal _ _ k

/-- Strict Banach contractivity of `fixedPointMap ghz3State` with `κ = 3 / 4 < 1` on the real
slice neighborhood `realQubitSlice ∩ Metric.closedBall (fun _ ↦ qubitKet0) (1 / 3)`. -/
theorem norm_fixedPointMap_ghz3State_sub_ket0Tuple_le {φ : Fin 3 → SingleQubit}
    (hφ : φ ∈ realQubitSlice ∩ Metric.closedBall (fun _ ↦ qubitKet0) (1 / 3)) :
    ‖fixedPointMap ghz3State φ - fixedPointMap ghz3State (fun _ ↦ qubitKet0)‖ ≤
      (3 / 4) * ‖φ - (fun _ ↦ qubitKet0)‖ := by
  rw [fixedPointMap_ghzState_ket0Tuple (N := 3) (by decide)]
  set δ := ‖φ - (fun _ ↦ qubitKet0)‖
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))).mpr fun i ↦ ?_
  obtain ⟨hα, hβ, hfp⟩ := fixedPointMap_ghz3State_real_eq hφ.1 hφ.2 i
  let α := ∏ j ∈ Finset.univ.erase i, (φ j 0).re
  let β := ∏ j ∈ Finset.univ.erase i, (φ j 1).re
  let R := Real.sqrt (α ^ 2 + β ^ 2)
  have hα_pos : 0 < α := by linarith
  have hR_sq : R ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
  have hα_le_R : α ≤ R := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg β])
  have hR_pos : 0 < R := lt_of_lt_of_le hα_pos hα_le_R
  change ‖fixedPointMap ghz3State φ i - qubitKet0‖ ≤ (3 / 4) * δ
  have hdiff : fixedPointMap ghz3State φ i - qubitKet0 =
      ((α / R - 1 : ℝ) : ℂ) • qubitKet0 + ((β / R : ℝ) : ℂ) • qubitKet1 := by
    rw [hfp]; change ((α / R : ℝ) : ℂ) • qubitKet0 + ((β / R : ℝ) : ℂ) • qubitKet1 - qubitKet0 = _
    push_cast; rw [sub_smul, one_smul]; abel
  have hnsq : ‖fixedPointMap ghz3State φ i - qubitKet0‖ ^ 2 =
      (α / R - 1) ^ 2 + (β / R) ^ 2 := by
    rw [hdiff, singleQubit_real_lin_norm_sq]
  have halg : (α / R - 1) ^ 2 + (β / R) ^ 2 ≤ (|β| / α) ^ 2 := by
    rw [div_pow (|β|) α 2, sq_abs, ← div_pow]
    have hmul : ((α / R - 1) ^ 2 + (β / R) ^ 2) * (α ^ 2 * R ^ 2) ≤
        (β / α) ^ 2 * (α ^ 2 * R ^ 2) := by
      have hlhs : ((α / R - 1) ^ 2 + (β / R) ^ 2) * (α ^ 2 * R ^ 2) =
          ((α - R) ^ 2 + β ^ 2) * α ^ 2 := by field_simp [hR_pos.ne']
      have hrhs : (β / α) ^ 2 * (α ^ 2 * R ^ 2) = β ^ 2 * R ^ 2 := by field_simp [hα_pos.ne']
      rw [hlhs, hrhs]
      nlinarith [hR_sq, hα_le_R, mul_nonneg (sub_nonneg.mpr hα_le_R) (by positivity : 0 ≤ R * α)]
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hquot : |β| / α ≤ (3 / 4) * δ := by
    rw [div_le_iff₀ hα_pos]
    nlinarith [hβ, hα, norm_nonneg (φ - (fun _ ↦ qubitKet0))]
  have hsq_le : ‖fixedPointMap ghz3State φ i - qubitKet0‖ ^ 2 ≤ ((3 / 4) * δ) ^ 2 := by
    rw [hnsq]
    exact halg.trans (pow_le_pow_left₀ (by positivity) hquot 2)
  exact (abs_le_of_sq_le_sq' hsq_le (mul_nonneg (by norm_num) (norm_nonneg _))).2

/-- `ghz3InitialPerturbed` is a normalized unit-factor product state (`IsUnitFactorTuple`),
belongs to `realQubitSlice ∩ Metric.closedBall (fun _ ↦ qubitKet0) (1 / 3)`, and is strictly
distinct from `fun _ ↦ qubitKet0`. -/
theorem ghz3InitialPerturbed_spec :
    IsUnitFactorTuple ghz3InitialPerturbed ∧
      ghz3InitialPerturbed ∈
        realQubitSlice ∩ Metric.closedBall (fun _ ↦ qubitKet0) (1 / 3) ∧
      ghz3InitialPerturbed ≠ (fun _ ↦ qubitKet0) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [isUnitFactorTuple_iff]
    intro i
    have hsq : ‖ghz3InitialPerturbed i‖ ^ 2 = 1 := by
      have heq : ghz3InitialPerturbed i =
          ((24 / 25 : ℝ) : ℂ) • qubitKet0 + ((7 / 25 : ℝ) : ℂ) • qubitKet1 := by
        simp [ghz3InitialPerturbed_def]
      rw [heq, singleQubit_real_lin_norm_sq]; norm_num
    nlinarith [norm_nonneg (ghz3InitialPerturbed i)]
  · intro i k
    fin_cases k <;> simp [ghz3InitialPerturbed_def, qubitKet0_def, qubitKet1_def]
  · rw [Metric.mem_closedBall, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
    have hdiff : ghz3InitialPerturbed i - qubitKet0 =
        ((-1 / 25 : ℝ) : ℂ) • qubitKet0 + ((7 / 25 : ℝ) : ℂ) • qubitKet1 := by
      have h1 : ((-1 / 25 : ℝ) : ℂ) • qubitKet0 =
          (24 / 25 : ℂ) • qubitKet0 - (1 : ℂ) • qubitKet0 := by
        rw [← sub_smul]; congr 1; push_cast; norm_num
      rw [ghz3InitialPerturbed_def]; dsimp only
      rw [h1, one_smul]; push_cast; abel
    have hsq : ‖ghz3InitialPerturbed i - qubitKet0‖ ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
      rw [hdiff, singleQubit_real_lin_norm_sq]; norm_num
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  · intro heq
    have h01 := congrArg (fun v : SingleQubit ↦ (v 1).re) (congrFun heq 0)
    simp [ghz3InitialPerturbed_def, qubitKet0_def, qubitKet1_def] at h01

/-- Concrete non-vacuous instantiation of local Banach contraction convergence on the entangled
three-qubit state `ghz3State`: starting from `ghz3InitialPerturbed ≠ fun _ ↦ qubitKet0` in
`realQubitSlice ∩ Metric.closedBall (fun _ ↦ qubitKet0) (1 / 3)`, `(fixedPointMap ghz3State)^[k]`
converges to `fun _ ↦ qubitKet0` with geometric error rate `(3 / 4) ^ k`. -/
theorem tendsto_iterate_fixedPointMap_ghz3State_perturbed :
    (∀ k : ℕ, ‖(fixedPointMap ghz3State)^[k] ghz3InitialPerturbed - (fun _ ↦ qubitKet0)‖ ≤
      (3 / 4) ^ k * ‖ghz3InitialPerturbed - (fun _ ↦ qubitKet0)‖) ∧
      Tendsto (fun k ↦ (fixedPointMap ghz3State)^[k] ghz3InitialPerturbed)
        atTop (𝓝 (fun _ ↦ qubitKet0)) := by
  have hfix := fixedPointMap_ghzState_ket0Tuple (N := 3) (by decide)
  have hmem := ghz3InitialPerturbed_spec.2.1
  exact ⟨norm_iterate_fixedPointMap_sub_le hfix fixedPointMap_mapsTo_realQubitSlice_ghz3State
      (by norm_num) (by norm_num) (fun _ hφ ↦ norm_fixedPointMap_ghz3State_sub_ket0Tuple_le hφ)
      hmem,
    tendsto_iterate_fixedPointMap hfix fixedPointMap_mapsTo_realQubitSlice_ghz3State
      (by norm_num) (by norm_num) (fun _ hφ ↦ norm_fixedPointMap_ghz3State_sub_ket0Tuple_le hφ)
      hmem⟩

/-- Concrete non-vacuous instantiation of `monotone_block_ascent_and_stationarity` and
`hybridGMESolver` on the entangled three-qubit state `ghz3State`, starting from the non-stationary
unit-norm initial tuple `ghz3InitialPerturbed` (`ghz3InitialPerturbed ≠ fun _ ↦ qubitKet0`). -/
theorem monotone_block_ascent_ghz3State_witness :
    IsNormalizedState ghz3State ∧
      IsUnitFactorTuple ghz3InitialPerturbed ∧
      ghz3InitialPerturbed ≠ (fun _ ↦ qubitKet0) ∧
      ¬ IsStationaryProductState ghz3State ghz3InitialPerturbed ∧
      Monotone (fun k : ℕ ↦
        sqProductOverlap ghz3State (gaussSeidelIter ghz3State ghz3InitialPerturbed k)) ∧
      (∀ k : ℕ,
        sqProductOverlap ghz3State (gaussSeidelIter ghz3State ghz3InitialPerturbed k) ≤ 1) ∧
      (∃ L ∈ Set.Icc (sqProductOverlap ghz3State ghz3InitialPerturbed) 1,
        Tendsto (fun k : ℕ ↦
          sqProductOverlap ghz3State (gaussSeidelIter ghz3State ghz3InitialPerturbed k))
          atTop (𝓝 L)) ∧
      (∃ φStar : Fin 3 → SingleQubit, IsStationaryProductState ghz3State φStar ∧
        MapClusterPt φStar atTop (gaussSeidelIter ghz3State ghz3InitialPerturbed)) ∧
      (∀ φStar : Fin 3 → SingleQubit, ∀ subseq : ℕ → ℕ, StrictMono subseq →
        Tendsto (fun m ↦ gaussSeidelIter ghz3State ghz3InitialPerturbed (subseq m))
          atTop (𝓝 φStar) →
        IsStationaryProductState ghz3State φStar) ∧
      (∀ φStar : Fin 3 → SingleQubit,
        MapClusterPt φStar atTop (gaussSeidelIter ghz3State ghz3InitialPerturbed) →
        IsStationaryProductState ghz3State φStar) ∧
      (let res := hybridGMESolver ghz3State ghz3InitialPerturbed (1 / 1000) 5;
        IsUnitFactorTuple res.factors ∧
          sqProductOverlap ghz3State ghz3InitialPerturbed ≤ res.lambdaSq ∧
          res.lambdaSq ≤ 1 ∧ res.iterations ≤ 5) := by
  have hψ : IsNormalizedState ghz3State := ghzState_isNormalizedState (by decide)
  have hφ₀ : IsUnitFactorTuple ghz3InitialPerturbed := ghz3InitialPerturbed_spec.1
  have hne : ghz3InitialPerturbed ≠ (fun _ ↦ qubitKet0) := ghz3InitialPerturbed_spec.2.2
  have hnotstat : ¬ IsStationaryProductState ghz3State ghz3InitialPerturbed := by
    intro hstat
    obtain ⟨hunit, heig⟩ := (isStationaryProductState_iff _ _).mp hstat
    have hfix : fixedPointMap ghz3State ghz3InitialPerturbed = ghz3InitialPerturbed := by
      refine funext fun i ↦ ?_
      have hi := heig i
      by_cases hlam : sqProductOverlap ghz3State ghz3InitialPerturbed = 0
      · have h0 : reducedOp ghz3State i ghz3InitialPerturbed (ghz3InitialPerturbed i) = 0 := by
          rw [hi, hlam, Complex.ofReal_zero, zero_smul]
        rw [fixedPointMap_apply_of_eq_zero h0]
      · have hlam_pos : 0 < sqProductOverlap ghz3State ghz3InitialPerturbed :=
          lt_of_le_of_ne (sqProductOverlap_nonneg _ _) (Ne.symm hlam)
        have hφi_norm : ‖ghz3InitialPerturbed i‖ = 1 := (isUnitFactorTuple_iff _).mp hunit i
        have hφi_ne : ghz3InitialPerturbed i ≠ 0 :=
          norm_ne_zero_iff.mp (by rw [hφi_norm]; exact one_ne_zero)
        have hne_red : reducedOp ghz3State i ghz3InitialPerturbed (ghz3InitialPerturbed i) ≠ 0 := by
          rw [hi]; exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hlam_pos.ne') hφi_ne
        rw [fixedPointMap_apply_of_ne_zero hne_red, hi, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hlam_pos.le, hφi_norm, mul_one, smul_smul, ← Complex.ofReal_inv,
          ← Complex.ofReal_mul, inv_mul_cancel₀ hlam_pos.ne', Complex.ofReal_one, one_smul]
    have hcontr := norm_fixedPointMap_ghz3State_sub_ket0Tuple_le ghz3InitialPerturbed_spec.2.1
    rw [hfix, fixedPointMap_ghzState_ket0Tuple (N := 3) (by decide)] at hcontr
    have hpos : 0 < ‖ghz3InitialPerturbed - (fun _ ↦ qubitKet0)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    linarith
  obtain ⟨hmono, hle1, hlim, hex, hsub, hcl⟩ := monotone_block_ascent_and_stationarity hψ hφ₀
  exact ⟨hψ, hφ₀, hne, hnotstat, hmono, hle1, hlim, hex, hsub, hcl,
    hφ₀.hybridGMESolver_factors ghz3State (1 / 1000) 5,
    sqProductOverlap_le_hybridGMESolver_lambdaSq ghz3State hφ₀ (1 / 1000) 5,
    hybridGMESolver_lambdaSq_le_one hψ hφ₀ (1 / 1000) 5,
    hybridGMESolver_iterations_le ghz3State ghz3InitialPerturbed (1 / 1000) (by decide)⟩

end GHZ3ContractionAndErrata

end Papers.arxiv_2511_11300
