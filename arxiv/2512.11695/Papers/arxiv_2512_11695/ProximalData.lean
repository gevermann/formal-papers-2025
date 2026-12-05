module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Bonomi, Francesco Banelli, Antonio
   Terpin, "Particle Image Velocimetry Refinement via Consensus ADMM for Active Fluid Control",
   arXiv:2512.11695 (v3), https://arxiv.org/abs/2512.11695. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11695.Basic
public import Papers.arxiv_2512_11695.ProximalScalar
public import PaperLib.Optimization.ADMM.Basic

import Mathlib.Analysis.Convex.Slope

/-!
# Distributed Data Terms and Consensus ADMM Local Update Decomposition

Inner-weighted distributed data-fidelity terms, consensus replication operators, coordinatewise
flow-field proximal maps (`l1DataProx`, `l2DataProx`, `huberDataProx`), exact coordinatewise
decomposition of the consensus ADMM `x`-update (including zero-weight outlier interpolation), and
a non-degenerate `2 × 2` consensus witness from *Particle Image Velocimetry Refinement via
Consensus ADMM for Active Fluid Control* (`arXiv:2512.11695v3`).

## Main declarations

- **Data-fidelity functionals**: `Papers.arxiv_2512_11695.dataTerm`,
  `Papers.arxiv_2512_11695.dataTermSum`, `Papers.arxiv_2512_11695.dataTerm_eq_l1`,
  `Papers.arxiv_2512_11695.dataTerm_eq_l2`, `Papers.arxiv_2512_11695.convexOn_dataTerm`,
  `Papers.arxiv_2512_11695.convexOn_dataTermSum`,
  `Papers.arxiv_2512_11695.exists_linear_lower_dataTerm`,
  `Papers.arxiv_2512_11695.exists_linear_lower_dataTermSum`.
- **Consensus ADMM `x`-subproblem decomposition**: `Papers.arxiv_2512_11695.consensusOp`,
  `Papers.arxiv_2512_11695.negConsensusMap`, `Papers.arxiv_2512_11695.l1DataProx`,
  `Papers.arxiv_2512_11695.l2DataProx`, `Papers.arxiv_2512_11695.huberDataProx`,
  `Papers.arxiv_2512_11695.isAdmmXMin_dataTermSum_iff`,
  `Papers.arxiv_2512_11695.isAdmmXMin_dataTermSum_scaled_iff`,
  `Papers.arxiv_2512_11695.isAdmmXMin_dataTermSum_l1_iff`,
  `Papers.arxiv_2512_11695.isAdmmXMin_dataTermSum_l2_iff`,
  `Papers.arxiv_2512_11695.isAdmmXMin_dataTermSum_huber_iff`,
  `Papers.arxiv_2512_11695.isAdmmXMin_dataTermSum_scaled_eq_of_weight_zero`.
- **Concrete `2 × 2` consensus witness**:
  `Papers.arxiv_2512_11695.consensus_admm_local_update_fin2_witness`.

## Source correspondence

Anchored to `sections/method.tex` and
`sections/appendix.tex` (`arXiv:2512.11695v3`):

- `sections/method.tex` (`\label{subsec:distributed_data_term}`,
  L104; `\label{eq:local-via-proximal}`, L118--126; L132): `dataTerm`, `dataTerm_eq_l1`,
  `dataTerm_eq_l2`, `isAdmmXMin_dataTermSum_iff`,
  `isAdmmXMin_dataTermSum_scaled_eq_of_weight_zero`.
- `sections/method.tex`: `consensusOp`, `negConsensusMap`,
  `isAdmmXMin_dataTermSum_scaled_iff`.
- `sections/appendix.tex` (`\label{appendix:other-losses}`, L1--36): `l1DataProx`, `l2DataProx`,
  `huberDataProx`, `isAdmmXMin_dataTermSum_l1_iff`, `isAdmmXMin_dataTermSum_l2_iff`,
  `isAdmmXMin_dataTermSum_huber_iff`.

## Formalization notes

In `arXiv:2512.11695v3`, `sections/method.tex` (L104, `eq:distributed_data_term`) defines the
inner-weighted data term `∑ ℓ, φ (w_{i,ℓ} * (u - uHat)_ℓ)`. Scalar loss definitions and repaired
closed-form scalar proximal updates live in `Papers/arxiv_2512_11695/ProximalScalar.lean`; this
module lifts them coordinatewise to `FlowField Ω` and multi-agent `ADMM.IsAdmmXMin`.
-/

public section

open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2512_11695

/-! ### Distributed data-fidelity functionals -/

section DataTerms

/-- Per-estimator distributed data term
`f_i(u) = ∑ ℓ : Fin 2 × Ω, φ (w ℓ * (u ℓ - uHat ℓ))` with confidence weights `w`, scalar loss `φ`,
and candidate flow field `uHat`. -/
noncomputable def dataTerm {Ω : Type*} [Fintype Ω] (w : Fin 2 × Ω → ℝ) (φ : ℝ → ℝ)
    (uHat u : FlowField Ω) : ℝ :=
  ∑ ℓ : Fin 2 × Ω, φ (w ℓ * (u ℓ - uHat ℓ))

/-- Definitional unfolding of `dataTerm`. -/
theorem dataTerm_def {Ω : Type*} [Fintype Ω] (w : Fin 2 × Ω → ℝ) (φ : ℝ → ℝ)
    (uHat u : FlowField Ω) :
    dataTerm w φ uHat u = ∑ ℓ : Fin 2 × Ω, φ (w ℓ * (u ℓ - uHat ℓ)) := by rfl

/-- Nonnegativity of `dataTerm` under nonnegative scalar loss `φ`. -/
theorem dataTerm_nonneg {Ω : Type*} [Fintype Ω] (w : Fin 2 × Ω → ℝ) {φ : ℝ → ℝ}
    (hφ : ∀ t, 0 ≤ φ t) (uHat u : FlowField Ω) :
    0 ≤ dataTerm w φ uHat u := by
  exact Finset.sum_nonneg fun _ℓ _ ↦ hφ _

/-- With `φ = abs` and `w ≥ 0`, `dataTerm w abs uHat u` equals the outer-weighted `ℓ₁` sum
`∑ ℓ, w ℓ * |u ℓ - uHat ℓ|`. -/
theorem dataTerm_eq_l1 {Ω : Type*} [Fintype Ω] {w : Fin 2 × Ω → ℝ}
    (hw : ∀ ℓ, 0 ≤ w ℓ) (uHat u : FlowField Ω) :
    dataTerm w abs uHat u = ∑ ℓ : Fin 2 × Ω, w ℓ * |u ℓ - uHat ℓ| := by
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (hw ℓ)]

/-- With `φ = sqLoss`, `dataTerm w sqLoss uHat u` equals the squared-weight `ℓ₂` sum
`∑ ℓ, w ℓ ^ 2 * (u ℓ - uHat ℓ) ^ 2`. -/
theorem dataTerm_eq_l2 {Ω : Type*} [Fintype Ω] (w : Fin 2 × Ω → ℝ) (uHat u : FlowField Ω) :
    dataTerm w sqLoss uHat u = ∑ ℓ : Fin 2 × Ω, w ℓ ^ 2 * (u ℓ - uHat ℓ) ^ 2 := by
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [sqLoss_def, mul_pow]

/-- Convexity of `dataTerm w φ uHat` on `FlowField Ω` when `φ` is convex on `ℝ`. -/
theorem convexOn_dataTerm {Ω : Type*} [Fintype Ω] (w : Fin 2 × Ω → ℝ) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (uHat : FlowField Ω) :
    ConvexOn ℝ Set.univ (fun u : FlowField Ω ↦ dataTerm w φ uHat u) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [dataTerm_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  have harg : w ℓ * ((a • u + b • v) ℓ - uHat ℓ) =
      a * (w ℓ * (u ℓ - uHat ℓ)) + b * (w ℓ * (v ℓ - uHat ℓ)) := by
    have hsm : (a • u + b • v) ℓ = a * u ℓ + b * v ℓ := rfl
    rw [hsm]
    calc w ℓ * (a * u ℓ + b * v ℓ - uHat ℓ)
        = w ℓ * (a * u ℓ + b * v ℓ - (a + b) * uHat ℓ) := by rw [hab, one_mul]
      _ = a * (w ℓ * (u ℓ - uHat ℓ)) + b * (w ℓ * (v ℓ - uHat ℓ)) := by ring
  have hconv := hφ.2 (Set.mem_univ (w ℓ * (u ℓ - uHat ℓ)))
    (Set.mem_univ (w ℓ * (v ℓ - uHat ℓ))) ha hb hab
  simp only [smul_eq_mul] at hconv
  rw [harg]
  exact hconv

/-- Continuity of `u ↦ dataTerm w φ uHat u` when `φ` is continuous. -/
theorem continuous_dataTerm {Ω : Type*} [Fintype Ω] (w : Fin 2 × Ω → ℝ) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (uHat : FlowField Ω) :
    Continuous (fun u : FlowField Ω ↦ dataTerm w φ uHat u) := by
  refine continuous_finsetSum _ fun ℓ _ ↦ ?_
  have hcoord : Continuous (fun u : FlowField Ω ↦ u ℓ) :=
    (continuous_apply ℓ).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 × Ω ↦ ℝ))
  exact hφ.comp (continuous_const.mul (hcoord.sub continuous_const))

private lemma exists_affine_le_of_convexOn_univ {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    ∃ m : ℝ, ∀ t : ℝ, φ 0 + m * t ≤ φ t := by
  let S : Set ℝ := {r : ℝ | ∃ x : ℝ, x < 0 ∧ r = (φ x - φ 0) / x}
  have hS_ne : S.Nonempty := ⟨(φ (-1) - φ 0) / (-1), -1, by norm_num, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨φ 1 - φ 0, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    have hs := hφ.secant_mono (Set.mem_univ 0) (Set.mem_univ x) (Set.mem_univ 1)
      hx.ne one_ne_zero (by linarith)
    simpa only [sub_zero, div_one] using hs
  refine ⟨sSup S, fun t ↦ ?_⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hmem : (φ t - φ 0) / t ∈ S := ⟨t, ht, rfl⟩
    have hle : (φ t - φ 0) / t ≤ sSup S := le_csSup hS_bdd hmem
    have hmul : sSup S * t ≤ ((φ t - φ 0) / t) * t := mul_le_mul_of_nonpos_right hle ht.le
    rw [div_mul_cancel₀ _ ht.ne] at hmul
    linarith
  · simp
  · have hle : sSup S ≤ (φ t - φ 0) / t := by
      refine csSup_le hS_ne ?_
      rintro r ⟨x, hx, rfl⟩
      have hs := hφ.secant_mono (Set.mem_univ 0) (Set.mem_univ x) (Set.mem_univ t)
        hx.ne ht.ne' (by linarith)
      simpa only [sub_zero] using hs
    have hmul : sSup S * t ≤ φ t - φ 0 := (le_div_iff₀ ht).mp hle
    linarith

/-- Global affine-norm lower bound on `dataTerm w φ uHat` for any globally convex scalar loss
`φ : ℝ → ℝ`. -/
theorem exists_linear_lower_dataTerm {Ω : Type*} [Fintype Ω] (w : Fin 2 × Ω → ℝ) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (uHat : FlowField Ω) :
    ∃ a b : ℝ, a ≤ 0 ∧ ∀ u : FlowField Ω, a * ‖u‖ + b ≤ dataTerm w φ uHat u := by
  obtain ⟨m, hm⟩ := exists_affine_le_of_convexOn_univ hφ
  refine ⟨-(∑ ℓ : Fin 2 × Ω, |w ℓ * m|),
    ∑ ℓ : Fin 2 × Ω, (φ 0 - w ℓ * m * uHat ℓ), ?_, fun u ↦ ?_⟩
  · exact neg_nonpos.mpr (Finset.sum_nonneg fun ℓ _ ↦ abs_nonneg _)
  · have hu_le : ∀ ℓ : Fin 2 × Ω, |u ℓ| ≤ ‖u‖ := fun ℓ ↦ by
      rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ ℓ)
    have hterm : ∀ ℓ : Fin 2 × Ω,
        -|w ℓ * m| * ‖u‖ + (φ 0 - w ℓ * m * uHat ℓ) ≤ φ (w ℓ * (u ℓ - uHat ℓ)) := fun ℓ ↦ by
      have haff := hm (w ℓ * (u ℓ - uHat ℓ))
      have hring : m * (w ℓ * (u ℓ - uHat ℓ)) = w ℓ * m * u ℓ - w ℓ * m * uHat ℓ := by ring
      rw [hring] at haff
      have habs : -|w ℓ * m| * ‖u‖ ≤ w ℓ * m * u ℓ := by
        have h1 : -|w ℓ * m| * |u ℓ| ≤ w ℓ * m * u ℓ := by
          rw [neg_mul, neg_le, ← abs_mul]
          exact neg_le_abs _
        have h2 : -|w ℓ * m| * ‖u‖ ≤ -|w ℓ * m| * |u ℓ| := by
          have hle := mul_le_mul_of_nonneg_left (hu_le ℓ) (abs_nonneg (w ℓ * m))
          linarith
        exact h2.trans h1
      linarith
    calc (-(∑ ℓ : Fin 2 × Ω, |w ℓ * m|)) * ‖u‖ +
          ∑ ℓ : Fin 2 × Ω, (φ 0 - w ℓ * m * uHat ℓ)
        = ∑ ℓ : Fin 2 × Ω, (-|w ℓ * m| * ‖u‖ + (φ 0 - w ℓ * m * uHat ℓ)) := by
          rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
      _ ≤ ∑ ℓ : Fin 2 × Ω, φ (w ℓ * (u ℓ - uHat ℓ)) := Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ
      _ = dataTerm w φ uHat u := rfl

/-- Total multi-agent distributed data term `∑ i : Fin N, dataTerm (w i) φ (uHat i) (x i)` over
`PiLp 2 (fun _ : Fin N ↦ FlowField Ω)`. -/
noncomputable def dataTermSum {N : ℕ} {Ω : Type*} [Fintype Ω]
    (w : Fin N → Fin 2 × Ω → ℝ) (φ : ℝ → ℝ) (uHat : Fin N → FlowField Ω)
    (x : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) : ℝ :=
  ∑ i : Fin N, dataTerm (w i) φ (uHat i) (x i)

/-- Definitional unfolding of `dataTermSum`. -/
theorem dataTermSum_def {N : ℕ} {Ω : Type*} [Fintype Ω]
    (w : Fin N → Fin 2 × Ω → ℝ) (φ : ℝ → ℝ) (uHat : Fin N → FlowField Ω)
    (x : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) :
    dataTermSum w φ uHat x = ∑ i : Fin N, dataTerm (w i) φ (uHat i) (x i) := by rfl

/-- Nonnegativity of `dataTermSum` under nonnegative scalar loss `φ`. -/
theorem dataTermSum_nonneg {N : ℕ} {Ω : Type*} [Fintype Ω]
    (w : Fin N → Fin 2 × Ω → ℝ) {φ : ℝ → ℝ} (hφ : ∀ t, 0 ≤ φ t)
    (uHat : Fin N → FlowField Ω) (x : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) :
    0 ≤ dataTermSum w φ uHat x := by
  exact Finset.sum_nonneg fun i _ ↦ dataTerm_nonneg (w i) hφ (uHat i) (x i)

/-- Global convexity of `dataTermSum w φ uHat` on `PiLp 2 (fun _ : Fin N ↦ FlowField Ω)`. -/
theorem convexOn_dataTermSum {N : ℕ} {Ω : Type*} [Fintype Ω]
    (w : Fin N → Fin 2 × Ω → ℝ) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (uHat : Fin N → FlowField Ω) :
    ConvexOn ℝ Set.univ (dataTermSum w φ uHat) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [dataTermSum_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hconv := (convexOn_dataTerm (w i) hφ (uHat i)).2 (Set.mem_univ (x i))
    (Set.mem_univ (y i)) ha hb hab
  simp only [PiLp.add_apply, PiLp.smul_apply]
  simpa only [smul_eq_mul] using hconv

/-- Continuity of `dataTermSum w φ uHat` when `φ` is continuous. -/
theorem continuous_dataTermSum {N : ℕ} {Ω : Type*} [Fintype Ω]
    (w : Fin N → Fin 2 × Ω → ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (uHat : Fin N → FlowField Ω) :
    Continuous (dataTermSum w φ uHat) := by
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have hproj : Continuous (fun x : PiLp 2 (fun _ : Fin N ↦ FlowField Ω) ↦ x i) :=
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin N ↦ FlowField Ω))
  exact (continuous_dataTerm (w i) hφ (uHat i)).comp hproj

/-- Global affine-norm lower bound on `dataTermSum w φ uHat` for any globally convex scalar loss
`φ : ℝ → ℝ`. -/
theorem exists_linear_lower_dataTermSum {N : ℕ} {Ω : Type*} [Fintype Ω]
    (w : Fin N → Fin 2 × Ω → ℝ) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (uHat : Fin N → FlowField Ω) :
    ∃ a b : ℝ, a ≤ 0 ∧ ∀ x : PiLp 2 (fun _ : Fin N ↦ FlowField Ω),
      a * ‖x‖ + b ≤ dataTermSum w φ uHat x := by
  choose a_i b_i ha_i hbd using fun i : Fin N ↦
    exists_linear_lower_dataTerm (w i) hφ (uHat i)
  refine ⟨∑ i : Fin N, a_i i, ∑ i : Fin N, b_i i,
    Finset.sum_nonpos fun i _ ↦ ha_i i, fun x ↦ ?_⟩
  have hnorm_le : ∀ i : Fin N, ‖x i‖ ≤ ‖x‖ := fun i ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ i)
  calc (∑ i : Fin N, a_i i) * ‖x‖ + ∑ i : Fin N, b_i i
      = ∑ i : Fin N, (a_i i * ‖x‖ + b_i i) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    _ ≤ ∑ i : Fin N, (a_i i * ‖x i‖ + b_i i) := Finset.sum_le_sum fun i _ ↦
        add_le_add (mul_le_mul_of_nonpos_left (hnorm_le i) (ha_i i)) le_rfl
    _ ≤ ∑ i : Fin N, dataTerm (w i) φ (uHat i) (x i) :=
        Finset.sum_le_sum fun i _ ↦ hbd i (x i)
    _ = dataTermSum w φ uHat x := rfl

end DataTerms

/-! ### Consensus operator and coordinatewise `ADMM.IsAdmmXMin` decomposition -/

section ConsensusADMMDecomposition

/-- Replication linear operator `z ↦ (z, ..., z)` from `FlowField Ω` into the `N`-fold `L²`
product space `PiLp 2 (fun _ : Fin N ↦ FlowField Ω)`. -/
noncomputable def consensusOp (N : ℕ) (Ω : Type*) :
    FlowField Ω →L[ℝ] PiLp 2 (fun _ : Fin N ↦ FlowField Ω) where
  toFun := fun z ↦ WithLp.toLp 2 (fun _ ↦ z)
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ FlowField Ω)).comp
    (continuous_pi fun _ ↦ continuous_id)

/-- Coordinate evaluation of `consensusOp`. -/
@[simp, grind =]
theorem consensusOp_apply {N : ℕ} {Ω : Type*} (z : FlowField Ω) (i : Fin N) :
    consensusOp N Ω z i = z := by rfl

/-- Negated consensus coupling operator `z ↦ (-z, ..., -z)` matching `A x + B z = 0` (`x_i = z`)
with `A = id` and `c = 0`. -/
noncomputable def negConsensusMap (N : ℕ) (Ω : Type*) [Fintype Ω] :
    FlowField Ω →L[ℝ] PiLp 2 (fun _ : Fin N ↦ FlowField Ω) :=
  -consensusOp N Ω

/-- Coordinate evaluation of `negConsensusMap`. -/
@[simp, grind =]
theorem negConsensusMap_apply {N : ℕ} {Ω : Type*} [Fintype Ω] (z : FlowField Ω) (i : Fin N) :
    negConsensusMap N Ω z i = -z := by rfl

/-- Flow-field `ℓ₁` proximal update applied coordinatewise on `Fin 2 × Ω`. -/
noncomputable def l1DataProx {Ω : Type*} (w : Fin 2 × Ω → ℝ) (ρ : ℝ)
    (uHat c : FlowField Ω) : FlowField Ω :=
  WithLp.toLp 2 (fun ℓ ↦ l1ProxScalar (w ℓ) ρ (uHat ℓ) (c ℓ))

/-- Definitional unfolding of `l1DataProx`. -/
theorem l1DataProx_def {Ω : Type*} (w : Fin 2 × Ω → ℝ) (ρ : ℝ) (uHat c : FlowField Ω) :
    l1DataProx w ρ uHat c = WithLp.toLp 2 (fun ℓ ↦ l1ProxScalar (w ℓ) ρ (uHat ℓ) (c ℓ)) := by
  rfl

/-- Coordinate evaluation of `l1DataProx`. -/
@[grind =]
theorem l1DataProx_apply {Ω : Type*} (w : Fin 2 × Ω → ℝ) (ρ : ℝ) (uHat c : FlowField Ω)
    (ℓ : Fin 2 × Ω) :
    l1DataProx w ρ uHat c ℓ = l1ProxScalar (w ℓ) ρ (uHat ℓ) (c ℓ) := by rfl

/-- Flow-field `ℓ₂` proximal update applied coordinatewise on `Fin 2 × Ω`. -/
noncomputable def l2DataProx {Ω : Type*} (w : Fin 2 × Ω → ℝ) (ρ : ℝ)
    (uHat c : FlowField Ω) : FlowField Ω :=
  WithLp.toLp 2 (fun ℓ ↦ l2ProxScalar (w ℓ) ρ (uHat ℓ) (c ℓ))

/-- Definitional unfolding of `l2DataProx`. -/
theorem l2DataProx_def {Ω : Type*} (w : Fin 2 × Ω → ℝ) (ρ : ℝ) (uHat c : FlowField Ω) :
    l2DataProx w ρ uHat c = WithLp.toLp 2 (fun ℓ ↦ l2ProxScalar (w ℓ) ρ (uHat ℓ) (c ℓ)) := by
  rfl

/-- Coordinate evaluation of `l2DataProx`. -/
@[grind =]
theorem l2DataProx_apply {Ω : Type*} (w : Fin 2 × Ω → ℝ) (ρ : ℝ) (uHat c : FlowField Ω)
    (ℓ : Fin 2 × Ω) :
    l2DataProx w ρ uHat c ℓ = l2ProxScalar (w ℓ) ρ (uHat ℓ) (c ℓ) := by rfl

/-- Flow-field Huber proximal update applied coordinatewise on `Fin 2 × Ω`. -/
noncomputable def huberDataProx {Ω : Type*} (w : Fin 2 × Ω → ℝ) (ρ δ : ℝ)
    (uHat c : FlowField Ω) : FlowField Ω :=
  WithLp.toLp 2 (fun ℓ ↦ huberProxScalar (w ℓ) ρ δ (uHat ℓ) (c ℓ))

/-- Definitional unfolding of `huberDataProx`. -/
theorem huberDataProx_def {Ω : Type*} (w : Fin 2 × Ω → ℝ) (ρ δ : ℝ) (uHat c : FlowField Ω) :
    huberDataProx w ρ δ uHat c =
      WithLp.toLp 2 (fun ℓ ↦ huberProxScalar (w ℓ) ρ δ (uHat ℓ) (c ℓ)) := by rfl

/-- Coordinate evaluation of `huberDataProx`. -/
@[grind =]
theorem huberDataProx_apply {Ω : Type*} (w : Fin 2 × Ω → ℝ) (ρ δ : ℝ) (uHat c : FlowField Ω)
    (ℓ : Fin 2 × Ω) :
    huberDataProx w ρ δ uHat c ℓ = huberProxScalar (w ℓ) ρ δ (uHat ℓ) (c ℓ) := by rfl

private lemma admmXObj_dataTermSum_eq {N : ℕ} {Ω : Type*} [Fintype Ω]
    (w : Fin N → Fin 2 × Ω → ℝ) (φ : ℝ → ℝ) (uHat : Fin N → FlowField Ω)
    {ρ : ℝ} (hρ : ρ ≠ 0) (z : FlowField Ω)
    (lam y : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) :
    dataTermSum w φ uHat y +
        ⟪lam, (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ FlowField Ω))) y⟫_ℝ +
        (ρ / 2) *
          ‖(ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ FlowField Ω))) y +
            negConsensusMap N Ω z - 0‖ ^ 2 =
      ∑ i : Fin N, ∑ ℓ : Fin 2 × Ω,
          (φ (w i ℓ * (y i ℓ - uHat i ℓ)) + (ρ / 2) * (y i ℓ - (z ℓ - lam i ℓ / ρ)) ^ 2) +
        ∑ i : Fin N, ∑ ℓ : Fin 2 × Ω,
          (lam i ℓ * z ℓ - lam i ℓ ^ 2 / (2 * ρ)) := by
  simp only [ContinuousLinearMap.id_apply, sub_zero, dataTermSum_def, dataTerm_def,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [PiLp.norm_sq_eq_of_L2]
  have hnorm : ∀ i : Fin N,
      ‖(y + negConsensusMap N Ω z) i‖ ^ 2 = ∑ ℓ : Fin 2 × Ω, (y i ℓ - z ℓ) ^ 2 := fun i ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, PiLp.add_apply, negConsensusMap_apply, sub_eq_add_neg]
    rfl
  simp_rw [hnorm]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
  field_simp [hρ]
  ring

/-- **Coordinatewise decomposition of the consensus ADMM `x`-subproblem**: for any scalar loss
`φ : ℝ → ℝ`, `0 < ρ`, and unscaled dual `lam`, `ADMM.IsAdmmXMin` decouples into `2 * |Ω| * N`
independent scalar proximal problems centered at `z ℓ - lam i ℓ / ρ`. -/
theorem isAdmmXMin_dataTermSum_iff {N : ℕ} {Ω : Type*} [Fintype Ω]
    (w : Fin N → Fin 2 × Ω → ℝ) (φ : ℝ → ℝ) (uHat : Fin N → FlowField Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (z : FlowField Ω)
    (lam x : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) :
    ADMM.IsAdmmXMin (dataTermSum w φ uHat)
        (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ FlowField Ω)))
        (negConsensusMap N Ω) 0 ρ z lam x ↔
      ∀ (i : Fin N) (ℓ : Fin 2 × Ω) (t : ℝ),
        φ (w i ℓ * (x i ℓ - uHat i ℓ)) + (ρ / 2) * (x i ℓ - (z ℓ - lam i ℓ / ρ)) ^ 2 ≤
          φ (w i ℓ * (t - uHat i ℓ)) + (ρ / 2) * (t - (z ℓ - lam i ℓ / ρ)) ^ 2 := by
  rw [ADMM.isAdmmXMin_iff]
  constructor
  · intro hmin i₀ ℓ₀ t
    classical
    let y : PiLp 2 (fun _ : Fin N ↦ FlowField Ω) :=
      WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun ℓ ↦ if i = i₀ ∧ ℓ = ℓ₀ then t else x i ℓ
    have hxy := hmin y
    rw [admmXObj_dataTermSum_eq w φ uHat hρ.ne' z lam x,
      admmXObj_dataTermSum_eq w φ uHat hρ.ne' z lam y] at hxy
    have hsum :
        ∑ i : Fin N, ∑ ℓ : Fin 2 × Ω,
            (φ (w i ℓ * (x i ℓ - uHat i ℓ)) + (ρ / 2) * (x i ℓ - (z ℓ - lam i ℓ / ρ)) ^ 2) ≤
          ∑ i : Fin N, ∑ ℓ : Fin 2 × Ω,
            (φ (w i ℓ * (y i ℓ - uHat i ℓ)) + (ρ / 2) * (y i ℓ - (z ℓ - lam i ℓ / ρ)) ^ 2) := by
      linarith
    have hi_split : ∀ (u : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)),
        (∑ i : Fin N, ∑ ℓ : Fin 2 × Ω,
          (φ (w i ℓ * (u i ℓ - uHat i ℓ)) + (ρ / 2) * (u i ℓ - (z ℓ - lam i ℓ / ρ)) ^ 2)) =
        (φ (w i₀ ℓ₀ * (u i₀ ℓ₀ - uHat i₀ ℓ₀)) +
          (ρ / 2) * (u i₀ ℓ₀ - (z ℓ₀ - lam i₀ ℓ₀ / ρ)) ^ 2) +
        ((∑ ℓ ∈ Finset.univ.erase ℓ₀,
          (φ (w i₀ ℓ * (u i₀ ℓ - uHat i₀ ℓ)) + (ρ / 2) * (u i₀ ℓ - (z ℓ - lam i₀ ℓ / ρ)) ^ 2)) +
        ∑ i ∈ Finset.univ.erase i₀, ∑ ℓ : Fin 2 × Ω,
          (φ (w i ℓ * (u i ℓ - uHat i ℓ)) + (ρ / 2) * (u i ℓ - (z ℓ - lam i ℓ / ρ)) ^ 2)) :=
      fun u ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ₀), add_assoc]
    rw [hi_split x, hi_split y] at hsum
    have hrest1 :
        ∑ ℓ ∈ Finset.univ.erase ℓ₀,
          (φ (w i₀ ℓ * (y i₀ ℓ - uHat i₀ ℓ)) + (ρ / 2) * (y i₀ ℓ - (z ℓ - lam i₀ ℓ / ρ)) ^ 2) =
        ∑ ℓ ∈ Finset.univ.erase ℓ₀,
          (φ (w i₀ ℓ * (x i₀ ℓ - uHat i₀ ℓ)) + (ρ / 2) * (x i₀ ℓ - (z ℓ - lam i₀ ℓ / ρ)) ^ 2) := by
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hne : ℓ ≠ ℓ₀ := (Finset.mem_erase.mp hℓ).1
      have hyℓ : y i₀ ℓ = x i₀ ℓ := by simp [y, hne]
      rw [hyℓ]
    have hrest2 :
        ∑ i ∈ Finset.univ.erase i₀, ∑ ℓ : Fin 2 × Ω,
          (φ (w i ℓ * (y i ℓ - uHat i ℓ)) + (ρ / 2) * (y i ℓ - (z ℓ - lam i ℓ / ρ)) ^ 2) =
        ∑ i ∈ Finset.univ.erase i₀, ∑ ℓ : Fin 2 × Ω,
          (φ (w i ℓ * (x i ℓ - uHat i ℓ)) + (ρ / 2) * (x i ℓ - (z ℓ - lam i ℓ / ρ)) ^ 2) := by
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hyi : y i ℓ = x i ℓ := by simp [y, hne]
      rw [hyi]
    have hy0 : y i₀ ℓ₀ = t := by simp [y]
    rw [hrest1, hrest2, hy0] at hsum
    linarith
  · intro hpt y
    rw [admmXObj_dataTermSum_eq w φ uHat hρ.ne' z lam x,
      admmXObj_dataTermSum_eq w φ uHat hρ.ne' z lam y]
    exact add_le_add (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun ℓ _ ↦
      hpt i ℓ (y i ℓ)) le_rfl

/-- Scaled-dual coordinate identity `z ℓ - (ρ • d) i ℓ / ρ = z ℓ - d i ℓ` (`ρ ≠ 0`). -/
theorem sub_smul_div_self {N : ℕ} {Ω : Type*} {ρ : ℝ} (hρ : ρ ≠ 0) (z : FlowField Ω)
    (d : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) (i : Fin N) (ℓ : Fin 2 × Ω) :
    z ℓ - (ρ • d) i ℓ / ρ = z ℓ - d i ℓ := by
  have hsm : (ρ • d) i ℓ = ρ * d i ℓ := rfl
  rw [hsm, mul_div_cancel_left₀ _ hρ]

/-- Scaled-dual flow-field identity `z - ρ⁻¹ • (ρ • d) i = z - d i` (`ρ ≠ 0`). -/
theorem sub_inv_smul_smul {N : ℕ} {Ω : Type*} {ρ : ℝ} (hρ : ρ ≠ 0) (z : FlowField Ω)
    (d : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) (i : Fin N) :
    z - ρ⁻¹ • (ρ • d) i = z - d i := by
  have hsm : (ρ • d) i = ρ • d i := rfl
  rw [hsm, smul_smul, inv_mul_cancel₀ hρ, one_smul]

/-- Scaled-dual (`lam = ρ • d`) coordinatewise decomposition of the consensus ADMM `x`-subproblem.
-/
theorem isAdmmXMin_dataTermSum_scaled_iff {N : ℕ} {Ω : Type*} [Fintype Ω]
    (w : Fin N → Fin 2 × Ω → ℝ) (φ : ℝ → ℝ) (uHat : Fin N → FlowField Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (z : FlowField Ω)
    (d x : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) :
    ADMM.IsAdmmXMin (dataTermSum w φ uHat)
        (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ FlowField Ω)))
        (negConsensusMap N Ω) 0 ρ z (ρ • d) x ↔
      ∀ (i : Fin N) (ℓ : Fin 2 × Ω) (t : ℝ),
        φ (w i ℓ * (x i ℓ - uHat i ℓ)) + (ρ / 2) * (x i ℓ - (z ℓ - d i ℓ)) ^ 2 ≤
          φ (w i ℓ * (t - uHat i ℓ)) + (ρ / 2) * (t - (z ℓ - d i ℓ)) ^ 2 := by
  rw [isAdmmXMin_dataTermSum_iff w φ uHat hρ z (ρ • d) x]
  simp only [sub_smul_div_self hρ.ne']

/-- Closed-form characterization of `ADMM.IsAdmmXMin` for the `ℓ₁` data term (`w ≥ 0`, `ρ > 0`).
-/
theorem isAdmmXMin_dataTermSum_l1_iff {N : ℕ} {Ω : Type*} [Fintype Ω]
    {w : Fin N → Fin 2 × Ω → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ) (uHat : Fin N → FlowField Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (z : FlowField Ω)
    (lam x : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) :
    ADMM.IsAdmmXMin (dataTermSum w abs uHat)
        (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ FlowField Ω)))
        (negConsensusMap N Ω) 0 ρ z lam x ↔
      ∀ i : Fin N, x i = l1DataProx (w i) ρ (uHat i) (z - ρ⁻¹ • lam i) := by
  rw [isAdmmXMin_dataTermSum_iff w abs uHat hρ z lam x]
  refine ⟨fun h i ↦ ?_, fun h i ℓ s ↦ ?_⟩
  · ext ℓ
    rw [l1DataProx_apply]
    have hc : (z - ρ⁻¹ • lam i) ℓ = z ℓ - lam i ℓ / ρ := by
      simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hc]
    exact (isMin_l1ProxScalar_iff (hw i ℓ) hρ (uHat i ℓ) (z ℓ - lam i ℓ / ρ) (x i ℓ)).mp
      (h i ℓ)
  · have hxi := congr_arg (fun f : FlowField Ω ↦ f ℓ) (h i)
    rw [l1DataProx_apply] at hxi
    have hc : (z - ρ⁻¹ • lam i) ℓ = z ℓ - lam i ℓ / ρ := by
      simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hc] at hxi
    exact ((isMin_l1ProxScalar_iff (hw i ℓ) hρ (uHat i ℓ) (z ℓ - lam i ℓ / ρ) (x i ℓ)).mpr
      hxi) s

/-- Scaled-dual closed-form characterization of `ADMM.IsAdmmXMin` for the `ℓ₁` data term (`w ≥ 0`,
`ρ > 0`). -/
theorem isAdmmXMin_dataTermSum_l1_scaled_iff {N : ℕ} {Ω : Type*} [Fintype Ω]
    {w : Fin N → Fin 2 × Ω → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ) (uHat : Fin N → FlowField Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (z : FlowField Ω)
    (d x : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) :
    ADMM.IsAdmmXMin (dataTermSum w abs uHat)
        (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ FlowField Ω)))
        (negConsensusMap N Ω) 0 ρ z (ρ • d) x ↔
      ∀ i : Fin N, x i = l1DataProx (w i) ρ (uHat i) (z - d i) := by
  rw [isAdmmXMin_dataTermSum_l1_iff hw uHat hρ z (ρ • d) x]
  simp only [sub_inv_smul_smul hρ.ne']

/-- Existence and uniqueness of the consensus ADMM `x`-subproblem minimizer for the `ℓ₁` data
term (`w ≥ 0`, `ρ > 0`). -/
theorem existsUnique_isAdmmXMin_dataTermSum_l1 {N : ℕ} {Ω : Type*} [Fintype Ω]
    {w : Fin N → Fin 2 × Ω → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ) (uHat : Fin N → FlowField Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (z : FlowField Ω)
    (lam : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) :
    ∃! x : PiLp 2 (fun _ : Fin N ↦ FlowField Ω),
      ADMM.IsAdmmXMin (dataTermSum w abs uHat)
        (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ FlowField Ω)))
        (negConsensusMap N Ω) 0 ρ z lam x := by
  refine ⟨WithLp.toLp 2 (fun i ↦ l1DataProx (w i) ρ (uHat i) (z - ρ⁻¹ • lam i)), ?_, ?_⟩
  · exact (isAdmmXMin_dataTermSum_l1_iff hw uHat hρ z lam _).mpr fun _ ↦ rfl
  · intro x hx
    exact PiLp.ext fun i ↦ (isAdmmXMin_dataTermSum_l1_iff hw uHat hρ z lam x).mp hx i

/-- Closed-form characterization of `ADMM.IsAdmmXMin` for the `ℓ₂` data term (`w ≥ 0`, `ρ > 0`).
-/
theorem isAdmmXMin_dataTermSum_l2_iff {N : ℕ} {Ω : Type*} [Fintype Ω]
    {w : Fin N → Fin 2 × Ω → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ) (uHat : Fin N → FlowField Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (z : FlowField Ω)
    (lam x : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) :
    ADMM.IsAdmmXMin (dataTermSum w sqLoss uHat)
        (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ FlowField Ω)))
        (negConsensusMap N Ω) 0 ρ z lam x ↔
      ∀ i : Fin N, x i = l2DataProx (w i) ρ (uHat i) (z - ρ⁻¹ • lam i) := by
  rw [isAdmmXMin_dataTermSum_iff w sqLoss uHat hρ z lam x]
  refine ⟨fun h i ↦ ?_, fun h i ℓ s ↦ ?_⟩
  · ext ℓ
    rw [l2DataProx_apply]
    have hc : (z - ρ⁻¹ • lam i) ℓ = z ℓ - lam i ℓ / ρ := by
      simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hc]
    exact (isMin_l2ProxScalar_iff (hw i ℓ) hρ (uHat i ℓ) (z ℓ - lam i ℓ / ρ) (x i ℓ)).mp
      (h i ℓ)
  · have hxi := congr_arg (fun f : FlowField Ω ↦ f ℓ) (h i)
    rw [l2DataProx_apply] at hxi
    have hc : (z - ρ⁻¹ • lam i) ℓ = z ℓ - lam i ℓ / ρ := by
      simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hc] at hxi
    exact ((isMin_l2ProxScalar_iff (hw i ℓ) hρ (uHat i ℓ) (z ℓ - lam i ℓ / ρ) (x i ℓ)).mpr
      hxi) s

/-- Scaled-dual closed-form characterization of `ADMM.IsAdmmXMin` for the `ℓ₂` data term (`w ≥ 0`,
`ρ > 0`). -/
theorem isAdmmXMin_dataTermSum_l2_scaled_iff {N : ℕ} {Ω : Type*} [Fintype Ω]
    {w : Fin N → Fin 2 × Ω → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ) (uHat : Fin N → FlowField Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (z : FlowField Ω)
    (d x : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) :
    ADMM.IsAdmmXMin (dataTermSum w sqLoss uHat)
        (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ FlowField Ω)))
        (negConsensusMap N Ω) 0 ρ z (ρ • d) x ↔
      ∀ i : Fin N, x i = l2DataProx (w i) ρ (uHat i) (z - d i) := by
  rw [isAdmmXMin_dataTermSum_l2_iff hw uHat hρ z (ρ • d) x]
  simp only [sub_inv_smul_smul hρ.ne']

/-- Existence and uniqueness of the consensus ADMM `x`-subproblem minimizer for the `ℓ₂` data
term (`w ≥ 0`, `ρ > 0`). -/
theorem existsUnique_isAdmmXMin_dataTermSum_l2 {N : ℕ} {Ω : Type*} [Fintype Ω]
    {w : Fin N → Fin 2 × Ω → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ) (uHat : Fin N → FlowField Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (z : FlowField Ω)
    (lam : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) :
    ∃! x : PiLp 2 (fun _ : Fin N ↦ FlowField Ω),
      ADMM.IsAdmmXMin (dataTermSum w sqLoss uHat)
        (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ FlowField Ω)))
        (negConsensusMap N Ω) 0 ρ z lam x := by
  refine ⟨WithLp.toLp 2 (fun i ↦ l2DataProx (w i) ρ (uHat i) (z - ρ⁻¹ • lam i)), ?_, ?_⟩
  · exact (isAdmmXMin_dataTermSum_l2_iff hw uHat hρ z lam _).mpr fun _ ↦ rfl
  · intro x hx
    exact PiLp.ext fun i ↦ (isAdmmXMin_dataTermSum_l2_iff hw uHat hρ z lam x).mp hx i

/-- Closed-form characterization of `ADMM.IsAdmmXMin` for the Huber data term (`w ≥ 0`, `ρ > 0`,
`δ ≥ 0`). -/
theorem isAdmmXMin_dataTermSum_huber_iff {N : ℕ} {Ω : Type*} [Fintype Ω]
    {w : Fin N → Fin 2 × Ω → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ) (uHat : Fin N → FlowField Ω)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 ≤ δ) (z : FlowField Ω)
    (lam x : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) :
    ADMM.IsAdmmXMin (dataTermSum w (Optimization.huber δ) uHat)
        (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ FlowField Ω)))
        (negConsensusMap N Ω) 0 ρ z lam x ↔
      ∀ i : Fin N, x i = huberDataProx (w i) ρ δ (uHat i) (z - ρ⁻¹ • lam i) := by
  rw [isAdmmXMin_dataTermSum_iff w (Optimization.huber δ) uHat hρ z lam x]
  refine ⟨fun h i ↦ ?_, fun h i ℓ s ↦ ?_⟩
  · ext ℓ
    rw [huberDataProx_apply]
    have hc : (z - ρ⁻¹ • lam i) ℓ = z ℓ - lam i ℓ / ρ := by
      simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hc]
    exact (isMin_huberProxScalar_iff (hw i ℓ) hρ hδ (uHat i ℓ) (z ℓ - lam i ℓ / ρ) (x i ℓ)).mp
      (h i ℓ)
  · have hxi := congr_arg (fun f : FlowField Ω ↦ f ℓ) (h i)
    rw [huberDataProx_apply] at hxi
    have hc : (z - ρ⁻¹ • lam i) ℓ = z ℓ - lam i ℓ / ρ := by
      simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hc] at hxi
    exact ((isMin_huberProxScalar_iff (hw i ℓ) hρ hδ (uHat i ℓ) (z ℓ - lam i ℓ / ρ)
      (x i ℓ)).mpr hxi) s

/-- Scaled-dual closed-form characterization of `ADMM.IsAdmmXMin` for the Huber data term
(`w ≥ 0`, `ρ > 0`, `δ ≥ 0`). -/
theorem isAdmmXMin_dataTermSum_huber_scaled_iff {N : ℕ} {Ω : Type*} [Fintype Ω]
    {w : Fin N → Fin 2 × Ω → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ) (uHat : Fin N → FlowField Ω)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 ≤ δ) (z : FlowField Ω)
    (d x : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) :
    ADMM.IsAdmmXMin (dataTermSum w (Optimization.huber δ) uHat)
        (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ FlowField Ω)))
        (negConsensusMap N Ω) 0 ρ z (ρ • d) x ↔
      ∀ i : Fin N, x i = huberDataProx (w i) ρ δ (uHat i) (z - d i) := by
  rw [isAdmmXMin_dataTermSum_huber_iff hw uHat hρ hδ z (ρ • d) x]
  simp only [sub_inv_smul_smul hρ.ne']

/-- Existence and uniqueness of the consensus ADMM `x`-subproblem minimizer for the Huber data
term (`w ≥ 0`, `ρ > 0`, `δ ≥ 0`). -/
theorem existsUnique_isAdmmXMin_dataTermSum_huber {N : ℕ} {Ω : Type*} [Fintype Ω]
    {w : Fin N → Fin 2 × Ω → ℝ} (hw : ∀ i ℓ, 0 ≤ w i ℓ) (uHat : Fin N → FlowField Ω)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 ≤ δ) (z : FlowField Ω)
    (lam : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)) :
    ∃! x : PiLp 2 (fun _ : Fin N ↦ FlowField Ω),
      ADMM.IsAdmmXMin (dataTermSum w (Optimization.huber δ) uHat)
        (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ FlowField Ω)))
        (negConsensusMap N Ω) 0 ρ z lam x := by
  refine ⟨WithLp.toLp 2 (fun i ↦ huberDataProx (w i) ρ δ (uHat i) (z - ρ⁻¹ • lam i)), ?_, ?_⟩
  · exact (isAdmmXMin_dataTermSum_huber_iff hw uHat hρ hδ z lam _).mpr fun _ ↦ rfl
  · intro x hx
    exact PiLp.ext fun i ↦ (isAdmmXMin_dataTermSum_huber_iff hw uHat hρ hδ z lam x).mp hx i

/-- **Outlier-rejection interpolation (general unscaled form)**: for any scalar loss `φ : ℝ → ℝ`
and `0 < ρ`, whenever an estimate coordinate is rejected by setting `w i ℓ = 0`, any ADMM
`x`-minimizer ignores `uHat i ℓ` and sets `x i ℓ = z ℓ - lam i ℓ / ρ`. -/
theorem isAdmmXMin_dataTermSum_eq_of_weight_zero {N : ℕ} {Ω : Type*} [Fintype Ω]
    {w : Fin N → Fin 2 × Ω → ℝ} {φ : ℝ → ℝ} {uHat : Fin N → FlowField Ω}
    {ρ : ℝ} (hρ : 0 < ρ) {z : FlowField Ω} {lam x : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)}
    (hmin : ADMM.IsAdmmXMin (dataTermSum w φ uHat)
        (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ FlowField Ω)))
        (negConsensusMap N Ω) 0 ρ z lam x)
    {i : Fin N} {ℓ : Fin 2 × Ω} (hw0 : w i ℓ = 0) :
    x i ℓ = z ℓ - lam i ℓ / ρ := by
  have hpt := (isAdmmXMin_dataTermSum_iff w φ uHat hρ z lam x).mp hmin i ℓ (z ℓ - lam i ℓ / ρ)
  rw [hw0] at hpt
  simp only [zero_mul, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] at hpt
  have hnonpos : (ρ / 2) * (x i ℓ - (z ℓ - lam i ℓ / ρ)) ^ 2 ≤ 0 := by linarith
  have hsq : (x i ℓ - (z ℓ - lam i ℓ / ρ)) ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hnonpos (half_pos hρ)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- **Outlier-rejection interpolation (scaled dual `lam = ρ • d`)**: whenever `w i ℓ = 0` and
`0 < ρ`, any ADMM `x`-minimizer interpolates strictly from consensus and dual state via
`x i ℓ = z ℓ - d i ℓ`. -/
theorem isAdmmXMin_dataTermSum_scaled_eq_of_weight_zero {N : ℕ} {Ω : Type*} [Fintype Ω]
    {w : Fin N → Fin 2 × Ω → ℝ} {φ : ℝ → ℝ} {uHat : Fin N → FlowField Ω}
    {ρ : ℝ} (hρ : 0 < ρ) {z : FlowField Ω} {d x : PiLp 2 (fun _ : Fin N ↦ FlowField Ω)}
    (hmin : ADMM.IsAdmmXMin (dataTermSum w φ uHat)
        (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ FlowField Ω)))
        (negConsensusMap N Ω) 0 ρ z (ρ • d) x)
    {i : Fin N} {ℓ : Fin 2 × Ω} (hw0 : w i ℓ = 0) :
    x i ℓ = z ℓ - d i ℓ := by
  simpa only [sub_smul_div_self hρ.ne'] using
    isAdmmXMin_dataTermSum_eq_of_weight_zero hρ hmin hw0

end ConsensusADMMDecomposition

/-! ### Non-degenerate `2 × 2` consensus witness -/

section Witnesses

/-- Non-degenerate `2 × 2` (`Ω = Fin 2 × Fin 2`, `N = 2` estimators) consensus ADMM local-update
witness exercising `l1ProxScalar`, `l2ProxScalar`, and `huberProxScalar` simultaneously across
active positive weights (`w > 0`) and rejected zero-weight outlier entries (`w = 0`). -/
theorem consensus_admm_local_update_fin2_witness :
    let Ω := Fin 2 × Fin 2
    let w : Fin 2 → Fin 2 × Ω → ℝ := fun i ℓ ↦
      if i = 0 then (if ℓ.2 = (1, 0) then 0 else 4)
      else (if ℓ.2 = (1, 1) then 0 else 2)
    let uHat : Fin 2 → FlowField Ω := fun i ↦
      if i = 0 then flowFieldMk (fun p ↦ if p.1 = 0 then 0 else 5) (fun _ ↦ 1)
      else flowFieldMk (fun p ↦ if p.2 = 0 then 1 else -3) (fun _ ↦ 2)
    let z : FlowField Ω := flowFieldMk (fun p ↦ (p.1 : ℝ) + 4) (fun p ↦ (p.2 : ℝ) + 1)
    let d : PiLp 2 (fun _ : Fin 2 ↦ FlowField Ω) :=
      WithLp.toLp 2 fun i ↦
        if i = 0 then flowFieldMk (fun _ ↦ 1) (fun _ ↦ -1)
        else flowFieldMk (fun _ ↦ -2) (fun _ ↦ 0)
    let ρ : ℝ := 2
    let δ : ℝ := 1
    let xL1 : PiLp 2 (fun _ : Fin 2 ↦ FlowField Ω) :=
      WithLp.toLp 2 fun i ↦ l1DataProx (w i) ρ (uHat i) (z - d i)
    let xL2 : PiLp 2 (fun _ : Fin 2 ↦ FlowField Ω) :=
      WithLp.toLp 2 fun i ↦ l2DataProx (w i) ρ (uHat i) (z - d i)
    let xHuber : PiLp 2 (fun _ : Fin 2 ↦ FlowField Ω) :=
      WithLp.toLp 2 fun i ↦ huberDataProx (w i) ρ δ (uHat i) (z - d i)
    uHat 0 ≠ uHat 1 ∧
      ADMM.IsAdmmXMin (dataTermSum w abs uHat)
        (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin 2 ↦ FlowField Ω)))
        (negConsensusMap 2 Ω) 0 ρ z (ρ • d) xL1 ∧
      ADMM.IsAdmmXMin (dataTermSum w sqLoss uHat)
        (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin 2 ↦ FlowField Ω)))
        (negConsensusMap 2 Ω) 0 ρ z (ρ • d) xL2 ∧
      ADMM.IsAdmmXMin (dataTermSum w (Optimization.huber δ) uHat)
        (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin 2 ↦ FlowField Ω)))
        (negConsensusMap 2 Ω) 0 ρ z (ρ • d) xHuber ∧
      (xL1 0 (0, (0, 0)) = 1 ∧ xL2 0 (0, (0, 0)) = 3 / 17 ∧ xHuber 0 (0, (0, 0)) = 1) ∧
      (xL1 0 (0, (1, 0)) = 4 ∧ xL2 0 (0, (1, 0)) = 4 ∧ xHuber 0 (0, (1, 0)) = 4) ∧
      (xL1 1 (1, (1, 1)) = 2 ∧ xL2 1 (1, (1, 1)) = 2 ∧ xHuber 1 (1, (1, 1)) = 2) := by
  intro Ω w uHat z d ρ δ xL1 xL2 xHuber
  have hw_nonneg : ∀ i ℓ, 0 ≤ w i ℓ := fun i ℓ ↦ by
    dsimp only [w]
    split_ifs <;> norm_num
  have hρ_pos : 0 < ρ := by norm_num [ρ]
  have hδ_nonneg : 0 ≤ δ := by norm_num [δ]
  have hne : uHat 0 ≠ uHat 1 := by
    intro h
    have h0 := congr_arg (fun f : FlowField Ω ↦ f (0, (0, 0))) h
    norm_num [uHat, flowFieldMk_zero] at h0
  have hL1 : ADMM.IsAdmmXMin (dataTermSum w abs uHat)
      (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin 2 ↦ FlowField Ω)))
      (negConsensusMap 2 Ω) 0 ρ z (ρ • d) xL1 :=
    (isAdmmXMin_dataTermSum_l1_scaled_iff hw_nonneg uHat hρ_pos z d xL1).mpr fun _ ↦ rfl
  have hL2 : ADMM.IsAdmmXMin (dataTermSum w sqLoss uHat)
      (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin 2 ↦ FlowField Ω)))
      (negConsensusMap 2 Ω) 0 ρ z (ρ • d) xL2 :=
    (isAdmmXMin_dataTermSum_l2_scaled_iff hw_nonneg uHat hρ_pos z d xL2).mpr fun _ ↦ rfl
  have hHuber : ADMM.IsAdmmXMin (dataTermSum w (Optimization.huber δ) uHat)
      (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin 2 ↦ FlowField Ω)))
      (negConsensusMap 2 Ω) 0 ρ z (ρ • d) xHuber :=
    (isAdmmXMin_dataTermSum_huber_scaled_iff hw_nonneg uHat hρ_pos hδ_nonneg z d xHuber).mpr
      fun _ ↦ rfl
  have hw00 : w 0 (0, (0, 0)) = 4 := by
    have hne0 : ((0 : Fin 2), (0 : Fin 2)) ≠ (1, 0) := by decide
    simp [w, hne0]
  have hu00 : uHat 0 (0, (0, 0)) = 0 := by simp [uHat, flowFieldMk_zero]
  have hzd00 : (z - d 0) (0, (0, 0)) = 3 := by
    simp only [PiLp.sub_apply, z, d, flowFieldMk_zero]
    norm_num
  refine ⟨hne, hL1, hL2, hHuber, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp only [xL1, l1DataProx_apply, l1ProxScalar_def, hw00, hu00, hzd00, ρ]
      rw [show (4 : ℝ) / 2 = 2 by norm_num, sub_zero, Real.softThreshold_of_ge (by norm_num)
        (by norm_num)]
      norm_num
    · simp only [xL2, l2DataProx_apply, l2ProxScalar_def, hw00, hu00, hzd00, ρ]
      norm_num
    · simp only [xHuber, huberDataProx_apply, huberProxScalar_def, hw00, hu00, hzd00, ρ, δ]
      norm_num
  · have hw0 : w 0 (0, (1, 0)) = 0 := by simp [w]
    have hzd : z (0, (1, 0)) - d 0 (0, (1, 0)) = 4 := by
      simp [z, d, flowFieldMk_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [isAdmmXMin_dataTermSum_scaled_eq_of_weight_zero hρ_pos hL1 hw0, hzd]
    · rw [isAdmmXMin_dataTermSum_scaled_eq_of_weight_zero hρ_pos hL2 hw0, hzd]
    · rw [isAdmmXMin_dataTermSum_scaled_eq_of_weight_zero hρ_pos hHuber hw0, hzd]
  · have hw0 : w 1 (1, (1, 1)) = 0 := by simp [w]
    have hzd : z (1, (1, 1)) - d 1 (1, (1, 1)) = 2 := by
      simp [z, d, flowFieldMk_one]
      norm_num
    refine ⟨?_, ?_, ?_⟩
    · rw [isAdmmXMin_dataTermSum_scaled_eq_of_weight_zero hρ_pos hL1 hw0, hzd]
    · rw [isAdmmXMin_dataTermSum_scaled_eq_of_weight_zero hρ_pos hL2 hw0, hzd]
    · rw [isAdmmXMin_dataTermSum_scaled_eq_of_weight_zero hρ_pos hHuber hw0, hzd]

end Witnesses

end Papers.arxiv_2512_11695
