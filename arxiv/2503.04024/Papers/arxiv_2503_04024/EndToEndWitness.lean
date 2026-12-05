module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Charles, Deep Ray, Yue Yu, Joost
   Prins, Hugo Melchers, Michael R. A. Abdelmalik, Jeffrey Cochran, Assad A. Oberai, Thomas J.
   R. Hughes, Mats G. Larson, "An optimal Petrov-Galerkin framework for operator networks",
   arXiv:2503.04024, https://arxiv.org/abs/2503.04024. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2503_04024.BenchmarkPDEs
public import Papers.arxiv_2503_04024.PGVarMiON
public import Papers.arxiv_2503_04024.VariationalPG
public import TauCeti.Analysis.Sobolev.W1p.ChainRule

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Analysis.Sobolev.W1p.Multiplication

/-!
# End-to-End Multi-Mode PDE, Operator-Network, and Quadrature Witnesses

This module wires together the variational Petrov–Galerkin theory (`VariationalPG`), the
PG-VarMiON architecture and generalization error analysis (`PGVarMiON`), and the concrete neural
network and benchmark PDE constructions (`BenchmarkPDEs`) of Charles et al., *An optimal
Petrov-Galerkin framework for operator networks* (`arXiv:2503.04024v1`) under standard Lean axioms
on concrete two-mode ($N = 2$) Sobolev PDE instances:

1. **Composite Midpoint Quadrature on `(0, 1)`**: defines `midpointNode1D` and `midpointWeight1D`
   and proves first-order $O(N_s^{-1})$ quadrature convergence (`α = 1` for all $N_s \ge 1$) on
   `unitIntervalOpen` for Lipschitz integrands (`midpoint_quadrature_error_le`).
2. **Sobolev $W^{1,2}$ Realization of Arbitrary-Depth `hatAct` Neural Networks**: constructs
   `hatActW1p`, `affineLayerW1p`, and `liftANNChainHat` via Sobolev positive-part chain rules,
   lifting every `NeuralNetwork.ANN` realized with `hatAct` (both raw `liftANNHat1D` and
   cutoff-multiplied `liftPGVarmionMLP1D`) into `TauCeti.W1p volume unitIntervalOpen 2`, and
   exhibits a concrete two-output hidden-layer network `witnessANN2`.
3. **End-to-End Two-Mode Homogeneous-Dirichlet Witness**: constructs the orthonormal two-mode sine
   trial basis `twoModeTrialBasis1D`, identifies its exact Lax–Milgram adjoint weighting functions
   `twoModeAdjointWeight1D`, solves the two-harmonic problem with strictly positive irreducible
   projection error `1 / (9 * π²) > 0`, and instantiates
   `pgVarmion_generalization_error_bound_dirichlet` for all $N_s \ge 1$
   (`endToEnd_pgVarmion_dirichlet_twoMode`).
4. **End-to-End Two-Mode Mixed-Boundary Witness with Nonzero Neumann Flux**: proves mixed-Dirichlet
   pure-diffusion coercivity on `H¹((0, 1), {0})`, computes the 0-dimensional surface measure on
   `{0}` and `{1}`, and instantiates the full `pgVarmion_generalization_error_bound` with nonzero
   bulk forcing, nonzero Neumann boundary flux on `{1}`, hidden-layer `hatAct` network, exact
   boundary quadrature, and composite midpoint interior quadrature for all $N_s \ge 1$
   (`endToEnd_pgVarmion_mixed_twoMode`).

## Main declarations

* `Papers.arxiv_2503_04024.midpointNode1D`, `Papers.arxiv_2503_04024.midpointWeight1D`,
  `Papers.arxiv_2503_04024.setIntegral_unitIntervalOpen_eq_intervalIntegral`,
  `Papers.arxiv_2503_04024.midpoint_quadrature_error_le_of_lipschitzOn`,
  `Papers.arxiv_2503_04024.midpoint_quadrature_error_le`.
* `Papers.arxiv_2503_04024.hatActW1p`, `Papers.arxiv_2503_04024.affineLayerW1p`,
  `Papers.arxiv_2503_04024.liftANNChainHat`, `Papers.arxiv_2503_04024.liftANNHat1D`,
  `Papers.arxiv_2503_04024.liftPGVarmionMLP1D`, `Papers.arxiv_2503_04024.witnessANN2`.
* `Papers.arxiv_2503_04024.twoModeTrialBasis1D`,
  `Papers.arxiv_2503_04024.twoModeAdjointWeight1D`,
  `Papers.arxiv_2503_04024.twoModeExactSol1D`,
  `Papers.arxiv_2503_04024.norm_projError_twoModeExactSol1D`,
  `Papers.arxiv_2503_04024.endToEnd_pgVarmion_dirichlet_twoMode`.
* `Papers.arxiv_2503_04024.isCoercive_pureDiffusionMixed1D`,
  `Papers.arxiv_2503_04024.twoModeMixedTrialBasis1D`,
  `Papers.arxiv_2503_04024.unitNeumannFlux1D`,
  `Papers.arxiv_2503_04024.endToEnd_pgVarmion_mixed_twoMode`.

## Source correspondence

From `manuscript_arxiv_v1.tex` (`arXiv:2503.04024v1`):

* Sections 2, 3.2 (Theorem 3.1 `\label{thm:error}`), 4.2 (`\eqref{eqn:hat}`, `\eqref{eqn:cutoff}`),
  and 4.3 (1D Diffusion): joint end-to-end instantiation of homogeneous-Dirichlet and mixed
  Dirichlet–Neumann PG-VarMiON error bounds on multi-mode Sobolev trial spaces, `hatAct` MLPs, and
  convergent composite midpoint quadrature rules.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_04024

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix NNReal

/-! ### Section 1: Composite Midpoint Quadrature on `unitIntervalOpen` -/

section MidpointQuadrature1D

private def realToEuclid1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 ![t]
  map_add' s t := by ext i; fin_cases i; simp
  map_smul' c t := by ext i; fin_cases i; simp
  invFun x := x 0
  left_inv t := by simp
  right_inv x := by ext i; fin_cases i; simp
  norm_map' t := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private lemma preimage_realToEuclid1_unitIntervalOpen :
    realToEuclid1 ⁻¹' (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) = Set.Ioo (0 : ℝ) 1 := by
  ext t
  simp [realToEuclid1]

/-- Identification of the Lebesgue set integral of `x ↦ g (x 0)` over `unitIntervalOpen` with the
1D interval integral `∫ t in (0 : ℝ)..1, g t`. -/
theorem setIntegral_unitIntervalOpen_eq_intervalIntegral (g : ℝ → ℝ) :
    (∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))), g (x 0)) =
      ∫ t in (0 : ℝ)..1, g t := by
  have hmp := realToEuclid1.measurePreserving.setIntegral_preimage_emb
    realToEuclid1.toHomeomorph.measurableEmbedding (fun x ↦ g (x 0))
    (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))
  rw [← hmp, preimage_realToEuclid1_unitIntervalOpen, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rfl

/-- Composite midpoint quadrature nodes `((k + 1 / 2) / Ns)` in `unitIntervalOpen`. -/
def midpointNode1D (Ns : ℕ) (k : Fin Ns) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![((k : ℝ) + 1 / 2) / (Ns : ℝ)]

/-- Definitional unfolding of `midpointNode1D`. -/
theorem midpointNode1D_def (Ns : ℕ) (k : Fin Ns) :
    midpointNode1D Ns k = WithLp.toLp 2 ![((k : ℝ) + 1 / 2) / (Ns : ℝ)] := by rfl

/-- Pointwise evaluation of `midpointNode1D` at coordinate `0`. -/
@[simp, grind =]
theorem midpointNode1D_apply (Ns : ℕ) (k : Fin Ns) :
    midpointNode1D Ns k 0 = ((k : ℝ) + 1 / 2) / (Ns : ℝ) := by rfl

/-- Uniform composite midpoint quadrature weights `1 / Ns` on `(0, 1)`. -/
def midpointWeight1D (Ns : ℕ) (_ : Fin Ns) : ℝ :=
  1 / (Ns : ℝ)

/-- Definitional unfolding of `midpointWeight1D`. -/
theorem midpointWeight1D_def (Ns : ℕ) :
    midpointWeight1D Ns = fun _ : Fin Ns ↦ 1 / (Ns : ℝ) := by rfl

/-- Pointwise evaluation of `midpointWeight1D`. -/
@[simp, grind =]
theorem midpointWeight1D_apply (Ns : ℕ) (k : Fin Ns) :
    midpointWeight1D Ns k = 1 / (Ns : ℝ) := by rfl

/-- Every composite midpoint quadrature node lies in `unitIntervalOpen`. -/
theorem midpointNode1D_mem_unitIntervalOpen {Ns : ℕ} (k : Fin Ns) :
    midpointNode1D Ns k ∈ (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [mem_unitIntervalOpen_iff, midpointNode1D_apply]
  have hNs : (0 : ℝ) < (Ns : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) k.isLt)
  have hk_lt : ((k : ℝ) + 1) ≤ (Ns : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  exact ⟨div_pos (by linarith) hNs, (div_lt_one hNs).mpr (by linarith)⟩

/-- First-order $O(N_s^{-1})$ composite midpoint quadrature error bound on `unitIntervalOpen` for
any function `g : ℝ → ℝ` that is `K`-Lipschitz on `[0, 1]`. -/
theorem midpoint_quadrature_error_le_of_lipschitzOn {K : ℝ≥0} {g : ℝ → ℝ}
    (hg : LipschitzOnWith K g (Set.Icc (0 : ℝ) 1)) {Ns : ℕ} (hNs : 0 < Ns) :
    |(∑ k : Fin Ns, midpointWeight1D Ns k * g (midpointNode1D Ns k 0)) -
        ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))), g (x 0)| ≤
      (K : ℝ) * ((Ns : ℝ) ^ (-1 : ℝ)) := by
  have hNs_pos : (0 : ℝ) < (Ns : ℝ) := Nat.cast_pos.mpr hNs
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (Ns : ℝ)
  let m : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1 / 2) / (Ns : ℝ)
  have hak_le : ∀ k : ℕ, a k ≤ a (k + 1) := fun k ↦ by
    dsimp only [a]; push_cast; linarith [div_pos one_pos hNs_pos, add_div (k : ℝ) 1 (Ns : ℝ)]
  have hk1_le : ∀ k < Ns, ((k : ℝ) + 1) ≤ (Ns : ℝ) := fun k hk ↦ by
    exact_mod_cast Nat.succ_le_of_lt hk
  have hcell_int : ∀ k < Ns, IntervalIntegrable g volume (a k) (a (k + 1)) := fun k hk ↦ by
    refine (hg.continuousOn.mono fun t ht ↦ ?_).intervalIntegrable_of_Icc (hak_le k)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (Ns : ℝ) := by push_cast; exact hk1_le k hk
    exact ⟨le_trans (div_nonneg (Nat.cast_nonneg k) hNs_pos.le) ht.1,
      ht.2.trans ((div_le_one hNs_pos).mpr hk1)⟩
  have hcell_err : ∀ k < Ns,
      |(1 / (Ns : ℝ)) * g (m k) - ∫ t in a k..a (k + 1), g t| ≤
        (K : ℝ) / ((Ns : ℝ) ^ 2) := fun k hk ↦ by
    have hdiff_a : a (k + 1) - a k = 1 / (Ns : ℝ) := by
      dsimp only [a]; push_cast; field_simp [hNs_pos.ne']; ring
    have hconst : ∫ _ in a k..a (k + 1), g (m k) = (1 / (Ns : ℝ)) * g (m k) := by
      rw [intervalIntegral.integral_const, hdiff_a, smul_eq_mul]
    rw [← hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hcell_int k hk)]
    have hm_mem : m k ∈ Set.Icc (0 : ℝ) 1 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk12 : (k : ℝ) + 1 / 2 ≤ (Ns : ℝ) := by linarith [hk1_le k hk]
      exact ⟨div_nonneg (by linarith) hNs_pos.le, (div_le_one hNs_pos).mpr hk12⟩
    have hpt : ∀ t ∈ Set.Ioc (a k) (a (k + 1)),
        ‖g (m k) - g t‖ ≤ (K : ℝ) / (Ns : ℝ) := fun t ht ↦ by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (Ns : ℝ) := by push_cast; exact hk1_le k hk
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(div_nonneg (Nat.cast_nonneg k) hNs_pos.le).trans ht.1.le,
          ht.2.trans ((div_le_one hNs_pos).mpr hk1)⟩
      have hdist := hg.dist_le_mul (m k) hm_mem t ht_mem
      rw [Real.dist_eq, Real.dist_eq] at hdist
      have hmt : |m k - t| ≤ 1 / (Ns : ℝ) := by
        have ha1 : a (k + 1) = ((k : ℝ) + 1) / (Ns : ℝ) := by dsimp only [a]; push_cast; rfl
        have h1 : -(1 / (Ns : ℝ)) ≤ m k - a (k + 1) := by
          dsimp only [m]; rw [ha1]; field_simp [hNs_pos.ne']; linarith
        have h2 : m k - a k ≤ 1 / (Ns : ℝ) := by
          dsimp only [m, a]; field_simp [hNs_pos.ne']; linarith
        exact abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [Real.norm_eq_abs]
      calc |g (m k) - g t| ≤ (K : ℝ) * |m k - t| := hdist
        _ ≤ (K : ℝ) * (1 / (Ns : ℝ)) := mul_le_mul_of_nonneg_left hmt (NNReal.coe_nonneg K)
        _ = (K : ℝ) / (Ns : ℝ) := mul_one_div (K : ℝ) (Ns : ℝ)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := (K : ℝ) / (Ns : ℝ))
      fun t ht ↦ hpt t (by rwa [Set.uIoc_of_le (hak_le k)] at ht)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hak_le k)), hdiff_a] at hnorm
    exact hnorm.trans_eq (by ring)
  have hsum_int : ∫ t in (0 : ℝ)..1, g t = ∑ k ∈ Finset.range Ns, ∫ t in a k..a (k + 1), g t := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals hcell_int
    rw [show a 0 = 0 by simp [a], show a Ns = 1 from div_self hNs_pos.ne'] at hadj
    exact hadj.symm
  have hsum_quad : (∑ k : Fin Ns, midpointWeight1D Ns k * g (midpointNode1D Ns k 0)) =
      ∑ k ∈ Finset.range Ns, (1 / (Ns : ℝ)) * g (m k) := by
    rw [← Fin.sum_univ_eq_sum_range]; rfl
  rw [setIntegral_unitIntervalOpen_eq_intervalIntegral, hsum_int, hsum_quad,
    ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.range Ns, ((1 / (Ns : ℝ)) * g (m k) - ∫ t in a k..a (k + 1), g t)|
      ≤ ∑ k ∈ Finset.range Ns, |(1 / (Ns : ℝ)) * g (m k) - ∫ t in a k..a (k + 1), g t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range Ns, (K : ℝ) / ((Ns : ℝ) ^ 2) :=
        Finset.sum_le_sum fun k hk ↦ hcell_err k (Finset.mem_range.mp hk)
    _ = (Ns : ℝ) * ((K : ℝ) / ((Ns : ℝ) ^ 2)) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = (K : ℝ) * ((Ns : ℝ) ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; field_simp [hNs_pos.ne']

/-- First-order $O(N_s^{-1})$ composite midpoint quadrature convergence on `unitIntervalOpen` for
any globally `K`-Lipschitz function `g : ℝ → ℝ` and every `Ns ≥ 1`. -/
theorem midpoint_quadrature_error_le {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g)
    {Ns : ℕ} (hNs : 0 < Ns) :
    |(∑ k : Fin Ns, midpointWeight1D Ns k * g (midpointNode1D Ns k 0)) -
        ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))), g (x 0)| ≤
      (K : ℝ) * ((Ns : ℝ) ^ (-1 : ℝ)) :=
  midpoint_quadrature_error_le_of_lipschitzOn hg.lipschitzOnWith hNs

end MidpointQuadrature1D

/-! ### Section 2: Sobolev `W^{1,2}` Realization of `hatAct` Neural Networks -/

section SobolevANN

/-- Sobolev realization of the three-ReLU `hatAct` activation on `TauCeti.W1p volume Ω 2` via
truncated positive-part operators. -/
def hatActW1p {E : Type*} [MeasureSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {Ω : Opens E} (u : TauCeti.W1p volume Ω 2) : TauCeti.W1p volume Ω 2 :=
  TauCeti.W1p.posPart ENNReal.ofNat_ne_top u -
    TauCeti.W1p.posPartAbove ENNReal.ofNat_ne_top (by norm_num : (0 : ℝ) ≤ 2) ((2 : ℝ) • u) +
    TauCeti.W1p.posPartAbove ENNReal.ofNat_ne_top (by norm_num : (0 : ℝ) ≤ 2) u

/-- Definitional unfolding of `hatActW1p`. -/
theorem hatActW1p_def {E : Type*} [MeasureSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {Ω : Opens E} (u : TauCeti.W1p volume Ω 2) :
    hatActW1p u =
      TauCeti.W1p.posPart ENNReal.ofNat_ne_top u -
        TauCeti.W1p.posPartAbove ENNReal.ofNat_ne_top (by norm_num : (0 : ℝ) ≤ 2) ((2 : ℝ) • u) +
        TauCeti.W1p.posPartAbove ENNReal.ofNat_ne_top (by norm_num : (0 : ℝ) ≤ 2) u := by rfl

/-- Almost-everywhere evaluation of `hatActW1p u` agrees with `x ↦ hatAct (W1p.value u x)`. -/
theorem value_hatActW1p_ae {E : Type*} [MeasureSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {Ω : Opens E} (u : TauCeti.W1p volume Ω 2) :
    (TauCeti.W1p.value (hatActW1p u) : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ hatAct (TauCeti.W1p.value u x) := by
  let p₁ := TauCeti.W1p.posPart ENNReal.ofNat_ne_top u
  let p₂ := TauCeti.W1p.posPartAbove ENNReal.ofNat_ne_top (by norm_num : (0 : ℝ) ≤ 2) ((2 : ℝ) • u)
  let p₃ := TauCeti.W1p.posPartAbove ENNReal.ofNat_ne_top (by norm_num : (0 : ℝ) ≤ 2) u
  have hp₁ : (TauCeti.W1p.value p₁ : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ max (TauCeti.W1p.value u x) 0 := by
    dsimp only [p₁]; rw [TauCeti.W1p.value_posPart]; exact Lp.coeFn_posPart (TauCeti.W1p.value u)
  have hp₂ : (TauCeti.W1p.value p₂ : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ max (2 * TauCeti.W1p.value u x - 2) 0 := by
    filter_upwards [TauCeti.W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top
        (by norm_num : (0 : ℝ) ≤ 2) ((2 : ℝ) • u),
      TauCeti.W1p.value_smul_ae (2 : ℝ) u] with x hx1 hx2
    simp only [p₂] at hx1 ⊢; rw [hx1, hx2, Pi.smul_apply, smul_eq_mul]
  have hp₃ : (TauCeti.W1p.value p₃ : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ max (TauCeti.W1p.value u x - 2) 0 :=
    TauCeti.W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top (by norm_num : (0 : ℝ) ≤ 2) u
  filter_upwards [TauCeti.W1p.value_add_ae (p₁ - p₂) p₃, TauCeti.W1p.value_sub_ae p₁ p₂,
    hp₁, hp₂, hp₃] with x ha hs h1 h2 h3
  change TauCeti.W1p.value (p₁ - p₂ + p₃) x = hatAct (TauCeti.W1p.value u x)
  rw [ha, Pi.add_apply, hs, Pi.sub_apply, h1, h2, h3, hatAct_apply, NeuralNetwork.relu_def,
    NeuralNetwork.relu_def, NeuralNetwork.relu_def]

/-- Sobolev realization of a single `NeuralNetwork.AffineLayer m n` on a finite-measure open
domain `Ω`. -/
def affineLayerW1p {E : Type*} [MeasureSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {Ω : Opens E} [IsFiniteMeasure (volume.restrict (Ω : Set E))] {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n) (u : Fin m → TauCeti.W1p volume Ω 2) :
    Fin n → TauCeti.W1p volume Ω 2 :=
  fun i ↦ (∑ j : Fin m, L.weight i j • u j) + TauCeti.W1p.const (L.bias i)

/-- Definitional unfolding of `affineLayerW1p`. -/
theorem affineLayerW1p_def {E : Type*} [MeasureSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {Ω : Opens E}
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n) (u : Fin m → TauCeti.W1p volume Ω 2) :
    affineLayerW1p L u =
      fun i ↦ (∑ j : Fin m, L.weight i j • u j) + TauCeti.W1p.const (L.bias i) := by rfl

/-- Almost-everywhere evaluation of `affineLayerW1p L u` agrees coordinatewise with `L.eval`. -/
theorem value_affineLayerW1p_ae {E : Type*} [MeasureSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {Ω : Opens E}
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n) (u : Fin m → TauCeti.W1p volume Ω 2)
    (uEval : E → Fin m → ℝ)
    (hu : ∀ j : Fin m, (TauCeti.W1p.value (u j) : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ uEval x j) (i : Fin n) :
    (TauCeti.W1p.value (affineLayerW1p L u i) : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ L.eval (uEval x) i := by
  have hall : ∀ᵐ x ∂volume.restrict (Ω : Set E), ∀ j : Fin m,
      TauCeti.W1p.value (L.weight i j • u j) x = L.weight i j * uEval x j := by
    rw [Filter.eventually_all]; intro j
    filter_upwards [TauCeti.W1p.value_smul_ae (L.weight i j) (u j), hu j] with x hs hj
    rw [hs, Pi.smul_apply, smul_eq_mul, hj]
  filter_upwards [TauCeti.W1p.value_add_const_ae (∑ j : Fin m, L.weight i j • u j) (L.bias i),
    TauCeti.W1p.value_finsetSum_ae Finset.univ (fun j : Fin m ↦ L.weight i j • u j),
    hall] with x hconst hsum hj
  rw [affineLayerW1p_def, hconst, hsum, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec,
    dotProduct]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ hj j

/-- Inductive Sobolev lifting of any arbitrary-depth `NeuralNetwork.ANNChain m n` realized with
`hatAct` on a finite-measure open domain `Ω`. -/
def liftANNChainHat {E : Type*} [MeasureSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {Ω : Opens E} [IsFiniteMeasure (volume.restrict (Ω : Set E))] :
    {m n : ℕ} → NeuralNetwork.ANNChain m n → (Fin m → TauCeti.W1p volume Ω 2) →
      (Fin n → TauCeti.W1p volume Ω 2)
  | _, _, .single L, u => affineLayerW1p L u
  | _, _, .cons head tail, u => liftANNChainHat tail (fun j ↦ hatActW1p (affineLayerW1p head u j))

/-- Single-layer reduction of `liftANNChainHat`. -/
@[simp]
theorem liftANNChainHat_single {E : Type*} [MeasureSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {Ω : Opens E}
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n) (u : Fin m → TauCeti.W1p volume Ω 2) :
    liftANNChainHat (.single L) u = affineLayerW1p L u := by rfl

/-- Hidden-layer recursion of `liftANNChainHat`. -/
@[simp]
theorem liftANNChainHat_cons {E : Type*} [MeasureSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {Ω : Opens E}
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] {m k n : ℕ}
    (head : NeuralNetwork.AffineLayer m k) (tail : NeuralNetwork.ANNChain k n)
    (u : Fin m → TauCeti.W1p volume Ω 2) :
    liftANNChainHat (.cons head tail) u =
      liftANNChainHat tail (fun j ↦ hatActW1p (affineLayerW1p head u j)) := by rfl

/-- Almost-everywhere faithfulness of `liftANNChainHat`: its Sobolev values match
`c.realize hatAct` on `Ω` for arbitrary depth and layer widths. -/
theorem value_liftANNChainHat_ae {E : Type*} [MeasureSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {Ω : Opens E}
    [IsFiniteMeasure (volume.restrict (Ω : Set E))] {m n : ℕ}
    (c : NeuralNetwork.ANNChain m n) (u : Fin m → TauCeti.W1p volume Ω 2)
    (uEval : E → Fin m → ℝ)
    (hu : ∀ j : Fin m, (TauCeti.W1p.value (u j) : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ uEval x j) (i : Fin n) :
    (TauCeti.W1p.value (liftANNChainHat c u i) : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ c.realize hatAct (uEval x) i := by
  induction c with
  | single L => exact value_affineLayerW1p_ae L u uEval hu i
  | cons head tail ih =>
    rw [liftANNChainHat_cons]
    refine ih (fun j ↦ hatActW1p (affineLayerW1p head u j))
      (fun x ↦ NeuralNetwork.multidimAct hatAct (head.eval (uEval x))) (fun j ↦ ?_) i
    filter_upwards [value_hatActW1p_ae (affineLayerW1p head u j),
      value_affineLayerW1p_ae head u uEval hu j] with x hx1 hx2
    rw [hx1, hx2]; rfl

private lemma unitIntervalOpen_coe_eq_ball :
    (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) =
      Metric.ball (WithLp.toLp 2 ![1 / 2]) (1 / 2) :=
  congrArg (fun U : Opens (EuclideanSpace ℝ (Fin 1)) ↦ (U : Set (EuclideanSpace ℝ (Fin 1))))
    unitIntervalOpen_def

private lemma isBounded_unitIntervalOpen :
    Bornology.IsBounded (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [unitIntervalOpen_coe_eq_ball]; exact Metric.isBounded_ball

/-- First coordinate function `x ↦ x 0` in `TauCeti.W1p volume unitIntervalOpen 2`. -/
def coord0W1p1D : TauCeti.W1p volume unitIntervalOpen 2 :=
  Classical.choose
    (TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
      (mu := volume) (Omega := unitIntervalOpen) (p := 2)
      isBounded_unitIntervalOpen (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)))

private lemma value_coord0W1p1D_ae :
    (TauCeti.W1p.value coord0W1p1D : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
        volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ x 0 :=
  (Classical.choose_spec
    (TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
      (mu := volume) (Omega := unitIntervalOpen) (p := 2)
      isBounded_unitIntervalOpen (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)))).1

/-- Canonical Sobolev lifting of any 1D `hatAct` neural network `ann : NeuralNetwork.ANN`
(`ann.inDim = 1`, `ann.outDim = N`) into `Fin N → TauCeti.W1p volume unitIntervalOpen 2`. -/
def liftANNHat1D (ann : NeuralNetwork.ANN) (N : ℕ) (hin : ann.inDim = 1) (hout : ann.outDim = N) :
    Fin N → TauCeti.W1p volume unitIntervalOpen 2 :=
  have : IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_unitIntervalOpen.measure_lt_top⟩
  fun i ↦ liftANNChainHat (ann.chain.cast hin hout) (fun _ ↦ coord0W1p1D) i

/-- Definitional unfolding of `liftANNHat1D`. -/
theorem liftANNHat1D_def (ann : NeuralNetwork.ANN) (N : ℕ)
    (hin : ann.inDim = 1) (hout : ann.outDim = N) :
    have : IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_unitIntervalOpen.measure_lt_top⟩
    liftANNHat1D ann N hin hout =
      fun i ↦ liftANNChainHat (ann.chain.cast hin hout) (fun _ ↦ coord0W1p1D) i := by rfl

/-- Almost-everywhere value identification for `liftANNHat1D`: each coordinate `i` represents
`x ↦ ann.realizeAt hatAct hin hout ![x 0] i` in `W^{1,2}(unitIntervalOpen)`. -/
theorem value_liftANNHat1D_ae (ann : NeuralNetwork.ANN) (N : ℕ)
    (hin : ann.inDim = 1) (hout : ann.outDim = N) (i : Fin N) :
    (TauCeti.W1p.value (liftANNHat1D ann N hin hout i) : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
        volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ ann.realizeAt hatAct hin hout ![x 0] i := by
  have : IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_unitIntervalOpen.measure_lt_top⟩
  have hu : ∀ j : Fin 1,
      (TauCeti.W1p.value coord0W1p1D : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
        volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ (![x 0] : Fin 1 → ℝ) j := fun j ↦ by fin_cases j; exact value_coord0W1p1D_ae
  filter_upwards [value_liftANNChainHat_ae (ann.chain.cast hin hout) (fun _ ↦ coord0W1p1D)
    (fun x ↦ ![x 0]) hu i] with x hx
  rw [liftANNHat1D_def, hx, NeuralNetwork.ANNChain.realize_cast, NeuralNetwork.ANN.realizeAt_apply,
    NeuralNetwork.ANN.realize_mk]
  rfl

private lemma exists_cutoff_w1p_bound (p : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x ∈ unitIntervalOpen, |dirichletCutoff p (x 0)| ≤ M) ∧
      (∀ x ∈ unitIntervalOpen,
        ‖∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ dirichletCutoff p (y 0)) x‖ ≤ M) := by
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ dirichletCutoff p (y 0)
  have hψ : ContDiff ℝ ∞ ψ :=
    (contDiff_dirichletCutoff p).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hK : IsCompact (closure (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
    isBounded_unitIntervalOpen.isCompact_closure
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hψ.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn
    ((ContDiff.continuous_gradient hψ (by simp)).continuousOn)
  refine ⟨max 0 (max C₁ C₂), le_max_left _ _, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (Real.norm_eq_abs _ ▸ hC₁ x (subset_closure hx)).trans
      ((le_max_left C₁ C₂).trans (le_max_right 0 _))
  · exact (hC₂ x (subset_closure hx)).trans ((le_max_right C₁ C₂).trans (le_max_right 0 _))

/-- Canonical Sobolev lifting of any cutoff-multiplied 1D PG-VarMiON MLP
`pgVarmionMLP1D ann p N hin hout` into `Fin N → TauCeti.W1p volume unitIntervalOpen 2`. -/
def liftPGVarmionMLP1D (ann : NeuralNetwork.ANN) (p : ℝ) (N : ℕ)
    (hin : ann.inDim = 1) (hout : ann.outDim = N) :
    Fin N → TauCeti.W1p volume unitIntervalOpen 2 :=
  let hψ : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 1) ↦ dirichletCutoff p (y 0)) :=
    (contDiff_dirichletCutoff p).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  let hbd := Classical.choose_spec (exists_cutoff_w1p_bound p)
  fun i ↦ TauCeti.W1p.contDiffSMul (fun y ↦ dirichletCutoff p (y 0)) hψ hbd.1 hbd.2.1 hbd.2.2
    (liftANNHat1D ann N hin hout i)

/-- Almost-everywhere value identification for `liftPGVarmionMLP1D`: every arbitrary-depth
`pgVarmionMLP1D` network lies in `W^{1,2}(unitIntervalOpen)`. -/
theorem value_liftPGVarmionMLP1D_ae (ann : NeuralNetwork.ANN) (p : ℝ) (N : ℕ)
    (hin : ann.inDim = 1) (hout : ann.outDim = N) (i : Fin N) :
    (TauCeti.W1p.value (liftPGVarmionMLP1D ann p N hin hout i) : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
        volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ pgVarmionMLP1D ann p N hin hout i (x 0) := by
  let hψ : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 1) ↦ dirichletCutoff p (y 0)) :=
    (contDiff_dirichletCutoff p).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  let hbd := Classical.choose_spec (exists_cutoff_w1p_bound p)
  filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hψ hbd.1 hbd.2.1 hbd.2.2
      (liftANNHat1D ann N hin hout i),
    value_liftANNHat1D_ae ann N hin hout i] with x hx1 hx2
  change TauCeti.W1p.value (TauCeti.W1p.contDiffSMul _ hψ hbd.1 hbd.2.1 hbd.2.2
    (liftANNHat1D ann N hin hout i)) x = pgVarmionMLP1D ann p N hin hout i (x 0)
  rw [hx1, hx2, smul_eq_mul, pgVarmionMLP1D_apply]

/-- Concrete hidden-layer two-output `NeuralNetwork.ANN` (`dims = [1, 2, 2]`, `hiddenLength = 1`)
generating two active `hatAct` bumps `t ↦ hatAct (2 * t)` and `t ↦ hatAct (2 * t - 1)`. -/
def witnessANN2 : NeuralNetwork.ANN :=
  ⟨1, 2, .cons ⟨!![2; 2], ![0, -1]⟩ (.single ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), 0⟩)⟩

/-- Input dimension `1` of `witnessANN2`. -/
@[simp] theorem inDim_witnessANN2 : witnessANN2.inDim = 1 := by rfl

/-- Output dimension `2` of `witnessANN2`. -/
@[simp] theorem outDim_witnessANN2 : witnessANN2.outDim = 2 := by rfl

/-- Hidden-layer count `1` and dimension tuple `[1, 2, 2]` of `witnessANN2`. -/
theorem dims_witnessANN2 :
    witnessANN2.hiddenLength = 1 ∧ witnessANN2.dims = [1, 2, 2] := ⟨rfl, rfl⟩

/-- Explicit two-channel evaluation of `witnessANN2` with `hatAct`: channel `0` is `hatAct (2 * t)`
and channel `1` is `hatAct (2 * t - 1)`. -/
theorem realizeAt_witnessANN2_hatAct (i : Fin 2) (t : ℝ) :
    witnessANN2.realizeAt hatAct inDim_witnessANN2 outDim_witnessANN2 ![t] i =
      if i = 0 then hatAct (2 * t) else hatAct (2 * t - 1) := by
  change witnessANN2.chain.realize hatAct ![t] i = _
  dsimp only [witnessANN2]
  fin_cases i <;>
    simp [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
      NeuralNetwork.multidimAct_def, Fin.sum_univ_two, sub_eq_add_neg]

/-- Non-triviality of `witnessANN2`: channel `0` equals `1` at the interior midpoint `t = 1 / 2`
and channel `1` equals `1` at the right boundary `t = 1`. -/
theorem witnessANN2_nontrivial_values :
    witnessANN2.realizeAt hatAct inDim_witnessANN2 outDim_witnessANN2 ![1 / 2] 0 = 1 ∧
      witnessANN2.realizeAt hatAct inDim_witnessANN2 outDim_witnessANN2 ![(1 : ℝ)] 1 = 1 := by
  rw [realizeAt_witnessANN2_hatAct 0 (1 / 2), realizeAt_witnessANN2_hatAct 1 1]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_right_iff.mpr fun h ↦ absurd h h10,
    hatAct_eq_piecewise, hatAct_eq_piecewise]
  norm_num

/-- Euclidean evaluation wrapper `(i, x) ↦ witnessANN2.realizeAt hatAct ... ![x 0] i` on
`EuclideanSpace ℝ (Fin 1)`. -/
def witnessNet2 (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  witnessANN2.realizeAt hatAct inDim_witnessANN2 outDim_witnessANN2 ![x 0] i

/-- Definitional unfolding of `witnessNet2`. -/
theorem witnessNet2_def :
    witnessNet2 = fun i x ↦
      witnessANN2.realizeAt hatAct inDim_witnessANN2 outDim_witnessANN2 ![x 0] i := by rfl

/-- Pointwise evaluation of `witnessNet2`. -/
@[simp, grind =]
theorem witnessNet2_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    witnessNet2 i x =
      witnessANN2.realizeAt hatAct inDim_witnessANN2 outDim_witnessANN2 ![x 0] i := by rfl

/-- Each channel of `witnessNet2` is globally continuous on `EuclideanSpace ℝ (Fin 1)`. -/
theorem continuous_witnessNet2 (i : Fin 2) : Continuous (witnessNet2 i) := by
  have hvec : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ (![x 0] : Fin 1 → ℝ)) :=
    continuous_pi fun j ↦ by
      fin_cases j
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  exact (continuous_apply i).comp
    ((witnessANN2.continuous_realizeAt continuous_hatAct inDim_witnessANN2
      outDim_witnessANN2).comp hvec)

private lemma lipschitzWith_witnessANN2_1D (i : Fin 2) :
    LipschitzWith 2
      (fun t : ℝ ↦ witnessANN2.realizeAt hatAct inDim_witnessANN2 outDim_witnessANN2 ![t] i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat, realizeAt_witnessANN2_hatAct i x,
    realizeAt_witnessANN2_hatAct i y]
  split_ifs
  · have h := lipschitzWith_one_hatAct.dist_le_mul (2 * x) (2 * y)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
    exact h.trans_eq (by
      rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)])
  · have h := lipschitzWith_one_hatAct.dist_le_mul (2 * x - 1) (2 * y - 1)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
    exact h.trans_eq (by
      rw [show (2 * x - 1) - (2 * y - 1) = 2 * (x - y) by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)])

private lemma abs_witnessANN2_1D_le_one (i : Fin 2) (t : ℝ) :
    |witnessANN2.realizeAt hatAct inDim_witnessANN2 outDim_witnessANN2 ![t] i| ≤ 1 := by
  rw [realizeAt_witnessANN2_hatAct i]
  split_ifs
  · have h := hatAct_mem_Icc (2 * t); exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
  · have h := hatAct_mem_Icc (2 * t - 1); exact abs_le.mpr ⟨by linarith [h.1], h.2⟩

end SobolevANN

/-! ### Section 3: End-to-End 2-Mode Homogeneous-Dirichlet Witness -/

section DirichletTwoModeWitness

private lemma lp2_inner_add_left {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g h : Lp ℝ 2 μ) : ⟪f + g, h⟫_ℝ = ⟪f, h⟫_ℝ + ⟪g, h⟫_ℝ := inner_add_left f g h

private lemma lp2_inner_smul_left {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : ℝ) (f g : Lp ℝ 2 μ) : ⟪c • f, g⟫_ℝ = c * ⟪f, g⟫_ℝ := real_inner_smul_left f g c

private lemma lp2_norm_smul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : ℝ) (f : Lp ℝ 2 μ) : ‖c • f‖ = |c| * ‖f‖ := by rw [norm_smul, Real.norm_eq_abs]

private lemma lp2_norm_eq_one_of_inner {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : Lp ℝ 2 μ} (h : ⟪f, f⟫_ℝ = 1) : ‖f‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, h, Real.sqrt_one]

private lemma lp2_ne_zero_of_inner_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : Lp ℝ 2 μ} (h : ⟪f, g⟫_ℝ = 1) : f ≠ 0 := fun h0 ↦ by
  rw [h0, inner_zero_left] at h; exact one_ne_zero h.symm

private lemma mem_span_of_eq_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {N : ℕ}
    {Φ : Fin N → V} {v : V} {c : ℝ} {i : Fin N} (hv : v = c • Φ i) :
    v ∈ Submodule.span ℝ (Set.range Φ) :=
  hv ▸ Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)

private lemma add_one_div_sqrt_mul_le {a b c d : ℝ}
    (h : a ≤ b + (1 / Real.sqrt c) * d) (hc : c = 1) : a ≤ b + d := by
  rw [hc, Real.sqrt_one, div_one, one_mul] at h; exact h

/-- Whenever `Φ` is `ι`-orthonormal (`N > 0`), the smallest eigenvalue `gramMassMinEigenvalue` of
its Gram mass matrix equals `1`. -/
theorem gramMassMinEigenvalue_eq_one_of_orthonormal {V H_dag : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H_dag] [InnerProductSpace ℝ H_dag]
    {N : ℕ} [NeZero N] (ι : V →L[ℝ] H_dag) (Φ : Fin N → V)
    (horth : Orthonormal ℝ (fun i ↦ ι (Φ i))) (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ)))) :
    gramMassMinEigenvalue ι Φ hli hinj = 1 := by
  have hM : Matrix.gramMass ι.toLinearMap Φ = 1 := gramMass_eq_one_of_orthonormal ι Φ horth
  let hSymm := (Matrix.posDef_gramMass hli hinj).isHermitian.isSymm
  rw [gramMassMinEigenvalue_def]
  refine le_antisymm ?_ ?_
  · let e0 : Fin N := ⟨0, NeZero.pos N⟩
    let v : Fin N → ℝ := fun i ↦ if i = e0 then 1 else 0
    have hv := hSymm.minEigenvalue_mul_dotProduct_le v
    have hdot : dotProduct v v = 1 := by
      rw [dotProduct, Finset.sum_eq_single e0]
      · simp [v]
      · intro b _ hb; simp [v, hb]
      · intro h; exact absurd (Finset.mem_univ e0) h
    have hmul : Matrix.gramMass ι.toLinearMap Φ *ᵥ v = v := by rw [hM, Matrix.one_mulVec]
    rw [hmul, hdot, mul_one] at hv; exact hv
  · refine hSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    rw [show Matrix.gramMass ι.toLinearMap Φ *ᵥ c = c by rw [hM, Matrix.one_mulVec], one_mul]

/-- Essential boundedness of the constant-diffusion zero-drift energy integrand on
`unitIntervalOpen` with explicit zero drift vector field. -/
theorem zeroDriftDiffusionMemLp1D (κ : ℝ) :
    MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand
        (advectionDiffusionMatrix (fun _ : EuclideanSpace ℝ (Fin 1) ↦ κ) x)
        ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x) 0) ⊤
      (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
  memLp_advectionDiffusionIntegrand_of_bounds (κ_max := |κ|) (β := 0)
    (abs_nonneg κ) aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)

/-- Homogeneous-Dirichlet pure-diffusion (`κ = 1`) continuous bilinear form on
`W^{1,2}_0(unitIntervalOpen)`. -/
def pureDiffusionFormDirichlet1D :
    TauCeti.W1p0 volume unitIntervalOpen 2 →L[ℝ]
      TauCeti.W1p0 volume unitIntervalOpen 2 →L[ℝ] ℝ :=
  advectionDiffusionFormDirichlet (zeroDriftDiffusionMemLp1D 1)

/-- Definitional unfolding of `pureDiffusionFormDirichlet1D`. -/
theorem pureDiffusionFormDirichlet1D_def :
    pureDiffusionFormDirichlet1D =
      advectionDiffusionFormDirichlet (zeroDriftDiffusionMemLp1D 1) := by rfl

/-- Coercivity of `pureDiffusionFormDirichlet1D` on `W^{1,2}_0(unitIntervalOpen)`. -/
theorem isCoercive_pureDiffusionFormDirichlet1D :
    IsCoercive pureDiffusionFormDirichlet1D :=
  isCoercive_advectionDiffusionFormDirichlet_of_divFree (d := 0)
    (zeroDriftDiffusionMemLp1D 1) zero_lt_one (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    (i := 0) (a := 0) (b := 1)
    (fun x hx ↦ Set.Ioo_subset_Icc_self ((mem_unitIntervalOpen_iff x).mp hx))
    (fun _ ↦ by simp)

/-- Lifted 1D sine mode `j` in `W^{1,2}_0(unitIntervalOpen)`. -/
def liftSineMode1D (j : ℕ) : TauCeti.W1p0 volume unitIntervalOpen 2 :=
  liftSmoothZeroBC1D (sineBasis1D j) ((contDiff_sineBasis1D j).of_le (by simp))
    (sineBasis1D_zero_one j).1 (sineBasis1D_zero_one j).2

private lemma value_liftSineMode1D_ae (j : ℕ) :
    (TauCeti.W1p.value (liftSineMode1D j).1 : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
        volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ sineBasis1D j (x 0) :=
  value_liftSmoothZeroBC1D_ae _ _ _ _

/-- Lifted 1D pure-diffusion optimal weighting mode `j` (`κ = 1`) in
`W^{1,2}_0(unitIntervalOpen)`. -/
def liftWeightMode1D (j : ℕ) : TauCeti.W1p0 volume unitIntervalOpen 2 :=
  liftSmoothZeroBC1D (pureDiffusionWeight1D 1 j)
    ((contDiff_pureDiffusionWeight1D 1 j).of_le (by simp))
    (pureDiffusionWeight1D_zero_one 1 j).1 (pureDiffusionWeight1D_zero_one 1 j).2

private lemma value_liftWeightMode1D_ae (j : ℕ) :
    (TauCeti.W1p.value (liftWeightMode1D j).1 : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
        volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ pureDiffusionWeight1D 1 j (x 0) :=
  value_liftSmoothZeroBC1D_ae _ _ _ _

private lemma liftWeightMode1D_eq_adjointWeighting (j : ℕ) :
    liftWeightMode1D j =
      adjointWeighting isCoercive_pureDiffusionFormDirichlet1D
        (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2))
        (liftSineMode1D j) := by
  have ha : IsCoercive (advectionDiffusionFormDirichlet (zeroDriftDiffusionMemLp1D 1)) :=
    isCoercive_pureDiffusionFormDirichlet1D
  have h :=
    pureDiffusionWeight1D_eq_adjointWeighting zero_lt_one (zeroDriftDiffusionMemLp1D 1) ha j
  change liftWeightMode1D j = adjointWeighting ha _ (liftSineMode1D j) at h
  exact h.trans (by congr 1)

private lemma pureDiffusionFormDirichlet1D_symm
    (u w : TauCeti.W1p0 volume unitIntervalOpen 2) :
    pureDiffusionFormDirichlet1D u w = pureDiffusionFormDirichlet1D w u := by
  have h1 := advectionDiffusionFormDirichlet_eq_integral (zeroDriftDiffusionMemLp1D 1) u w
  have h2 := advectionDiffusionFormDirichlet_eq_integral (zeroDriftDiffusionMemLp1D 1) w u
  change advectionDiffusionFormDirichlet (zeroDriftDiffusionMemLp1D 1) u w =
    advectionDiffusionFormDirichlet (zeroDriftDiffusionMemLp1D 1) w u
  refine h1.trans ((integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans h2.symm)
  simp only [Pi.zero_apply, inner_zero_left, zero_mul, add_zero, real_inner_comm]

private lemma pureDiffusionFormDirichlet1D_eq_inner (j : ℕ)
    (w : TauCeti.W1p0 volume unitIntervalOpen 2) :
    pureDiffusionFormDirichlet1D (liftWeightMode1D j) w =
      ⟪TauCeti.W1p0.valueL (liftSineMode1D j), TauCeti.W1p0.valueL w⟫_ℝ := by
  refine (pureDiffusionFormDirichlet1D_symm (liftWeightMode1D j) w).trans ?_
  refine (congrArg (pureDiffusionFormDirichlet1D w)
    (liftWeightMode1D_eq_adjointWeighting j)).trans ?_
  exact (apply_adjointWeighting_eq isCoercive_pureDiffusionFormDirichlet1D
    (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2)) w
    (liftSineMode1D j)).trans (real_inner_comm _ _)

private lemma inner_liftSineMode1D (j k : ℕ) :
    ⟪TauCeti.W1p0.valueL (liftSineMode1D j), TauCeti.W1p0.valueL (liftSineMode1D k)⟫_ℝ =
      if j = k then 1 else 0 := by
  rw [TauCeti.W1p0.valueL_apply, TauCeti.W1p0.valueL_apply, MeasureTheory.L2.inner_def]
  have hae : (∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
        ⟪TauCeti.W1p.value (liftSineMode1D j).1 x,
          TauCeti.W1p.value (liftSineMode1D k).1 x⟫_ℝ) =
      ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
        sineBasis1D j (x 0) * sineBasis1D k (x 0) := by
    refine integral_congr_ae ?_
    filter_upwards [value_liftSineMode1D_ae j, value_liftSineMode1D_ae k] with x hxj hxk
    rw [hxj, hxk]; simp [mul_comm]
  rw [hae,
    setIntegral_unitIntervalOpen_eq_intervalIntegral (fun t ↦ sineBasis1D j t * sineBasis1D k t),
    integral_sineBasis1D_mul]

private lemma liftWeightMode1D_eq_smul (j : ℕ) :
    liftWeightMode1D j = (1 / ((((j : ℝ) + 1) ^ 2) * Real.pi ^ 2)) • liftSineMode1D j := by
  let c : ℝ := 1 / ((((j : ℝ) + 1) ^ 2) * Real.pi ^ 2)
  refine Subtype.ext (TauCeti.W1p.ext_value (Lp.ext ?_))
  change (TauCeti.W1p.value (liftWeightMode1D j).1 : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[_]
    TauCeti.W1p.value (c • (liftSineMode1D j).1)
  filter_upwards [value_liftWeightMode1D_ae j,
    TauCeti.W1p.value_smul_ae c (liftSineMode1D j).1,
    value_liftSineMode1D_ae j] with x h1 hsm h2
  rw [h1, hsm, Pi.smul_apply, h2, smul_eq_mul, pureDiffusionWeight1D_apply, sineBasis1D_apply]
  dsimp only [c]; ring

/-- Two-mode orthonormal sine trial basis `(φ_0, φ_1)` in `W^{1,2}_0(unitIntervalOpen)`. -/
def twoModeTrialBasis1D (i : Fin 2) : TauCeti.W1p0 volume unitIntervalOpen 2 :=
  liftSineMode1D (i : ℕ)

/-- Definitional unfolding of `twoModeTrialBasis1D`. -/
theorem twoModeTrialBasis1D_def (i : Fin 2) :
    twoModeTrialBasis1D i = liftSineMode1D (i : ℕ) := by rfl

/-- `L²(0, 1)`-orthonormality of `twoModeTrialBasis1D`. -/
theorem orthonormal_twoModeTrialBasis1D :
    Orthonormal ℝ (fun i : Fin 2 ↦ TauCeti.W1p0.valueL (twoModeTrialBasis1D i)) := by
  rw [orthonormal_iff_ite]; intro i j
  have hi := congrArg (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2))
    (twoModeTrialBasis1D_def i)
  have hj := congrArg (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2))
    (twoModeTrialBasis1D_def j)
  rw [hi, hj, inner_liftSineMode1D]; simp [Fin.ext_iff]

/-- Linear independence of `twoModeTrialBasis1D` in `W^{1,2}_0(unitIntervalOpen)`. -/
theorem linearIndependent_twoModeTrialBasis1D : LinearIndependent ℝ twoModeTrialBasis1D :=
  LinearIndependent.of_comp
    (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2)).toLinearMap
    orthonormal_twoModeTrialBasis1D.linearIndependent

/-- Injectivity of `TauCeti.W1p0.valueL` restricted to `span twoModeTrialBasis1D`. -/
theorem injective_domRestrict_twoModeTrialBasis1D :
    Function.Injective
      ((TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen)
        (p := 2)).toLinearMap.domRestrict (Submodule.span ℝ (Set.range twoModeTrialBasis1D))) :=
  fun _ _ h ↦ Subtype.ext (valueL_w1p0_injective h)

/-- The `2 × 2` Gram mass matrix of `twoModeTrialBasis1D` is the identity matrix `1`. -/
@[simp]
theorem gramMass_twoModeTrialBasis1D :
    Matrix.gramMass
      (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2)).toLinearMap
      twoModeTrialBasis1D = 1 :=
  gramMass_eq_one_of_orthonormal _ _ orthonormal_twoModeTrialBasis1D

/-- The minimum Gram mass eigenvalue of `twoModeTrialBasis1D` equals `1`. -/
@[simp]
theorem gramMassMinEigenvalue_twoModeTrialBasis1D :
    gramMassMinEigenvalue
      (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2))
      twoModeTrialBasis1D linearIndependent_twoModeTrialBasis1D
      injective_domRestrict_twoModeTrialBasis1D = 1 :=
  gramMassMinEigenvalue_eq_one_of_orthonormal _ _ orthonormal_twoModeTrialBasis1D
    linearIndependent_twoModeTrialBasis1D injective_domRestrict_twoModeTrialBasis1D

/-- Exact two-mode optimal adjoint weighting functions `(ψ_0, ψ_1)` for 1D pure diffusion (`κ = 1`)
on `unitIntervalOpen`. -/
def twoModeAdjointWeight1D (i : Fin 2) : TauCeti.W1p0 volume unitIntervalOpen 2 :=
  liftWeightMode1D (i : ℕ)

/-- Definitional unfolding of `twoModeAdjointWeight1D`. -/
theorem twoModeAdjointWeight1D_def (i : Fin 2) :
    twoModeAdjointWeight1D i = liftWeightMode1D (i : ℕ) := by rfl

/-- Identification of `twoModeAdjointWeight1D i` with the Lax–Milgram `adjointWeighting` of
`twoModeTrialBasis1D i`. -/
theorem twoModeAdjointWeight1D_eq_adjointWeighting (i : Fin 2) :
    twoModeAdjointWeight1D i =
      adjointWeighting isCoercive_pureDiffusionFormDirichlet1D
        (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2))
        (twoModeTrialBasis1D i) :=
  liftWeightMode1D_eq_adjointWeighting (i : ℕ)

/-- Adjoint variational identity for `twoModeAdjointWeight1D`. -/
theorem adjoint_twoModeAdjointWeight1D (i : Fin 2)
    (w : TauCeti.W1p0 volume unitIntervalOpen 2) :
    pureDiffusionFormDirichlet1D w (twoModeAdjointWeight1D i) =
      ⟪TauCeti.W1p0.valueL w, TauCeti.W1p0.valueL (twoModeTrialBasis1D i)⟫_ℝ :=
  (congrArg (pureDiffusionFormDirichlet1D w) (twoModeAdjointWeight1D_eq_adjointWeighting i)).trans
    (apply_adjointWeighting_eq _ _ w _)

/-- Smooth two-harmonic forcing function `x ↦ sineBasis1D 0 (x 0) + sineBasis1D 2 (x 0)` combining
an in-subspace mode (`j = 0`) and an out-of-subspace mode (`j = 2`). -/
def twoModeForcingEval1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  sineBasis1D 0 (x 0) + sineBasis1D 2 (x 0)

/-- Definitional unfolding of `twoModeForcingEval1D`. -/
theorem twoModeForcingEval1D_def :
    twoModeForcingEval1D = fun x ↦ sineBasis1D 0 (x 0) + sineBasis1D 2 (x 0) := by rfl

/-- Pointwise evaluation of `twoModeForcingEval1D`. -/
@[simp, grind =]
theorem twoModeForcingEval1D_apply (x : EuclideanSpace ℝ (Fin 1)) :
    twoModeForcingEval1D x = sineBasis1D 0 (x 0) + sineBasis1D 2 (x 0) := by rfl

/-- `L²(unitIntervalOpen)` representation of the two-harmonic forcing `twoModeForcingEval1D`. -/
def twoModeForcing1D :
    Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
  TauCeti.W1p0.valueL (liftSineMode1D 0 + liftSineMode1D 2)

/-- Definitional unfolding of `twoModeForcing1D`. -/
theorem twoModeForcing1D_def :
    twoModeForcing1D = TauCeti.W1p0.valueL (liftSineMode1D 0 + liftSineMode1D 2) := by rfl

private lemma twoModeForcing1D_eq_add :
    twoModeForcing1D =
      TauCeti.W1p0.valueL (liftSineMode1D 0) + TauCeti.W1p0.valueL (liftSineMode1D 2) :=
  (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2)).map_add
    (liftSineMode1D 0) (liftSineMode1D 2)

/-- Almost-everywhere agreement of `twoModeForcing1D` with `twoModeForcingEval1D`. -/
theorem coeFn_twoModeForcing1D_ae :
    (twoModeForcing1D : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
        volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
      twoModeForcingEval1D := by
  have hval : twoModeForcing1D =
      TauCeti.W1p.value ((liftSineMode1D 0).1 + (liftSineMode1D 2).1) :=
    TauCeti.W1p0.valueL_apply (liftSineMode1D 0 + liftSineMode1D 2)
  rw [hval]
  filter_upwards [TauCeti.W1p.value_add_ae (liftSineMode1D 0).1 (liftSineMode1D 2).1,
    value_liftSineMode1D_ae 0, value_liftSineMode1D_ae 2] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, twoModeForcingEval1D_apply]

/-- Non-degeneracy (`f ≠ 0`) of `twoModeForcing1D` in `L²(unitIntervalOpen)`. -/
theorem twoModeForcing1D_ne_zero : twoModeForcing1D ≠ 0 := by
  have h1 : ⟪twoModeForcing1D, TauCeti.W1p0.valueL (liftSineMode1D 0)⟫_ℝ = 1 := by
    have hadd : ⟪twoModeForcing1D, TauCeti.W1p0.valueL (liftSineMode1D 0)⟫_ℝ =
        ⟪TauCeti.W1p0.valueL (liftSineMode1D 0), TauCeti.W1p0.valueL (liftSineMode1D 0)⟫_ℝ +
        ⟪TauCeti.W1p0.valueL (liftSineMode1D 2), TauCeti.W1p0.valueL (liftSineMode1D 0)⟫_ℝ :=
      (congrArg (fun z ↦ ⟪z, TauCeti.W1p0.valueL (liftSineMode1D 0)⟫_ℝ)
        twoModeForcing1D_eq_add).trans (lp2_inner_add_left _ _ _)
    rw [hadd, inner_liftSineMode1D, inner_liftSineMode1D]; norm_num
  exact lp2_ne_zero_of_inner_eq_one h1

/-- Exact weak solution `u = ψ_0 + ψ_2 ∈ W^{1,2}_0(unitIntervalOpen)` of `-u'' = f` for the
two-harmonic forcing `twoModeForcing1D`. -/
def twoModeExactSol1D : TauCeti.W1p0 volume unitIntervalOpen 2 :=
  liftWeightMode1D 0 + liftWeightMode1D 2

/-- Definitional unfolding of `twoModeExactSol1D`. -/
theorem twoModeExactSol1D_def :
    twoModeExactSol1D = liftWeightMode1D 0 + liftWeightMode1D 2 := by rfl

private lemma isWeakSolution_add_of_modes {V H_dag : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H_dag] [InnerProductSpace ℝ H_dag]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (ι : V →L[ℝ] H_dag) (ℓ : StrongDual ℝ V) (u₀ u₂ v₀ v₂ : V)
    (h0 : ∀ w : V, a u₀ w = ⟪ι v₀, ι w⟫_ℝ) (h2 : ∀ w : V, a u₂ w = ⟪ι v₂, ι w⟫_ℝ)
    (hℓ : ∀ w : V, ℓ w = ⟪ι v₀, ι w⟫_ℝ + ⟪ι v₂, ι w⟫_ℝ) :
    IsWeakSolution a ℓ (u₀ + u₂) := by
  rw [isWeakSolution_iff]; intro w
  rw [DFunLike.congr_fun (a.map_add u₀ u₂) w, add_apply, h0 w, h2 w, hℓ w]

/-- `twoModeExactSol1D` solves the homogeneous-Dirichlet pure-diffusion weak formulation with
forcing `twoModeForcing1D`. -/
theorem isWeakSolution_twoModeExactSol1D :
    IsWeakSolution pureDiffusionFormDirichlet1D
      (TauCeti.PDE.dirichletForcing twoModeForcing1D) twoModeExactSol1D := by
  have hℓ : ∀ w : TauCeti.W1p0 volume unitIntervalOpen 2,
      (TauCeti.PDE.dirichletForcing twoModeForcing1D) w =
        ⟪TauCeti.W1p0.valueL (liftSineMode1D 0), TauCeti.W1p0.valueL w⟫_ℝ +
          ⟪TauCeti.W1p0.valueL (liftSineMode1D 2), TauCeti.W1p0.valueL w⟫_ℝ := fun w ↦ by
    have h1 := TauCeti.PDE.dirichletForcing_apply twoModeForcing1D w
    have hw : (TauCeti.W1p.value w.1 :
        Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))))) =
        TauCeti.W1p0.valueL w := (TauCeti.W1p0.valueL_apply w).symm
    exact h1.trans ((congrArg₂ (inner ℝ) twoModeForcing1D_eq_add hw).trans
      (lp2_inner_add_left _ _ _))
  exact isWeakSolution_add_of_modes pureDiffusionFormDirichlet1D TauCeti.W1p0.valueL
    (TauCeti.PDE.dirichletForcing twoModeForcing1D) (liftWeightMode1D 0) (liftWeightMode1D 2)
    (liftSineMode1D 0) (liftSineMode1D 2)
    (pureDiffusionFormDirichlet1D_eq_inner 0) (pureDiffusionFormDirichlet1D_eq_inner 2) hℓ

private lemma eq_pgSolution_of_add_orth {V H_dag : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H_dag] [InnerProductSpace ℝ H_dag]
    {N : ℕ} (a : V →L[ℝ] V →L[ℝ] ℝ) (ι : V →L[ℝ] H_dag) (Φ Ψ : Fin N → V)
    (ℓ : StrongDual ℝ V) (u₀ u₂ : V) (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))))
    (hadj : ∀ (i : Fin N) (w : V), a w (Ψ i) = ⟪ι w, ι (Φ i)⟫_ℝ)
    (hu : IsWeakSolution a ℓ (u₀ + u₂)) (hmem : u₀ ∈ Submodule.span ℝ (Set.range Φ))
    (horth : ∀ i : Fin N, ⟪ι u₂, ι (Φ i)⟫_ℝ = 0) :
    pgSolution ι Φ Ψ ℓ = u₀ := by
  symm; refine eq_pgSolution_of_mem_span ι Φ Ψ ℓ hli hinj hmem fun i ↦ ?_
  have h1 : ⟪ι u₀, ι (Φ i)⟫_ℝ = ⟪ι (u₀ + u₂), ι (Φ i)⟫_ℝ := by
    rw [ι.map_add u₀ u₂, inner_add_left, horth i, add_zero]
  exact h1.trans ((hadj i (u₀ + u₂)).symm.trans ((isWeakSolution_iff a ℓ _).mp hu (Ψ i)))

/-- Exact identification of the optimal Petrov–Galerkin projection `pgSolution` in
`span twoModeTrialBasis1D` as `twoModeAdjointWeight1D 0`. -/
theorem pgSolution_twoModeExactSol1D :
    pgSolution (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2))
      twoModeTrialBasis1D twoModeAdjointWeight1D
      (TauCeti.PDE.dirichletForcing twoModeForcing1D) =
      twoModeAdjointWeight1D 0 := by
  let ι₀ := TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2)
  refine eq_pgSolution_of_add_orth pureDiffusionFormDirichlet1D ι₀ twoModeTrialBasis1D
    twoModeAdjointWeight1D (TauCeti.PDE.dirichletForcing twoModeForcing1D)
    (liftWeightMode1D 0) (liftWeightMode1D 2) linearIndependent_twoModeTrialBasis1D
    injective_domRestrict_twoModeTrialBasis1D adjoint_twoModeAdjointWeight1D
    isWeakSolution_twoModeExactSol1D ?_ fun i ↦ ?_
  · refine mem_span_of_eq_smul (c := 1 / Real.pi ^ 2) (i := 0) ?_
    change liftWeightMode1D 0 = (1 / Real.pi ^ 2) • liftSineMode1D 0
    have hcoeff : (1 : ℝ) / ((((0 : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2) = 1 / Real.pi ^ 2 := by
      push_cast; ring
    exact (liftWeightMode1D_eq_smul 0).trans (congrArg (· • liftSineMode1D 0) hcoeff)
  · have hi : ι₀ (twoModeTrialBasis1D i) = ι₀ (liftSineMode1D (i : ℕ)) :=
      congrArg ι₀ (twoModeTrialBasis1D_def i)
    have hsm2 : ι₀ (liftWeightMode1D 2) =
        (1 / ((((2 : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2)) • ι₀ (liftSineMode1D 2) :=
      (congrArg ι₀ (liftWeightMode1D_eq_smul 2)).trans (ι₀.map_smul _ _)
    have hinn : ⟪ι₀ (liftWeightMode1D 2), ι₀ (twoModeTrialBasis1D i)⟫_ℝ =
        (1 / ((((2 : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2)) *
          ⟪ι₀ (liftSineMode1D 2), ι₀ (liftSineMode1D (i : ℕ))⟫_ℝ :=
      (congrArg₂ (inner ℝ) hsm2 hi).trans (lp2_inner_smul_left _ _ _)
    rw [hinn, inner_liftSineMode1D,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by have := i.isLt; omega), mul_zero]

/-- Exact evaluation and strict positivity of the irreducible `L²` trial-subspace projection error
`‖ι (u - pgSolution)‖ = 1 / (9 * π²) > 0`. -/
theorem norm_projError_twoModeExactSol1D :
    ‖TauCeti.W1p0.valueL
        (twoModeExactSol1D -
          pgSolution (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2))
            twoModeTrialBasis1D twoModeAdjointWeight1D
            (TauCeti.PDE.dirichletForcing twoModeForcing1D))‖ =
      1 / (9 * Real.pi ^ 2) ∧ 0 < 1 / (9 * Real.pi ^ 2) := by
  let ι₀ := TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2)
  have hpos : 0 < 1 / (9 * Real.pi ^ 2) := by positivity
  refine ⟨?_, hpos⟩
  have hsub : twoModeExactSol1D - twoModeAdjointWeight1D 0 = liftWeightMode1D 2 :=
    add_sub_cancel_left (liftWeightMode1D 0) (liftWeightMode1D 2)
  have hpg := congrArg (fun v ↦ ‖ι₀ (twoModeExactSol1D - v)‖) pgSolution_twoModeExactSol1D
  have hsm2 : ι₀ (liftWeightMode1D 2) =
      (1 / ((((2 : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2)) • ι₀ (liftSineMode1D 2) :=
    (congrArg ι₀ (liftWeightMode1D_eq_smul 2)).trans (ι₀.map_smul _ _)
  have hnorm_sm : ‖ι₀ (liftWeightMode1D 2)‖ =
      |1 / ((((2 : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2)| * ‖ι₀ (liftSineMode1D 2)‖ :=
    (congrArg norm hsm2).trans (lp2_norm_smul _ _)
  have hc : (((2 : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2 = 9 * Real.pi ^ 2 := by push_cast; ring
  have hnorm1 : ‖ι₀ (liftSineMode1D 2)‖ = 1 :=
    lp2_norm_eq_one_of_inner
      (by rw [inner_liftSineMode1D, ite_eq_left_iff.mpr fun h ↦ absurd rfl h])
  rw [hpg, congrArg (fun v ↦ ‖ι₀ v‖) hsub, hnorm_sm, hc, abs_of_pos hpos, hnorm1, mul_one]

private lemma lipschitzWith_mul_of_bdd {K₁ K₂ B₁ B₂ : ℝ≥0} {g₁ g₂ : ℝ → ℝ}
    (hl₁ : LipschitzWith K₁ g₁) (hl₂ : LipschitzWith K₂ g₂)
    (hb₁ : ∀ t : ℝ, |g₁ t| ≤ B₁) (hb₂ : ∀ t : ℝ, |g₂ t| ≤ B₂) :
    LipschitzWith (B₂ * K₁ + B₁ * K₂) (fun t ↦ g₁ t * g₂ t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [Real.dist_eq, NNReal.coe_add, NNReal.coe_mul]
  have h1 := hl₁.dist_le_mul x y
  have h2 := hl₂.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at h1 h2
  rw [show g₁ x * g₂ x - g₁ y * g₂ y = (g₁ x - g₁ y) * g₂ x + g₁ y * (g₂ x - g₂ y) by ring]
  calc |(g₁ x - g₁ y) * g₂ x + g₁ y * (g₂ x - g₂ y)|
      ≤ |(g₁ x - g₁ y) * g₂ x| + |g₁ y * (g₂ x - g₂ y)| := abs_add_le _ _
    _ = |g₁ x - g₁ y| * |g₂ x| + |g₁ y| * |g₂ x - g₂ y| := by rw [abs_mul, abs_mul]
    _ ≤ ((K₁ : ℝ) * |x - y|) * (B₂ : ℝ) + (B₁ : ℝ) * ((K₂ : ℝ) * |x - y|) :=
        add_le_add (mul_le_mul h1 (hb₂ x) (abs_nonneg _) (by positivity))
          (mul_le_mul (hb₁ y) h2 (abs_nonneg _) (NNReal.coe_nonneg _))
    _ = ((B₂ : ℝ) * (K₁ : ℝ) + (B₁ : ℝ) * (K₂ : ℝ)) * |x - y| := by ring

private lemma lipschitzWith_sineBasis1D (j : ℕ) :
    LipschitzWith ⟨Real.sqrt 2 * (((j : ℝ) + 1) * Real.pi), by positivity⟩ (sineBasis1D j) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  have hsin := Real.abs_sin_sub_sin_le (((j : ℝ) + 1) * Real.pi * x) (((j : ℝ) + 1) * Real.pi * y)
  have hsub : ((j : ℝ) + 1) * Real.pi * x - ((j : ℝ) + 1) * Real.pi * y =
      (((j : ℝ) + 1) * Real.pi) * (x - y) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((j : ℝ) + 1) * Real.pi)] at hsin
  calc |sineBasis1D j x - sineBasis1D j y|
      = Real.sqrt 2 * |Real.sin (((j : ℝ) + 1) * Real.pi * x) -
          Real.sin (((j : ℝ) + 1) * Real.pi * y)| := by
        rw [sineBasis1D_apply, sineBasis1D_apply, ← mul_sub, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg 2)]
    _ ≤ Real.sqrt 2 * ((((j : ℝ) + 1) * Real.pi) * |x - y|) :=
        mul_le_mul_of_nonneg_left hsin (Real.sqrt_nonneg 2)
    _ = (Real.sqrt 2 * (((j : ℝ) + 1) * Real.pi)) * |x - y| := by ring

private lemma abs_sineBasis1D_le_two (j : ℕ) (t : ℝ) : |sineBasis1D j t| ≤ 2 := by
  rw [sineBasis1D_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact (mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)).trans
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)

/-- Uniform Lipschitz constant governing the composite midpoint interior quadrature error of
`witnessNet2 * twoModeForcingEval1D`. -/
def witnessQuadConst : ℝ≥0 :=
  4 * 2 + 1 * (⟨Real.sqrt 2 * ((((0 : ℕ) : ℝ) + 1) * Real.pi), by positivity⟩ +
    ⟨Real.sqrt 2 * ((((2 : ℕ) : ℝ) + 1) * Real.pi), by positivity⟩)

/-- Constant interior quadrature prefactor vector `i ↦ witnessQuadConst` for the two-mode witness.
-/
def witnessQuadVec : Fin 2 → ℝ := fun _ ↦ (witnessQuadConst : ℝ)

private lemma witness_dom_quadrature_bound (i : Fin 2) {Ns : ℕ} (hNs : 0 < Ns) :
    |(∑ k : Fin Ns,
        midpointWeight1D Ns k * witnessNet2 i (midpointNode1D Ns k) *
          twoModeForcingEval1D (midpointNode1D Ns k)) -
      ∫ z in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
        witnessNet2 i z * twoModeForcingEval1D z| ≤
      witnessQuadVec i * ((Ns : ℝ) ^ (-1 : ℝ)) := by
  let g₁ : ℝ → ℝ :=
    fun t ↦ witnessANN2.realizeAt hatAct inDim_witnessANN2 outDim_witnessANN2 ![t] i
  let g₂ : ℝ → ℝ := fun t ↦ sineBasis1D 0 t + sineBasis1D 2 t
  have hl₂ : LipschitzWith
      (⟨Real.sqrt 2 * ((((0 : ℕ) : ℝ) + 1) * Real.pi), by positivity⟩ +
        ⟨Real.sqrt 2 * ((((2 : ℕ) : ℝ) + 1) * Real.pi), by positivity⟩) g₂ :=
    (lipschitzWith_sineBasis1D 0).add (lipschitzWith_sineBasis1D 2)
  have hb₁ : ∀ t : ℝ, |g₁ t| ≤ (1 : ℝ≥0) := fun t ↦ abs_witnessANN2_1D_le_one i t
  have hb₂ : ∀ t : ℝ, |g₂ t| ≤ (4 : ℝ≥0) := fun t ↦ by
    dsimp only [g₂, NNReal.coe_ofNat]
    refine (abs_add_le _ _).trans ?_
    linarith [abs_sineBasis1D_le_two 0 t, abs_sineBasis1D_le_two 2 t]
  have hlip : LipschitzWith witnessQuadConst (fun t ↦ g₁ t * g₂ t) :=
    lipschitzWith_mul_of_bdd (lipschitzWith_witnessANN2_1D i) hl₂ hb₁ hb₂
  simpa only [witnessNet2_apply, twoModeForcingEval1D_apply, witnessQuadVec, g₁, g₂, mul_assoc]
    using midpoint_quadrature_error_le hlip hNs

/-- Sobolev realization of `witnessANN2` in `Fin 2 → TauCeti.W1p volume unitIntervalOpen 2`. -/
def witnessANNSobolev2 : Fin 2 → TauCeti.W1p volume unitIntervalOpen 2 :=
  liftANNHat1D witnessANN2 2 inDim_witnessANN2 outDim_witnessANN2

private lemma value_witnessANNSobolev2_ae (i : Fin 2) :
    (TauCeti.W1p.value (witnessANNSobolev2 i) : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
        volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
      witnessNet2 i :=
  value_liftANNHat1D_ae witnessANN2 2 inDim_witnessANN2 outDim_witnessANN2 i

private lemma witness_ae_of_orthonormal {V H_dag : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H_dag] [InnerProductSpace ℝ H_dag]
    (ι : V →L[ℝ] H_dag) (Φ : Fin 2 → V) (horth : Orthonormal ℝ (fun i ↦ ι (Φ i)))
    (i : Fin 2) :
    (TauCeti.W1p.value (witnessANNSobolev2 i) : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
      volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
      approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) witnessNet2 i := by
  have heq := approxWeightingFun_gramMass_of_orthonormal ι Φ horth witnessNet2
  exact (value_witnessANNSobolev2_ae i).trans (congrFun heq.symm i).eventuallyEq

private lemma witness_dom_quad_of_orthonormal {V H_dag : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H_dag] [InnerProductSpace ℝ H_dag]
    (ι : V →L[ℝ] H_dag) (Φ : Fin 2 → V) (horth : Orthonormal ℝ (fun i ↦ ι (Φ i)))
    {Ns : ℕ} (hNs : 0 < Ns) (i : Fin 2) :
    |(∑ k : Fin Ns,
        midpointWeight1D Ns k *
          approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) witnessNet2 i
            (midpointNode1D Ns k) *
          twoModeForcingEval1D (midpointNode1D Ns k)) -
      ∫ z in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
        approxWeightingFun (Matrix.gramMass ι.toLinearMap Φ) witnessNet2 i z *
          twoModeForcingEval1D z| ≤
      witnessQuadVec i * ((Ns : ℝ) ^ (-1 : ℝ)) := by
  rw [approxWeightingFun_gramMass_of_orthonormal ι Φ horth witnessNet2]
  exact witness_dom_quadrature_bound i hNs

/-- **End-to-end 2-mode homogeneous-Dirichlet PG-VarMiON witness**: simultaneously verifies on
`unitIntervalOpen` (`N = 2`, `κ = 1`) that `witnessANN2` has a nontrivial hidden layer and lifts
into `W^{1,2}(unitIntervalOpen)`, `twoModeExactSol1D` solves the PDE with nonzero forcing and
strictly positive irreducible projection error `1 / (9 * π²) > 0`, and
`pgVarmion_generalization_error_bound_dirichlet` holds for all `Ns ≥ 1` with composite midpoint
quadrature (`α = 1`). -/
theorem endToEnd_pgVarmion_dirichlet_twoMode :
    witnessANN2.hiddenLength = 1 ∧
      twoModeForcing1D ≠ 0 ∧
      IsWeakSolution pureDiffusionFormDirichlet1D
        (TauCeti.PDE.dirichletForcing twoModeForcing1D) twoModeExactSol1D ∧
      pgSolution (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2))
        twoModeTrialBasis1D twoModeAdjointWeight1D
        (TauCeti.PDE.dirichletForcing twoModeForcing1D) = twoModeAdjointWeight1D 0 ∧
      ‖TauCeti.W1p0.valueL
          (twoModeExactSol1D -
            pgSolution (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2))
              twoModeTrialBasis1D twoModeAdjointWeight1D
              (TauCeti.PDE.dirichletForcing twoModeForcing1D))‖ =
        1 / (9 * Real.pi ^ 2) ∧
      0 < ‖TauCeti.W1p0.valueL
          (twoModeExactSol1D -
            pgSolution (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2))
              twoModeTrialBasis1D twoModeAdjointWeight1D
              (TauCeti.PDE.dirichletForcing twoModeForcing1D))‖ ∧
      ∀ (Ns : ℕ), 0 < Ns →
        IsBestApprox (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2))
          (Submodule.span ℝ (Set.range twoModeTrialBasis1D)) twoModeExactSol1D
          (pgSolution (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2))
            twoModeTrialBasis1D twoModeAdjointWeight1D
            (TauCeti.PDE.dirichletForcing twoModeForcing1D)) ∧
        ‖TauCeti.W1p0.valueL
            (twoModeExactSol1D -
              bnetEval (sensorMatrix witnessNet2 (midpointNode1D Ns) *
                Matrix.diagonal (midpointWeight1D Ns))
                (midpointNode1D Ns) twoModeForcingEval1D twoModeTrialBasis1D)‖ ≤
          ‖TauCeti.W1p0.valueL
              (twoModeExactSol1D -
                pgSolution
                  (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2))
                  twoModeTrialBasis1D twoModeAdjointWeight1D
                  (TauCeti.PDE.dirichletForcing twoModeForcing1D))‖ +
            (‖twoModeForcing1D‖ *
              ∑ i : Fin 2,
                ‖TauCeti.W1p.valueL ((twoModeAdjointWeight1D i :
                  TauCeti.W1p volume unitIntervalOpen 2) - witnessANNSobolev2 i)‖ +
              (∑ i : Fin 2, |witnessQuadVec i|) * ((Ns : ℝ) ^ (-1 : ℝ))) := by
  have hproj := norm_projError_twoModeExactSol1D
  refine ⟨dims_witnessANN2.1, twoModeForcing1D_ne_zero, isWeakSolution_twoModeExactSol1D,
    pgSolution_twoModeExactSol1D, hproj.1, hproj.2.trans_eq hproj.1.symm, fun Ns hNs ↦ ?_⟩
  let ι₀ := TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2)
  have hbound := pgVarmion_generalization_error_bound_dirichlet
    pureDiffusionFormDirichlet1D ι₀ twoModeForcing1D twoModeForcingEval1D coeFn_twoModeForcing1D_ae
    twoModeTrialBasis1D twoModeAdjointWeight1D linearIndependent_twoModeTrialBasis1D
    injective_domRestrict_twoModeTrialBasis1D adjoint_twoModeAdjointWeight1D
    isWeakSolution_twoModeExactSol1D witnessNet2 witnessANNSobolev2
    (witness_ae_of_orthonormal ι₀ twoModeTrialBasis1D orthonormal_twoModeTrialBasis1D) hNs
    (midpointNode1D Ns) (midpointWeight1D Ns) witnessQuadVec (α := 1)
    (witness_dom_quad_of_orthonormal ι₀ twoModeTrialBasis1D orthonormal_twoModeTrialBasis1D hNs)
  exact ⟨hbound.1, add_one_div_sqrt_mul_le hbound.2 gramMassMinEigenvalue_twoModeTrialBasis1D⟩

end DirichletTwoModeWitness

/-! ### Section 4: End-to-End 2-Mode Mixed-Boundary Witness with Nonzero Neumann Flux -/

section MixedTwoModeWitness

private lemma endpoint1D_mem_frontier {t : ℝ} (ht : |t - 1 / 2| = 1 / 2) :
    realToEuclid1 t ∈ frontier (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [unitIntervalOpen_coe_eq_ball,
    frontier_ball (WithLp.toLp 2 ![1 / 2]) (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Metric.mem_sphere, show WithLp.toLp 2 ![1 / 2] = realToEuclid1 (1 / 2) from rfl,
    realToEuclid1.isometry.dist_eq, Real.dist_eq]
  exact ht

private lemma euclideanSurfaceMeasure_singleton_of_mem_frontier
    {p : EuclideanSpace ℝ (Fin 1)}
    (hp : p ∈ frontier (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :
    TauCeti.PDE.euclideanSurfaceMeasure
        (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) {p} = 1 := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_apply _ (measurableSet_singleton p),
    Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hp), Nat.sub_self,
    Measure.euclideanHausdorffMeasure_zero]
  exact Measure.hausdorffMeasure_zero_singleton p

/-- The 0-dimensional Euclidean surface measure of `{0}` on `unitIntervalOpen` equals `1`. -/
theorem euclideanSurfaceMeasure_leftEndpoint1D :
    TauCeti.PDE.euclideanSurfaceMeasure
        (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) {leftEndpoint1D} = 1 := by
  rw [leftEndpoint1D_def]
  exact euclideanSurfaceMeasure_singleton_of_mem_frontier
    (endpoint1D_mem_frontier (t := 0) (by norm_num))

/-- The 0-dimensional Euclidean surface measure of `{1}` on `unitIntervalOpen` equals `1`. -/
theorem euclideanSurfaceMeasure_rightEndpoint1D :
    TauCeti.PDE.euclideanSurfaceMeasure
        (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) {rightEndpoint1D} = 1 := by
  rw [rightEndpoint1D_def]
  exact euclideanSurfaceMeasure_singleton_of_mem_frontier
    (endpoint1D_mem_frontier (t := 1) (by norm_num))

private lemma isCoercive_pureDiffusionMixed_of_pos_surface {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓ : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand
        (advectionDiffusionMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsCoercive (advectionDiffusionFormMixed hd hΩ ΓD hcoeff) := by
  obtain ⟨C, hC, hpoinc⟩ := TauCeti.PDE.exists_poincare_scalarMixedDirichlet hd hΩ hconn hΓ
  refine ⟨C, hC, fun u₀ ↦ ?_⟩
  rw [advectionDiffusionFormMixed_apply hd hΩ ΓD hcoeff u₀ u₀, advectionDiffusionForm_apply hcoeff]
  have hint : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ((1 : ℝ) * ⟪TauCeti.W1p.gradient (u₀ : TauCeti.W1p volume Ω 2) x,
            TauCeti.W1p.gradient (u₀ : TauCeti.W1p volume Ω 2) x⟫_ℝ +
          ⟪(0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x,
            TauCeti.W1p.gradient (u₀ : TauCeti.W1p volume Ω 2) x⟫_ℝ *
              TauCeti.W1p.value (u₀ : TauCeti.W1p volume Ω 2) x)) =
      ‖TauCeti.W1p.gradient (u₀ : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq
      (u₀ : TauCeti.W1p volume Ω 2)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp)
  rw [hint, mul_assoc, ← sq, ← Submodule.norm_coe u₀]
  exact hpoinc (u₀ : TauCeti.W1p volume Ω 2) u₀.2

/-- Mixed-Dirichlet pure-diffusion (`κ = 1`) continuous bilinear form on `H¹((0, 1), {0})`. -/
def pureDiffusionFormMixed1D :
    TauCeti.PDE.scalarMixedDirichletSubmodule Nat.one_pos
        isBoundedLipschitzDomain_unitIntervalOpen {leftEndpoint1D} →L[ℝ]
      TauCeti.PDE.scalarMixedDirichletSubmodule Nat.one_pos
        isBoundedLipschitzDomain_unitIntervalOpen {leftEndpoint1D} →L[ℝ] ℝ :=
  advectionDiffusionFormMixed Nat.one_pos isBoundedLipschitzDomain_unitIntervalOpen
    {leftEndpoint1D} (zeroDriftDiffusionMemLp1D 1)

/-- Definitional unfolding of `pureDiffusionFormMixed1D`. -/
theorem pureDiffusionFormMixed1D_def :
    pureDiffusionFormMixed1D =
      advectionDiffusionFormMixed Nat.one_pos isBoundedLipschitzDomain_unitIntervalOpen
        {leftEndpoint1D} (zeroDriftDiffusionMemLp1D 1) := by rfl

/-- Coercivity of the 1D pure-diffusion (`κ = 1`) bilinear form on the mixed-Dirichlet Sobolev
subspace `H¹((0, 1), {0})` vanishing at the left endpoint `{0}`. -/
theorem isCoercive_pureDiffusionMixed1D : IsCoercive pureDiffusionFormMixed1D :=
  isCoercive_pureDiffusionMixed_of_pos_surface Nat.one_pos isBoundedLipschitzDomain_unitIntervalOpen
    (by rw [unitIntervalOpen_coe_eq_ball]; exact (convex_ball _ _).isPreconnected)
    (by rw [euclideanSurfaceMeasure_leftEndpoint1D]; exact zero_lt_one)
    (zeroDriftDiffusionMemLp1D 1)

/-- Continuous Sobolev inclusion of `H¹((0, 1), {0})` into `W^{1,2}(unitIntervalOpen)`. -/
def mixedSubtypeL1D :
    TauCeti.PDE.scalarMixedDirichletSubmodule Nat.one_pos
        isBoundedLipschitzDomain_unitIntervalOpen {leftEndpoint1D} →L[ℝ]
      TauCeti.W1p volume unitIntervalOpen 2 :=
  (TauCeti.PDE.scalarMixedDirichletSubmodule Nat.one_pos
    isBoundedLipschitzDomain_unitIntervalOpen {leftEndpoint1D}).subtypeL

/-- Continuous `L²(unitIntervalOpen)` value projection on `H¹((0, 1), {0})`. -/
def mixedValueL1D :
    TauCeti.PDE.scalarMixedDirichletSubmodule Nat.one_pos
        isBoundedLipschitzDomain_unitIntervalOpen {leftEndpoint1D} →L[ℝ]
      Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
  TauCeti.W1p.valueL.comp mixedSubtypeL1D

/-- Definitional unfolding of `mixedValueL1D`. -/
theorem mixedValueL1D_def : mixedValueL1D = TauCeti.W1p.valueL.comp mixedSubtypeL1D := by rfl

/-- Pointwise evaluation of `mixedValueL1D`. -/
@[simp, grind =]
theorem mixedValueL1D_apply
    (v : TauCeti.PDE.scalarMixedDirichletSubmodule Nat.one_pos
      isBoundedLipschitzDomain_unitIntervalOpen {leftEndpoint1D}) :
    mixedValueL1D v = TauCeti.W1p.value (v : TauCeti.W1p volume unitIntervalOpen 2) :=
  TauCeti.W1p.valueL_apply (v : TauCeti.W1p volume unitIntervalOpen 2)

/-- Two-mode sine trial basis lifted into the mixed-Dirichlet Sobolev space `H¹((0, 1), {0})`. -/
def twoModeMixedTrialBasis1D (i : Fin 2) :
    TauCeti.PDE.scalarMixedDirichletSubmodule Nat.one_pos
      isBoundedLipschitzDomain_unitIntervalOpen {leftEndpoint1D} :=
  ⟨(twoModeTrialBasis1D i : TauCeti.W1p volume unitIntervalOpen 2),
    TauCeti.PDE.w1p0Submodule_le_scalarMixedDirichletSubmodule Nat.one_pos
      isBoundedLipschitzDomain_unitIntervalOpen {leftEndpoint1D} (twoModeTrialBasis1D i).2⟩

/-- `L²(0, 1)`-orthonormality of `twoModeMixedTrialBasis1D`. -/
theorem orthonormal_twoModeMixedTrialBasis1D :
    Orthonormal ℝ (fun i : Fin 2 ↦ mixedValueL1D (twoModeMixedTrialBasis1D i)) := by
  have heq : (fun i : Fin 2 ↦ mixedValueL1D (twoModeMixedTrialBasis1D i)) =
      fun i : Fin 2 ↦ TauCeti.W1p0.valueL (twoModeTrialBasis1D i) := by
    ext i : 1
    exact (mixedValueL1D_apply (twoModeMixedTrialBasis1D i)).trans
      (TauCeti.W1p0.valueL_apply (twoModeTrialBasis1D i)).symm
  rw [heq]; exact orthonormal_twoModeTrialBasis1D

/-- Linear independence of `twoModeMixedTrialBasis1D` in `H¹((0, 1), {0})`. -/
theorem linearIndependent_twoModeMixedTrialBasis1D :
    LinearIndependent ℝ twoModeMixedTrialBasis1D :=
  LinearIndependent.of_comp mixedValueL1D.toLinearMap
    orthonormal_twoModeMixedTrialBasis1D.linearIndependent

/-- Injectivity of `mixedValueL1D` restricted to `span twoModeMixedTrialBasis1D`. -/
theorem injective_domRestrict_twoModeMixedTrialBasis1D :
    Function.Injective
      (mixedValueL1D.toLinearMap.domRestrict
        (Submodule.span ℝ (Set.range twoModeMixedTrialBasis1D))) := by
  intro u v huv
  refine Subtype.ext (Subtype.ext (TauCeti.W1p.ext_value ?_))
  exact (mixedValueL1D_apply u.1).symm.trans (huv.trans (mixedValueL1D_apply v.1))

/-- Optimal adjoint weighting functions in `H¹((0, 1), {0})` for `twoModeMixedTrialBasis1D`. -/
def twoModeMixedAdjointWeight1D (i : Fin 2) :
    TauCeti.PDE.scalarMixedDirichletSubmodule Nat.one_pos
      isBoundedLipschitzDomain_unitIntervalOpen {leftEndpoint1D} :=
  adjointWeighting isCoercive_pureDiffusionMixed1D mixedValueL1D (twoModeMixedTrialBasis1D i)

private instance instIsFiniteMeasureSurfaceUnitIntervalOpen :
    IsFiniteMeasure
      ((TauCeti.PDE.euclideanSurfaceMeasure
        (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))).restrict {rightEndpoint1D}) := by
  have : IsFiniteMeasure
      (TauCeti.PDE.euclideanSurfaceMeasure (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
    TauCeti.PDE.isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain
      isBoundedLipschitzDomain_unitIntervalOpen
  infer_instance

/-- Nonzero unit Neumann boundary flux `η ≡ 1` in `L²({1}, σ_∂ ⌞ {1})` at `rightEndpoint1D`. -/
def unitNeumannFlux1D :
    Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))).restrict {rightEndpoint1D}) :=
  Lp.const 2 _ 1

/-- Almost-everywhere evaluation of `unitNeumannFlux1D` as the constant function `1`. -/
theorem coeFn_unitNeumannFlux1D_ae :
    (unitNeumannFlux1D : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
      (TauCeti.PDE.euclideanSurfaceMeasure
        (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))).restrict {rightEndpoint1D}]
      fun _ ↦ (1 : ℝ) :=
  Lp.coeFn_const 2 _ 1

/-- Non-degeneracy (`η ≠ 0`) of the Neumann boundary flux `unitNeumannFlux1D`. -/
theorem unitNeumannFlux1D_ne_zero : unitNeumannFlux1D ≠ 0 := by
  intro h0
  have hae : ∀ᵐ _ ∂(TauCeti.PDE.euclideanSurfaceMeasure
      (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))).restrict {rightEndpoint1D},
      (1 : ℝ) = 0 := by
    filter_upwards [coeFn_unitNeumannFlux1D_ae.symm,
      h0 ▸ Lp.coeFn_zero ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
        (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))).restrict {rightEndpoint1D})]
      with _ h1 h2
    exact h1.trans h2
  have hmeas0 : ((TauCeti.PDE.euclideanSurfaceMeasure
      (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))).restrict {rightEndpoint1D})
      {x | ¬((1 : ℝ) = 0)} = 0 := ae_iff.mp hae
  have huniv : {x : EuclideanSpace ℝ (Fin 1) | ¬((1 : ℝ) = 0)} = Set.univ := by ext; simp
  rw [huniv, Measure.restrict_apply_univ, euclideanSurfaceMeasure_rightEndpoint1D] at hmeas0
  exact one_ne_zero hmeas0

/-- Mixed-boundary PDE forcing functional combining bulk forcing `twoModeForcing1D` on `(0, 1)` and
nonzero Neumann flux `unitNeumannFlux1D` at `{1}`. -/
def twoModeMixedForcing1D :
    StrongDual ℝ
      (TauCeti.PDE.scalarMixedDirichletSubmodule Nat.one_pos
        isBoundedLipschitzDomain_unitIntervalOpen {leftEndpoint1D}) :=
  (pdeForcingFunctional Nat.one_pos isBoundedLipschitzDomain_unitIntervalOpen
    {rightEndpoint1D} twoModeForcing1D unitNeumannFlux1D).comp mixedSubtypeL1D

/-- Definitional unfolding of `twoModeMixedForcing1D`. -/
theorem twoModeMixedForcing1D_def :
    twoModeMixedForcing1D =
      (pdeForcingFunctional Nat.one_pos isBoundedLipschitzDomain_unitIntervalOpen
        {rightEndpoint1D} twoModeForcing1D unitNeumannFlux1D).comp mixedSubtypeL1D := by rfl

/-- Exact Lax–Milgram weak solution in `H¹((0, 1), {0})` of the mixed Dirichlet–Neumann problem. -/
def twoModeMixedExactSol1D :
    TauCeti.PDE.scalarMixedDirichletSubmodule Nat.one_pos
      isBoundedLipschitzDomain_unitIntervalOpen {leftEndpoint1D} :=
  weakSolution isCoercive_pureDiffusionMixed1D twoModeMixedForcing1D

/-- **End-to-end 2-mode mixed Dirichlet–Neumann PG-VarMiON witness**: instantiates the full
`pgVarmion_generalization_error_bound` on `H¹((0, 1), {0})` (`N = 2`, `Γ_D = {0}`, `Γ_η = {1}`,
`Nb = 1`) with nonzero bulk forcing `twoModeForcing1D ≠ 0`, nonzero Neumann boundary flux
`unitNeumannFlux1D ≠ 0` on `{1}`, hidden-layer `hatAct` network `witnessANN2` (active on `{1}`),
exact 1-point boundary quadrature (`C_η = 0`), and first-order composite midpoint interior
quadrature (`α = 1`) for all `Ns ≥ 1`. -/
theorem endToEnd_pgVarmion_mixed_twoMode :
    witnessANN2.hiddenLength = 1 ∧
      witnessNet2 1 rightEndpoint1D = 1 ∧
      twoModeForcing1D ≠ 0 ∧
      unitNeumannFlux1D ≠ 0 ∧
      IsWeakSolution pureDiffusionFormMixed1D twoModeMixedForcing1D twoModeMixedExactSol1D ∧
      ∀ (Ns : ℕ), 0 < Ns →
        IsBestApprox mixedValueL1D (Submodule.span ℝ (Set.range twoModeMixedTrialBasis1D))
          twoModeMixedExactSol1D
          (pgSolution mixedValueL1D twoModeMixedTrialBasis1D twoModeMixedAdjointWeight1D
            twoModeMixedForcing1D) ∧
        ‖mixedValueL1D
            (twoModeMixedExactSol1D -
              pgVarmionEval witnessNet2 witnessNet2 (midpointNode1D Ns) (midpointWeight1D Ns)
                (fun _ : Fin 1 ↦ rightEndpoint1D) (fun _ : Fin 1 ↦ (1 : ℝ))
                twoModeForcingEval1D (fun _ ↦ 1) twoModeMixedTrialBasis1D)‖ ≤
          ‖mixedValueL1D
              (twoModeMixedExactSol1D -
                pgSolution mixedValueL1D twoModeMixedTrialBasis1D twoModeMixedAdjointWeight1D
                  twoModeMixedForcing1D)‖ +
            (‖twoModeForcing1D‖ *
                ∑ i : Fin 2,
                  ‖TauCeti.W1p.valueL
                    (mixedSubtypeL1D (twoModeMixedAdjointWeight1D i) - witnessANNSobolev2 i)‖ +
              ‖TauCeti.PDE.frontierTraceEuclidL Nat.one_pos
                  isBoundedLipschitzDomain_unitIntervalOpen‖ *
                ‖unitNeumannFlux1D‖ *
                ∑ i : Fin 2,
                  ‖mixedSubtypeL1D (twoModeMixedAdjointWeight1D i) - witnessANNSobolev2 i‖ +
              max (∑ i : Fin 2, |witnessQuadVec i|) (∑ i : Fin 2, |(0 : Fin 2 → ℝ) i|) *
                ((Ns : ℝ) ^ (-1 : ℝ) + ((1 : ℕ) : ℝ) ^ (-1 : ℝ))) := by
  have hnet_right : witnessNet2 1 rightEndpoint1D = 1 := by
    rw [witnessNet2_apply]
    have hx : (![rightEndpoint1D 0] : Fin 1 → ℝ) = ![(1 : ℝ)] := by
      ext j; fin_cases j; simp [rightEndpoint1D_def]
    rw [hx]; exact witnessANN2_nontrivial_values.2
  have hu_weak :
      IsWeakSolution pureDiffusionFormMixed1D twoModeMixedForcing1D twoModeMixedExactSol1D :=
    isWeakSolution_weakSolution isCoercive_pureDiffusionMixed1D twoModeMixedForcing1D
  refine ⟨dims_witnessANN2.1, hnet_right, twoModeForcing1D_ne_zero, unitNeumannFlux1D_ne_zero,
    hu_weak, fun Ns hNs ↦ ?_⟩
  have hmeas_right :
      (TauCeti.PDE.euclideanSurfaceMeasure
        (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))).real {rightEndpoint1D} = 1 := by
    rw [Measure.real, euclideanSurfaceMeasure_rightEndpoint1D, ENNReal.toReal_one]
  have hquad_bdry : ∀ i : Fin 2,
      |(∑ _k : Fin 1,
          (1 : ℝ) *
            approxWeightingFun (Matrix.gramMass mixedValueL1D.toLinearMap twoModeMixedTrialBasis1D)
              witnessNet2 i rightEndpoint1D *
            (1 : ℝ)) -
        ∫ z in ({rightEndpoint1D} : Set (EuclideanSpace ℝ (Fin 1))),
          approxWeightingFun (Matrix.gramMass mixedValueL1D.toLinearMap twoModeMixedTrialBasis1D)
            witnessNet2 i z * (1 : ℝ)
          ∂TauCeti.PDE.euclideanSurfaceMeasure
            (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))| ≤
        (0 : Fin 2 → ℝ) i * (((1 : ℕ) : ℝ) ^ (-1 : ℝ)) := fun i ↦ by
    rw [approxWeightingFun_gramMass_of_orthonormal mixedValueL1D twoModeMixedTrialBasis1D
      orthonormal_twoModeMixedTrialBasis1D witnessNet2,
      MeasureTheory.integral_singleton, hmeas_right]
    simp
  have hmin : gramMassMinEigenvalue mixedValueL1D twoModeMixedTrialBasis1D
      linearIndependent_twoModeMixedTrialBasis1D
      injective_domRestrict_twoModeMixedTrialBasis1D = 1 :=
    gramMassMinEigenvalue_eq_one_of_orthonormal mixedValueL1D twoModeMixedTrialBasis1D
      orthonormal_twoModeMixedTrialBasis1D linearIndependent_twoModeMixedTrialBasis1D
      injective_domRestrict_twoModeMixedTrialBasis1D
  have hadj : ∀ (i : Fin 2) (w : TauCeti.PDE.scalarMixedDirichletSubmodule Nat.one_pos
        isBoundedLipschitzDomain_unitIntervalOpen {leftEndpoint1D}),
      pureDiffusionFormMixed1D w (twoModeMixedAdjointWeight1D i) =
        ⟪mixedValueL1D w, mixedValueL1D (twoModeMixedTrialBasis1D i)⟫_ℝ :=
    fun i w ↦ apply_adjointWeighting_eq isCoercive_pureDiffusionMixed1D mixedValueL1D w
      (twoModeMixedTrialBasis1D i)
  have hbound := pgVarmion_generalization_error_bound Nat.one_pos
    isBoundedLipschitzDomain_unitIntervalOpen {rightEndpoint1D} pureDiffusionFormMixed1D
    mixedSubtypeL1D mixedValueL1D twoModeForcing1D unitNeumannFlux1D twoModeForcingEval1D
    (fun _ ↦ 1) coeFn_twoModeForcing1D_ae coeFn_unitNeumannFlux1D_ae twoModeMixedTrialBasis1D
    twoModeMixedAdjointWeight1D linearIndependent_twoModeMixedTrialBasis1D
    injective_domRestrict_twoModeMixedTrialBasis1D hadj hu_weak witnessNet2
    (fun k ↦ (continuous_witnessNet2 k).continuousOn) witnessANNSobolev2
    (witness_ae_of_orthonormal mixedValueL1D twoModeMixedTrialBasis1D
      orthonormal_twoModeMixedTrialBasis1D)
    hNs Nat.one_pos (midpointNode1D Ns) (midpointWeight1D Ns) (fun _ ↦ rightEndpoint1D)
    (fun _ ↦ 1) witnessQuadVec 0 (α := 1) (αb := 1)
    (witness_dom_quad_of_orthonormal mixedValueL1D twoModeMixedTrialBasis1D
      orthonormal_twoModeMixedTrialBasis1D hNs)
    hquad_bdry
  exact ⟨hbound.1, add_one_div_sqrt_mul_le hbound.2 hmin⟩

end MixedTwoModeWitness

end Papers.arxiv_2503_04024
