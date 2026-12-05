module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Ivanov, "An etude on a
   renormalization", arXiv:2504.12818, https://arxiv.org/abs/2504.12818, DOI:
   https://doi.org/10.1142/S0219025725500092. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2504_12818.Defs
public import Papers.arxiv_2504_12818.DirichletBallGreen
public import Papers.arxiv_2504_12818.WickDiagrams
public import TauCeti.Analysis.InnerProductSpace.L2.Product
public import TauCeti.Analysis.PDE.Spectrum.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential
import TauCeti.Analysis.PDE.GreenFunction.Ball
import TauCeti.Analysis.PDE.GreenFunction.Planar
import TauCeti.Analysis.PDE.Spectrum.Sequence
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Dirichlet-Laplacian Spectrum and Trace Identities on the Unit Ball

Formalization of `Example 1` (`\label{34-e-7}`, `34_eng.tex:123-144`) in A. V. Ivanov's
*An etude on a renormalization* (`arXiv:2504.12818`, DOI `10.1142/S0219025725500092`) on the
canonical `TauCeti` Dirichlet-Laplacian spectrum and `unitBallGreenKernel` carriers (`n ≥ 2`).

## Main declarations

- `Papers.arxiv_2504_12818.unitBallEigenbasis`,
  `Papers.arxiv_2504_12818.unitBallEigenvalues`: countable `L²(B)` orthonormal eigenbasis and
  positive monotone sequence `0 < β_0 ≤ β_1 ≤ ... → +∞` of Dirichlet `-Δ` eigenvalues on the
  `n`-dimensional unit ball `B ⊂ ℝ^n` (`n ≥ 2`).
- `Papers.arxiv_2504_12818.unitBallGreenOp_eigenmode`,
  `Papers.arxiv_2504_12818.inner_unitBallGreenOp_eq_tsum`: spectral diagonalization
  `unitBallGreenOp (φ_j) = β_j⁻¹ • φ_j`.
- `Papers.arxiv_2504_12818.unitBallEigenvalues_inBClass2`: `β ∈ B_2` for `n = 2, 3`, proved via
  `HilbertBasis.prod` Hilbert–Schmidt Parseval on `unitBallGreenKernel_memLp_two_prod`.
- `Papers.arxiv_2504_12818.unitBallEigenvalues_not_inBClass1`: `β ∉ B_1` (`b_1(β) = +∞`) for
  every dimension `n ≥ 2` via dyadic subcube orthonormal test vectors and Bessel's inequality.
- `Papers.arxiv_2504_12818.unitBall_cyclic_trace_eq_bSum`: repaired cyclic Green trace identity
  `∫_{B^k} ∏ G(x_m, x_{m+1}) = b_k(β)` for `n = 2, 3` and `k ≥ 2`, plus strict positivity of the
  unclosed double integral `unitBall_unclosed_green_integral_pos`.
-/

noncomputable section

namespace Papers.arxiv_2504_12818

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

public section

/-! ### Dirichlet-Laplacian eigenbasis and spectrum on the unit ball -/

private structure UnitBallSpecData (n : ℕ) where
  basis : HilbertBasis ℕ ℝ
    (Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)))
  vals : ℕ → ℝ
  modes : ℕ → W1p0 volume (unitBallOpens n) 2
  vals_zero_pos : 0 < vals 0
  vals_mono : Monotone vals
  vals_tendsto : Tendsto vals atTop atTop
  modes_val : ∀ k, W1p.value (modes k : W1p volume (unitBallOpens n) 2) = basis k
  modes_eigen : ∀ (k : ℕ) (v : W1p0 volume (unitBallOpens n) 2),
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
        (modes k : W1p volume (unitBallOpens n) 2) (v : W1p volume (unitBallOpens n) 2) =
      vals k * ⟪W1p.value (modes k : W1p volume (unitBallOpens n) 2),
        W1p.value (v : W1p volume (unitBallOpens n) 2)⟫_ℝ
  eigen_iff : ∀ κ : ℝ,
    IsDirichletEigenvalue volume (unitBallOpens n) (fun _ ↦ 1) 0 0 κ ↔ ∃ k, vals k = κ

private lemma nonempty_unitBallSpecData (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (UnitBallSpecData n) := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    have hne : (unitBallOpens (m + 1) : Set (EuclideanSpace ℝ (Fin (m + 1)))).Nonempty :=
      ⟨0, by simp⟩
    have hex :=
      TauCeti.PDE.exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone
        (Omega := unitBallOpens (m + 1)) isBounded_ball hne
    refine hex.elim fun basis h ↦ h.elim fun vals h ↦ h.elim fun modes h ↦ ?_
    exact ⟨⟨basis, vals, modes, h.1, h.2.1, h.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

private noncomputable def unitBallSpec (n : ℕ) (hn : 2 ≤ n) : UnitBallSpecData n :=
  Classical.choice (nonempty_unitBallSpecData n (by omega))

private lemma unitBall_exists_isCoercive (n : ℕ) (hn : 1 ≤ n) :
    ∃ hcoeff : MemLp (fun _ : EuclideanSpace ℝ (Fin n) ↦
        energyIntegrand (1 : Matrix (Fin n) (Fin n) ℝ) 0 0) ⊤
        (volume.restrict (unitBallOpens n)),
      IsCoercive (energyFormH1L0 hcoeff) := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    exact TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded
      (Omega := unitBallOpens (m + 1)) isBounded_ball

/-- Orthonormal Hilbert basis of `L²(ball 0 1)` consisting of Dirichlet `-Δ` eigenfunctions on
the `n`-dimensional unit ball (`n ≥ 2`). -/
def unitBallEigenbasis (n : ℕ) (hn : 2 ≤ n) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) :=
  (unitBallSpec n hn).basis

/-- Countable monotone Dirichlet `-Δ` eigenvalue sequence `0 < β_0 ≤ β_1 ≤ ... → +∞` on the
`n`-dimensional unit ball (`n ≥ 2`). -/
def unitBallEigenvalues (n : ℕ) (hn : 2 ≤ n) : ℕ → ℝ :=
  (unitBallSpec n hn).vals

theorem unitBallEigenvalues_pos (n : ℕ) (hn : 2 ≤ n) (j : ℕ) :
    0 < unitBallEigenvalues n hn j :=
  (unitBallSpec n hn).vals_zero_pos.trans_le ((unitBallSpec n hn).vals_mono (Nat.zero_le j))

theorem unitBallEigenvalues_monotone (n : ℕ) (hn : 2 ≤ n) :
    Monotone (unitBallEigenvalues n hn) :=
  (unitBallSpec n hn).vals_mono

theorem unitBallEigenvalues_tendsto_atTop (n : ℕ) (hn : 2 ≤ n) :
    Tendsto (unitBallEigenvalues n hn) atTop atTop :=
  (unitBallSpec n hn).vals_tendsto

theorem isDirichletEigenvalue_iff_unitBallEigenvalues (n : ℕ) (hn : 2 ≤ n) (κ : ℝ) :
    IsDirichletEigenvalue volume (unitBallOpens n) (fun _ ↦ 1) 0 0 κ ↔
      ∃ j : ℕ, unitBallEigenvalues n hn j = κ :=
  (unitBallSpec n hn).eigen_iff κ

private lemma unitBall_energyFormH1_smul_left {n : ℕ} (c : ℝ)
    (u v : W1p0 volume (unitBallOpens n) 2) :
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
        ((c • u : W1p0 volume (unitBallOpens n) 2) : W1p volume (unitBallOpens n) 2)
        (v : W1p volume (unitBallOpens n) 2) =
      c * energyFormH1 (fun _ ↦ 1) 0 0
        (u : W1p volume (unitBallOpens n) 2) (v : W1p volume (unitBallOpens n) 2) := by
  rw [energyFormH1_one_zero_zero_eq_inner, energyFormH1_one_zero_zero_eq_inner]
  change ⟪W1p.gradient (c • (u : W1p volume (unitBallOpens n) 2)),
    W1p.gradient (v : W1p volume (unitBallOpens n) 2)⟫_ℝ = _
  rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply, inner_smul_left, conj_trivial]

private lemma unitBallSpec_weakSolution {n : ℕ} (d : UnitBallSpecData n) (j : ℕ)
    (hβpos : 0 < d.vals j) :
    IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
      (d.basis j) ((d.vals j)⁻¹ • d.modes j) := by
  rw [TauCeti.PDE.isWeakSolutionDirichlet_iff]
  intro v
  rw [unitBall_energyFormH1_smul_left, d.modes_eigen j v, d.modes_val j, ← mul_assoc,
    inv_mul_cancel₀ hβpos.ne', one_mul, L2.inner_def]
  have hrhs : (∫ x in (unitBallOpens n : Set (EuclideanSpace ℝ (Fin n))),
        (d.basis j) x * (W1p.value (v : W1p volume (unitBallOpens n) 2)) x) =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        (d.basis j) x * (W1p.value (v : W1p volume (unitBallOpens n) 2)) x := rfl
  rw [hrhs]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [mul_comm]
  exact RCLike.inner_apply _ _

private lemma unitBallSpec_value_smul {n : ℕ} (d : UnitBallSpecData n) (j : ℕ) :
    W1p.value (((d.vals j)⁻¹ • d.modes j : W1p0 volume (unitBallOpens n) 2) :
        W1p volume (unitBallOpens n) 2) =
      (d.vals j)⁻¹ • d.basis j := by
  refine Lp.ext ?_
  have hw_coe : (((d.vals j)⁻¹ • d.modes j : W1p0 volume (unitBallOpens n) 2) :
        W1p volume (unitBallOpens n) 2) =
      (d.vals j)⁻¹ • (d.modes j : W1p volume (unitBallOpens n) 2) := rfl
  rw [hw_coe]
  filter_upwards [W1p.value_smul_ae (d.vals j)⁻¹ (d.modes j : W1p volume (unitBallOpens n) 2),
    Lp.coeFn_smul (d.vals j)⁻¹ (d.basis j)] with x hx1 hx2
  rw [hx1, hx2, d.modes_val j]

/-- Every Dirichlet eigenfunction `φ_j` is an eigenvector of `unitBallGreenOp` with eigenvalue
`β_j⁻¹`. -/
theorem unitBallGreenOp_eigenmode {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    unitBallGreenOp n hn (unitBallEigenbasis n hn j) =
      (unitBallEigenvalues n hn j)⁻¹ • unitBallEigenbasis n hn j := by
  obtain ⟨hcoeff, hcoercive⟩ := unitBall_exists_isCoercive n (by omega)
  have hw := unitBallSpec_weakSolution (unitBallSpec n hn) j (unitBallEigenvalues_pos n hn j)
  have hweq := TauCeti.PDE.eq_weakSolutionDirichlet hcoeff hcoercive hw
  have hval := unitBallSpec_value_smul (unitBallSpec n hn) j
  change unitBallGreenOp n hn ((unitBallSpec n hn).basis j) =
    ((unitBallSpec n hn).vals j)⁻¹ • (unitBallSpec n hn).basis j
  rw [unitBallGreenOp_eq_dirichletSolutionOperator hn hcoeff hcoercive,
    TauCeti.PDE.dirichletSolutionOperator_apply, ← hweq, hval]

theorem isSymmetric_unitBallGreenOp {n : ℕ} (hn : 2 ≤ n)
    (f g : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    ⟪unitBallGreenOp n hn f, g⟫_ℝ = ⟪f, unitBallGreenOp n hn g⟫_ℝ := by
  obtain ⟨hcoeff, hcoercive⟩ := unitBall_exists_isCoercive n (by omega)
  have hsymm : ∀ u v : W1p0 volume (unitBallOpens n) 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
        (u : W1p volume (unitBallOpens n) 2) (v : W1p volume (unitBallOpens n) 2) =
      energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p volume (unitBallOpens n) 2)
        (u : W1p volume (unitBallOpens n) 2) :=
    fun u v ↦ energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _
  rw [unitBallGreenOp_eq_dirichletSolutionOperator hn hcoeff hcoercive]
  exact TauCeti.PDE.isSymmetric_dirichletSolutionOperator hcoeff hcoercive hsymm f g

theorem hasSum_inner_unitBallGreenOp {n : ℕ} (hn : 2 ≤ n)
    (f g : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    HasSum (fun j ↦ (unitBallEigenvalues n hn j)⁻¹ *
        ⟪f, unitBallEigenbasis n hn j⟫_ℝ * ⟪unitBallEigenbasis n hn j, g⟫_ℝ)
      ⟪f, unitBallGreenOp n hn g⟫_ℝ := by
  let φ := unitBallEigenbasis n hn
  let β := unitBallEigenvalues n hn
  have hs := φ.hasSum_inner_mul_inner f (unitBallGreenOp n hn g)
  refine hs.congr_fun fun j ↦ ?_
  rw [← isSymmetric_unitBallGreenOp hn (φ j) g, unitBallGreenOp_eigenmode hn j,
    inner_smul_left, conj_trivial]
  ring

theorem inner_unitBallGreenOp_eq_tsum {n : ℕ} (hn : 2 ≤ n)
    (f g : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    ⟪f, unitBallGreenOp n hn g⟫_ℝ =
      ∑' j : ℕ, (unitBallEigenvalues n hn j)⁻¹ *
        ⟪f, unitBallEigenbasis n hn j⟫_ℝ * ⟪unitBallEigenbasis n hn j, g⟫_ℝ :=
  (hasSum_inner_unitBallGreenOp hn f g).tsum_eq.symm

/-! ### Spectral Hilbert–Schmidt expansion and `β ∈ B_2` (`n = 2, 3`) -/

/-- The unit-ball Dirichlet Green kernel viewed as an element of `L²(ball 0 1 × ball 0 1)`
for dimensions `n = 2, 3`. -/
def unitBallGreenKernelLp {n : ℕ} (hn : n = 2 ∨ n = 3) :
    Lp ℝ 2 ((volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).prod
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) :=
  (unitBallGreenKernel_memLp_two_prod hn).toLp (Function.uncurry (unitBallGreenKernel n))

theorem inner_prodBasis_unitBallGreenKernelLp {n : ℕ} (hn : n = 2 ∨ n = 3) (i k : ℕ) :
    ⟪(unitBallEigenbasis n (by omega)).prod (unitBallEigenbasis n (by omega)) (i, k),
      unitBallGreenKernelLp hn⟫_ℝ =
      if i = k then (unitBallEigenvalues n (by omega) k)⁻¹ else 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let ν : Measure E := volume.restrict (Metric.ball 0 1)
  let φ := unitBallEigenbasis n (by omega)
  let β := unitBallEigenvalues n (by omega)
  let B := φ.prod φ
  have hmem := unitBallGreenKernel_memLp_two_prod hn
  have hkerLp_coe :
      unitBallGreenKernelLp hn =ᵐ[ν.prod ν] Function.uncurry (unitBallGreenKernel n) :=
    hmem.coeFn_toLp
  have hprod_int : Integrable (fun p : E × E ↦ (B (i, k) p) * unitBallGreenKernel n p.1 p.2)
      (ν.prod ν) := by
    have hi : Integrable (fun p : E × E ↦ ⟪B (i, k) p, unitBallGreenKernelLp hn p⟫_ℝ)
        (ν.prod ν) :=
      L2.integrable_inner (B (i, k)) (unitBallGreenKernelLp hn)
    refine hi.congr ?_
    filter_upwards [hkerLp_coe] with p hp
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hp, Function.uncurry_apply_pair,
      mul_comm]
  have hB_eq : B (i, k) =ᵐ[ν.prod ν] fun p : E × E ↦ φ i p.1 * φ k p.2 :=
    HilbertBasis.coeFn_prod φ φ (i, k)
  have hker_int : Integrable (fun p : E × E ↦ (φ i p.1 * φ k p.2) * unitBallGreenKernel n p.1 p.2)
      (ν.prod ν) := by
    refine hprod_int.congr ?_
    filter_upwards [hB_eq] with p hp
    rw [hp]
  calc ⟪B (i, k), unitBallGreenKernelLp hn⟫_ℝ
    _ = ∫ p : E × E, ⟪B (i, k) p, unitBallGreenKernelLp hn p⟫_ℝ ∂(ν.prod ν) :=
        L2.inner_def (B (i, k)) (unitBallGreenKernelLp hn)
    _ = ∫ p : E × E, (φ i p.1 * φ k p.2) * unitBallGreenKernel n p.1 p.2 ∂(ν.prod ν) := by
        refine integral_congr_ae ?_
        filter_upwards [hB_eq, hkerLp_coe] with p hp1 hp2
        rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hp1, hp2,
          Function.uncurry_apply_pair, mul_comm]
    _ = ∫ x : E, ∫ y : E, (φ i x * φ k y) * unitBallGreenKernel n x y ∂ν ∂ν :=
        integral_prod _ hker_int
    _ = ∫ x : E, φ i x * (∫ y : E, unitBallGreenKernel n x y * φ k y ∂ν) ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        ring
    _ = ∫ x : E, φ i x * (unitBallGreenOp n (by omega) (φ k) x) ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_unitBallGreenOp (by omega) (φ k)] with x hx
        rw [hx]
    _ = ∫ x : E, ⟪φ i x, (unitBallGreenOp n (by omega) (φ k)) x⟫_ℝ ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
    _ = ⟪φ i, unitBallGreenOp n (by omega) (φ k)⟫_ℝ :=
        (L2.inner_def (φ i) (unitBallGreenOp n (by omega) (φ k))).symm
    _ = ⟪φ i, (β k)⁻¹ • φ k⟫_ℝ := by rw [unitBallGreenOp_eigenmode (by omega) k]
    _ = (β k)⁻¹ * ⟪φ i, φ k⟫_ℝ := inner_smul_right _ _ _
    _ = if i = k then (β k)⁻¹ else 0 := by
        rw [orthonormal_iff_ite.mp φ.orthonormal i k]
        split_ifs <;> ring

theorem hasSum_unitBallGreenKernelLp {n : ℕ} (hn : n = 2 ∨ n = 3) :
    HasSum (fun j : ℕ ↦ (unitBallEigenvalues n (by omega) j)⁻¹ •
        ((unitBallEigenbasis n (by omega)).prod (unitBallEigenbasis n (by omega)) (j, j)))
      (unitBallGreenKernelLp hn) := by
  let φ := unitBallEigenbasis n (by omega)
  let β := unitBallEigenvalues n (by omega)
  let B := φ.prod φ
  have hrepr := B.hasSum_repr (unitBallGreenKernelLp hn)
  have hdiag : (fun ik : ℕ × ℕ ↦ B.repr (unitBallGreenKernelLp hn) ik • B ik) =
      fun ik : ℕ × ℕ ↦ if ik.1 = ik.2 then (β ik.2)⁻¹ • B ik else 0 := by
    ext ⟨i, k⟩
    rw [HilbertBasis.repr_apply_apply, inner_prodBasis_unitBallGreenKernelLp hn i k]
    by_cases hik : i = k
    · simp only [hik, ↓reduceIte]; rfl
    · simp only [hik, ↓reduceIte, zero_smul]; rfl
  rw [hdiag] at hrepr
  have hinj : Function.Injective (fun j : ℕ ↦ (j, j)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hzero : ∀ ik ∉ Set.range (fun j : ℕ ↦ (j, j)),
      (if ik.1 = ik.2 then (β ik.2)⁻¹ • B ik else 0) = 0 := by
    rintro ⟨i, k⟩ hne
    simp only [Set.mem_range, not_exists] at hne
    have hik : i ≠ k := fun h ↦ hne i (by rw [h])
    simp [hik]
  have hcomp := (hinj.hasSum_iff hzero).mpr hrepr
  refine hcomp.congr_fun fun j ↦ ?_
  simp only [Function.comp_apply, ↓reduceIte]
  rfl

/-- For dimensions `n = 2` and `n = 3`, the Dirichlet-Laplacian eigenvalue sequence belongs to
`B_2` (`34_eng.tex:142-143`). -/
theorem unitBallEigenvalues_inBClass2 {n : ℕ} (hn : n = 2 ∨ n = 3) :
    InBClass 2 (unitBallEigenvalues n (by omega)) := by
  rw [inBClass_iff]
  refine ⟨fun j ↦ unitBallEigenvalues_pos n (by omega) j, ?_⟩
  let φ := unitBallEigenbasis n (by omega)
  have hsum : Summable fun ik : ℕ × ℕ ↦
      ‖⟪(φ.prod φ) ik, unitBallGreenKernelLp hn⟫_ℝ‖ ^ 2 :=
    (φ.prod φ).summable_norm_sq_inner (unitBallGreenKernelLp hn)
  have hcomp := hsum.comp_injective (show Function.Injective (fun j : ℕ ↦ (j, j)) from
    fun _ _ h ↦ (Prod.ext_iff.mp h).1)
  refine hcomp.congr fun j ↦ ?_
  dsimp only [Function.comp_def]
  rw [inner_prodBasis_unitBallGreenKernelLp hn j j]
  simp only [↓reduceIte, Real.norm_of_nonneg (inv_nonneg.mpr
    (unitBallEigenvalues_pos n (by omega) j).le)]

/-! ### Divergence `b_1(β) = +∞` for all `n ≥ 2` (`34_eng.tex:138-139`) -/

private lemma unitBallGreenKernel_integrableOn_closedBall {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1 / 4) :
    IntegrableOn (unitBallGreenKernel n x) (Metric.closedBall 0 (1 / 4)) volume := by
  have hisComp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)) :=
    isCompact_closedBall 0 (1 / 4)
  rcases eq_or_lt_of_le hn with rfl | hn3
  · let corr : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
      TauCeti.planarNewtonianKernel
        (1 - starRingEnd ℂ (euclidFin2EquivComplex x) * euclidFin2EquivComplex y)
    have hcont : ContinuousOn corr (Metric.closedBall 0 (1 / 4)) := by
      have hne : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
          1 - starRingEnd ℂ (euclidFin2EquivComplex x) * euclidFin2EquivComplex y ≠ 0 :=
        fun y hy ↦ by
          have hy' : ‖y‖ ≤ 1 / 4 := by simpa using hy
          have hm : ‖starRingEnd ℂ (euclidFin2EquivComplex x) * euclidFin2EquivComplex y‖ < 1 := by
            rw [norm_mul, Complex.norm_conj, euclidFin2EquivComplex.norm_map,
              euclidFin2EquivComplex.norm_map]
            nlinarith [norm_nonneg x, norm_nonneg y]
          exact sub_ne_zero.mpr fun h ↦ by
            have hn := congrArg norm h
            simp only [norm_one] at hn
            linarith
      have hnorm_cont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ‖1 - starRingEnd ℂ (euclidFin2EquivComplex x) * euclidFin2EquivComplex y‖)
          (Metric.closedBall 0 (1 / 4)) :=
        (continuous_const.sub
          (continuous_const.mul euclidFin2EquivComplex.continuous)).norm.continuousOn
      have hcorr_eq : corr = fun y : EuclideanSpace ℝ (Fin 2) ↦
          -(2 * Real.pi)⁻¹ * Real.log
            ‖1 - starRingEnd ℂ (euclidFin2EquivComplex x) * euclidFin2EquivComplex y‖ :=
        funext fun y ↦ TauCeti.planarNewtonianKernel_def _
      rw [hcorr_eq]
      exact continuousOn_const.mul (hnorm_cont.log fun y hy ↦ norm_ne_zero_iff.mpr (hne y hy))
    have hnewt : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
        TauCeti.planarNewtonianKernel (euclidFin2EquivComplex y - euclidFin2EquivComplex x))
        (Metric.closedBall 0 (1 / 4)) volume := by
      let e := euclidFin2EquivComplex
      let f := e.toHomeomorph.trans (Homeomorph.subLeft (e x))
      have hmp : MeasurePreserving f volume volume :=
        ((volume : Measure ℂ).measurePreserving_sub_left (e x)).comp
          euclidFin2EquivComplex_measurePreserving
      have hme : MeasurableEmbedding f :=
        (Homeomorph.subLeft (e x)).measurableEmbedding.comp e.toHomeomorph.measurableEmbedding
      have hint_c : IntegrableOn TauCeti.planarNewtonianKernel (Metric.closedBall (0 : ℂ) 1)
          volume :=
        TauCeti.locallyIntegrable_planarNewtonianKernel.integrableOn_isCompact
          (isCompact_closedBall 0 1)
      have hcomp := (hmp.integrableOn_comp_preimage hme).mpr hint_c
      have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) ⊆
          f ⁻¹' Metric.closedBall (0 : ℂ) 1 := fun y hy ↦ by
        rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
        have hy' : ‖y‖ ≤ 1 / 4 := by simpa using hy
        change ‖e x - e y‖ ≤ 1
        rw [← map_sub, e.norm_map]
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          _ ≤ 1 / 4 + 1 / 4 := add_le_add hx hy'
          _ ≤ 1 := by norm_num
      have hsym : (fun y ↦ TauCeti.planarNewtonianKernel (e y - e x)) =
          (TauCeti.planarNewtonianKernel ∘ f) := by
        ext y
        change TauCeti.planarNewtonianKernel (e y - e x) = TauCeti.planarNewtonianKernel (e x - e y)
        exact TauCeti.planarNewtonianKernel_sub_comm (e y) (e x)
      rw [hsym]
      exact hcomp.mono_set hsub
    have heq : (unitBallGreenKernel 2 x) = fun y ↦
        TauCeti.planarNewtonianKernel (euclidFin2EquivComplex y - euclidFin2EquivComplex x) -
          corr y := by
      ext y; rw [unitBallGreenKernel_two, TauCeti.planarGreenKernel_def]
    rw [heq]
    exact hnewt.sub (hcont.integrableOn_compact hisComp)
  · have hvol : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      TauCeti.volume_real_unitBall_pos n
    have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hlt : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < 2 - (n : ℝ) := by
      rw [finrank_euclideanSpace_fin]; linarith
    have hnewt : IntegrableOn (TauCeti.newtonianKernel n ∘ fun y ↦ y - x)
        (Metric.closedBall 0 (1 / 4)) volume := by
      have hi : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (2 - (n : ℝ)))
          (Metric.ball x 1) volume :=
        TauCeti.integrableOn_norm_sub_rpow_ball hlt x
      have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) ⊆ Metric.ball x 1 :=
        fun y hy ↦ by
          rw [Metric.mem_ball, dist_eq_norm]
          have hy' : ‖y‖ ≤ 1 / 4 := by simpa using hy
          calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
            _ ≤ 1 / 4 + 1 / 4 := add_le_add hy' hx
            _ < 1 := by norm_num
      have heq_f : (TauCeti.newtonianKernel n ∘ fun y ↦ y - x) = fun y ↦
          ((n : ℝ) * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
            ‖x - y‖ ^ (2 - (n : ℝ)) := by
        ext y; simp [TauCeti.newtonianKernel_def, norm_sub_rev y x]
      rw [heq_f]
      exact (hi.mono_set hsub).const_mul _
    have hcorr : ContinuousOn (TauCeti.ballGreenCorrector n x) (Metric.closedBall 0 (1 / 4)) :=
      (TauCeti.harmonicOnNhd_ballGreenCorrector (by linarith)).contDiffOn.continuousOn.mono
        (Metric.closedBall_subset_ball (by norm_num))
    have heq : unitBallGreenKernel n x = fun y ↦
        (TauCeti.newtonianKernel n ∘ fun z ↦ z - x) y - TauCeti.ballGreenCorrector n x y := by
      ext y; rw [unitBallGreenKernel_of_ne_two (by omega), TauCeti.ballGreenKernel_def]; rfl
    rw [heq]
    exact hnewt.sub (hcorr.integrableOn_compact hisComp)

private lemma unitBallGreenKernel_lower_on_quarter {n : ℕ} (hn : 2 ≤ n)
    {N : ℕ} (hN : 1 ≤ N) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ 1 / 4) (hy : ‖y‖ ≤ 1 / 4) (hxy : x ≠ y)
    (hdist : ‖x - y‖ ≤ 1 / (4 * (N : ℝ))) :
    (n = 2 → (2 * Real.pi)⁻¹ * Real.log (15 * (N : ℝ) / 4) ≤ unitBallGreenKernel n x y) ∧
    (3 ≤ n → ((n : ℝ) * ((n : ℝ) - 2) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        ((4 * (N : ℝ)) ^ (n - 2) - (15 / 16 : ℝ) ^ (2 - (n : ℝ))) ≤
        unitBallGreenKernel n x y) := by
  constructor
  · intro hn2; subst hn2
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hmul : ‖starRingEnd ℂ (euclidFin2EquivComplex x) * euclidFin2EquivComplex y‖ ≤ 1 / 16 := by
      rw [norm_mul, Complex.norm_conj, euclidFin2EquivComplex.norm_map,
        euclidFin2EquivComplex.norm_map]
      nlinarith [norm_nonneg x, norm_nonneg y]
    have hden_ge : 15 / 16 ≤
        ‖1 - starRingEnd ℂ (euclidFin2EquivComplex x) * euclidFin2EquivComplex y‖ := by
      have := norm_sub_norm_le (1 : ℂ)
        (starRingEnd ℂ (euclidFin2EquivComplex x) * euclidFin2EquivComplex y)
      rw [norm_one] at this
      linarith
    have hsym : ‖euclidFin2EquivComplex y - euclidFin2EquivComplex x‖ = ‖x - y‖ := by
      rw [← map_sub, euclidFin2EquivComplex.norm_map, norm_sub_rev]
    have hratio : 15 * (N : ℝ) / 4 ≤
        ‖1 - starRingEnd ℂ (euclidFin2EquivComplex x) * euclidFin2EquivComplex y‖ / ‖x - y‖ := by
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      calc 15 * (N : ℝ) / 4 = (15 / 16) / (1 / (4 * (N : ℝ))) := by field_simp; ring
        _ ≤ ‖1 - starRingEnd ℂ (euclidFin2EquivComplex x) * euclidFin2EquivComplex y‖ /
              ‖x - y‖ := div_le_div₀ (by positivity) hden_ge hpos hdist
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [unitBallGreenKernel_two, TauCeti.planarGreenKernel_def, TauCeti.planarNewtonianKernel_def,
      TauCeti.planarNewtonianKernel_def, hsym]
    have hdiv : -(2 * Real.pi)⁻¹ * Real.log ‖x - y‖ -
          -(2 * Real.pi)⁻¹ *
            Real.log ‖1 - starRingEnd ℂ (euclidFin2EquivComplex x) * euclidFin2EquivComplex y‖ =
        (2 * Real.pi)⁻¹ *
          Real.log (‖1 - starRingEnd ℂ (euclidFin2EquivComplex x) * euclidFin2EquivComplex y‖ /
            ‖x - y‖) := by
      rw [Real.log_div (lt_of_lt_of_le (by positivity) hden_ge).ne' hpos.ne']; ring
    rw [hdiv]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hratio) (by positivity)
  · intro hn3
    set c := ((n : ℝ) * ((n : ℝ) - 2) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
    have hvol : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      TauCeti.volume_real_unitBall_pos n
    have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hc : 0 < c := by
      have : (0 : ℝ) < n := by linarith
      have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      dsimp only [c]; positivity
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have h1xy : 15 / 16 ≤ 1 - ‖x‖ * ‖y‖ := by
      nlinarith [norm_nonneg x, norm_nonneg y]
    have hQ : (15 / 16 : ℝ) ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1 :=
      (pow_le_pow_left₀ (by positivity) h1xy 2).trans (TauCeti.one_sub_norm_mul_norm_sq_le x y)
    have hcorr : TauCeti.ballGreenCorrector n x y ≤ c * (15 / 16 : ℝ) ^ (2 - (n : ℝ)) := by
      rw [TauCeti.ballGreenCorrector_def]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      have hexp : (2 - (n : ℝ)) / 2 ≤ 0 := by linarith
      have h1 : (‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) ^ ((2 - (n : ℝ)) / 2) ≤
          ((15 / 16 : ℝ) ^ 2) ^ ((2 - (n : ℝ)) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hQ hexp
      have h2 : ((15 / 16 : ℝ) ^ 2) ^ ((2 - (n : ℝ)) / 2) = (15 / 16 : ℝ) ^ (2 - (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      exact h1.trans_eq h2
    have hnewt : c * (4 * (N : ℝ)) ^ (n - 2) ≤ TauCeti.newtonianKernel n (y - x) := by
      rw [TauCeti.newtonianKernel_def, norm_sub_rev y x]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      have hexp : 2 - (n : ℝ) ≤ 0 := by linarith
      have h1 : (1 / (4 * (N : ℝ))) ^ (2 - (n : ℝ)) ≤ ‖x - y‖ ^ (2 - (n : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hpos hdist hexp
      have h2 : (1 / (4 * (N : ℝ))) ^ (2 - (n : ℝ)) = (4 * (N : ℝ)) ^ (n - 2) := by
        rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          show -(2 - (n : ℝ)) = ((n - 2 : ℕ) : ℝ) by
            rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring,
          Real.rpow_natCast]
      exact h2 ▸ h1
    rw [unitBallGreenKernel_of_ne_two (by omega), TauCeti.ballGreenKernel_def]
    have hmul : c * ((4 * (N : ℝ)) ^ (n - 2) - (15 / 16 : ℝ) ^ (2 - (n : ℝ))) =
        c * (4 * (N : ℝ)) ^ (n - 2) - c * (15 / 16 : ℝ) ^ (2 - (n : ℝ)) := by ring
    rw [hmul]
    exact sub_le_sub hnewt hcorr

private lemma bessel_tile_bound {n : ℕ} (hn : 2 ≤ n) (hB1 : InBClass 1 (unitBallEigenvalues n hn))
    (N : ℕ) (hN : 1 ≤ N) (L : ℝ)
    (hL_bd : ∀ {x y : EuclideanSpace ℝ (Fin n)},
      ‖x‖ ≤ 1 / 4 → ‖y‖ ≤ 1 / 4 → x ≠ y → ‖x - y‖ ≤ 1 / (4 * (N : ℝ)) →
      L ≤ unitBallGreenKernel n x y) :
    ((4 * Real.sqrt (n : ℝ))⁻¹) ^ n * L ≤ ∑' j : ℕ, (unitBallEigenvalues n hn j)⁻¹ := by
  let E := EuclideanSpace ℝ (Fin n)
  let ν : Measure E := volume.restrict (Metric.ball 0 1)
  have hnt : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let s : ℝ := (4 * Real.sqrt (n : ℝ))⁻¹
  have hn_pos : (0 : ℝ) < n := by positivity
  have hs_pos : 0 < s := by dsimp [s]; positivity
  let step : ℝ := s / (N : ℝ)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hstep_pos : 0 < step := div_pos hs_pos hN_pos
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have he_mp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  let box : (Fin n → Fin N) → Set (Fin n → ℝ) := fun m ↦
    Set.pi Set.univ fun i ↦ Set.Ioo ((m i : ℝ) * step) (((m i : ℝ) + 1) * step)
  let Q : (Fin n → Fin N) → Set E := fun m ↦ e ⁻¹' box m
  have hbox_meas (m : Fin n → Fin N) : MeasurableSet (box m) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hQ_meas (m : Fin n → Fin N) : MeasurableSet (Q m) :=
    (hbox_meas m).preimage e.measurable
  have hQ_cb (m : Fin n → Fin N) : Q m ⊆ Metric.closedBall 0 (1 / 4) := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_box : ∀ i : Fin n, x i ∈ Set.Ioo ((m i : ℝ) * step) (((m i : ℝ) + 1) * step) :=
      fun i ↦ hx i trivial
    have hx_le (i : Fin n) : |x i| ≤ s := by
      have h1 : 0 ≤ x i := le_trans (mul_nonneg (Nat.cast_nonneg _) hstep_pos.le) (hx_box i).1.le
      have h2 : x i ≤ s := (hx_box i).2.le.trans (by
        have hmi : ((m i : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast (m i).isLt
        dsimp only [step]
        calc ((m i : ℝ) + 1) * (s / (N : ℝ)) ≤ (N : ℝ) * (s / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hmi (div_nonneg hs_pos.le hN_pos.le)
          _ = s := mul_div_cancel₀ s hN_pos.ne')
      rw [abs_of_nonneg h1]
      exact h2
    have hsq : ‖x‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : Fin n, ‖x i‖ ^ 2 ≤ ∑ _ : Fin n, s ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hx_le i) 2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hns : (n : ℝ) * s ^ 2 = (1 / 4 : ℝ) ^ 2 := by
        dsimp only [s]
        rw [inv_pow, mul_pow, Real.sq_sqrt hn_pos.le]
        field_simp
      exact hsum.trans_eq hns
    exact le_of_sq_le_sq hsq (by norm_num)
  have hQ_ball (m : Fin n → Fin N) : Q m ⊆ Metric.ball 0 1 :=
    (hQ_cb m).trans (Metric.closedBall_subset_ball (by norm_num))
  have hQ_vol (m : Fin n → Fin N) : volume (Q m) = ENNReal.ofReal (step ^ n) := by
    have hpre := he_mp.measure_preimage (hbox_meas m).nullMeasurableSet
    rw [show e ⁻¹' box m = Q m from rfl] at hpre
    rw [hpre, MeasureTheory.volume_pi_pi]
    have hterm (i : Fin n) : volume (Set.Ioo ((m i : ℝ) * step) (((m i : ℝ) + 1) * step)) =
        ENNReal.ofReal step := by
      rw [Real.volume_Ioo]
      congr 1; ring
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow hstep_pos.le]
  have hQ_nu (m : Fin n → Fin N) : ν (Q m) = ENNReal.ofReal (step ^ n) := by
    dsimp only [ν]
    rw [Measure.restrict_apply (hQ_meas m), Set.inter_eq_left.mpr (hQ_ball m), hQ_vol m]
  have hQ_nu_real (m : Fin n → Fin N) : ν.real (Q m) = step ^ n := by
    rw [Measure.real_def, hQ_nu m, ENNReal.toReal_ofReal (pow_nonneg hstep_pos.le n)]
  have hQ_disj : Pairwise fun m₁ m₂ : Fin n → Fin N ↦ Disjoint (Q m₁) (Q m₂) := by
    intro m₁ m₂ hm
    rw [Function.ne_iff] at hm
    obtain ⟨i, hi⟩ := hm
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have h1 : x i ∈ Set.Ioo ((m₁ i : ℝ) * step) (((m₁ i : ℝ) + 1) * step) := hx₁ i trivial
    have h2 : x i ∈ Set.Ioo ((m₂ i : ℝ) * step) (((m₂ i : ℝ) + 1) * step) := hx₂ i trivial
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
    · have hle : ((m₁ i : ℝ) + 1) * step ≤ (m₂ i : ℝ) * step := by
        have hnat : ((m₁ i : ℕ) + 1 : ℝ) ≤ (m₂ i : ℕ) := by exact_mod_cast hlt
        exact mul_le_mul_of_nonneg_right (by simpa using hnat) hstep_pos.le
      linarith [h1.2, h2.1]
    · have hle : ((m₂ i : ℝ) + 1) * step ≤ (m₁ i : ℝ) * step := by
        have hnat : ((m₂ i : ℕ) + 1 : ℝ) ≤ (m₁ i : ℕ) := by exact_mod_cast hgt
        exact mul_le_mul_of_nonneg_right (by simpa using hnat) hstep_pos.le
      linarith [h2.2, h1.1]
  have hQ_diam {m : Fin n → Fin N} {x y : E} (hx : x ∈ Q m) (hy : y ∈ Q m) :
      ‖x - y‖ ≤ 1 / (4 * (N : ℝ)) := by
    have hc (i : Fin n) : |x i - y i| ≤ step := by
      have hx_i : x i ∈ Set.Ioo ((m i : ℝ) * step) (((m i : ℝ) + 1) * step) := hx i trivial
      have hy_i : y i ∈ Set.Ioo ((m i : ℝ) * step) (((m i : ℝ) + 1) * step) := hy i trivial
      rw [abs_le]
      exact ⟨by linarith [hx_i.1, hy_i.2], by linarith [hx_i.2, hy_i.1]⟩
    have hsq : ‖x - y‖ ^ 2 ≤ (1 / (4 * (N : ℝ))) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ i : Fin n, ‖(x - y) i‖ ^ 2 ≤ ∑ _ : Fin n, step ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [PiLp.sub_apply, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hns : (n : ℝ) * step ^ 2 = (1 / (4 * (N : ℝ))) ^ 2 := by
        dsimp only [step, s]
        rw [div_pow, inv_pow, mul_pow, Real.sq_sqrt hn_pos.le]
        field_simp
      exact hsum.trans_eq hns
    exact le_of_sq_le_sq hsq (by positivity)
  let c : ℝ := (Real.sqrt (step ^ n))⁻¹
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_sq : c ^ 2 = (step ^ n)⁻¹ := by
    dsimp [c]; rw [inv_pow, Real.sq_sqrt (pow_nonneg hstep_pos.le n)]
  have hnu_ne (m : Fin n → Fin N) : ν (Q m) ≠ ∞ := by
    rw [hQ_nu m]; exact ENNReal.ofReal_ne_top
  let ind : (Fin n → Fin N) → Lp ℝ 2 ν := fun m ↦
    indicatorConstLp 2 (hQ_meas m) (hnu_ne m) (1 : ℝ)
  let ψ : (Fin n → Fin N) → Lp ℝ 2 ν := fun m ↦ c • ind m
  have hψ_ortho : Orthonormal ℝ ψ := by
    rw [orthonormal_iff_ite]
    intro m₁ m₂
    rw [inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc,
      show c * c = c ^ 2 by ring, hc_sq,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hQ_meas m₁) (hQ_meas m₂)
        (hnu_ne m₁) (hnu_ne m₂)]
    by_cases heq : m₁ = m₂
    · subst heq
      simp only [↓reduceIte, Set.inter_self, hQ_nu_real m₁,
        inv_mul_cancel₀ (pow_ne_zero n hstep_pos.ne')]
    · simp only [heq, ↓reduceIte, (hQ_disj heq).inter_eq, Measure.real_def,
        measure_empty, ENNReal.toReal_zero, mul_zero]
  let φ := unitBallEigenbasis n hn
  let β := unitBallEigenvalues n hn
  have hupper : ∑ m : Fin n → Fin N, ⟪ψ m, unitBallGreenOp n hn (ψ m)⟫_ℝ ≤ ∑' j : ℕ, (β j)⁻¹ := by
    have hterm (m : Fin n → Fin N) : ⟪ψ m, unitBallGreenOp n hn (ψ m)⟫_ℝ =
        ∑' j : ℕ, (β j)⁻¹ * ⟪ψ m, φ j⟫_ℝ ^ 2 := by
      rw [inner_unitBallGreenOp_eq_tsum hn (ψ m) (ψ m)]
      refine tsum_congr fun j ↦ ?_
      rw [real_inner_comm (φ j) (ψ m), mul_assoc, ← sq]
    have hs_summable (m : Fin n → Fin N) : Summable fun j : ℕ ↦ (β j)⁻¹ * ⟪ψ m, φ j⟫_ℝ ^ 2 := by
      refine (hasSum_inner_unitBallGreenOp hn (ψ m) (ψ m)).summable.congr fun j ↦ ?_
      rw [real_inner_comm (φ j) (ψ m), mul_assoc, ← sq]
    have hsum1 : ∑ m : Fin n → Fin N, ⟪ψ m, unitBallGreenOp n hn (ψ m)⟫_ℝ =
        ∑' j : ℕ, ∑ m : Fin n → Fin N, (β j)⁻¹ * ⟪ψ m, φ j⟫_ℝ ^ 2 := by
      simp_rw [hterm]
      exact (Summable.tsum_finsetSum (fun m _ ↦ hs_summable m)).symm
    rw [hsum1]
    refine Summable.tsum_le_tsum ?_ ?_ (by simpa [pow_one] using hB1.summable)
    · intro j
      rw [← Finset.mul_sum]
      have hbes := hψ_ortho.sum_inner_products_le (s := Finset.univ) (x := φ j)
      have hnorm1 : ‖φ j‖ ^ 2 = 1 := by rw [φ.orthonormal.norm_eq_one j, one_pow]
      have hbes' : ∑ m : Fin n → Fin N, ⟪ψ m, φ j⟫_ℝ ^ 2 ≤ 1 := by
        simpa only [Real.norm_eq_abs, sq_abs, hnorm1] using hbes
      exact mul_le_of_le_one_right (inv_nonneg.mpr (unitBallEigenvalues_pos n hn j).le) hbes'
    · refine Summable.of_nonneg_of_le
        (fun j ↦ Finset.sum_nonneg fun m _ ↦
          mul_nonneg (inv_nonneg.mpr (unitBallEigenvalues_pos n hn j).le) (sq_nonneg _))
        (fun j ↦ ?_) (by simpa [pow_one] using hB1.summable)
      rw [← Finset.mul_sum]
      have hbes := hψ_ortho.sum_inner_products_le (s := Finset.univ) (x := φ j)
      have hnorm1 : ‖φ j‖ ^ 2 = 1 := by rw [φ.orthonormal.norm_eq_one j, one_pow]
      have hbes' : ∑ m : Fin n → Fin N, ⟪ψ m, φ j⟫_ℝ ^ 2 ≤ 1 := by
        simpa only [Real.norm_eq_abs, sq_abs, hnorm1] using hbes
      exact mul_le_of_le_one_right (inv_nonneg.mpr (unitBallEigenvalues_pos n hn j).le) hbes'
  have hlower_cell (m : Fin n → Fin N) :
      step ^ n * L ≤ ⟪ψ m, unitBallGreenOp n hn (ψ m)⟫_ℝ := by
    have hsmul : ⟪ψ m, unitBallGreenOp n hn (ψ m)⟫_ℝ =
        c ^ 2 * ⟪ind m, unitBallGreenOp n hn (ind m)⟫_ℝ := by
      dsimp only [ψ]
      rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc,
        show c * c = c ^ 2 by ring]
    rw [hsmul, hc_sq, L2.inner_indicatorConstLp_one (hQ_meas m) (hnu_ne m)]
    have hcoe_out : ∫ x in Q m, (unitBallGreenOp n hn (ind m)) x ∂ν =
        ∫ x in Q m, ∫ y in Q m, unitBallGreenKernel n x y ∂volume ∂volume := by
      have hae_op : (fun x ↦ (unitBallGreenOp n hn (ind m)) x) =ᵐ[ν.restrict (Q m)]
          fun x ↦ ∫ y in Metric.ball (0 : E) 1, unitBallGreenKernel n x y * (ind m) y ∂volume :=
        ae_restrict_of_ae (coeFn_unitBallGreenOp hn (ind m))
      have hae_ind : ∀ x : E,
          ∫ y in Metric.ball (0 : E) 1, unitBallGreenKernel n x y * (ind m) y ∂volume =
            ∫ y in Q m, unitBallGreenKernel n x y ∂volume := fun x ↦ by
        have hind_eq : (fun y ↦ unitBallGreenKernel n x y * (ind m) y) =ᵐ[ν]
            (Q m).indicator (unitBallGreenKernel n x) := by
          filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hQ_meas m)
            (hμs := hnu_ne m) (c := (1 : ℝ))] with y hy
          rw [hy]
          by_cases hym : y ∈ Q m <;> simp [hym]
        have h1 : ∫ y in Metric.ball (0 : E) 1, unitBallGreenKernel n x y * (ind m) y ∂volume =
            ∫ y in Metric.ball (0 : E) 1, (Q m).indicator (unitBallGreenKernel n x) y ∂volume :=
          integral_congr_ae hind_eq
        rw [h1, setIntegral_indicator (hQ_meas m), Set.inter_eq_right.mpr (hQ_ball m)]
      have hres_eq : ν.restrict (Q m) = volume.restrict (Q m) := by
        dsimp only [ν]
        rw [Measure.restrict_restrict (hQ_meas m), Set.inter_eq_left.mpr (hQ_ball m)]
      rw [hres_eq]
      rw [hres_eq] at hae_op
      refine integral_congr_ae (hae_op.mono fun x hx ↦ hx.trans (hae_ind x))
    rw [hcoe_out]
    have hinner_ge : ∀ x ∈ Q m, step ^ n * L ≤ ∫ y in Q m, unitBallGreenKernel n x y ∂volume :=
      fun x hx ↦ by
        have hint_x : IntegrableOn (unitBallGreenKernel n x) (Q m) volume :=
          (unitBallGreenKernel_integrableOn_closedBall hn (by simpa using hQ_cb m hx)).mono_set
            (hQ_cb m)
        have hne_ae : ∀ᵐ y ∂(volume.restrict (Q m)), x ≠ y := by
          have hsing : (volume.restrict (Q m)) {x} = 0 :=
            le_zero_iff.mp ((Measure.restrict_le_self {x}).trans_eq (measure_singleton x))
          filter_upwards [compl_mem_ae_iff.mpr hsing] with y hy using Ne.symm hy
        have hle_ae : (fun _ ↦ L) ≤ᵐ[volume.restrict (Q m)] unitBallGreenKernel n x := by
          filter_upwards [ae_restrict_mem (hQ_meas m), hne_ae] with y hy hxy
          exact hL_bd (by simpa using hQ_cb m hx) (by simpa using hQ_cb m hy) hxy
            (hQ_diam hx hy)
        have hmono := setIntegral_mono_ae_restrict
          (integrableOn_const (by rw [hQ_vol m]; exact ENNReal.ofReal_ne_top)) hint_x hle_ae
        rw [setIntegral_const, Measure.real_def, hQ_vol m,
          ENNReal.toReal_ofReal (pow_nonneg hstep_pos.le n), smul_eq_mul] at hmono
        exact hmono
    have hint_outer : IntegrableOn (fun x ↦ ∫ y in Q m, unitBallGreenKernel n x y ∂volume) (Q m)
        volume := by
      have hae_op : (fun x ↦ (unitBallGreenOp n hn (ind m)) x) =ᵐ[volume.restrict (Q m)]
          fun x ↦ ∫ y in Q m, unitBallGreenKernel n x y ∂volume := by
        have hres_eq : ν.restrict (Q m) = volume.restrict (Q m) := by
          dsimp only [ν]
          rw [Measure.restrict_restrict (hQ_meas m), Set.inter_eq_left.mpr (hQ_ball m)]
        have hae : (fun x ↦ (unitBallGreenOp n hn (ind m)) x) =ᵐ[ν.restrict (Q m)]
            fun x ↦ ∫ y in Metric.ball (0 : E) 1,
              unitBallGreenKernel n x y * (ind m) y ∂volume :=
          ae_restrict_of_ae (coeFn_unitBallGreenOp hn (ind m))
        rw [hres_eq] at hae
        refine hae.mono fun x hx ↦ hx.trans ?_
        dsimp only
        have hind_eq : (fun y ↦ unitBallGreenKernel n x y * (ind m) y) =ᵐ[ν]
            (Q m).indicator (unitBallGreenKernel n x) := by
          filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hQ_meas m)
            (hμs := hnu_ne m) (c := (1 : ℝ))] with y hy
          rw [hy]
          by_cases hym : y ∈ Q m <;> simp [hym]
        rw [integral_congr_ae hind_eq, setIntegral_indicator (hQ_meas m),
          Set.inter_eq_right.mpr (hQ_ball m)]
      have hi_L1 : IntegrableOn (fun x ↦ (unitBallGreenOp n hn (ind m)) x) (Q m) volume := by
        have hν_fin : IsFiniteMeasure ν :=
          ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_ball.measure_lt_top⟩
        have h2 : Integrable (fun x ↦ (unitBallGreenOp n hn (ind m)) x) ν :=
          (Lp.memLp (unitBallGreenOp n hn (ind m))).integrable one_le_two
        have hres_eq : ν.restrict (Q m) = volume.restrict (Q m) := by
          dsimp only [ν]
          rw [Measure.restrict_restrict (hQ_meas m), Set.inter_eq_left.mpr (hQ_ball m)]
        rw [IntegrableOn, ← hres_eq]
        exact h2.integrableOn
      exact hi_L1.congr hae_op
    have houter_ge : step ^ n * (step ^ n * L) ≤
        ∫ x in Q m, ∫ y in Q m, unitBallGreenKernel n x y ∂volume ∂volume := by
      have hle : (fun _ ↦ step ^ n * L) ≤ᵐ[volume.restrict (Q m)]
          fun x ↦ ∫ y in Q m, unitBallGreenKernel n x y ∂volume := by
        filter_upwards [ae_restrict_mem (hQ_meas m)] with x hx
        exact hinner_ge x hx
      have hmono := setIntegral_mono_ae_restrict
        (integrableOn_const (by rw [hQ_vol m]; exact ENNReal.ofReal_ne_top)) hint_outer hle
      rw [setIntegral_const, Measure.real_def, hQ_vol m,
        ENNReal.toReal_ofReal (pow_nonneg hstep_pos.le n), smul_eq_mul] at hmono
      exact hmono
    calc step ^ n * L = (step ^ n)⁻¹ * (step ^ n * (step ^ n * L)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hstep_pos.ne'), one_mul]
      _ ≤ (step ^ n)⁻¹ *
            ∫ x in Q m, ∫ y in Q m, unitBallGreenKernel n x y ∂volume ∂volume :=
          mul_le_mul_of_nonneg_left houter_ge (inv_nonneg.mpr (pow_nonneg hstep_pos.le n))
  have hsum_cells : s ^ n * L ≤ ∑ m : Fin n → Fin N, ⟪ψ m, unitBallGreenOp n hn (ψ m)⟫_ℝ := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun (m : Fin n → Fin N) _ ↦ hlower_cell m
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, ← mul_pow] at h1
    have hNs : (N : ℝ) * step = s := by
      dsimp only [step]; exact mul_div_cancel₀ s hN_pos.ne'
    rwa [hNs] at h1
  exact hsum_cells.trans hupper

/-- For every dimension `n ≥ 2`, the Dirichlet-Laplacian eigenvalue sequence does not belong to
`B_1` (`b_1(β) = +∞`, `34_eng.tex:138-139`). -/
theorem unitBallEigenvalues_not_inBClass1 {n : ℕ} (hn : 2 ≤ n) :
    ¬ InBClass 1 (unitBallEigenvalues n hn) := by
  intro hB1
  set S := ∑' j : ℕ, (unitBallEigenvalues n hn j)⁻¹
  let s : ℝ := (4 * Real.sqrt (n : ℝ))⁻¹
  have hn_pos : (0 : ℝ) < n := by positivity
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hsn_pos : 0 < s ^ n := pow_pos hs_pos n
  rcases eq_or_lt_of_le hn with rfl | hn3
  · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * Real.exp (2 * Real.pi * (S + 1) / s ^ 2) / 15)
    let N : ℕ := max N₀ 1
    have hN1 : 1 ≤ N := le_max_right _ _
    have hN_gt : 4 * Real.exp (2 * Real.pi * (S + 1) / s ^ 2) / 15 < (N : ℝ) :=
      hN₀.trans_le (by exact_mod_cast le_max_left N₀ 1)
    have hlog : S + 1 < s ^ 2 * ((2 * Real.pi)⁻¹ * Real.log (15 * (N : ℝ) / 4)) := by
      have harg : Real.exp (2 * Real.pi * (S + 1) / s ^ 2) < 15 * (N : ℝ) / 4 := by linarith
      have h1 : 2 * Real.pi * (S + 1) / s ^ 2 < Real.log (15 * (N : ℝ) / 4) := by
        rw [← Real.log_exp (2 * Real.pi * (S + 1) / s ^ 2)]
        exact Real.log_lt_log (Real.exp_pos _) harg
      have h2 : (S + 1) / s ^ 2 < (2 * Real.pi)⁻¹ * Real.log (15 * (N : ℝ) / 4) := by
        rw [inv_mul_eq_div, lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)]
        linarith [show (S + 1) / s ^ 2 * (2 * Real.pi) = 2 * Real.pi * (S + 1) / s ^ 2 by ring]
      rwa [div_lt_iff₀ hsn_pos, mul_comm _ (s ^ 2)] at h2
    have hbd := bessel_tile_bound le_rfl hB1 N hN1
      ((2 * Real.pi)⁻¹ * Real.log (15 * (N : ℝ) / 4))
      (fun hx hy hxy hdist ↦
        (unitBallGreenKernel_lower_on_quarter le_rfl hN1 hx hy hxy hdist).1 rfl)
    change s ^ 2 * ((2 * Real.pi)⁻¹ * Real.log (15 * (N : ℝ) / 4)) ≤ S at hbd
    linarith
  · set c := ((n : ℝ) * ((n : ℝ) - 2) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
    have hvol : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      TauCeti.volume_real_unitBall_pos n
    have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hc_pos : 0 < c := by
      have : (0 : ℝ) < n := by linarith
      have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      dsimp only [c]; positivity
    set C₀ : ℝ := (15 / 16 : ℝ) ^ (2 - (n : ℝ))
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((S + 1) / (s ^ n * c) + C₀)
    let N : ℕ := max N₀ 1
    have hN1 : 1 ≤ N := le_max_right _ _
    have hN_gt : (S + 1) / (s ^ n * c) + C₀ < (N : ℝ) :=
      hN₀.trans_le (by exact_mod_cast le_max_left N₀ 1)
    have hN_pow : (N : ℝ) ≤ (4 * (N : ℝ)) ^ (n - 2) := by
      have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      have h4N : (1 : ℝ) ≤ 4 * (N : ℝ) := by linarith
      have hexp1 : (4 * (N : ℝ)) ^ (1 : ℕ) ≤ (4 * (N : ℝ)) ^ (n - 2) :=
        pow_le_pow_right₀ h4N (by omega : 1 ≤ n - 2)
      rw [pow_one] at hexp1
      linarith
    have hlow : S + 1 < s ^ n * (c * ((4 * (N : ℝ)) ^ (n - 2) - C₀)) := by
      have h1 : (S + 1) / (s ^ n * c) < (4 * (N : ℝ)) ^ (n - 2) - C₀ := by linarith
      rw [div_lt_iff₀ (mul_pos hsn_pos hc_pos)] at h1
      linarith
    have hbd := bessel_tile_bound hn hB1 N hN1 (c * ((4 * (N : ℝ)) ^ (n - 2) - C₀))
      (fun hx hy hxy hdist ↦
        (unitBallGreenKernel_lower_on_quarter hn hN1 hx hy hxy hdist).2 hn3)
    change s ^ n * (c * ((4 * (N : ℝ)) ^ (n - 2) - C₀)) ≤ S at hbd
    linarith

/-! ### Cyclic Green trace identity (`k ≥ 2`) and unclosed positivity (`34_eng.tex:139-142`) -/

private noncomputable def greenSection {n : ℕ} (hn : n = 2 ∨ n = 3)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
  (unitBallGreenKernel_memLp_two_slice hn (by simpa using hx)).toLp (unitBallGreenKernel n x)

private noncomputable def iterK (n : ℕ) :
    ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞
  | 0 => fun x y ↦ ENNReal.ofReal (unitBallGreenKernel n x y)
  | m + 1 => fun x y ↦
      ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ENNReal.ofReal (unitBallGreenKernel n x z) * iterK n m z y

private noncomputable def openChain (n : ℕ) :
    ∀ r : ℕ, EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      (Fin r → EuclideanSpace ℝ (Fin n)) → ℝ≥0∞
  | 0 => fun x y _ ↦ ENNReal.ofReal (unitBallGreenKernel n x y)
  | r + 1 => fun x y z ↦
      ENNReal.ofReal (unitBallGreenKernel n x (z 0)) *
        openChain n r (z 0) y (Fin.tail z)

private lemma measurable_iterK (n m : ℕ) :
    Measurable (Function.uncurry (iterK n m)) := by
  induction m with
  | zero => exact ENNReal.measurable_ofReal.comp (measurable_unitBallGreenKernel n)
  | succ m ih =>
    let E := EuclideanSpace ℝ (Fin n)
    let f : (E × E) × E → ℝ≥0∞ := fun q ↦
      ENNReal.ofReal (unitBallGreenKernel n q.1.1 q.2) * iterK n m q.2 q.1.2
    have hf : Measurable f := by
      have hm1 : Measurable fun q : (E × E) × E ↦
          ENNReal.ofReal (unitBallGreenKernel n q.1.1 q.2) := by
        change Measurable fun q : (E × E) × E ↦
          ENNReal.ofReal (Function.uncurry (unitBallGreenKernel n) (q.1.1, q.2))
        exact ENNReal.measurable_ofReal.comp ((measurable_unitBallGreenKernel n).comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      have hm2 : Measurable fun q : (E × E) × E ↦ iterK n m q.2 q.1.2 :=
        ih.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
      exact hm1.mul hm2
    change Measurable fun p : E × E ↦ ∫⁻ z in Metric.ball (0 : E) 1, f (p, z)
    exact hf.lintegral_prod_right'

private lemma measurable_openChain (n r : ℕ) :
    Measurable fun q :
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
          (Fin r → EuclideanSpace ℝ (Fin n)) ↦
      openChain n r q.1.1 q.1.2 q.2 := by
  let E := EuclideanSpace ℝ (Fin n)
  induction r with
  | zero =>
    exact ENNReal.measurable_ofReal.comp ((measurable_unitBallGreenKernel n).comp measurable_fst)
  | succ t iht =>
    have h1 : Measurable fun q : (E × E) × (Fin (t + 1) → E) ↦
        ENNReal.ofReal (unitBallGreenKernel n q.1.1 (q.2 0)) := by
      change Measurable fun q : (E × E) × (Fin (t + 1) → E) ↦
        ENNReal.ofReal (Function.uncurry (unitBallGreenKernel n) (q.1.1, q.2 0))
      exact ENNReal.measurable_ofReal.comp ((measurable_unitBallGreenKernel n).comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_pi_apply (0 : Fin (t + 1))).comp measurable_snd)))
    have htail : Measurable fun z : Fin (t + 1) → E ↦ Fin.tail z :=
      (continuous_pi fun i : Fin t ↦ continuous_apply i.succ).measurable
    have h2 : Measurable fun q : (E × E) × (Fin (t + 1) → E) ↦
        openChain n t (q.2 0) q.1.2 (Fin.tail q.2) :=
      iht.comp ((((measurable_pi_apply (0 : Fin (t + 1))).comp measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)).prodMk (htail.comp measurable_snd))
    exact h1.mul h2

private lemma lintegral_openChain {n : ℕ} (r : ℕ) (a b : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ z : Fin r → EuclideanSpace ℝ (Fin n), openChain n r a b z
        ∂(Measure.pi fun _ ↦ volume.restrict (Metric.ball 0 1)) =
      iterK n r a b := by
  let E := EuclideanSpace ℝ (Fin n)
  let ν : Measure E := volume.restrict (Metric.ball 0 1)
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_ball.measure_lt_top⟩
  induction r generalizing a with
  | zero =>
    have : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 ↦ ν) := by
      constructor; rw [Measure.pi_empty_univ]
    simp [openChain, iterK, lintegral_const]
  | succ r ih =>
    let mp := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (r + 1) ↦ ν) 0).symm
    have hm_oc : Measurable fun p : E × (Fin r → E) ↦
        ENNReal.ofReal (unitBallGreenKernel n a p.1) * openChain n r p.1 b p.2 := by
      have hm1 : Measurable fun p : E × (Fin r → E) ↦
          ENNReal.ofReal (unitBallGreenKernel n a p.1) := by
        change Measurable fun p : E × (Fin r → E) ↦
          ENNReal.ofReal (Function.uncurry (unitBallGreenKernel n) (a, p.1))
        exact ENNReal.measurable_ofReal.comp ((measurable_unitBallGreenKernel n).comp
          (measurable_const.prodMk measurable_fst))
      have hm2 : Measurable fun p : E × (Fin r → E) ↦ openChain n r p.1 b p.2 :=
        (measurable_openChain n r).comp
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
      exact hm1.mul hm2
    rw [← mp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hcomp : (fun p : E × (Fin r → E) ↦ openChain n (r + 1) a b
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ E) 0).symm p)) =
        fun p : E × (Fin r → E) ↦
          ENNReal.ofReal (unitBallGreenKernel n a p.1) * openChain n r p.1 b p.2 := by
      ext ⟨z0, zt⟩
      rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
      simp [openChain, Fin.cons_zero, Fin.tail_cons]
    change ∫⁻ x, openChain n (r + 1) a b
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ E) 0).symm x) ∂(ν.prod _) = _
    rw [hcomp, lintegral_prod _ hm_oc.aemeasurable]
    refine lintegral_congr_ae (ae_of_all _ fun z0 ↦ ?_)
    have hml : Measurable fun zt : Fin r → E ↦ openChain n r z0 b zt :=
      (measurable_openChain n r).comp ((measurable_const (a := (z0, b))).prodMk measurable_id)
    dsimp only
    rw [lintegral_const_mul _ hml, ih z0]

private lemma openChain_eq_prod {n : ℕ} (r : ℕ) (a b : EuclideanSpace ℝ (Fin n))
    (y : Fin (r + 1) → EuclideanSpace ℝ (Fin n)) :
    openChain n (r + 1) a b y =
      ENNReal.ofReal (unitBallGreenKernel n a (y 0)) *
        (∏ i : Fin r, ENNReal.ofReal (unitBallGreenKernel n (y i.castSucc) (y i.succ))) *
        ENNReal.ofReal (unitBallGreenKernel n (y (Fin.last r)) b) := by
  induction r generalizing a with
  | zero =>
    simp [openChain, Fin.last_zero]
  | succ r ih =>
    rw [show openChain n (r + 1 + 1) a b y = ENNReal.ofReal (unitBallGreenKernel n a (y 0)) *
      openChain n (r + 1) (y 0) b (Fin.tail y) from rfl, ih (y 0) (Fin.tail y), Fin.prod_univ_succ]
    have h0 : Fin.tail y 0 = y 1 := rfl
    have hlast : Fin.tail y (Fin.last r) = y (Fin.last (r + 1)) := rfl
    have hmid : (∏ i : Fin r, ENNReal.ofReal
          (unitBallGreenKernel n (Fin.tail y i.castSucc) (Fin.tail y i.succ))) =
        ∏ i : Fin r, ENNReal.ofReal
          (unitBallGreenKernel n (y i.succ.castSucc) (y i.succ.succ)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change ENNReal.ofReal (unitBallGreenKernel n (y i.castSucc.succ) (y i.succ.succ)) = _
      rw [Fin.castSucc_succ]
    rw [h0, hlast, hmid]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
    ring

private lemma cycleProd_eq_openChain {n m : ℕ} (p : Fin (m + 2) → EuclideanSpace ℝ (Fin n)) :
    (∏ i : Fin (m + 2), ENNReal.ofReal (unitBallGreenKernel n (p i) (p (cycleNext i)))) =
      openChain n (m + 1) (p 0) (p 0) (Fin.tail p) := by
  rw [openChain_eq_prod m (p 0) (p 0) (Fin.tail p), Fin.prod_univ_succ]
  have hc0 : cycleNext (0 : Fin (m + 2)) = 1 := by
    ext; simp [cycleNext_def, Nat.mod_eq_of_lt (by omega : 1 < m + 2)]
  have hcl : cycleNext ((Fin.last m).succ : Fin (m + 2)) = 0 := by
    ext; simp [cycleNext_def]
  have hcm (i : Fin m) : cycleNext (i.castSucc.succ : Fin (m + 2)) = i.succ.succ := by
    ext
    simp only [cycleNext_def, Fin.val_succ, Fin.val_castSucc]
    rw [Nat.mod_eq_of_lt (by omega)]
  have hsplit : (∏ i : Fin (m + 1), ENNReal.ofReal (unitBallGreenKernel n (p i.succ)
        (p (cycleNext i.succ)))) =
      (∏ i : Fin m, ENNReal.ofReal (unitBallGreenKernel n (p i.castSucc.succ)
        (p (cycleNext i.castSucc.succ)))) *
        ENNReal.ofReal (unitBallGreenKernel n (p (Fin.last m).succ)
          (p (cycleNext (Fin.last m).succ))) :=
    Fin.prod_univ_castSucc fun i : Fin (m + 1) ↦
      ENNReal.ofReal (unitBallGreenKernel n (p i.succ) (p (cycleNext i.succ)))
  rw [hc0, hsplit, hcl]
  have ht0 : Fin.tail p 0 = p 1 := rfl
  have htl : Fin.tail p (Fin.last m) = p (Fin.last m).succ := rfl
  have hmid : (∏ i : Fin m, ENNReal.ofReal (unitBallGreenKernel n (p i.castSucc.succ)
      (p (cycleNext i.castSucc.succ)))) =
      ∏ i : Fin m, ENNReal.ofReal (unitBallGreenKernel n (Fin.tail p i.castSucc)
        (Fin.tail p i.succ)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hcm i]
    rfl
  rw [ht0, htl, hmid]
  ring

private lemma iterate_greenOp_nonneg_ae {n : ℕ} (hn : n = 2 ∨ n = 3)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (m : ℕ) :
    (0 ≤ᵐ[volume.restrict (Metric.ball 0 1)]
      ((unitBallGreenOp n (by omega))^[m] (greenSection hn hx))) ∧
    ((fun y ↦ iterK n m y x) =ᵐ[volume.restrict (Metric.ball 0 1)]
      fun y ↦ ENNReal.ofReal (((unitBallGreenOp n (by omega))^[m] (greenSection hn hx)) y)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let ν : Measure E := volume.restrict (Metric.ball 0 1)
  have hnt : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    have hmem := unitBallGreenKernel_memLp_two_slice hn (by simpa using hx)
    have hne : ∀ᵐ y ∂ν, x ≠ y := by
      have hsing : ν {x} = 0 :=
        le_zero_iff.mp ((Measure.restrict_le_self {x}).trans_eq (measure_singleton x))
      filter_upwards [compl_mem_ae_iff.mpr hsing] with y hy using Ne.symm hy
    have hnn : 0 ≤ᵐ[ν] greenSection hn hx := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hne, hmem.coeFn_toLp] with
        y hy hxy hgy
      change 0 ≤ (unitBallGreenKernel_memLp_two_slice hn (by simpa using hx)).toLp
        (unitBallGreenKernel n x) y
      rw [hgy]
      exact (unitBallGreenKernel_pos (by omega) (by simpa using hx) (by simpa using hy) hxy).le
    refine ⟨hnn, ?_⟩
    filter_upwards [hmem.coeFn_toLp] with y hy
    dsimp only [iterK, greenSection]
    rw [unitBallGreenKernel_comm n y x, hy]
  | succ m ih =>
    let T := unitBallGreenOp n (by omega)
    let h : Lp ℝ 2 ν := T^[m] (greenSection hn hx)
    have hnn_m : 0 ≤ᵐ[ν] h := ih.1
    have hiter_m : (fun z ↦ iterK n m z x) =ᵐ[ν] fun z ↦ ENNReal.ofReal (h z) := ih.2
    have hcoe := coeFn_unitBallGreenOp (by omega : 2 ≤ n) h
    have hstep_ae : (T^[m + 1] (greenSection hn hx)) =ᵐ[ν]
        fun y ↦ ∫ z in Metric.ball (0 : E) 1, unitBallGreenKernel n y z * h z := by
      rw [Function.iterate_succ_apply']
      exact hcoe
    have hnn_succ : 0 ≤ᵐ[ν] T^[m + 1] (greenSection hn hx) := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hstep_ae] with y hy hyeq
      change 0 ≤ (T^[m + 1] (greenSection hn hx)) y
      rw [hyeq]
      refine integral_nonneg_of_ae ?_
      have hne_y : ∀ᵐ z ∂ν, y ≠ z := by
        have hsing : ν {y} = 0 :=
          le_zero_iff.mp ((Measure.restrict_le_self {y}).trans_eq (measure_singleton y))
        filter_upwards [compl_mem_ae_iff.mpr hsing] with z hz using Ne.symm hz
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hne_y, hnn_m] with z hz hyz hhz
      exact mul_nonneg (unitBallGreenKernel_pos (by omega) (by simpa using hy)
        (by simpa using hz) hyz).le hhz
    refine ⟨hnn_succ, ?_⟩
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hstep_ae] with y hy hyeq
    change iterK n (m + 1) y x = ENNReal.ofReal ((T^[m + 1] (greenSection hn hx)) y)
    rw [hyeq, iterK]
    have hgs_eq : greenSection hn hy =ᵐ[ν] unitBallGreenKernel n y :=
      (unitBallGreenKernel_memLp_two_slice hn (by simpa using hy)).coeFn_toLp
    have hprod_int : Integrable (fun z ↦ unitBallGreenKernel n y z * h z) ν := by
      have hi : Integrable (fun z ↦ ⟪greenSection hn hy z, h z⟫_ℝ) ν :=
        L2.integrable_inner (greenSection hn hy) h
      refine hi.congr ?_
      filter_upwards [hgs_eq] with z hz
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hz, mul_comm]
    have hprod_nn : 0 ≤ᵐ[ν] fun z ↦ unitBallGreenKernel n y z * h z := by
      have hne_y : ∀ᵐ z ∂ν, y ≠ z := by
        have hsing : ν {y} = 0 :=
          le_zero_iff.mp ((Measure.restrict_le_self {y}).trans_eq (measure_singleton y))
        filter_upwards [compl_mem_ae_iff.mpr hsing] with z hz using Ne.symm hz
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hne_y, hnn_m] with z hz hyz hhz
      exact mul_nonneg (unitBallGreenKernel_pos (by omega) (by simpa using hy)
        (by simpa using hz) hyz).le hhz
    rw [ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nn]
    refine lintegral_congr_ae ?_
    have hne_y : ∀ᵐ z ∂ν, y ≠ z := by
      have hsing : ν {y} = 0 :=
        le_zero_iff.mp ((Measure.restrict_le_self {y}).trans_eq (measure_singleton y))
      filter_upwards [compl_mem_ae_iff.mpr hsing] with z hz using Ne.symm hz
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hne_y, hnn_m, hiter_m] with
      z hz hyz hhz hiz
    have hG_nn : 0 ≤ unitBallGreenKernel n y z :=
      (unitBallGreenKernel_pos (by omega) (by simpa using hy) (by simpa using hz) hyz).le
    rw [ENNReal.ofReal_mul hG_nn, hiz]

private lemma iterate_unitBallGreenOp_eigenmode {n : ℕ} (hn : 2 ≤ n) (j m : ℕ) :
    (unitBallGreenOp n hn)^[m] (unitBallEigenbasis n hn j) =
      ((unitBallEigenvalues n hn j)⁻¹ ^ m) • unitBallEigenbasis n hn j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, unitBallGreenOp_eigenmode hn j, smul_smul,
      ← pow_succ]

private lemma inner_iterate_unitBallGreenOp {n : ℕ} (hn : 2 ≤ n) (m : ℕ)
    (f g : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    ⟪f, (unitBallGreenOp n hn)^[m] g⟫_ℝ = ⟪(unitBallGreenOp n hn)^[m] f, g⟫_ℝ := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← isSymmetric_unitBallGreenOp, ih,
      ← Function.iterate_succ_apply]

/-- Repaired cyclic Green-function trace identity (`34-e-7`, `34_eng.tex:139-142`): for
dimensions `n = 2, 3` and every cycle length `k ≥ 2`,
`∫_{B^k} ∏_{m=0}^{k-1} G(x_m, x_{m+1 \bmod k}) = b_k(β)`. -/
theorem unitBall_cyclic_trace_eq_bSum {n k : ℕ} (hn : n = 2 ∨ n = 3) (hk : 2 ≤ k) :
    ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
      ∏ m : Fin k, unitBallGreenKernel n (x m) (x (cycleNext m)) =
        bSum k (unitBallEigenvalues n (by omega)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let ν : Measure E := volume.restrict (Metric.ball 0 1)
  let T := unitBallGreenOp n (by omega)
  let φ := unitBallEigenbasis n (by omega)
  let β := unitBallEigenvalues n (by omega)
  have hnt : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hβ2 : InBClass 2 β := unitBallEigenvalues_inBClass2 hn
  have hβk : InBClass k β := hβ2.mono hk
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  let S : Set (Fin (m + 2) → E) := Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : E) 1
  let μ : Measure (Fin (m + 2) → E) := Measure.pi fun _ ↦ ν
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_ball.measure_lt_top⟩
  have hvol_res : (volume : Measure (Fin (m + 2) → E)).restrict S = μ := by
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
    congr 1; funext _
    exact volume_restrict_closedBall_eq_ball (by omega)
  have hcoord_mem (i : Fin (m + 2)) : ∀ᵐ x : Fin (m + 2) → E ∂μ, x i ∈ Metric.ball (0 : E) 1 :=
    (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin (m + 2) ↦ ν) i).ae
      (ae_restrict_mem isOpen_ball.measurableSet)
  have hcoord_ne (i : Fin (m + 2)) : ∀ᵐ x : Fin (m + 2) → E ∂μ, x i ≠ x (cycleNext i) := by
    have hi_ne : i ≠ cycleNext i := by
      intro h
      have h1 := congrArg Fin.val h
      simp only [cycleNext_def] at h1
      have hmod : i.1 + 1 < m + 2 ∨ i.1 + 1 = m + 2 := by omega
      rcases hmod with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · rw [heq, Nat.mod_self] at h1; omega
    obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq hi_ne.symm
    let diagSet : Set (Fin (m + 2) → E) := {x | x i = x (cycleNext i)}
    have hdiag_meas : MeasurableSet diagSet :=
      (isClosed_eq (continuous_apply i) (continuous_apply (cycleNext i))).measurableSet
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ E) i
    let mp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ν) i
    have hnull : μ diagSet = 0 := by
      rw [(mp.symm.measure_preimage hdiag_meas.nullMeasurableSet).symm]
      rw [Measure.prod_apply_symm (hdiag_meas.preimage e.symm.measurable)]
      have hzero_w (w : Fin (m + 1) → E) :
          ν ((fun a : E ↦ (a, w)) ⁻¹' (e.symm ⁻¹' diagSet)) = 0 := by
        have hset : ((fun a : E ↦ (a, w)) ⁻¹' (e.symm ⁻¹' diagSet)) = {w j₀} := by
          ext a
          have ha : e.symm (a, w) i = a := by simp [e]
          have hw : e.symm (a, w) (i.succAbove j₀) = w j₀ := by simp [e]
          change (e.symm (a, w) i = e.symm (a, w) (cycleNext i)) ↔ a = w j₀
          rw [ha, ← hj₀, hw]
        rw [hset]
        exact le_zero_iff.mp ((Measure.restrict_le_self _).trans_eq (measure_singleton (w j₀)))
      exact (lintegral_congr_ae (ae_of_all _ hzero_w)).trans lintegral_zero
    exact compl_mem_ae_iff.mpr hnull
  have hall_mem : ∀ᵐ x : Fin (m + 2) → E ∂μ, ∀ i : Fin (m + 2), x i ∈ Metric.ball (0 : E) 1 :=
    ae_all_iff.mpr hcoord_mem
  have hall_ne : ∀ᵐ x : Fin (m + 2) → E ∂μ, ∀ i : Fin (m + 2), x i ≠ x (cycleNext i) :=
    ae_all_iff.mpr hcoord_ne
  have hae_cycle_nn : 0 ≤ᵐ[μ] fun x : Fin (m + 2) → E ↦
      ∏ i : Fin (m + 2), unitBallGreenKernel n (x i) (x (cycleNext i)) := by
    filter_upwards [hall_mem, hall_ne] with x hm hne
    refine Finset.prod_nonneg fun i _ ↦ ?_
    exact (unitBallGreenKernel_pos (by omega) (by simpa using hm i)
      (by simpa using hm (cycleNext i)) (hne i)).le
  have hm_prod_real : Measurable fun x : Fin (m + 2) → E ↦
      ∏ i : Fin (m + 2), unitBallGreenKernel n (x i) (x (cycleNext i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ by
      change Measurable fun x : Fin (m + 2) → E ↦
        Function.uncurry (unitBallGreenKernel n) (x i, x (cycleNext i))
      exact (measurable_unitBallGreenKernel n).comp
        ((measurable_pi_apply i).prodMk (measurable_pi_apply (cycleNext i)))
  have hofReal_prod : (fun x : Fin (m + 2) → E ↦
        ENNReal.ofReal (∏ i : Fin (m + 2), unitBallGreenKernel n (x i) (x (cycleNext i)))) =ᵐ[μ]
      fun x ↦
        ∏ i : Fin (m + 2), ENNReal.ofReal (unitBallGreenKernel n (x i) (x (cycleNext i))) := by
    filter_upwards [hall_mem, hall_ne] with x hm hne
    refine ENNReal.ofReal_prod_of_nonneg fun i _ ↦ ?_
    exact (unitBallGreenKernel_pos (by omega) (by simpa using hm i)
      (by simpa using hm (cycleNext i)) (hne i)).le
  have hlint_eq1 : ∫⁻ x : Fin (m + 2) → E,
        ENNReal.ofReal (∏ i : Fin (m + 2), unitBallGreenKernel n (x i) (x (cycleNext i))) ∂μ =
      ∫⁻ a : E, iterK n (m + 1) a a ∂ν := by
    rw [lintegral_congr_ae hofReal_prod]
    let mp0 := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 2) ↦ ν) 0).symm
    have hrew : (fun x : Fin (m + 2) → E ↦
          ∏ i : Fin (m + 2), ENNReal.ofReal (unitBallGreenKernel n (x i) (x (cycleNext i)))) =
        fun x ↦ openChain n (m + 1) (x 0) (x 0) (Fin.tail x) :=
      funext (cycleProd_eq_openChain (n := n) (m := m))
    rw [hrew, ← mp0.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hm_pair : Measurable fun p : E × (Fin (m + 1) → E) ↦
        openChain n (m + 1) p.1 p.1 p.2 :=
      (measurable_openChain n (m + 1)).comp ((measurable_fst.prodMk measurable_fst).prodMk
        measurable_snd)
    have hcomp : (fun p : E × (Fin (m + 1) → E) ↦
          openChain n (m + 1)
            (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ E) 0).symm p) 0)
            (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ E) 0).symm p) 0)
            (Fin.tail
              ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ E) 0).symm p))) =
        fun p : E × (Fin (m + 1) → E) ↦ openChain n (m + 1) p.1 p.1 p.2 := by
      ext ⟨a, q⟩
      rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
      simp [Fin.cons_zero, Fin.tail_cons]
    change ∫⁻ p, openChain n (m + 1)
        (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ E) 0).symm p) 0)
        (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ E) 0).symm p) 0)
        (Fin.tail ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ E) 0).symm p))
        ∂(ν.prod _) = _
    rw [hcomp, lintegral_prod _ hm_pair.aemeasurable]
    refine lintegral_congr_ae (ae_of_all _ fun a ↦ ?_)
    exact lintegral_openChain (n := n) (m + 1) a a
  have hae_eigen_coeff : ∀ᵐ a ∂ν, ∃ ha : a ∈ Metric.ball (0 : E) 1,
      ∀ j : ℕ, ⟪greenSection hn ha, φ j⟫_ℝ = (β j)⁻¹ * φ j a := by
    have heach (j : ℕ) : ∀ᵐ a ∂ν, ∃ ha : a ∈ Metric.ball (0 : E) 1,
        ⟪greenSection hn ha, φ j⟫_ℝ = (β j)⁻¹ * φ j a := by
      have hcoe := coeFn_unitBallGreenOp (by omega : 2 ≤ n) (φ j)
      have heig : (T (φ j)) =ᵐ[ν] fun a ↦ (β j)⁻¹ * φ j a := by
        have := Lp.coeFn_smul (β j)⁻¹ (φ j)
        rw [unitBallGreenOp_eigenmode (by omega) j]
        exact this.mono fun a ha ↦ by simpa [smul_eq_mul] using ha
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hcoe, heig] with a ha h1 h2
      refine ⟨ha, ?_⟩
      have hgs_eq : greenSection hn ha =ᵐ[ν] unitBallGreenKernel n a :=
        (unitBallGreenKernel_memLp_two_slice hn (by simpa using ha)).coeFn_toLp
      calc ⟪greenSection hn ha, φ j⟫_ℝ
        _ = ∫ y : E, ⟪greenSection hn ha y, φ j y⟫_ℝ ∂ν := L2.inner_def _ _
        _ = ∫ y : E, greenSection hn ha y * φ j y ∂ν :=
            integral_congr_ae (ae_of_all _ fun y ↦ by
              dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm])
        _ = ∫ y : E, unitBallGreenKernel n a y * φ j y ∂ν := by
            refine integral_congr_ae ?_
            filter_upwards [hgs_eq] with y hy
            rw [hy]
        _ = (T (φ j)) a := h1.symm
        _ = (β j)⁻¹ * φ j a := h2
    have hconj := ae_all_iff.mpr heach
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hconj] with a ha hj
    refine ⟨ha, fun j ↦ ?_⟩
    obtain ⟨_, hjeq⟩ := hj j
    exact hjeq
  have hae_diag_eq : (fun a ↦ iterK n (m + 1) a a) =ᵐ[ν]
      fun a ↦ ∑' j : ℕ, ENNReal.ofReal ((β j)⁻¹ ^ (m + 2) * (φ j a) ^ 2) := by
    filter_upwards [hae_eigen_coeff] with a ⟨ha, hcoeff⟩
    rw [iterK]
    dsimp only
    let g := greenSection hn ha
    have hiter := iterate_greenOp_nonneg_ae hn ha m
    have hg0 : g =ᵐ[ν] unitBallGreenKernel n a :=
      (unitBallGreenKernel_memLp_two_slice hn (by simpa using ha)).coeFn_toLp
    have hprod_int : Integrable (fun y ↦ g y * (T^[m] g) y) ν :=
      (L2.integrable_inner g (T^[m] g)).congr (ae_of_all _ fun y ↦ by
        dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm])
    have hprod_nn : 0 ≤ᵐ[ν] fun y ↦ g y * (T^[m] g) y := by
      filter_upwards [(iterate_greenOp_nonneg_ae hn ha 0).1, hiter.1] with y hy1 hy2
      exact mul_nonneg hy1 hy2
    have hlint_in : ∫⁻ y in Metric.ball (0 : E) 1,
          ENNReal.ofReal (unitBallGreenKernel n a y) * iterK n m y a =
        ENNReal.ofReal ⟪g, T^[m] g⟫_ℝ := by
      have h1 : ∫⁻ y in Metric.ball (0 : E) 1,
            ENNReal.ofReal (unitBallGreenKernel n a y) * iterK n m y a =
          ∫⁻ y, ENNReal.ofReal (g y * (T^[m] g) y) ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [hg0, hiter.2, (iterate_greenOp_nonneg_ae hn ha 0).1, hiter.1] with
          y hy0 hym hnn0 hnnm
        have hnn_g : 0 ≤ g y := hnn0
        rw [← hy0, hym, ENNReal.ofReal_mul hnn_g]
      have hinn_eq : ∫ y : E, g y * (T^[m] g) y ∂ν = ⟪g, T^[m] g⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nn, hinn_eq]
    have htsum_in : ⟪g, T^[m] g⟫_ℝ = ∑' j : ℕ, (β j)⁻¹ ^ (m + 2) * (φ j a) ^ 2 := by
      have hpars := φ.hasSum_inner_mul_inner g (T^[m] g)
      have hterm (j : ℕ) : ⟪g, φ j⟫_ℝ * ⟪φ j, T^[m] g⟫_ℝ =
          (β j)⁻¹ ^ (m + 2) * (φ j a) ^ 2 := by
        rw [inner_iterate_unitBallGreenOp (by omega) m (φ j) g,
          iterate_unitBallGreenOp_eigenmode (by omega) j m, inner_smul_left, conj_trivial]
        have h1 : ⟪unitBallEigenbasis n (by omega) j, g⟫_ℝ = (β j)⁻¹ * φ j a := by
          rw [real_inner_comm]; exact hcoeff j
        have h2 : ⟪g, φ j⟫_ℝ = (β j)⁻¹ * φ j a := hcoeff j
        rw [h1, h2]
        ring
      have htsum := hpars.tsum_eq.symm
      rw [htsum]
      exact tsum_congr hterm
    rw [hlint_in, htsum_in]
    refine ENNReal.ofReal_tsum_of_nonneg (fun j ↦ ?_) ?_
    · exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (unitBallEigenvalues_pos n (by omega) j).le) _)
        (sq_nonneg _)
    · have hpars := φ.hasSum_inner_mul_inner g (T^[m] g)
      refine hpars.summable.congr fun j ↦ ?_
      rw [inner_iterate_unitBallGreenOp (by omega) m (φ j) g,
        iterate_unitBallGreenOp_eigenmode (by omega) j m, inner_smul_left, conj_trivial]
      have h1 : ⟪unitBallEigenbasis n (by omega) j, g⟫_ℝ = (β j)⁻¹ * φ j a := by
        rw [real_inner_comm]; exact hcoeff j
      have h2 : ⟪g, φ j⟫_ℝ = (β j)⁻¹ * φ j a := hcoeff j
      rw [h1, h2]
      ring
  have hlint_eq2 : ∫⁻ a : E, iterK n (m + 1) a a ∂ν = ENNReal.ofReal (bSum (m + 2) β) := by
    rw [lintegral_congr_ae hae_diag_eq]
    have hmeas_j (j : ℕ) : AEMeasurable
        (fun a : E ↦ ENNReal.ofReal ((β j)⁻¹ ^ (m + 2) * (φ j a) ^ 2)) ν :=
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (aemeasurable_const.mul ((Lp.aestronglyMeasurable (φ j)).aemeasurable.pow_const 2)))
    rw [lintegral_tsum hmeas_j]
    have hterm_j (j : ℕ) : ∫⁻ a : E, ENNReal.ofReal ((β j)⁻¹ ^ (m + 2) * (φ j a) ^ 2) ∂ν =
        ENNReal.ofReal ((β j)⁻¹ ^ (m + 2)) := by
      have hi : Integrable (fun a : E ↦ (β j)⁻¹ ^ (m + 2) * (φ j a) ^ 2) ν := by
        have hsq : Integrable (fun a : E ↦ ⟪φ j a, φ j a⟫_ℝ) ν :=
          L2.integrable_inner (φ j) (φ j)
        exact (hsq.congr (ae_of_all _ fun a ↦ by
          dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, ← sq])).const_mul _
      have hnn : 0 ≤ᵐ[ν] fun a : E ↦ (β j)⁻¹ ^ (m + 2) * (φ j a) ^ 2 :=
        ae_of_all _ fun a ↦ mul_nonneg
          (pow_nonneg (inv_nonneg.mpr (unitBallEigenvalues_pos n (by omega) j).le) _) (sq_nonneg _)
      rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, integral_const_mul]
      have h1 : ∫ a : E, (φ j a) ^ 2 ∂ν = 1 := by
        have hn1 := φ.orthonormal.norm_eq_one j
        have hn2 : ⟪φ j, φ j⟫_ℝ = ‖φ j‖ ^ 2 := real_inner_self_eq_norm_sq _
        have hsq_eq : ⟪φ j, φ j⟫_ℝ = ∫ a : E, (φ j a) ^ 2 ∂ν := by
          rw [L2.inner_def]
          refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
          dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, ← sq]
        rw [← hsq_eq, hn2, hn1, one_pow]
      rw [h1, mul_one]
    simp_rw [hterm_j]
    rw [bSum_def]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun j ↦
      pow_nonneg (inv_nonneg.mpr (unitBallEigenvalues_pos n (by omega) j).le) _)
      hβk.summable).symm
  have hlint_total : ∫⁻ x : Fin (m + 2) → E,
      ENNReal.ofReal (∏ i : Fin (m + 2), unitBallGreenKernel n (x i) (x (cycleNext i))) ∂μ =
      ENNReal.ofReal (bSum (m + 2) β) :=
    hlint_eq1.trans hlint_eq2
  change ∫ x in S, ∏ i : Fin (m + 2), unitBallGreenKernel n (x i) (x (cycleNext i)) =
    bSum (m + 2) β
  rw [hvol_res, integral_eq_lintegral_of_nonneg_ae hae_cycle_nn hm_prod_real.aestronglyMeasurable,
    hlint_total, ENNReal.toReal_ofReal]
  exact bSum_nonneg (unitBallEigenvalues_pos n (by omega))

/-- For every dimension `n ≥ 2`, the unclosed double integral `∫_B ∫_B G(x, y)` is strictly
positive (`34_eng.tex:140-141`). -/
theorem unitBall_unclosed_green_integral_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, unitBallGreenKernel n x y := by
  let E := EuclideanSpace ℝ (Fin n)
  let ν : Measure E := volume.restrict (Metric.ball 0 1)
  have hν_ne : ν Set.univ ≠ ∞ := by
    rw [Measure.restrict_apply_univ]; exact isBounded_ball.measure_lt_top.ne
  let oneLp : Lp ℝ 2 ν := indicatorConstLp 2 MeasurableSet.univ hν_ne (1 : ℝ)
  have hres := volume_restrict_closedBall_eq_ball (n := n) (by omega)
  have heq : ∫ x in Metric.closedBall (0 : E) 1, ∫ y in Metric.closedBall (0 : E) 1,
      unitBallGreenKernel n x y = ⟪oneLp, unitBallGreenOp n hn oneLp⟫_ℝ := by
    rw [L2.inner_indicatorConstLp_one MeasurableSet.univ hν_ne (unitBallGreenOp n hn oneLp)]
    simp_rw [hres]
    have hset : ∫ x in Set.univ, (unitBallGreenOp n hn oneLp) x ∂ν =
        ∫ x in Metric.ball (0 : E) 1, (unitBallGreenOp n hn oneLp) x := setIntegral_univ
    rw [hset]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_unitBallGreenOp hn oneLp] with x hx
    rw [hx]
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ) (hμs := hν_ne)
      (c := (1 : ℝ))] with y hy
    rw [hy, Set.indicator_univ, mul_one]
  rw [heq, inner_unitBallGreenOp_eq_tsum hn oneLp oneLp]
  let φ := unitBallEigenbasis n hn
  let β := unitBallEigenvalues n hn
  have hterm_eq (j : ℕ) : (unitBallEigenvalues n hn j)⁻¹ *
        ⟪oneLp, unitBallEigenbasis n hn j⟫_ℝ * ⟪unitBallEigenbasis n hn j, oneLp⟫_ℝ =
      (β j)⁻¹ * ⟪φ j, oneLp⟫_ℝ ^ 2 := by
    change (β j)⁻¹ * ⟪oneLp, φ j⟫_ℝ * ⟪φ j, oneLp⟫_ℝ = _
    rw [real_inner_comm oneLp (φ j), mul_assoc, ← sq]
  rw [tsum_congr hterm_eq]
  have hsum : Summable fun j : ℕ ↦ (β j)⁻¹ * ⟪φ j, oneLp⟫_ℝ ^ 2 :=
    (hasSum_inner_unitBallGreenOp hn oneLp oneLp).summable.congr hterm_eq
  have hnn : ∀ j : ℕ, 0 ≤ (β j)⁻¹ * ⟪φ j, oneLp⟫_ℝ ^ 2 := fun j ↦
    mul_nonneg (inv_nonneg.mpr (unitBallEigenvalues_pos n hn j).le) (sq_nonneg _)
  by_contra hle
  push Not at hle
  have hzero_tsum : ∑' j : ℕ, (β j)⁻¹ * ⟪φ j, oneLp⟫_ℝ ^ 2 = 0 :=
    le_antisymm hle (tsum_nonneg hnn)
  have hzero_each : ∀ j : ℕ, (β j)⁻¹ * ⟪φ j, oneLp⟫_ℝ ^ 2 = 0 := fun j ↦ by
    by_contra hj_ne
    have hj_pos : 0 < (β j)⁻¹ * ⟪φ j, oneLp⟫_ℝ ^ 2 := lt_of_le_of_ne (hnn j) (Ne.symm hj_ne)
    have hle_sum := hsum.le_tsum j (fun k _ ↦ hnn k)
    linarith
  have hzero_inn : ∀ j : ℕ, ‖⟪φ j, oneLp⟫_ℝ‖ ^ 2 = 0 := fun j ↦ by
    rcases mul_eq_zero.mp (hzero_each j) with hb | hi
    · exact absurd hb (inv_ne_zero (unitBallEigenvalues_pos n hn j).ne')
    · simp only [Real.norm_eq_abs, sq_abs, hi]
  have hnorm_sq : ‖oneLp‖ ^ 2 = 0 := by
    rw [← φ.tsum_norm_sq_inner oneLp]
    simp_rw [hzero_inn, tsum_zero]
  have hnorm_pos : 0 < ‖oneLp‖ ^ 2 := by
    have hν_pos : 0 < ν.real Set.univ := by
      rw [Measure.real_def, Measure.restrict_apply_univ]
      have : Nontrivial E :=
        Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
        isBounded_ball.measure_lt_top.ne
    rw [MeasureTheory.norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
    exact pow_pos (Real.rpow_pos_of_pos hν_pos _) 2
  linarith

end

end Papers.arxiv_2504_12818


