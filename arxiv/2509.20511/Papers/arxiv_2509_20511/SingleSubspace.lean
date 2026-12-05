module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Leong, Yann Traonmilin, "A Recovery
   Theory for Diffusion Priors: Deterministic Analysis of the Implicit Prior Algorithm",
   arXiv:2509.20511 (v1), https://arxiv.org/abs/2509.20511. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20511.Defs
public import Papers.arxiv_2509_20511.GeneralConvergence
public import PaperLib.Optimization.VariationalAnalysis.RestrictedLipschitz
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Single-Subspace Rates and Almost-Sure Unique-Subspace Property

Formalizes the single-subspace and measure-theoretic results of `arXiv:2509.20511v1`:
- Single-subspace (`K = 1`) exact unit-sphere operator norm `‖P^σ - P_Σ^⊥‖_op = σ² / (1 + σ²)`
  (`sec-theory.tex:137-141`) and GPGD-VP convergence rates (`single_subspace_convergence`,
  `single_subspace_convergence_geometric`).
- Almost-sure unique-subspace membership under degenerate LR-GMM priors (`sec-theory.tex:174`,
  `aistats-version-supp.tex:630`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_20511

open Convexity MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ## Single-Subspace Uniform Convergence (`sec-theory.tex:137-141`) -/

section SingleSubspace

/-- When `κ` is a singleton (`Unique κ`), `lrgmmProjOp` simplifies to `(1 + t)⁻¹ • P_S`. -/
theorem lrgmmProjOp_unique_eq {κ E : Type*} [Unique κ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (π : κ → ℝ) (S : κ → Submodule ℝ E)
    {t : ℝ} (hπ : 0 < π default) (ht : 0 < t) (x : E) :
    lrgmmProjOp π S t x = (1 + t)⁻¹ • (S default).starProjection x := by
  have hw : lrgmmWeight π S default x t = 1 := by
    rw [lrgmmWeight_def, Fintype.sum_unique]
    exact div_self (lrgmmNu_pos S x hπ ht).ne'
  rw [lrgmmProjOp_apply, Fintype.sum_unique, hw, one_smul]

private theorem norm_lrgmmProjOp_unique_sub {κ E : Type*} [Unique κ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (π : κ → ℝ) (S : κ → Submodule ℝ E)
    {t : ℝ} (hπ : 0 < π default) (ht : 0 < t) (x : E) :
    ‖lrgmmProjOp π S t x - (S default).starProjection x‖ =
      (t / (1 + t)) * ‖(S default).starProjection x‖ := by
  have h1t : 0 < 1 + t := by linarith
  rw [lrgmmProjOp_unique_eq π S hπ ht x]
  have hsub : (1 + t)⁻¹ • (S default).starProjection x - (S default).starProjection x =
      (-(t / (1 + t))) • (S default).starProjection x := by
    rw [show (1 + t)⁻¹ • (S default).starProjection x - (S default).starProjection x =
        ((1 + t)⁻¹ - 1) • (S default).starProjection x by rw [sub_smul, one_smul]]
    congr 1; field_simp [h1t.ne']; ring
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg ht.le h1t.le)]

/-- For a single-subspace LR-GMM (`Unique κ`), `‖P^σ - P_Σ^⊥‖_op ≤ σ² / (1 + σ²)` whenever
`σ ≠ 0`. -/
theorem unitSphereOpNorm_lrgmmProjOp_unique_le {κ E : Type*} [Unique κ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (π : κ → ℝ) (S : κ → Submodule ℝ E)
    (hπ : 0 < π default) {σ : ℝ} (hσ : σ ≠ 0) :
    unitSphereOpNorm (fun x ↦ lrgmmProjOp π S (σ ^ 2) x - (S default).starProjection x) ≤
      σ ^ 2 / (1 + σ ^ 2) := by
  have ht : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have h1t : 0 < 1 + σ ^ 2 := by positivity
  refine unitSphereOpNorm_le_of_bound (div_nonneg ht.le h1t.le) fun x hx ↦ ?_
  rw [norm_lrgmmProjOp_unique_sub π S hπ ht x]
  have hproj : ‖(S default).starProjection x‖ ≤ 1 := by
    calc ‖(S default).starProjection x‖
        ≤ ‖(S default).starProjection‖ * ‖x‖ := (S default).starProjection.le_opNorm x
      _ ≤ 1 * 1 := mul_le_mul (S default).starProjection_norm_le hx.le (norm_nonneg x) zero_le_one
      _ = 1 := one_mul 1
  exact (mul_le_mul_of_nonneg_left hproj (div_nonneg ht.le h1t.le)).trans_eq (mul_one _)

/-- Exact unit-sphere operator norm equality `‖P^σ - P_Σ^⊥‖_op = σ² / (1 + σ²)` when the single
subspace `S default` is nontrivial (`S default ≠ ⊥`). -/
theorem unitSphereOpNorm_lrgmmProjOp_unique_eq {κ E : Type*} [Unique κ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (π : κ → ℝ) (S : κ → Submodule ℝ E)
    (hπ : 0 < π default) (hS : S default ≠ ⊥) {σ : ℝ} (hσ : σ ≠ 0) :
    unitSphereOpNorm (fun x ↦ lrgmmProjOp π S (σ ^ 2) x - (S default).starProjection x) =
      σ ^ 2 / (1 + σ ^ 2) := by
  have ht : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have h1t : 0 < 1 + σ ^ 2 := by positivity
  refine le_antisymm (unitSphereOpNorm_lrgmmProjOp_unique_le π S hπ hσ) ?_
  obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  set u : E := (‖v‖)⁻¹ • v
  have huS : u ∈ S default := (S default).smul_mem _ hvS
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have hbdd : BddAbove ((fun x ↦
      ‖lrgmmProjOp π S (σ ^ 2) x - (S default).starProjection x‖) '' Metric.sphere (0 : E) 1) := by
    refine ⟨σ ^ 2 / (1 + σ ^ 2), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [norm_lrgmmProjOp_unique_sub π S hπ ht x]
    have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
    have hproj : ‖(S default).starProjection x‖ ≤ 1 := by
      calc ‖(S default).starProjection x‖
          ≤ ‖(S default).starProjection‖ * ‖x‖ := (S default).starProjection.le_opNorm x
        _ ≤ 1 * 1 :=
            mul_le_mul (S default).starProjection_norm_le hx1.le (norm_nonneg x) zero_le_one
        _ = 1 := one_mul 1
    exact (mul_le_mul_of_nonneg_left hproj (div_nonneg ht.le h1t.le)).trans_eq (mul_one _)
  have hle := norm_le_unitSphereOpNorm hu_norm hbdd
  rw [norm_lrgmmProjOp_unique_sub π S hπ ht u, (S default).starProjection_eq_self_iff.mpr huS,
    hu_norm, mul_one] at hle
  exact hle

/-- Asymptotic bound `‖P^n - P_Σ^⊥‖_op = O(σ_n²)` in the single-subspace LR-GMM case
(`sec-theory.tex:140`). -/
theorem unitSphereOpNorm_lrgmmProjOp_unique_isBigO {κ E : Type*} [Unique κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (π : κ → ℝ)
    (S : κ → Submodule ℝ E) (hπ : 0 < π default) {σ : ℕ → ℝ} (hσ : ∀ n, σ n ≠ 0) :
    (fun n ↦ unitSphereOpNorm
        (fun x ↦ lrgmmProjOp π S (σ n ^ 2) x - (S default).starProjection x)) =O[atTop]
      (fun n ↦ σ n ^ 2) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun n ↦ ?_⟩
  rw [one_mul, Real.norm_of_nonneg (unitSphereOpNorm_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have h1t : 1 ≤ 1 + σ n ^ 2 := by linarith [sq_nonneg (σ n)]
  exact (unitSphereOpNorm_lrgmmProjOp_unique_le π S hπ (hσ n)).trans
    (div_le_self (sq_nonneg _) h1t)

/-- Uniform convergence `‖P^n - P_Σ^⊥‖_op → 0` for a single-subspace LR-GMM
(`sec-theory.tex:140`). -/
theorem tendsto_unitSphereOpNorm_lrgmmProjOp_unique {κ E : Type*} [Unique κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (π : κ → ℝ)
    (S : κ → Submodule ℝ E) (hπ : 0 < π default)
    {σ : ℕ → ℝ} (hσ : ∀ n, σ n ≠ 0) (hσ_lim : Tendsto σ atTop (𝓝 0)) :
    Tendsto (fun n ↦ unitSphereOpNorm
        (fun x ↦ lrgmmProjOp π S (σ n ^ 2) x - (S default).starProjection x))
      atTop (𝓝 0) := by
  have hsq : Tendsto (fun n ↦ σ n ^ 2) atTop (𝓝 0) := by simpa using hσ_lim.pow 2
  exact (unitSphereOpNorm_lrgmmProjOp_unique_isBigO π S hπ hσ).trans_tendsto hsq

/-- Single-subspace GPGD-VP convergence rate (`sec-theory.tex:137-141`): for `Unique κ`, every
initialization converges with rate `C * (δ ^ (n / 2) + max_{l ∈ [⌊n/2⌋, n]} σ l ^ 2)`. -/
theorem single_subspace_convergence {κ E F : Type*} [Unique κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (π : κ → ℝ) (hπ : 0 < π default) (S : κ → Submodule ℝ E)
    (A : E →L[ℝ] F) (μ : ℝ) {δ : ℝ}
    (hδ : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) (S default : Set E) δ)
    (hδ1 : δ < 1) {xHat : E} (hxHat : xHat ∈ S default) (x₀ : E)
    {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n) (hσ_lim : Tendsto σ atTop (𝓝 0)) :
    let x := gpgdVPIterates (fun n ↦ lrgmmProjOp π S (σ n ^ 2)) A μ (A xHat) x₀
    ∃ C ≥ 0, ∀ n : ℕ,
      ‖x n - xHat‖ ≤
        C * (δ ^ ((n : ℝ) / 2) +
          (Finset.Icc (n / 2) n).sup' (Finset.nonempty_Icc.mpr (Nat.div_le_self n 2))
            (fun l ↦ σ l ^ 2)) := by
  intro x
  have hP0 := VariationalAnalysis.isRestrictedLipschitz_starProjection (S default)
  have hpt : ∀ n z,
      ‖lrgmmProjOp π S (σ n ^ 2) z - (S default).starProjection z‖ ≤ σ n ^ 2 * ‖z‖ := by
    intro n z
    rw [norm_lrgmmProjOp_unique_sub π S hπ (sq_pos_of_pos (hσ_pos n)) z]
    have hproj : ‖(S default).starProjection z‖ ≤ ‖z‖ :=
      ((S default).starProjection.le_opNorm z).trans <| by
        simpa using mul_le_mul_of_nonneg_right (S default).starProjection_norm_le (norm_nonneg z)
    have hcoeff : σ n ^ 2 / (1 + σ n ^ 2) ≤ σ n ^ 2 :=
      div_le_self (sq_nonneg _) (by linarith [sq_nonneg (σ n)])
    exact mul_le_mul hcoeff hproj (norm_nonneg _) (sq_nonneg _)
  set L_A := ‖ContinuousLinearMap.id ℝ E - gpgdOperator A μ‖
  have hL : 0 ≤ L_A := norm_nonneg _
  have hσ2_lim : Tendsto (fun n ↦ σ n ^ 2) atTop (𝓝 0) := by simpa using hσ_lim.pow 2
  have hgap : L_A * 0 < min ((1 - δ) / 2) 1 := by
    rw [mul_zero]; exact lt_min (half_pos (sub_pos.mpr hδ1)) zero_lt_one
  obtain ⟨N₀, hN₀⟩ :=
    ((hσ2_lim.const_mul L_A).eventually (Iio_mem_nhds hgap)).exists_forall_of_atTop
  set ρ := (1 + δ) / 2
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith [hδ.nonneg]
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  set B_tail := max ‖x N₀ - xHat‖ (‖xHat‖ / (1 - ρ))
  have htail : ∀ k : ℕ, ‖x (N₀ + k) - xHat‖ ≤ B_tail := fun k ↦ by
    induction k with
    | zero => rw [Nat.add_zero]; exact le_max_left _ _
    | succ k ih =>
      have hstep := bound_iterates_gen2_step (fun m ↦ lrgmmProjOp π S (σ m ^ 2)) A μ x₀ hP0
        hδ hxHat (N₀ + k)
      rw [mul_one] at hstep
      have hlt := hN₀ (N₀ + k) (Nat.le_add_right N₀ k)
      have hLAσ_gap : L_A * σ (N₀ + k) ^ 2 ≤ ρ - δ := by
        have h1 : L_A * σ (N₀ + k) ^ 2 < (1 - δ) / 2 := lt_of_lt_of_le hlt (min_le_left _ _)
        dsimp [ρ]; linarith
      have hLAσ_one : L_A * σ (N₀ + k) ^ 2 ≤ 1 := (lt_of_lt_of_le hlt (min_le_right _ _)).le
      have hnorm_x : ‖x (N₀ + k)‖ ≤ ‖x (N₀ + k) - xHat‖ + ‖xHat‖ := by
        simpa using norm_add_le (x (N₀ + k) - xHat) xHat
      have hpt' := mul_le_mul_of_nonneg_left (hpt (N₀ + k) (x (N₀ + k))) hL
      have hprod : L_A * (σ (N₀ + k) ^ 2 * ‖x (N₀ + k)‖) ≤
          (L_A * σ (N₀ + k) ^ 2) * ‖x (N₀ + k) - xHat‖ + ‖xHat‖ := by
        rw [← mul_assoc]
        calc (L_A * σ (N₀ + k) ^ 2) * ‖x (N₀ + k)‖
            ≤ (L_A * σ (N₀ + k) ^ 2) * (‖x (N₀ + k) - xHat‖ + ‖xHat‖) :=
              mul_le_mul_of_nonneg_left hnorm_x (mul_nonneg hL (sq_nonneg _))
          _ = (L_A * σ (N₀ + k) ^ 2) * ‖x (N₀ + k) - xHat‖ + (L_A * σ (N₀ + k) ^ 2) * ‖xHat‖ :=
              mul_add _ _ _
          _ ≤ (L_A * σ (N₀ + k) ^ 2) * ‖x (N₀ + k) - xHat‖ + 1 * ‖xHat‖ :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hLAσ_one (norm_nonneg _))
          _ = (L_A * σ (N₀ + k) ^ 2) * ‖x (N₀ + k) - xHat‖ + ‖xHat‖ := by rw [one_mul]
      have hxHat_le : ‖xHat‖ ≤ (1 - ρ) * B_tail :=
        (div_le_iff₀' h1ρ).mp (le_max_right _ _)
      rw [← Nat.add_assoc]
      calc ‖x (N₀ + k + 1) - xHat‖
          ≤ δ * ‖x (N₀ + k) - xHat‖ + (L_A * σ (N₀ + k) ^ 2) * ‖x (N₀ + k) - xHat‖ + ‖xHat‖ := by
              linarith
        _ = (δ + L_A * σ (N₀ + k) ^ 2) * ‖x (N₀ + k) - xHat‖ + ‖xHat‖ := by ring
        _ ≤ ρ * B_tail + (1 - ρ) * B_tail :=
            add_le_add (mul_le_mul (by linarith) ih (norm_nonneg _) hρ0) hxHat_le
        _ = B_tail := by ring
  set B₀ := max B_tail (∑ i ∈ Finset.range N₀, ‖x i - xHat‖)
  have hall : ∀ n : ℕ, ‖x n‖ ≤ B₀ + ‖xHat‖ := fun n ↦ by
    have hdiff : ‖x n - xHat‖ ≤ B₀ := by
      rcases lt_or_ge n N₀ with hn | hn
      · exact (Finset.single_le_sum (fun i _ ↦ norm_nonneg (x i - xHat))
          (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        exact (htail k).trans (le_max_left _ _)
    have htri : ‖x n‖ ≤ ‖x n - xHat‖ + ‖xHat‖ := by simpa using norm_add_le (x n - xHat) xHat
    exact htri.trans (add_le_add hdiff le_rfl)
  set B := B₀ + ‖xHat‖
  have hB_nn : 0 ≤ B := (norm_nonneg _).trans (hall 0)
  have hu_le : ∀ n : ℕ, ‖lrgmmProjOp π S (σ n ^ 2) (x n) - (S default).starProjection (x n)‖ ≤
      B * σ n ^ 2 := fun n ↦
    (hpt n (x n)).trans ((mul_le_mul_of_nonneg_left (hall n) (sq_nonneg _)).trans_eq (mul_comm _ _))
  have hu_lim : Tendsto (fun n ↦
      ‖lrgmmProjOp π S (σ n ^ 2) (x n) - (S default).starProjection (x n)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hu_le (by simpa using hσ2_lim.const_mul B)
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := conv_var_proj (fun n ↦ lrgmmProjOp π S (σ n ^ 2)) A μ x₀ hP0
    hδ hxHat (by simpa using hδ1) hu_lim
  set K := max 1 B
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKB : B ≤ K := le_max_right _ _
  refine ⟨C₀ * K, mul_nonneg hC₀_nn (by positivity), fun n ↦ ?_⟩
  have hne : (Finset.Icc (n / 2) n).Nonempty := Finset.nonempty_Icc.mpr (Nat.div_le_self n 2)
  have hsup_le : (Finset.Icc (n / 2) n).sup' hne
      (fun l ↦ ‖lrgmmProjOp π S (σ l ^ 2) (x l) - (S default).starProjection (x l)‖) ≤
      K * (Finset.Icc (n / 2) n).sup' hne (fun l ↦ σ l ^ 2) := by
    rw [Finset.sup'_le_iff]; intro l hl
    exact (hu_le l).trans (mul_le_mul hKB (Finset.le_sup' (fun j ↦ σ j ^ 2) hl)
      (sq_nonneg _) (by positivity))
  have hpow_le : (δ * 1) ^ ((n : ℝ) / 2) ≤ K * δ ^ ((n : ℝ) / 2) := by
    rw [mul_one]; exact le_mul_of_one_le_left (Real.rpow_nonneg hδ.nonneg _) hK1
  calc ‖x n - xHat‖
      ≤ C₀ * ((δ * 1) ^ ((n : ℝ) / 2) + (Finset.Icc (n / 2) n).sup' hne
          (fun l ↦ ‖lrgmmProjOp π S (σ l ^ 2) (x l) - (S default).starProjection (x l)‖)) :=
        hC₀ n
    _ ≤ C₀ * (K * (δ ^ ((n : ℝ) / 2) + (Finset.Icc (n / 2) n).sup' hne (fun l ↦ σ l ^ 2))) :=
        mul_le_mul_of_nonneg_left ((add_le_add hpow_le hsup_le).trans_eq (by ring)) hC₀_nn
    _ = (C₀ * K) * (δ ^ ((n : ℝ) / 2) + (Finset.Icc (n / 2) n).sup' hne (fun l ↦ σ l ^ 2)) := by
        ring

/-- Single-subspace geometric convergence rate (`sec-theory.tex:137-141`): under
`σ n = infGeomSchedule σ₀ q n` (`0 < σ₀`, `0 < q < 1`), iterates converge linearly at rate
`max (√δ) q < 1`. -/
theorem single_subspace_convergence_geometric {κ E F : Type*} [Unique κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (π : κ → ℝ) (hπ : 0 < π default) (S : κ → Submodule ℝ E)
    (A : E →L[ℝ] F) (μ : ℝ) {δ : ℝ}
    (hδ : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) (S default : Set E) δ)
    (hδ1 : δ < 1) {xHat : E} (hxHat : xHat ∈ S default) (x₀ : E)
    {σ₀ q : ℝ} (hσ₀ : 0 < σ₀) (hq0 : 0 < q) (hq1 : q < 1) :
    let x := gpgdVPIterates (fun n ↦ lrgmmProjOp π S (infGeomSchedule σ₀ q n ^ 2)) A μ
      (A xHat) x₀
    max (Real.sqrt δ) q < 1 ∧
      ∃ C' ≥ 0, ∀ n : ℕ, ‖x n - xHat‖ ≤ C' * (max (Real.sqrt δ) q) ^ n := by
  intro x
  set γ : ℝ := max (Real.sqrt δ) q
  have hγ_lt : γ < 1 := max_lt ((Real.sqrt_lt_sqrt hδ.nonneg hδ1).trans_eq Real.sqrt_one) hq1
  refine ⟨hγ_lt, ?_⟩
  have hσ_pos : ∀ n, 0 < infGeomSchedule σ₀ q n := fun n ↦ by
    rw [infGeomSchedule_apply]; exact mul_pos hσ₀ (pow_pos hq0 n)
  have hσ_lim : Tendsto (infGeomSchedule σ₀ q) atTop (𝓝 0) := by
    simpa [infGeomSchedule_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul σ₀
  obtain ⟨C, hC_nn, hC⟩ := single_subspace_convergence π hπ S A μ hδ hδ1 hxHat x₀ hσ_pos hσ_lim
  refine ⟨C * (1 + σ₀ ^ 2 * q⁻¹), by positivity, fun n ↦ ?_⟩
  have hrpow_le : δ ^ ((n : ℝ) / 2) ≤ γ ^ n := by
    rw [show δ ^ ((n : ℝ) / 2) = (Real.sqrt δ) ^ n by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (δ ^ ((1 : ℝ) / 2)) n,
        ← Real.rpow_mul hδ.nonneg]; congr 1; ring]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) n
  have hne : (Finset.Icc (n / 2) n).Nonempty := Finset.nonempty_Icc.mpr (Nat.div_le_self n 2)
  have hsup_le : (Finset.Icc (n / 2) n).sup' hne (fun l ↦ infGeomSchedule σ₀ q l ^ 2) ≤
      (σ₀ ^ 2 * q⁻¹) * γ ^ n := by
    rw [Finset.sup'_le_iff]; intro l hl
    have hl_ge : n / 2 ≤ l := (Finset.mem_Icc.mp hl).1
    have hpow_le : q ^ (2 * l) ≤ q⁻¹ * γ ^ n := calc
      q ^ (2 * l) = q⁻¹ * q ^ (2 * l + 1) := by
          rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hq0.ne', one_mul]
      _ ≤ q⁻¹ * q ^ n := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hq0.le hq1.le (by omega : n ≤ 2 * l + 1)) (inv_nonneg.mpr hq0.le)
      _ ≤ q⁻¹ * γ ^ n := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hq0.le (le_max_right _ _) n) (inv_nonneg.mpr hq0.le)
    rw [infGeomSchedule_apply, mul_pow, ← pow_mul, mul_comm l 2]
    exact (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)).trans_eq (by ring)
  calc ‖x n - xHat‖
      ≤ C * (δ ^ ((n : ℝ) / 2) +
          (Finset.Icc (n / 2) n).sup' hne (fun l ↦ infGeomSchedule σ₀ q l ^ 2)) := hC n
    _ ≤ C * (γ ^ n + (σ₀ ^ 2 * q⁻¹) * γ ^ n) :=
        mul_le_mul_of_nonneg_left (add_le_add hrpow_le hsup_le) hC_nn
    _ = C * (1 + σ₀ ^ 2 * q⁻¹) * γ ^ n := by ring

end SingleSubspace

/-! ## Almost-Sure Unique-Subspace Property (`sec-theory.tex:174`, `supp:630`) -/

section UniqueSubspaceAE

/-- Pushforward representation of a low-rank centered Gaussian `N(0, U Uᵀ)` as the image of
`stdGaussian (EuclideanSpace ℝ (Fin r))` under `U.toEuclideanLin`. -/
theorem multivariateGaussian_lrgmmCovMatrix_eq_map {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin r))).map U.toEuclideanLin =
      ProbabilityTheory.multivariateGaussian 0 (lrgmmCovMatrix U) := by
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin r))
    (Matrix.PosDef.one (R := ℝ) (n := Fin r)).posSemidef U (0 : EuclideanSpace ℝ (Fin d))
  simp only [add_zero, map_zero, Matrix.mul_one, ProbabilityTheory.multivariateGaussian_zero_one]
    at hmap
  simpa [lrgmmCovMatrix_def] using hmap

/-- The standard Gaussian measure on a finite-dimensional real inner product space assigns
measure zero to every proper linear subspace. -/
theorem stdGaussian_submodule_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (W : Submodule ℝ E) (hW : W ≠ ⊤) : stdGaussian E (W : Set E) = 0 := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
  exact withDensity_absolutelyContinuous volume _ (Measure.addHaar_submodule volume W hW)

/-- Any subspace `W` that does not contain `range U.toEuclideanLin` has measure zero under the
low-rank Gaussian `N(0, U Uᵀ)`. -/
theorem multivariateGaussian_lrgmmCovMatrix_submodule_eq_zero {d r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hW : ¬ LinearMap.range U.toEuclideanLin ≤ W) :
    ProbabilityTheory.multivariateGaussian 0 (lrgmmCovMatrix U)
        (W : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  have hcomap : W.comap U.toEuclideanLin ≠ ⊤ := by
    intro htop
    apply hW
    rintro _ ⟨z, rfl⟩
    change z ∈ W.comap U.toEuclideanLin
    rw [htop]
    trivial
  have hmeas : MeasurableSet (W : Set (EuclideanSpace ℝ (Fin d))) :=
    W.isClosed_of_finiteDimensional.measurableSet
  rw [← multivariateGaussian_lrgmmCovMatrix_eq_map U,
    Measure.map_apply U.toEuclideanLin.continuous_of_finiteDimensional.measurable hmeas]
  exact stdGaussian_submodule_eq_zero (W.comap U.toEuclideanLin) hcomap

/-- A low-rank Gaussian `N(0, U Uᵀ)` is concentrated almost surely on `range U.toEuclideanLin`. -/
theorem ae_mem_range_multivariateGaussian_lrgmmCovMatrix {d r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) :
    ∀ᵐ x ∂ProbabilityTheory.multivariateGaussian 0 (lrgmmCovMatrix U),
      x ∈ LinearMap.range U.toEuclideanLin := by
  rw [← multivariateGaussian_lrgmmCovMatrix_eq_map U]
  have hmeas : MeasurableSet (LinearMap.range U.toEuclideanLin : Set (EuclideanSpace ℝ (Fin d))) :=
    (LinearMap.range U.toEuclideanLin).isClosed_of_finiteDimensional.measurableSet
  exact (ae_map_iff U.toEuclideanLin.continuous_of_finiteDimensional.measurable.aemeasurable
    hmeas).mpr (Filter.Eventually.of_forall fun z ↦ ⟨z, rfl⟩)

/-- **Probability-1 unique-subspace property** (`sec-theory.tex:174`): if no component subspace
`S l` is contained in another component subspace `S k` (`l ≠ k`), then a sample from the LR-GMM
measure `∑ k, p_k N(0, U_k U_kᵀ)` belongs to a unique `S k` almost surely. -/
theorem ae_unique_subspace_lrgmm {κ : Type*} [Fintype κ] {d : ℕ} {r : κ → ℕ}
    (p : StdSimplex ℝ≥0 κ) (U : ∀ k, Matrix (Fin d) (Fin (r k)) ℝ)
    (hle : ∀ l k : κ, l ≠ k →
      ¬ LinearMap.range (U l).toEuclideanLin ≤ LinearMap.range (U k).toEuclideanLin) :
    let S : κ → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      fun k ↦ LinearMap.range (U k).toEuclideanLin
    ∀ᵐ x ∂TauCeti.Probability.multivariateGaussianMixtureMeasure p 0
        (fun k ↦ lrgmmCovMatrix (U k)),
      x ∈ lrgmmSubspaceUnion S ∧ ∃! k : κ, x ∈ S k := by
  intro S
  have hcomp : ∀ k : κ, ∀ᵐ x ∂ProbabilityTheory.multivariateGaussian 0 (lrgmmCovMatrix (U k)),
      x ∈ lrgmmSubspaceUnion S ∧ ∃! j : κ, x ∈ S j := fun k ↦ by
    have hmem : ∀ᵐ x ∂ProbabilityTheory.multivariateGaussian 0 (lrgmmCovMatrix (U k)), x ∈ S k :=
      ae_mem_range_multivariateGaussian_lrgmmCovMatrix (U k)
    have hnot : ∀ l : κ, l ≠ k →
        ∀ᵐ x ∂ProbabilityTheory.multivariateGaussian 0 (lrgmmCovMatrix (U k)), x ∉ S l :=
      fun l hlk ↦ by
        rw [ae_iff]; push Not
        exact multivariateGaussian_lrgmmCovMatrix_submodule_eq_zero (U k) (S l) (hle k l hlk.symm)
    have hall : ∀ᵐ x ∂ProbabilityTheory.multivariateGaussian 0 (lrgmmCovMatrix (U k)),
        ∀ l : κ, l ≠ k → x ∉ S l := ae_all_iff.mpr fun l ↦ by
      by_cases hlk : l = k
      · subst hlk; exact Filter.Eventually.of_forall fun _ h ↦ (h rfl).elim
      · exact Filter.Eventually.mono (hnot l hlk) fun x hx _ ↦ hx
    refine (hmem.and hall).mono fun x ⟨hxk, hxnot⟩ ↦ ?_
    refine ⟨mem_lrgmmSubspaceUnion_iff.mpr ⟨k, hxk⟩, k, hxk, fun j hxj ↦ ?_⟩
    by_contra hjk
    exact hxnot j hjk hxj
  rw [ae_iff, TauCeti.Probability.multivariateGaussianMixtureMeasure_def, _root_.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Pi.zero_apply, ae_iff.mp (hcomp k), mul_zero]

/-- Equal-dimension form of `ae_unique_subspace_lrgmm` (`supp:630`): when all subspaces `S k` have
the same dimension `r₀` and are pairwise distinct, almost every sample under `p` lies strictly in a
single subspace `S k`. -/
theorem ae_unique_subspace_lrgmm_of_ne_finrank_eq {κ : Type*} [Fintype κ] {d r₀ : ℕ} {r : κ → ℕ}
    (p : StdSimplex ℝ≥0 κ) (U : ∀ k, Matrix (Fin d) (Fin (r k)) ℝ)
    (hr : ∀ k, Module.finrank ℝ (LinearMap.range (U k).toEuclideanLin) = r₀)
    (hne : Pairwise fun l k ↦
      LinearMap.range (U l).toEuclideanLin ≠ LinearMap.range (U k).toEuclideanLin) :
    let S : κ → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      fun k ↦ LinearMap.range (U k).toEuclideanLin
    ∀ᵐ x ∂TauCeti.Probability.multivariateGaussianMixtureMeasure p 0
        (fun k ↦ lrgmmCovMatrix (U k)),
      x ∈ lrgmmSubspaceUnion S ∧ ∃! k : κ, x ∈ S k := by
  refine ae_unique_subspace_lrgmm p U fun l k hlk hsub ↦ ?_
  exact hne hlk (Submodule.eq_of_le_of_finrank_eq hsub ((hr l).trans (hr k).symm))

/-- When every component subspace has positive dimension, a sample from the LR-GMM is nonzero
almost surely. -/
theorem ae_ne_zero_lrgmm_of_pos_finrank {κ : Type*} [Fintype κ] {d : ℕ} {r : κ → ℕ}
    (p : StdSimplex ℝ≥0 κ) (U : ∀ k, Matrix (Fin d) (Fin (r k)) ℝ)
    (hr : ∀ k, 0 < Module.finrank ℝ (LinearMap.range (U k).toEuclideanLin)) :
    ∀ᵐ x ∂TauCeti.Probability.multivariateGaussianMixtureMeasure p 0
        (fun k ↦ lrgmmCovMatrix (U k)),
      x ≠ 0 := by
  have hcomp : ∀ k : κ,
      ProbabilityTheory.multivariateGaussian 0 (lrgmmCovMatrix (U k))
        ({(0 : EuclideanSpace ℝ (Fin d))} : Set (EuclideanSpace ℝ (Fin d))) = 0 := fun k ↦ by
    rw [show ({(0 : EuclideanSpace ℝ (Fin d))} : Set _) =
        ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Set _) by simp]
    refine multivariateGaussian_lrgmmCovMatrix_submodule_eq_zero (U k) ⊥ fun hle ↦ ?_
    have hfin := Submodule.finrank_mono hle
    rw [finrank_bot] at hfin
    have hk := hr k
    omega
  rw [ae_iff, TauCeti.Probability.multivariateGaussianMixtureMeasure_def, _root_.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Pi.zero_apply]
  have hset : {a : EuclideanSpace ℝ (Fin d) | ¬a ≠ 0} =
      ({(0 : EuclideanSpace ℝ (Fin d))} : Set _) := by ext a; simp
  rw [hset, hcomp k, mul_zero]

end UniqueSubspaceAE

end Papers.arxiv_2509_20511
