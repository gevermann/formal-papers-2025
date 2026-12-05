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
public import Papers.arxiv_2509_20511.GaussianMixtureScore
public import Papers.arxiv_2509_20511.ConvexUniform
public import PaperLib.Optimization.VariationalAnalysis.RestrictedLipschitz
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Lattice
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Local and Global Convergence for Low-Rank Gaussian Mixture Models (arXiv:2509.20511)

Restricted radial operator norm estimates away from the subspace frontier (`lem:bound_op_norm1`),
local basin stability (`lem:stability_local`), local convergence (`th:local_convergence`, repaired),
frontier escape bounds (`lem:bound_iterates_F`, `lem:bound_tail_omega`), continuity of frontier
gaps (`lem:continuity_argument`, repaired), global convergence (`th:global_convergence_gmm`),
geometric schedule rates, sparse-vector specialization, and non-vacuity witnesses for Oscar Leong
and Yann Traonmilin, *A Recovery Theory for Diffusion Priors: Deterministic Analysis of the Implicit
Prior Algorithm* (`arXiv:2509.20511v1`). All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_20511

open Filter Topology
open scoped RealInnerProductSpace

/-! ## Local Convergence (`sec:local-convergence-appx`) -/

section LocalConvergence

private theorem bddBelow_norm_sub_submodule {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Submodule ℝ E) (x : E) :
    BddBelow (Set.range fun u : U ↦ ‖x - (u : E)‖) :=
  ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩

private theorem norm_starProjection_le_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection] (x : E) :
    ‖U.starProjection x‖ ≤ ‖x‖ :=
  (U.starProjection.le_opNorm x).trans <| by
    simpa using mul_le_mul_of_nonneg_right U.starProjection_norm_le (norm_nonneg x)

private theorem lrgmmProjOp_zero {κ E : Type*} [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (π : κ → ℝ) (S : κ → Submodule ℝ E) (t : ℝ) :
    lrgmmProjOp π S t (0 : E) = 0 := by
  simp [lrgmmProjOp_apply]

private theorem sum_erase_div_le_M {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
    (π : κ → ℝ) (hπ : ∀ j, 0 < π j) (k : κ) :
    ∑ l ∈ Finset.univ.erase k, π l / π k ≤
      ∑ l : κ, π l / Finset.univ.inf' Finset.univ_nonempty π := by
  set πMin := Finset.univ.inf' Finset.univ_nonempty π
  have hπMin_pos : 0 < πMin := by rw [Finset.lt_inf'_iff]; exact fun j _ ↦ hπ j
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k Finset.univ)
    fun l _ _ ↦ div_nonneg (hπ l).le (hπ k).le).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  exact div_le_div_of_nonneg_left (hπ l).le hπMin_pos (Finset.inf'_le π (Finset.mem_univ k))

private theorem exp_neg_div_two_mul_le {η t : ℝ} (hη : 0 ≤ η) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Real.exp (-η / (2 * t * (1 + t))) ≤ Real.exp (-η / (4 * t)) := by
  refine Real.exp_le_exp.mpr ?_
  have hle : η / (4 * t) ≤ η / (2 * t * (1 + t)) :=
    div_le_div_of_nonneg_left hη (by positivity) (by nlinarith)
  linarith [show -η / (2 * t * (1 + t)) = -(η / (2 * t * (1 + t))) by ring,
    show -η / (4 * t) = -(η / (4 * t)) by ring]

private theorem tendsto_exp_neg_div_two_mul {η : ℝ} (hη : 0 < η) {σ : ℕ → ℝ}
    (hσ_pos : ∀ n, 0 < σ n) (hσ_lim : Tendsto σ atTop (𝓝 0)) :
    Tendsto (fun n ↦ Real.exp (-η / (2 * σ n ^ 2 * (1 + σ n ^ 2)))) atTop (𝓝 0) := by
  have hsq_lim : Tendsto (fun n ↦ σ n ^ 2) atTop (𝓝 0) := by simpa using hσ_lim.pow 2
  have hden_lim : Tendsto (fun n ↦ 2 * σ n ^ 2 * (1 + σ n ^ 2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hsq_lim).mul (tendsto_const_nhds.add hsq_lim)
  have hinv := Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hden_lim,
    Eventually.of_forall fun n ↦ mul_pos (mul_pos two_pos (sq_pos_of_pos (hσ_pos n)))
      (by positivity)⟩)
  have hfun : (fun n ↦ Real.exp (-η / (2 * σ n ^ 2 * (1 + σ n ^ 2)))) =
      fun n ↦ Real.exp (-η * (2 * σ n ^ 2 * (1 + σ n ^ 2))⁻¹) :=
    funext fun n ↦ by rw [div_eq_mul_inv]
  rw [hfun]
  exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hη) hinv)

private theorem sum_geom_sub_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ l ∈ Finset.range m, r ^ (m - l - 1) ≤ (1 - r)⁻¹ := by
  have hgeom : ∀ k : ℕ, (∑ j ∈ Finset.range k, r ^ j) * (1 - r) = 1 - r ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  have hsum : ∑ l ∈ Finset.range m, r ^ (m - l - 1) = ∑ j ∈ Finset.range m, r ^ j := by
    simpa [Nat.sub_sub, add_comm] using Finset.sum_range_reflect (fun j ↦ r ^ j) m
  rw [hsum, ← one_div, le_div_iff₀ (sub_pos.mpr hr1), hgeom m]
  linarith [pow_nonneg hr0 m]

/-- The origin does not belong to `lrgmmAwayFromFrontier S η` when `η > 0` and `κ` has at
least two components. -/
theorem lrgmmAwayFromFrontier_ne_zero {κ E : Type*} [Nontrivial κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : κ → Submodule ℝ E) [∀ k, (S k).HasOrthogonalProjection]
    {η : ℝ} (hη : 0 < η) : (0 : E) ∉ lrgmmAwayFromFrontier S η := by
  intro h0
  obtain ⟨k, hk⟩ := mem_lrgmmAwayFromFrontier_iff.mp h0
  obtain ⟨l, hlk⟩ := exists_ne k
  have hle := hk l hlk
  simp only [map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_self] at hle
  linarith

/-- On `lrgmmAwayFromFrontier S η` (`η > 0`), the nearest-point set onto `lrgmmSubspaceUnion S`
is the singleton consisting of the closest subspace's orthogonal projection. -/
theorem nearestPts_lrgmmSubspaceUnion_eq_singleton_of_mem_away {κ E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : κ → Submodule ℝ E} [∀ k, (S k).HasOrthogonalProjection]
    {η : ℝ} (hη : 0 < η) {x : E} {k : κ}
    (hk : ∀ l : κ, l ≠ k →
      η ≤ ‖x - (S l).starProjection x‖ ^ 2 - ‖x - (S k).starProjection x‖ ^ 2) :
    VariationalAnalysis.nearestPts (lrgmmSubspaceUnion S) x = {(S k).starProjection x} := by
  have hk_mem :
      (S k).starProjection x ∈ VariationalAnalysis.nearestPts (lrgmmSubspaceUnion S) x := by
    refine VariationalAnalysis.mem_nearestPts_iff.mpr
      ⟨mem_lrgmmSubspaceUnion_iff.mpr ⟨k, Submodule.starProjection_apply_mem (S k) x⟩,
        fun z hz ↦ ?_⟩
    obtain ⟨l, hl⟩ := mem_lrgmmSubspaceUnion_iff.mp hz
    have hsq : ‖x - (S k).starProjection x‖ ^ 2 ≤ ‖x - (S l).starProjection x‖ ^ 2 := by
      by_cases hlk : l = k
      · subst hlk; exact le_rfl
      · linarith [hk l hlk]
    have hnorm : ‖x - (S k).starProjection x‖ ≤ ‖x - (S l).starProjection x‖ := by
      nlinarith [norm_nonneg (x - (S k).starProjection x),
        norm_nonneg (x - (S l).starProjection x)]
    have hmin : ‖x - (S l).starProjection x‖ ≤ ‖x - z‖ := by
      rw [Submodule.starProjection_minimal]
      exact ciInf_le (bddBelow_norm_sub_submodule (S l) x) ⟨z, hl⟩
    simpa [dist_eq_norm] using hnorm.trans hmin
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ by rw [Set.mem_singleton_iff.mp hy]; exact hk_mem⟩
  obtain ⟨hy_union, hy_min⟩ := VariationalAnalysis.mem_nearestPts_iff.mp hy
  obtain ⟨l, hl⟩ := mem_lrgmmSubspaceUnion_iff.mp hy_union
  have hdist_eq : ‖x - y‖ = ‖x - (S k).starProjection x‖ := by
    simpa [dist_eq_norm] using VariationalAnalysis.dist_eq_of_mem_nearestPts hy hk_mem
  have hproj_le : ‖x - (S l).starProjection x‖ ≤ ‖x - y‖ := by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le (bddBelow_norm_sub_submodule (S l) x) ⟨y, hl⟩
  have hlk : l = k := by
    by_contra hne
    linarith [pow_le_pow_left₀ (norm_nonneg _) (hproj_le.trans_eq hdist_eq) 2, hk l hne]
  subst hlk
  exact VariationalAnalysis.subsingleton_nearestPts_of_convex (S l).convex x
    (VariationalAnalysis.mem_nearestPts_iff.mpr
      ⟨hl, fun z hz ↦ hy_min z (mem_lrgmmSubspaceUnion_iff.mpr ⟨l, hz⟩)⟩)
    (VariationalAnalysis.mem_nearestPts_iff.mpr
      ⟨Submodule.starProjection_apply_mem (S l) x, fun z hz ↦ by
        rw [dist_eq_norm, dist_eq_norm, Submodule.starProjection_minimal]
        exact ciInf_le (bddBelow_norm_sub_submodule (S l) x) ⟨z, hz⟩⟩)

/-- Every single-valued metric projection selector `P_S` onto `lrgmmSubspaceUnion S` coincides
with `(S k).starProjection` on `lrgmmAwayFromFrontier S η` (`η > 0`). -/
theorem isMetricProj_lrgmmSubspaceUnion_eq_of_mem_away {κ E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : κ → Submodule ℝ E} [∀ k, (S k).HasOrthogonalProjection]
    {P_S : E → E} (hP : VariationalAnalysis.IsMetricProj (lrgmmSubspaceUnion S) P_S)
    {η : ℝ} (hη : 0 < η) {x : E} {k : κ}
    (hk : ∀ l : κ, l ≠ k →
      η ≤ ‖x - (S l).starProjection x‖ ^ 2 - ‖x - (S k).starProjection x‖ ^ 2) :
    P_S x = (S k).starProjection x := by
  have hmem := hP x
  rwa [nearestPts_lrgmmSubspaceUnion_eq_singleton_of_mem_away hη hk, Set.mem_singleton_iff] at hmem

/-- Pointwise approximation bound (`lem:bound_op_norm1`) on `lrgmmAwayFromFrontier S η`. -/
theorem lrgmmProjOp_sub_metricProj_norm_le_of_mem_away {κ E : Type*} [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (π : κ → ℝ) (hπ : ∀ j, 0 < π j) (S : κ → Submodule ℝ E)
    {r : ℕ} (hr : ∀ l, Module.finrank ℝ (S l) = r)
    {P_S : E → E} (hP : VariationalAnalysis.IsMetricProj (lrgmmSubspaceUnion S) P_S)
    {η t : ℝ} (hη : 0 < η) (ht : 0 < t) {x : E} {k : κ}
    (hk : ∀ l : κ, l ≠ k →
      η ≤ ‖x - (S l).starProjection x‖ ^ 2 - ‖x - (S k).starProjection x‖ ^ 2) :
    ‖lrgmmProjOp π S t x - P_S x‖ ≤
      (2 * (∑ l ∈ Finset.univ.erase k, π l / π k) * Real.exp (-η / (2 * t * (1 + t))) + t) *
        ‖x‖ := by
  have h1t_pos : 0 < 1 + t := by linarith
  have h1t_inv_le1 : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hω_nn : ∀ l, 0 ≤ lrgmmWeight π S l x t := fun l ↦
    lrgmmWeight_nonneg S l x (fun j ↦ (hπ j).le) ht
  have hsum_erase : ∑ l ∈ Finset.univ.erase k, lrgmmWeight π S l x t ≤
      (∑ l ∈ Finset.univ.erase k, π l / π k) * Real.exp (-η / (2 * t * (1 + t))) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun l hl ↦ ?_
    have h1 := lrgmmWeight_le_div_lrgmmNu S l k x (fun j ↦ (hπ j).le) (hπ k) ht
    have h2 := lrgmmNu_div_lrgmmNu_of_finrank_eq (π := π) ((hr l).trans (hr k).symm) x ht
    have hexp := Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
      (neg_le_neg (hk l (Finset.ne_of_mem_erase hl))) (by positivity : 0 ≤ 2 * t * (1 + t))
    exact h1.trans (h2.symm ▸ mul_le_mul_of_nonneg_left hexp (div_pos (hπ l) (hπ k)).le)
  have hsum_eq1 := sum_lrgmmWeight_eq_one S x (fun j ↦ (hπ j).le) ⟨k, hπ k⟩ ht
  have hωk_sub : 1 - lrgmmWeight π S k x t = ∑ l ∈ Finset.univ.erase k, lrgmmWeight π S l x t := by
    linarith [Finset.add_sum_erase Finset.univ (fun l ↦ lrgmmWeight π S l x t) (Finset.mem_univ k)]
  have hωk_le1 := lrgmmWeight_le_one S k x (fun j ↦ (hπ j).le) ht
  have hdecomp : lrgmmProjOp π S t x - P_S x =
      ((1 + t)⁻¹ * lrgmmWeight π S k x t - 1) • (S k).starProjection x +
        (1 + t)⁻¹ • ∑ l ∈ Finset.univ.erase k,
          lrgmmWeight π S l x t • (S l).starProjection x := by
    rw [isMetricProj_lrgmmSubspaceUnion_eq_of_mem_away hP hη hk, lrgmmProjOp_apply,
      ← Finset.add_sum_erase Finset.univ (fun l ↦ lrgmmWeight π S l x t • (S l).starProjection x)
        (Finset.mem_univ k), smul_add, smul_smul, sub_smul, one_smul]; abel
  have hcoeff_k : |(1 + t)⁻¹ * lrgmmWeight π S k x t - 1| ≤
      ∑ l ∈ Finset.univ.erase k, lrgmmWeight π S l x t + t := by
    have ht_bd : |(1 + t)⁻¹ - 1| ≤ t := by
      rw [show (1 + t)⁻¹ - 1 = -(t / (1 + t)) by field_simp [h1t_pos.ne']; ring, abs_neg,
        abs_of_nonneg (div_nonneg ht.le h1t_pos.le)]
      exact div_le_self ht.le (by linarith)
    calc |(1 + t)⁻¹ * lrgmmWeight π S k x t - 1|
        = |(1 + t)⁻¹ * (lrgmmWeight π S k x t - 1) + ((1 + t)⁻¹ - 1)| := by congr 1; ring
      _ ≤ |(1 + t)⁻¹ * (lrgmmWeight π S k x t - 1)| + |(1 + t)⁻¹ - 1| := abs_add_le _ _
      _ = (1 + t)⁻¹ * (1 - lrgmmWeight π S k x t) + |(1 + t)⁻¹ - 1| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr h1t_pos),
            abs_of_nonpos (sub_nonpos.mpr hωk_le1), neg_sub]
      _ ≤ 1 * (1 - lrgmmWeight π S k x t) + t :=
          add_le_add (mul_le_mul_of_nonneg_right h1t_inv_le1 (sub_nonneg.mpr hωk_le1)) ht_bd
      _ = ∑ l ∈ Finset.univ.erase k, lrgmmWeight π S l x t + t := by rw [one_mul, hωk_sub]
  have htail_norm : ‖(1 + t)⁻¹ • ∑ l ∈ Finset.univ.erase k,
      lrgmmWeight π S l x t • (S l).starProjection x‖ ≤
      (∑ l ∈ Finset.univ.erase k, lrgmmWeight π S l x t) * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t_pos.le)]
    refine (mul_le_of_le_one_left (norm_nonneg _) h1t_inv_le1).trans
      ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ ↦ ?_).trans_eq
        (Finset.sum_mul _ _ _).symm))
    rw [norm_smul, Real.norm_of_nonneg (hω_nn l)]
    exact mul_le_mul_of_nonneg_left (norm_starProjection_le_norm (S l) x) (hω_nn l)
  have hhead_norm : ‖((1 + t)⁻¹ * lrgmmWeight π S k x t - 1) • (S k).starProjection x‖ ≤
      (∑ l ∈ Finset.univ.erase k, lrgmmWeight π S l x t + t) * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hcoeff_k (norm_starProjection_le_norm (S k) x) (norm_nonneg _)
      (add_nonneg (Finset.sum_nonneg fun l _ ↦ hω_nn l) ht.le)
  calc ‖lrgmmProjOp π S t x - P_S x‖
      ≤ ‖((1 + t)⁻¹ * lrgmmWeight π S k x t - 1) • (S k).starProjection x‖ +
          ‖(1 + t)⁻¹ • ∑ l ∈ Finset.univ.erase k,
            lrgmmWeight π S l x t • (S l).starProjection x‖ := by
          rw [hdecomp]; exact norm_add_le _ _
    _ ≤ (2 * (∑ l ∈ Finset.univ.erase k, lrgmmWeight π S l x t) + t) * ‖x‖ := by
        linarith [add_le_add hhead_norm htail_norm]
    _ ≤ (2 * (∑ l ∈ Finset.univ.erase k, π l / π k) * Real.exp (-η / (2 * t * (1 + t))) + t) *
          ‖x‖ := mul_le_mul_of_nonneg_right
          (by linarith [mul_le_mul_of_nonneg_left hsum_erase zero_le_two]) (norm_nonneg x)

private theorem lrgmmProjOp_sub_metricProj_norm_le_M {κ E : Type*} [Fintype κ] [Nonempty κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (π : κ → ℝ) (hπ : ∀ j, 0 < π j) (S : κ → Submodule ℝ E)
    {r : ℕ} (hr : ∀ l, Module.finrank ℝ (S l) = r)
    {P_S : E → E} (hP : VariationalAnalysis.IsMetricProj (lrgmmSubspaceUnion S) P_S)
    {η t : ℝ} (hη : 0 < η) (ht : 0 < t) {x : E} (hx : x ∈ lrgmmAwayFromFrontier S η) :
    let M_π := ∑ l : κ, π l / Finset.univ.inf' Finset.univ_nonempty π
    ‖lrgmmProjOp π S t x - P_S x‖ ≤
      (2 * M_π * Real.exp (-η / (2 * t * (1 + t))) + t) * ‖x‖ := by
  intro M_π
  classical
  obtain ⟨k, hk⟩ := mem_lrgmmAwayFromFrontier_iff.mp hx
  have hpt := lrgmmProjOp_sub_metricProj_norm_le_of_mem_away π hπ S hr hP hη ht hk
  have hsum_le := sum_erase_div_le_M π hπ k
  refine hpt.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
  nlinarith [Real.exp_nonneg (-η / (2 * t * (1 + t)))]

private theorem lrgmmProjOp_sub_metricProj_norm_le_of_le_one {κ E : Type*} [Fintype κ] [Nonempty κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (π : κ → ℝ) (hπ : ∀ j, 0 < π j) (S : κ → Submodule ℝ E)
    {r : ℕ} (hr : ∀ l, Module.finrank ℝ (S l) = r)
    {P_S : E → E} (hP : VariationalAnalysis.IsMetricProj (lrgmmSubspaceUnion S) P_S)
    {η t : ℝ} (hη : 0 < η) (ht0 : 0 < t) (ht1 : t ≤ 1)
    {x : E} (hx : x ∈ lrgmmAwayFromFrontier S η) :
    let M_π := ∑ l : κ, π l / Finset.univ.inf' Finset.univ_nonempty π
    ‖lrgmmProjOp π S t x - P_S x‖ ≤
      max (2 * M_π) 1 * (Real.exp (-η / (4 * t)) + t) * ‖x‖ := by
  intro M_π
  have hpt := lrgmmProjOp_sub_metricProj_norm_le_M π hπ S hr hP hη ht0 hx; dsimp only at hpt
  have h1 : 2 * M_π * Real.exp (-η / (2 * t * (1 + t))) + t ≤
      max (2 * M_π) 1 * (Real.exp (-η / (4 * t)) + t) := by
    rw [mul_add (max (2 * M_π) 1)]
    exact add_le_add ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (exp_neg_div_two_mul_le hη.le ht0 ht1)
        (le_trans zero_le_one (le_max_right _ _))))
      (le_mul_of_one_le_left ht0.le (le_max_right _ _))
  exact hpt.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg x))

/-- Restricted radial operator norm bound (`lem:bound_op_norm1`) on `lrgmmAwayFromFrontier S η`. -/
theorem radialOpNormOn_lrgmmAwayFromFrontier_le {κ E : Type*} [Fintype κ] [Nonempty κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (π : κ → ℝ) (hπ : ∀ j, 0 < π j) (S : κ → Submodule ℝ E)
    {r : ℕ} (hr : ∀ l, Module.finrank ℝ (S l) = r)
    {P_S : E → E} (hP : VariationalAnalysis.IsMetricProj (lrgmmSubspaceUnion S) P_S)
    {η t : ℝ} (hη : 0 < η) (ht : 0 < t) :
    let M_π := ∑ l : κ, π l / Finset.univ.inf' Finset.univ_nonempty π
    radialOpNormOn (lrgmmAwayFromFrontier S η) (fun x ↦ lrgmmProjOp π S t x - P_S x) ≤
      2 * M_π * Real.exp (-η / (2 * t * (1 + t))) + t := by
  intro M_π
  have hπMin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty π := by
    rw [Finset.lt_inf'_iff]; exact fun j _ ↦ hπ j
  have hM_nn : 0 ≤ M_π := Finset.sum_nonneg fun l _ ↦ div_nonneg (hπ l).le hπMin_pos.le
  exact radialOpNormOn_le_of_bound (by positivity) fun x hx hx0 ↦
    (div_le_iff₀ (norm_pos_iff.mpr hx0)).mpr
      (lrgmmProjOp_sub_metricProj_norm_le_M π hπ S hr hP hη ht hx)

/-- Finite-step bound on `radialOpNormOn (lrgmmAwayFromFrontier S η)` for `0 < t ≤ 1`. -/
theorem radialOpNormOn_lrgmmAwayFromFrontier_le_of_le_one {κ E : Type*} [Fintype κ] [Nonempty κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (π : κ → ℝ) (hπ : ∀ j, 0 < π j) (S : κ → Submodule ℝ E)
    {r : ℕ} (hr : ∀ l, Module.finrank ℝ (S l) = r)
    {P_S : E → E} (hP : VariationalAnalysis.IsMetricProj (lrgmmSubspaceUnion S) P_S)
    {η t : ℝ} (hη : 0 < η) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let M_π := ∑ l : κ, π l / Finset.univ.inf' Finset.univ_nonempty π
    radialOpNormOn (lrgmmAwayFromFrontier S η) (fun x ↦ lrgmmProjOp π S t x - P_S x) ≤
      max (2 * M_π) 1 * (Real.exp (-η / (4 * t)) + t) := by
  intro M_π
  exact radialOpNormOn_le_of_bound (by positivity) fun x hx hx0 ↦
    (div_le_iff₀ (norm_pos_iff.mpr hx0)).mpr
      (lrgmmProjOp_sub_metricProj_norm_le_of_le_one π hπ S hr hP hη ht0 ht1 hx)

/-- Asymptotic bound (`lem:bound_op_norm1`) `radialOpNormOn =O[atTop] (exp(-η/(4σ_n²)) + σ_n²)`. -/
theorem radialOpNormOn_lrgmmAwayFromFrontier_isBigO {κ E : Type*} [Fintype κ] [Nonempty κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (π : κ → ℝ) (hπ : ∀ j, 0 < π j) (S : κ → Submodule ℝ E)
    {r : ℕ} (hr : ∀ l, Module.finrank ℝ (S l) = r)
    {P_S : E → E} (hP : VariationalAnalysis.IsMetricProj (lrgmmSubspaceUnion S) P_S)
    {η : ℝ} (hη : 0 < η) {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n)
    (hσ_lim : Tendsto σ atTop (𝓝 0)) :
    (fun n ↦ radialOpNormOn (lrgmmAwayFromFrontier S η)
        (fun x ↦ lrgmmProjOp π S (σ n ^ 2) x - P_S x)) =O[atTop]
      fun n ↦ Real.exp (-η / (4 * σ n ^ 2)) + σ n ^ 2 := by
  set M_π := ∑ l : κ, π l / Finset.univ.inf' Finset.univ_nonempty π
  refine Asymptotics.isBigO_iff.mpr ⟨max (2 * M_π) 1, ?_⟩
  refine ((hσ_lim.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ hn ↦ hn.le).mono fun n hn ↦ ?_
  rw [Real.norm_of_nonneg (radialOpNormOn_nonneg _ _), Real.norm_of_nonneg (by positivity)]
  exact radialOpNormOn_lrgmmAwayFromFrontier_le_of_le_one π hπ S hr hP hη
    (sq_pos_of_pos (hσ_pos n)) (by nlinarith [hσ_pos n, hn])

/-- Local basin stability (`lem:stability_local`): every iterate in a ball `Metric.ball xHat C`
strictly away from the frontier remains inside `Metric.ball xHat C` once `σ n` is sufficiently
small. -/
theorem stability_local {κ E F : Type*} [Fintype κ] [Nonempty κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (π : κ → ℝ) (hπ : ∀ j, 0 < π j) (S : κ → Submodule ℝ E) {r : ℕ}
    (hr : ∀ l, Module.finrank ℝ (S l) = r)
    {P_S : E → E} (hP : VariationalAnalysis.IsMetricProj (lrgmmSubspaceUnion S) P_S)
    {β δ : ℝ} (hP_lip : VariationalAnalysis.IsRestrictedLipschitz (lrgmmSubspaceUnion S) P_S β)
    (A : E →L[ℝ] F) (μ : ℝ) (hδ : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ)
      (lrgmmSubspaceUnion S) δ)
    (hdb : δ * β < 1) {C η : ℝ} (hC : 0 < C) (hη : 0 < η) {xHat : E}
    (hball : Metric.ball xHat C ⊆ lrgmmAwayFromFrontier S η)
    (hxHat : xHat ∈ lrgmmSubspaceUnion S)
    {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n) (hσ_lim : Tendsto σ atTop (𝓝 0)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x ∈ Metric.ball xHat C,
      lrgmmProjOp π S (σ n ^ 2) x -
          μ • ContinuousLinearMap.adjoint A (A (lrgmmProjOp π S (σ n ^ 2) x - xHat)) ∈
        Metric.ball xHat C := by
  set M_π := ∑ l : κ, π l / Finset.univ.inf' Finset.univ_nonempty π
  set B : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - gpgdOperator A μ
  set ε : ℝ := (1 - δ * β) * C / 2
  have hε_pos : 0 < ε := div_pos (mul_pos (sub_pos.mpr hdb) hC) two_pos
  have hrate : Tendsto (fun n ↦ ‖B‖ * (C + ‖xHat‖) *
      (2 * M_π * Real.exp (-η / (2 * σ n ^ 2 * (1 + σ n ^ 2))) + σ n ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ 2 * M_π * Real.exp (-η / (2 * σ n ^ 2 * (1 + σ n ^ 2))) + σ n ^ 2)
        atTop (𝓝 0) := by
      simpa using ((tendsto_exp_neg_div_two_mul hη hσ_pos hσ_lim).const_mul (2 * M_π)).add
        (by simpa using hσ_lim.pow 2 : Tendsto (fun n ↦ σ n ^ 2) atTop (𝓝 0))
    simpa using h1.const_mul (‖B‖ * (C + ‖xHat‖))
  obtain ⟨n₀, hn₀⟩ := (hrate.eventually (Iio_mem_nhds hε_pos)).exists_forall_of_atTop
  refine ⟨n₀, fun n hn x hx ↦ ?_⟩
  have hx_dist : ‖x - xHat‖ < C := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hx_norm : ‖x‖ ≤ C + ‖xHat‖ := by
    linarith [show ‖x‖ ≤ ‖x - xHat‖ + ‖xHat‖ by simpa using norm_add_le (x - xHat) xHat]
  set z : E := lrgmmProjOp π S (σ n ^ 2) x
  have hsub_eq : z - μ • ContinuousLinearMap.adjoint A (A (z - xHat)) - xHat =
      B (P_S x - xHat) + B (z - P_S x) := by
    rw [← map_add]; simp only [B, sub_apply, ContinuousLinearMap.id_apply, gpgdOperator_apply]; abel
  have hric : ‖B (P_S x - xHat)‖ ≤ δ * β * C := by
    rw [show B (P_S x - xHat) = -((gpgdOperator A μ - ContinuousLinearMap.id ℝ E) (P_S x - xHat))
        by simp [B], norm_neg]
    have h2 : ‖P_S x - xHat‖ ≤ β * ‖x - xHat‖ := by
      simpa [dist_eq_norm] using hP_lip.dist_le x hxHat
    exact ((hδ.bound (hP.apply_mem x) hxHat).trans (mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_left hx_dist.le hP_lip.nonneg)) hδ.nonneg)).trans_eq
      (by ring)
  have hz_err := lrgmmProjOp_sub_metricProj_norm_le_M π hπ S hr hP hη (sq_pos_of_pos (hσ_pos n))
    (hball hx)
  dsimp only at hz_err
  have hπMin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty π := by
    rw [Finset.lt_inf'_iff]; exact fun j _ ↦ hπ j
  have hM_nn : 0 ≤ M_π := Finset.sum_nonneg fun l _ ↦ div_nonneg (hπ l).le hπMin_pos.le
  have hsecond : ‖B (z - P_S x)‖ < ε := calc
    ‖B (z - P_S x)‖ ≤ ‖B‖ * ‖z - P_S x‖ := B.le_opNorm _
    _ ≤ ‖B‖ * (C + ‖xHat‖) *
          (2 * M_π * Real.exp (-η / (2 * σ n ^ 2 * (1 + σ n ^ 2))) + σ n ^ 2) := by
        have h1 := hz_err.trans (mul_le_mul_of_nonneg_left hx_norm (by positivity))
        linarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg B)]
    _ < ε := hn₀ n hn
  have hfinal : ‖z - μ • ContinuousLinearMap.adjoint A (A (z - xHat)) - xHat‖ < C :=
    calc ‖z - μ • ContinuousLinearMap.adjoint A (A (z - xHat)) - xHat‖
        ≤ ‖B (P_S x - xHat)‖ + ‖B (z - P_S x)‖ := by rw [hsub_eq]; exact norm_add_le _ _
      _ < δ * β * C + ε := add_lt_add_of_le_of_lt hric hsecond
      _ < C := by dsimp only [ε]; nlinarith
  simpa [Metric.mem_ball, dist_eq_norm] using hfinal

/-- Any point belonging to a unique component subspace `S k` admits an open ball neighborhood
contained in `lrgmmAwayFromFrontier S η` for some `η > 0`. -/
theorem exists_ball_subset_lrgmmAwayFromFrontier {κ E : Type*} [Finite κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : κ → Submodule ℝ E) [∀ k, (S k).HasOrthogonalProjection] {xHat : E}
    (hk : ∃! k : κ, xHat ∈ S k) :
    ∃ η > 0, ∃ C > 0, Metric.ball xHat C ⊆ lrgmmAwayFromFrontier S η := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  obtain ⟨k, hxk, hk_uniq⟩ := hk
  have hPk_zero : ‖xHat - (S k).starProjection xHat‖ ^ 2 = 0 := by
    rw [Submodule.starProjection_eq_self_iff.mpr hxk, sub_self, norm_zero]; norm_num
  by_cases hother : (Finset.univ.erase k).Nonempty
  · set m := (Finset.univ.erase k).inf' hother (fun l ↦ ‖xHat - (S l).starProjection xHat‖ ^ 2)
    have hm_pos : 0 < m := by
      rw [Finset.lt_inf'_iff]; intro l hl
      have hne_k : l ≠ k := Finset.ne_of_mem_erase hl
      exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hne_k (hk_uniq l ((sub_eq_zero.mp h0) ▸
        Submodule.starProjection_apply_mem (S l) xHat)))
    set η : ℝ := m / 2
    have hcont : ∀ l : κ, Continuous fun x : E ↦
        ‖x - (S l).starProjection x‖ ^ 2 - ‖x - (S k).starProjection x‖ ^ 2 := fun l ↦
      ((continuous_id.sub (S l).starProjection.continuous).norm.pow 2).sub
        ((continuous_id.sub (S k).starProjection.continuous).norm.pow 2)
    have hball_l : ∀ l ∈ Finset.univ.erase k, ∃ r_l > 0, ∀ x ∈ Metric.ball xHat r_l,
        η ≤ ‖x - (S l).starProjection x‖ ^ 2 - ‖x - (S k).starProjection x‖ ^ 2 := by
      intro l hl
      have hval : m ≤ ‖xHat - (S l).starProjection xHat‖ ^ 2 -
          ‖xHat - (S k).starProjection xHat‖ ^ 2 := by
        rw [hPk_zero, sub_zero]
        exact Finset.inf'_le (fun j ↦ ‖xHat - (S j).starProjection xHat‖ ^ 2) hl
      obtain ⟨r_l, hr_l, hsub⟩ := Metric.mem_nhds_iff.mp ((hcont l).continuousAt.eventually
        (Ioi_mem_nhds (show η < ‖xHat - (S l).starProjection xHat‖ ^ 2 -
          ‖xHat - (S k).starProjection xHat‖ ^ 2 by dsimp only [η]; linarith)))
      exact ⟨r_l, hr_l, fun x hx ↦ (hsub hx).le⟩
    choose r_l hr_l_pos hr_l_spec using fun l : {l // l ∈ Finset.univ.erase k} ↦ hball_l l.1 l.2
    obtain ⟨l₀, hl₀⟩ := hother
    have hne_sub : (Finset.univ : Finset {l // l ∈ Finset.univ.erase k}).Nonempty :=
      ⟨⟨l₀, hl₀⟩, Finset.mem_univ _⟩
    set C : ℝ := Finset.univ.inf' hne_sub fun l ↦ r_l l
    refine ⟨η, half_pos hm_pos, C, (Finset.lt_inf'_iff _).mpr fun l _ ↦ hr_l_pos l, fun x hx ↦ ?_⟩
    refine mem_lrgmmAwayFromFrontier_iff.mpr ⟨k, fun l hlk ↦ ?_⟩
    have hl_mem : l ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ l⟩
    exact hr_l_spec ⟨l, hl_mem⟩ x (Metric.ball_subset_ball
      (Finset.inf'_le _ (Finset.mem_univ ⟨l, hl_mem⟩)) hx)
  · refine ⟨1, one_pos, 1, one_pos, fun x _ ↦ mem_lrgmmAwayFromFrontier_iff.mpr ⟨k, fun l hlk ↦ ?_⟩⟩
    exact False.elim (hother ⟨l, Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ l⟩⟩)

/-- Local convergence theorem (`th:local_convergence`, repaired): once an iterate `x_{n₁}` with
`n₁ ≥ n₀` enters `Metric.ball xHat C`, all subsequent iterates converge at the combined linear and
schedule rate without multiplying `C₁` by `‖x_{n₁} - xHat‖`. -/
theorem local_convergence_repaired {κ E F : Type*} [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (π : κ → ℝ) (hπ : ∀ j, 0 < π j) (S : κ → Submodule ℝ E) {r : ℕ}
    (hr : ∀ l, Module.finrank ℝ (S l) = r)
    {P_S : E → E} (hP : VariationalAnalysis.IsMetricProj (lrgmmSubspaceUnion S) P_S)
    {β δ : ℝ} (hP_lip : VariationalAnalysis.IsRestrictedLipschitz (lrgmmSubspaceUnion S) P_S β)
    (A : E →L[ℝ] F) (μ : ℝ) (hδ : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ)
      (lrgmmSubspaceUnion S) δ)
    (hdb : δ * β < 1) {xHat : E} (hxHat : xHat ∈ lrgmmSubspaceUnion S)
    (hk_uniq : ∃! k : κ, xHat ∈ S k)
    {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n) (hσ_anti : Antitone σ)
    (hσ_lim : Tendsto σ atTop (𝓝 0)) :
    ∃ c > 0, ∃ C > 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∃ n₀ : ℕ,
      ∀ x₀ : E, ∀ n₁ ≥ n₀,
        gpgdVPIterates (fun n ↦ lrgmmProjOp π S (σ n ^ 2)) A μ (A xHat) x₀ n₁ ∈
            Metric.ball xHat C →
          ∀ n : ℕ,
            ‖gpgdVPIterates (fun n ↦ lrgmmProjOp π S (σ n ^ 2)) A μ (A xHat) x₀ (n₁ + n) -
                xHat‖ ≤
              C₁ * (Real.sqrt (δ * β)) ^ n +
                C₂ * (Real.exp (-c / σ (n / 2) ^ 2) + σ (n / 2) ^ 2) := by
  have : Nonempty κ := ⟨hk_uniq.exists.choose⟩
  obtain ⟨η, hη, C, hC, hball⟩ := exists_ball_subset_lrgmmAwayFromFrontier S hk_uniq
  obtain ⟨n₀₁, hn₀₁⟩ := stability_local π hπ S hr hP hP_lip A μ hδ hdb hC hη hball hxHat
    hσ_pos hσ_lim
  obtain ⟨n₀₂, hn₀₂⟩ :=
    ((hσ_lim.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le).exists_forall_of_atTop
  set M_π := ∑ l : κ, π l / Finset.univ.inf' Finset.univ_nonempty π
  set K₀ := max (2 * M_π) 1
  set L_A := ‖ContinuousLinearMap.id ℝ E - gpgdOperator A μ‖
  have hdb_nn : 0 ≤ δ * β := mul_nonneg hδ.nonneg hP_lip.nonneg
  set c : ℝ := η / 4
  set C₂ : ℝ := L_A * (1 - δ * β)⁻¹ * K₀ * (C + ‖xHat‖)
  have hK₀_nn : 0 ≤ K₀ := le_trans zero_le_one (le_max_right _ _)
  refine ⟨c, by positivity, C, hC, C, hC.le, C₂, by positivity, max n₀₁ n₀₂,
    fun x₀ n₁ hn₁ hx_n₁ n ↦ ?_⟩
  set P : ℕ → E → E := fun m ↦ lrgmmProjOp π S (σ m ^ 2)
  set x : ℕ → E := gpgdVPIterates P A μ (A xHat) x₀
  have hx_ball : ∀ k : ℕ, x (n₁ + k) ∈ Metric.ball xHat C := fun k ↦ by
    induction k with
    | zero => simpa using hx_n₁
    | succ k ih =>
        dsimp only [x]; rw [← Nat.add_assoc, gpgdVPIterates_succ, ← map_sub A _ xHat]
        exact hn₀₁ (n₁ + k) (by omega) (x (n₁ + k)) ih
  have herr_bound : ∀ k : ℕ, n / 2 ≤ k → ‖P (n₁ + k) (x (n₁ + k)) - P_S (x (n₁ + k))‖ ≤
      K₀ * (C + ‖xHat‖) * (Real.exp (-c / σ (n / 2) ^ 2) + σ (n / 2) ^ 2) := by
    intro k hk_ge
    have hx_dist : ‖x (n₁ + k) - xHat‖ < C := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx_ball k
    have hx_norm : ‖x (n₁ + k)‖ ≤ C + ‖xHat‖ := by
      linarith [show ‖x (n₁ + k)‖ ≤ ‖x (n₁ + k) - xHat‖ + ‖xHat‖ by
        simpa using norm_add_le (x (n₁ + k) - xHat) xHat]
    have ht0 : 0 < σ (n₁ + k) ^ 2 := sq_pos_of_pos (hσ_pos (n₁ + k))
    have hpt := lrgmmProjOp_sub_metricProj_norm_le_of_le_one π hπ S hr hP hη ht0
      (by nlinarith [hσ_pos (n₁ + k), hn₀₂ (n₁ + k) (by omega)]) (hball (hx_ball k))
    dsimp only at hpt
    have hsq_le : σ (n₁ + k) ^ 2 ≤ σ (n / 2) ^ 2 := by
      nlinarith [hσ_pos (n₁ + k), hσ_pos (n / 2), hσ_anti (by omega : n / 2 ≤ n₁ + k)]
    have hexp_le : Real.exp (-c / σ (n₁ + k) ^ 2) ≤ Real.exp (-c / σ (n / 2) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ c) ht0 hsq_le
      linarith [show -c / σ (n₁ + k) ^ 2 = -(c / σ (n₁ + k) ^ 2) by ring,
        show -c / σ (n / 2) ^ 2 = -(c / σ (n / 2) ^ 2) by ring]
    rw [show -η / (4 * σ (n₁ + k) ^ 2) = -c / σ (n₁ + k) ^ 2 by dsimp only [c]; ring] at hpt
    calc ‖P (n₁ + k) (x (n₁ + k)) - P_S (x (n₁ + k))‖
        ≤ K₀ * (Real.exp (-c / σ (n₁ + k) ^ 2) + σ (n₁ + k) ^ 2) * (C + ‖xHat‖) :=
          hpt.trans (mul_le_mul_of_nonneg_left hx_norm (by positivity))
      _ ≤ K₀ * (Real.exp (-c / σ (n / 2) ^ 2) + σ (n / 2) ^ 2) * (C + ‖xHat‖) := by gcongr
      _ = K₀ * (C + ‖xHat‖) * (Real.exp (-c / σ (n / 2) ^ 2) + σ (n / 2) ^ 2) := by ring
  set n₂ := n / 2; set m := n - n₂
  have hshift := bound_iterates_gen2 (fun j ↦ P (n₁ + n₂ + j)) A μ (x (n₁ + n₂))
    hP_lip hδ hxHat m
  have hiter_eq : ∀ j : ℕ,
      gpgdVPIterates (fun l ↦ P (n₁ + n₂ + l)) A μ (A xHat) (x (n₁ + n₂)) j =
        x (n₁ + n₂ + j) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => dsimp only [x] at ih ⊢; rw [← Nat.add_assoc, gpgdVPIterates_succ,
        gpgdVPIterates_succ, ih]
  simp_rw [hiter_eq] at hshift
  rw [show n₁ + n₂ + m = n₁ + n by omega] at hshift
  have hpow_le : (δ * β) ^ m ≤ (Real.sqrt (δ * β)) ^ n := by
    rw [show (Real.sqrt (δ * β)) ^ n = (δ * β) ^ ((n : ℝ) / 2) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((δ * β) ^ ((1 : ℝ) / 2)) n,
          ← Real.rpow_mul hdb_nn]; congr 1; ring,
      ← Real.rpow_natCast (δ * β) m]
    have hcast : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * m)
    exact Real.rpow_le_rpow_of_exponent_ge' hdb_nn hdb.le (by positivity) (by linarith)
  have hterm1 : (δ * β) ^ m * ‖x (n₁ + n₂) - xHat‖ ≤ C * (Real.sqrt (δ * β)) ^ n := by
    have hdist_le : ‖x (n₁ + n₂) - xHat‖ ≤ C :=
      (by simpa [Metric.mem_ball, dist_eq_norm] using hx_ball n₂ : ‖x (n₁ + n₂) - xHat‖ < C).le
    exact (mul_le_mul_of_nonneg_left hdist_le (pow_nonneg hdb_nn _)).trans
      ((mul_le_mul_of_nonneg_right hpow_le hC.le).trans_eq (mul_comm _ _))
  set E_n := Real.exp (-c / σ (n / 2) ^ 2) + σ (n / 2) ^ 2
  have hsum2 : ∑ l ∈ Finset.range m,
      (δ * β) ^ (m - l - 1) * ‖P (n₁ + n₂ + l) (x (n₁ + n₂ + l)) - P_S (x (n₁ + n₂ + l))‖ ≤
      (1 - δ * β)⁻¹ * (K₀ * (C + ‖xHat‖) * E_n) := by
    calc ∑ l ∈ Finset.range m, (δ * β) ^ (m - l - 1) *
            ‖P (n₁ + n₂ + l) (x (n₁ + n₂ + l)) - P_S (x (n₁ + n₂ + l))‖
        ≤ ∑ l ∈ Finset.range m, (δ * β) ^ (m - l - 1) * (K₀ * (C + ‖xHat‖) * E_n) :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
            (by rw [Nat.add_assoc]; exact herr_bound (n₂ + l) (Nat.le_add_right n₂ l))
            (pow_nonneg hdb_nn _)
      _ = (∑ l ∈ Finset.range m, (δ * β) ^ (m - l - 1)) * (K₀ * (C + ‖xHat‖) * E_n) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 - δ * β)⁻¹ * (K₀ * (C + ‖xHat‖) * E_n) :=
          mul_le_mul_of_nonneg_right (sum_geom_sub_le_inv hdb_nn hdb m) (by positivity)
  have hterm2 : L_A * ∑ l ∈ Finset.range m, (δ * β) ^ (m - l - 1) *
        ‖P (n₁ + n₂ + l) (x (n₁ + n₂ + l)) - P_S (x (n₁ + n₂ + l))‖ ≤ C₂ * E_n :=
    (mul_le_mul_of_nonneg_left hsum2 (norm_nonneg _)).trans_eq (by dsimp only [C₂]; ring)
  exact hshift.trans (add_le_add hterm1 hterm2)

end LocalConvergence

/-! ## Frontier Bounds and Continuity Argument (`sec:LR-GMM-theory`, `supp:651-745`) -/

section FrontierAndContinuity

/-- Any single-valued metric projection `P` onto `T` that is `β`-restricted Lipschitz forces the
set-valued nearest-point map `nearestPts T` to be `β`-restricted Lipschitz in any real inner
product space. -/
theorem isRestrictedLipschitzOn_nearestPts_of_isMetricProj {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : Set E} {P : E → E} {β : ℝ}
    (hP : VariationalAnalysis.IsMetricProj T P)
    (hPlip : VariationalAnalysis.IsRestrictedLipschitz T P β) :
    VariationalAnalysis.IsRestrictedLipschitzOn T (VariationalAnalysis.nearestPts T) β := by
  rw [VariationalAnalysis.isRestrictedLipschitzOn_iff]
  refine ⟨hPlip.nonneg, VariationalAnalysis.nearestPts_subset T, fun z x hx p hp ↦ ?_⟩
  have hpT : p ∈ T := (VariationalAnalysis.mem_nearestPts_iff.mp hp).1
  have hid : ∀ (a b : E) (t : ℝ), ‖(1 - t) • a - t • b‖ ^ 2 + t * (1 - t) * ‖a + b‖ ^ 2 =
      (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 := fun a b t ↦ by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm b a]
    ring
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, dist p x ≤ β * dist ((1 - t) • z + t • p) x := by
    intro t ⟨ht0, ht1⟩
    set w : E := (1 - t) • z + t • p; set u : E := P w
    have hwu : ‖w - u‖ ≤ ‖w - p‖ := by simpa [dist_eq_norm] using hP.dist_le w hpT
    have hzp : ‖z - p‖ ≤ ‖z - u‖ := by
      simpa [dist_eq_norm] using (VariationalAnalysis.mem_nearestPts_iff.mp hp).2 u (hP.apply_mem w)
    have hid_w := hid (z - w) (w - u) t
    rw [show (1 - t) • (z - w) - t • (w - u) = t • (u - p) by dsimp only [w]; module,
      show (z - w) + (w - u) = z - u by abel] at hid_w
    have hnorm_a : ‖z - w‖ = t * ‖z - p‖ := by
      rw [show z - w = t • (z - p) by dsimp only [w]; module, norm_smul, Real.norm_of_nonneg ht0.le]
    have hnorm_wp : ‖w - p‖ = (1 - t) * ‖z - p‖ := by
      rw [show w - p = (1 - t) • (z - p) by dsimp only [w]; module, norm_smul,
        Real.norm_of_nonneg (sub_pos.mpr ht1).le]
    have hsq_b : ‖w - u‖ ^ 2 ≤ ((1 - t) * ‖z - p‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hwu.trans_eq hnorm_wp) 2
    have hsq_zp : ‖z - p‖ ^ 2 ≤ ‖z - u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzp 2
    have h1mt : 0 < 1 - t := sub_pos.mpr ht1
    have hmain : t ^ 2 * ‖u - p‖ ^ 2 + t * (1 - t) * ‖z - p‖ ^ 2 ≤
        t * (1 - t) * ‖z - p‖ ^ 2 := calc
      t ^ 2 * ‖u - p‖ ^ 2 + t * (1 - t) * ‖z - p‖ ^ 2
          = ‖t • (u - p)‖ ^ 2 + t * (1 - t) * ‖z - p‖ ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg ht0.le, mul_pow]
        _ ≤ ‖t • (u - p)‖ ^ 2 + t * (1 - t) * ‖z - u‖ ^ 2 := by gcongr
        _ = (1 - t) * ‖z - w‖ ^ 2 + t * ‖w - u‖ ^ 2 := hid_w
        _ ≤ (1 - t) * (t * ‖z - p‖) ^ 2 + t * ((1 - t) * ‖z - p‖) ^ 2 := by
            rw [hnorm_a]; gcongr
        _ = t * (1 - t) * ‖z - p‖ ^ 2 := by ring
    have hsq0 : ‖u - p‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (sq_pos_of_pos ht0)) (sq_nonneg _)
    rw [← sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))]
    exact hPlip.dist_le w hx
  have htend : Tendsto (fun t : ℝ ↦ β * dist ((1 - t) • z + t • p) x) (𝓝[>] 0)
      (𝓝 (β * dist z x)) := by
    have hc : Continuous fun t : ℝ ↦ β * dist ((1 - t) • z + t • p) x :=
      continuous_const.mul (((((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))).dist continuous_const)
    simpa using ((hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
  exact ge_of_tendsto htend (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) hbound)

/-- Frontier-based one-step iterate error bound (`lem:bound_iterates_F`, `supp:651-698`). -/
theorem bound_iterates_F {κ E F : Type*} [Fintype κ] [Nonempty κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (π : κ → ℝ) (hπ : ∀ j, 0 < π j) (S : κ → Submodule ℝ E)
    {P_S : E → E} (hP : VariationalAnalysis.IsMetricProj (lrgmmSubspaceUnion S) P_S)
    {β δ : ℝ} (hP_lip : VariationalAnalysis.IsRestrictedLipschitz (lrgmmSubspaceUnion S) P_S β)
    (A : E →L[ℝ] F) (μ : ℝ)
    (hδ : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) (lrgmmSubspaceUnion S) δ)
    {xHat : E} (hxHat : xHat ∈ lrgmmSubspaceUnion S)
    (L : Set κ) [DecidablePred (· ∉ L)] {v : E} (hv : v ∈ lrgmmFrontier S L)
    {t : ℝ} (ht : 0 < t) (x_n : E) :
    let z := lrgmmProjOp π S t x_n
    ‖z - μ • ContinuousLinearMap.adjoint A (A z - A xHat) - xHat‖ ≤
      δ * β * ‖x_n - xHat‖ +
        ‖v‖ * δ * (∑ l ∈ Finset.univ.filter (· ∉ L), lrgmmWeight π S l x_n t) +
        δ * (1 + β) * ‖x_n - v‖ + δ * t * ‖xHat‖ := by
  intro z
  set B : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - gpgdOperator A μ
  have hB_norm : ∀ u ∈ lrgmmSubspaceUnion S, ∀ w ∈ lrgmmSubspaceUnion S,
      ‖B (u - w)‖ ≤ δ * ‖u - w‖ := fun u hu w hw ↦ by
    rw [show B (u - w) = -((gpgdOperator A μ - ContinuousLinearMap.id ℝ E) (u - w)) by simp [B],
      norm_neg]
    exact hδ.bound hu hw
  have hB_mem : ∀ u ∈ lrgmmSubspaceUnion S, ‖B u‖ ≤ δ * ‖u‖ := fun u hu ↦ by
    simpa using hB_norm u hu 0 (zero_mem_lrgmmSubspaceUnion S)
  have h1t_pos : 0 < 1 + t := by linarith
  have h1t_inv_le1 : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hω_nn : ∀ l, 0 ≤ lrgmmWeight π S l x_n t := fun l ↦
    lrgmmWeight_nonneg S l x_n (fun j ↦ (hπ j).le) ht
  have hω_sum1 := sum_lrgmmWeight_eq_one S x_n (fun j ↦ (hπ j).le) ⟨Classical.arbitrary κ, hπ _⟩ ht
  have hz_sub : B (z - xHat) =
      (1 + t)⁻¹ • ∑ l : κ, lrgmmWeight π S l x_n t • B ((S l).starProjection v - (1 + t) • xHat) +
        (1 + t)⁻¹ • ∑ l : κ, lrgmmWeight π S l x_n t • B ((S l).starProjection (x_n - v)) := by
    have hz_eq : z - xHat =
        (1 + t)⁻¹ • ∑ l : κ, lrgmmWeight π S l x_n t • ((S l).starProjection v - (1 + t) • xHat) +
          (1 + t)⁻¹ • ∑ l : κ, lrgmmWeight π S l x_n t • ((S l).starProjection (x_n - v)) := by
      dsimp only [z]; rw [lrgmmProjOp_apply, ← smul_add, ← Finset.sum_add_distrib]
      have h1 : ∀ l : κ, lrgmmWeight π S l x_n t • ((S l).starProjection v - (1 + t) • xHat) +
          lrgmmWeight π S l x_n t • (S l).starProjection (x_n - v) =
          lrgmmWeight π S l x_n t • (S l).starProjection x_n -
            lrgmmWeight π S l x_n t • ((1 + t) • xHat) := fun l ↦ by
        rw [smul_sub, map_sub, smul_sub]; abel
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_smul, hω_sum1, one_smul]
      rw [smul_sub, smul_smul, inv_mul_cancel₀ h1t_pos.ne', one_smul]
    rw [hz_eq, map_add, map_smul, map_smul, map_sum, map_sum]; simp only [map_smul]
  have hterm1 : ‖(1 + t)⁻¹ • ∑ l : κ,
      lrgmmWeight π S l x_n t • B ((S l).starProjection v - (1 + t) • xHat)‖ ≤
      δ * (∑ l : κ, lrgmmWeight π S l x_n t * ‖(S l).starProjection v - xHat‖) +
        δ * t * ‖xHat‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t_pos.le)]
    refine (mul_le_of_le_one_left (norm_nonneg _) h1t_inv_le1).trans ?_
    calc ‖∑ l : κ, lrgmmWeight π S l x_n t • B ((S l).starProjection v - (1 + t) • xHat)‖
        ≤ ∑ l : κ, lrgmmWeight π S l x_n t * ‖B ((S l).starProjection v - (1 + t) • xHat)‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hω_nn l)])
      _ ≤ ∑ l : κ, lrgmmWeight π S l x_n t *
            (δ * ‖(S l).starProjection v - xHat‖ + δ * t * ‖xHat‖) := by
          refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ (hω_nn l)
          have h1 := hB_norm ((S l).starProjection v)
            (mem_lrgmmSubspaceUnion_iff.mpr ⟨l, Submodule.starProjection_apply_mem (S l) v⟩)
            xHat hxHat
          have h2 := hB_mem xHat hxHat
          rw [show (S l).starProjection v - (1 + t) • xHat =
              ((S l).starProjection v - xHat) - t • xHat by rw [add_smul, one_smul]; abel,
            map_sub, map_smul]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg ht.le]
          linarith [mul_le_mul_of_nonneg_left h2 ht.le]
      _ = δ * (∑ l : κ, lrgmmWeight π S l x_n t * ‖(S l).starProjection v - xHat‖) +
            δ * t * ‖xHat‖ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hω_sum1, one_mul,
            Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hterm2 : ‖(1 + t)⁻¹ • ∑ l : κ,
      lrgmmWeight π S l x_n t • B ((S l).starProjection (x_n - v))‖ ≤ δ * ‖x_n - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t_pos.le)]
    refine (mul_le_of_le_one_left (norm_nonneg _) h1t_inv_le1).trans ?_
    calc ‖∑ l : κ, lrgmmWeight π S l x_n t • B ((S l).starProjection (x_n - v))‖
        ≤ ∑ l : κ, lrgmmWeight π S l x_n t * ‖B ((S l).starProjection (x_n - v))‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hω_nn l)])
      _ ≤ ∑ l : κ, lrgmmWeight π S l x_n t * (δ * ‖x_n - v‖) :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ((hB_mem ((S l).starProjection
            (x_n - v)) (mem_lrgmmSubspaceUnion_iff.mpr
            ⟨l, Submodule.starProjection_apply_mem (S l) (x_n - v)⟩)).trans
            (mul_le_mul_of_nonneg_left (norm_starProjection_le_norm (S l) (x_n - v)) hδ.nonneg))
            (hω_nn l)
      _ = δ * ‖x_n - v‖ := by rw [← Finset.sum_mul, hω_sum1, one_mul]
  have hrlOn := isRestrictedLipschitzOn_nearestPts_of_isMetricProj hP hP_lip
  have hfront : ∀ l ∈ L, ‖(S l).starProjection v - xHat‖ ≤ β * ‖v - xHat‖ := fun l hl ↦ by
    simpa [dist_eq_norm] using hrlOn.dist_le v hxHat
      ((Set.ext_iff.mp (lrgmmFrontier_eq_setOf_nearestPts S L) v).mp hv l hl)
  have htail_diff : ∀ l : κ, ‖(S l).starProjection v - xHat‖ - β * ‖v - xHat‖ ≤ ‖v‖ := fun l ↦ by
    by_cases hzero : ∀ y ∈ lrgmmSubspaceUnion S, y = 0
    · rw [hzero _ (mem_lrgmmSubspaceUnion_iff.mpr ⟨l, Submodule.starProjection_apply_mem (S l) v⟩),
        hzero xHat hxHat, sub_self, norm_zero, zero_sub]
      linarith [mul_nonneg hP_lip.nonneg (norm_nonneg (v - 0)), norm_nonneg v]
    · push Not at hzero; obtain ⟨y, hy, hy0⟩ := hzero
      have h1leβ := VariationalAnalysis.one_le_of_isRestrictedLipschitz hP_lip
        ⟨y, hy, 0, zero_mem_lrgmmSubspaceUnion S, dist_pos.mpr hy0⟩
      have htri : ‖(S l).starProjection v - xHat‖ ≤ ‖v - (S l).starProjection v‖ + ‖v - xHat‖ := by
        simpa [sub_sub_sub_cancel_left, add_comm] using
          norm_sub_le (v - xHat) (v - (S l).starProjection v)
      have hproj_v : ‖v - (S l).starProjection v‖ ≤ ‖v‖ := by
        rw [Submodule.starProjection_minimal]
        simpa using ciInf_le (bddBelow_norm_sub_submodule (S l) v) ⟨0, (S l).zero_mem⟩
      nlinarith [norm_nonneg (v - xHat)]
  classical
  have hsplit_sum : ∑ l : κ, lrgmmWeight π S l x_n t * ‖(S l).starProjection v - xHat‖ ≤
      β * ‖v - xHat‖ + ‖v‖ * ∑ l ∈ Finset.univ.filter (· ∉ L), lrgmmWeight π S l x_n t := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ L)
      (fun l ↦ lrgmmWeight π S l x_n t * ‖(S l).starProjection v - xHat‖)).symm
    have hω_split : ∑ l ∈ Finset.univ.filter (· ∈ L), lrgmmWeight π S l x_n t =
        1 - ∑ l ∈ Finset.univ.filter (· ∉ L), lrgmmWeight π S l x_n t := by
      linarith [Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ L)
        (fun l ↦ lrgmmWeight π S l x_n t), hω_sum1]
    have hL_sum : ∑ l ∈ Finset.univ.filter (· ∈ L),
        lrgmmWeight π S l x_n t * ‖(S l).starProjection v - xHat‖ ≤
        (1 - ∑ l ∈ Finset.univ.filter (· ∉ L), lrgmmWeight π S l x_n t) * (β * ‖v - xHat‖) := by
      rw [← hω_split, Finset.sum_mul]
      exact Finset.sum_le_sum fun l hl ↦
        mul_le_mul_of_nonneg_left (hfront l (Finset.mem_filter.mp hl).2) (hω_nn l)
    have hLc_sum : ∑ l ∈ Finset.univ.filter (· ∉ L),
        lrgmmWeight π S l x_n t * (‖(S l).starProjection v - xHat‖ - β * ‖v - xHat‖) ≤
        ‖v‖ * ∑ l ∈ Finset.univ.filter (· ∉ L), lrgmmWeight π S l x_n t := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun l _ ↦
        (mul_le_mul_of_nonneg_left (htail_diff l) (hω_nn l)).trans_eq (mul_comm _ _)
    rw [sub_mul, one_mul, Finset.sum_mul] at hL_sum
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hLc_sum
    linarith
  have htri_vx : ‖v - xHat‖ ≤ ‖x_n - xHat‖ + ‖x_n - v‖ := by
    simpa [sub_sub_sub_cancel_left] using norm_sub_le (x_n - xHat) (x_n - v)
  have hstep_eq : z - μ • ContinuousLinearMap.adjoint A (A z - A xHat) - xHat = B (z - xHat) := by
    simp only [B, sub_apply, ContinuousLinearMap.id_apply, gpgdOperator_apply, map_sub, smul_sub]
    abel
  calc ‖z - μ • ContinuousLinearMap.adjoint A (A z - A xHat) - xHat‖
      ≤ ‖(1 + t)⁻¹ • ∑ l : κ,
            lrgmmWeight π S l x_n t • B ((S l).starProjection v - (1 + t) • xHat)‖ +
          ‖(1 + t)⁻¹ • ∑ l : κ,
            lrgmmWeight π S l x_n t • B ((S l).starProjection (x_n - v))‖ := by
          rw [hstep_eq, hz_sub]; exact norm_add_le _ _
    _ ≤ δ * (∑ l : κ, lrgmmWeight π S l x_n t * ‖(S l).starProjection v - xHat‖) +
          δ * t * ‖xHat‖ + δ * ‖x_n - v‖ := add_le_add hterm1 hterm2
    _ ≤ δ * (β * (‖x_n - xHat‖ + ‖x_n - v‖) +
          ‖v‖ * ∑ l ∈ Finset.univ.filter (· ∉ L), lrgmmWeight π S l x_n t) +
          δ * t * ‖xHat‖ + δ * ‖x_n - v‖ := by
        have h1 := mul_le_mul_of_nonneg_left htri_vx hP_lip.nonneg
        have h2 := mul_le_mul_of_nonneg_left (hsplit_sum.trans (add_le_add h1 le_rfl)) hδ.nonneg
        linarith
    _ = δ * β * ‖x_n - xHat‖ +
          ‖v‖ * δ * (∑ l ∈ Finset.univ.filter (· ∉ L), lrgmmWeight π S l x_n t) +
          δ * (1 + β) * ‖x_n - v‖ + δ * t * ‖xHat‖ := by ring

/-- Triangle-inequality variant of `bound_iterates_F` (`supp:768`) replacing `‖v‖` by
`‖x_n‖ + ‖x_n - v‖`. -/
theorem bound_iterates_F_norm {κ E F : Type*} [Fintype κ] [Nonempty κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (π : κ → ℝ) (hπ : ∀ j, 0 < π j) (S : κ → Submodule ℝ E)
    {P_S : E → E} (hP : VariationalAnalysis.IsMetricProj (lrgmmSubspaceUnion S) P_S)
    {β δ : ℝ} (hP_lip : VariationalAnalysis.IsRestrictedLipschitz (lrgmmSubspaceUnion S) P_S β)
    (A : E →L[ℝ] F) (μ : ℝ)
    (hδ : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) (lrgmmSubspaceUnion S) δ)
    {xHat : E} (hxHat : xHat ∈ lrgmmSubspaceUnion S)
    (L : Set κ) [DecidablePred (· ∉ L)] {v : E} (hv : v ∈ lrgmmFrontier S L)
    {t : ℝ} (ht : 0 < t) (x_n : E) :
    let z := lrgmmProjOp π S t x_n
    ‖z - μ • ContinuousLinearMap.adjoint A (A z - A xHat) - xHat‖ ≤
      δ * β * ‖x_n - xHat‖ +
        ‖x_n‖ * δ * (∑ l ∈ Finset.univ.filter (· ∉ L), lrgmmWeight π S l x_n t) +
        δ * (2 + β) * ‖x_n - v‖ + δ * t * ‖xHat‖ := by
  have hF := bound_iterates_F π hπ S hP hP_lip A μ hδ hxHat L hv ht x_n; dsimp only at hF ⊢
  have hv_le : ‖v‖ ≤ ‖x_n‖ + ‖x_n - v‖ := by
    simpa [sub_sub_cancel] using norm_sub_le x_n (x_n - v)
  have hsum_le1 : ∑ l ∈ Finset.univ.filter (· ∉ L), lrgmmWeight π S l x_n t ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ ↦
      lrgmmWeight_nonneg S l x_n (fun j ↦ (hπ j).le) ht).trans_eq
      (sum_lrgmmWeight_eq_one S x_n (fun j ↦ (hπ j).le) ⟨Classical.arbitrary κ, hπ _⟩ ht)
  have hsum_nn : 0 ≤ ∑ l ∈ Finset.univ.filter (· ∉ L), lrgmmWeight π S l x_n t :=
    Finset.sum_nonneg fun l _ ↦ lrgmmWeight_nonneg S l x_n (fun j ↦ (hπ j).le) ht
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv_le hδ.nonneg) hsum_nn
  have h2 := (mul_le_mul_of_nonneg_left hsum_le1 (mul_nonneg (norm_nonneg (x_n - v))
    hδ.nonneg)).trans_eq (by ring : ‖x_n - v‖ * δ * 1 = δ * ‖x_n - v‖)
  linarith

/-- Tail weight bound (`lem:bound_tail_omega`, `supp:701-721`). -/
theorem bound_tail_omega {κ E : Type*} [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (π : κ → ℝ) (hπ : ∀ j, 0 < π j) (S : κ → Submodule ℝ E)
    {r : ℕ} (hr : ∀ l, Module.finrank ℝ (S l) = r)
    (L : Set κ) [DecidablePred (· ∉ L)] (k : κ) (x : E) {t α : ℝ} (ht : 0 < t)
    (hα : ∀ l ∉ L, α ≤ ‖x - (S l).starProjection x‖ ^ 2 - ‖x - (S k).starProjection x‖ ^ 2) :
    ∑ l ∈ Finset.univ.filter (· ∉ L), lrgmmWeight π S l x t ≤
      (∑ l ∈ Finset.univ.filter (· ∉ L), π l / π k) * Real.exp (-α / (2 * t * (1 + t))) := by
  have h1t_pos : 0 < 1 + t := by linarith
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have h1 := lrgmmWeight_le_div_lrgmmNu S l k x (fun j ↦ (hπ j).le) (hπ k) ht
  have h2 := lrgmmNu_div_lrgmmNu_of_finrank_eq (π := π) ((hr l).trans (hr k).symm) x ht
  have hexp := Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
    (neg_le_neg (hα l (Finset.mem_filter.mp hl).2)) (by positivity : 0 ≤ 2 * t * (1 + t))
  exact h1.trans (h2.symm ▸ mul_le_mul_of_nonneg_left hexp (div_pos (hπ l) (hπ k)).le)

/-- Scaling invariance of the frontier set `lrgmmFrontier S L` under scalar multiplication. -/
theorem smul_mem_lrgmmFrontier {κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : κ → Submodule ℝ E} [∀ k, (S k).HasOrthogonalProjection] {L : Set κ}
    {v : E} (hv : v ∈ lrgmmFrontier S L) (c : ℝ) : c • v ∈ lrgmmFrontier S L := by
  rw [mem_lrgmmFrontier_iff] at hv ⊢
  intro l hl j
  simp only [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  exact mul_le_mul_of_nonneg_left (hv l hl j) (sq_nonneg c)

private theorem lrgmmGap_smul_le {κ E : Type*} [Nonempty κ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : κ → Submodule ℝ E) [∀ k, (S k).HasOrthogonalProjection]
    (L : Set κ) (c : ℝ) (x : E) : lrgmmGap S L (c • x) ≤ c ^ 2 * lrgmmGap S L x := by
  have hsq : ∀ j : κ, ‖c • x - (S j).starProjection (c • x)‖ ^ 2 =
      c ^ 2 * ‖x - (S j).starProjection x‖ ^ 2 := fun j ↦ by
    simp only [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hiInf : c ^ 2 * (⨅ j : κ, ‖x - (S j).starProjection x‖ ^ 2) ≤
      ⨅ j : κ, ‖c • x - (S j).starProjection (c • x)‖ ^ 2 := by
    simp_rw [hsq]; exact le_ciInf fun j ↦ mul_le_mul_of_nonneg_left
      (ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; positivity⟩ j) (sq_nonneg c)
  rw [lrgmmGap_def]
  refine Real.sSup_le ?_ (mul_nonneg (sq_nonneg c) (lrgmmGap_nonneg S L x))
  rintro _ ⟨l, hl, rfl⟩; rw [lrgmmGap_def]
  have hbdd : BddAbove ((fun l ↦ ‖x - (S l).starProjection x‖ ^ 2 -
      ⨅ j : κ, ‖x - (S j).starProjection x‖ ^ 2) '' L) := by
    refine ⟨‖x‖ ^ 2, ?_⟩
    rintro _ ⟨m, -, rfl⟩
    have hm : ‖x - (S m).starProjection x‖ ≤ ‖x‖ := by
      rw [Submodule.starProjection_minimal]
      simpa using ciInf_le (bddBelow_norm_sub_submodule (S m) x) ⟨0, (S m).zero_mem⟩
    linarith [pow_le_pow_left₀ (norm_nonneg _) hm 2,
      le_ciInf fun j : κ ↦ sq_nonneg ‖x - (S j).starProjection x‖]
  have hmem := le_csSup hbdd ⟨l, hl, rfl⟩
  calc ‖c • x - (S l).starProjection (c • x)‖ ^ 2 -
        ⨅ j : κ, ‖c • x - (S j).starProjection (c • x)‖ ^ 2
      ≤ c ^ 2 * (‖x - (S l).starProjection x‖ ^ 2 - ⨅ j : κ, ‖x - (S j).starProjection x‖ ^ 2) := by
          rw [hsq l, mul_sub]; linarith
    _ ≤ c ^ 2 * _ := mul_le_mul_of_nonneg_left hmem (sq_nonneg c)

/-- Quadratic scaling of `lrgmmGap` under scalar multiplication. -/
theorem lrgmmGap_smul {κ E : Type*} [Nonempty κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : κ → Submodule ℝ E) [∀ k, (S k).HasOrthogonalProjection] (L : Set κ) (c : ℝ) (x : E) :
    lrgmmGap S L (c • x) = c ^ 2 * lrgmmGap S L x := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, zero_pow two_ne_zero, zero_mul, lrgmmGap_def]
    exact le_antisymm (Real.sSup_le (by rintro _ ⟨l, -, rfl⟩; simp) le_rfl)
      (Real.sSup_nonneg (by rintro _ ⟨l, -, rfl⟩; simp))
  refine le_antisymm (lrgmmGap_smul_le S L c x) ?_
  have hrev := lrgmmGap_smul_le S L c⁻¹ (c • x)
  rw [inv_smul_smul₀ hc, inv_pow] at hrev
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  exact (mul_le_mul_of_nonneg_left hrev hc2.le).trans_eq (by field_simp [hc2.ne'])

private theorem continuous_lrgmmGap {κ E : Type*} [Finite κ] [Nonempty κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : κ → Submodule ℝ E) [∀ k, (S k).HasOrthogonalProjection] (L : Set κ) :
    Continuous (lrgmmGap S L) := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  rcases L.eq_empty_or_nonempty with rfl | hL
  · rw [show lrgmmGap S ∅ = fun _ ↦ 0 from funext fun x ↦ by simp [lrgmmGap_def]]
    exact continuous_const
  obtain ⟨l₀, hl₀⟩ := hL
  have hLf : (Finset.univ.filter (· ∈ L)).Nonempty :=
    ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hl₀⟩⟩
  have hcont_d : ∀ j : κ, Continuous fun x : E ↦ ‖x - (S j).starProjection x‖ ^ 2 := fun j ↦
    (continuous_id.sub (S j).starProjection.continuous).norm.pow 2
  have h_eq : lrgmmGap S L = fun x ↦
      (Finset.univ.filter (· ∈ L)).sup' hLf (fun l ↦ ‖x - (S l).starProjection x‖ ^ 2) -
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ‖x - (S j).starProjection x‖ ^ 2) := by
    ext x; rw [lrgmmGap_def]
    have hinf : (⨅ j : κ, ‖x - (S j).starProjection x‖ ^ 2) =
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ‖x - (S j).starProjection x‖ ^ 2) := by
      refine le_antisymm ?_ (le_ciInf fun j ↦ Finset.inf'_le _ (Finset.mem_univ j))
      obtain ⟨j₀, -, hj₀⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ ‖x - (S j).starProjection x‖ ^ 2)
      rw [hj₀]; exact ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; positivity⟩ j₀
    rw [hinf]
    set m := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ‖x - (S j).starProjection x‖ ^ 2)
    refine le_antisymm ?_ ?_
    · refine Real.sSup_le ?_ (sub_nonneg.mpr
        ((Finset.inf'_le (fun j ↦ ‖x - (S j).starProjection x‖ ^ 2) (Finset.mem_univ l₀)).trans
          (Finset.le_sup' (fun l ↦ ‖x - (S l).starProjection x‖ ^ 2)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hl₀⟩))))
      rintro _ ⟨l, hl, rfl⟩
      exact sub_le_sub_right (Finset.le_sup' (fun l ↦ ‖x - (S l).starProjection x‖ ^ 2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩)) m
    · rw [sub_le_iff_le_add, Finset.sup'_le_iff]; intro l hl
      have hbdd : BddAbove ((fun j ↦ ‖x - (S j).starProjection x‖ ^ 2 - m) '' L) :=
        ((Set.toFinite L).image fun j ↦ ‖x - (S j).starProjection x‖ ^ 2 - m).bddAbove
      linarith [le_csSup hbdd ⟨l, (Finset.mem_filter.mp hl).2, rfl⟩]
  rw [h_eq]
  exact (Continuous.finset_sup'_apply hLf fun l _ ↦ hcont_d l).sub
    (Continuous.finset_inf'_apply Finset.univ_nonempty fun j _ ↦ hcont_d j)

private theorem exists_gap_pos_of_isCompact {κ E : Type*} [Finite κ] [Nonempty κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : κ → Submodule ℝ E) [∀ k, (S k).HasOrthogonalProjection]
    {K : Set E} (hK : IsCompact K) (L : Set κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ K, lrgmmGap S L y < δ → Metric.infDist y (lrgmmFrontier S L) < ε := by
  set K_ε : Set E := {y ∈ K | ε ≤ Metric.infDist y (lrgmmFrontier S L)}
  have hK_ε : IsCompact K_ε :=
    hK.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
  rcases K_ε.eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, one_pos, fun y hy _ ↦ ?_⟩
    by_contra hge; push Not at hge
    have hy_mem : y ∈ K_ε := ⟨hy, hge⟩
    rw [hemp] at hy_mem; exact hy_mem
  · obtain ⟨y₀, hy₀, hmin⟩ := hK_ε.exists_isMinOn hne (continuous_lrgmmGap S L).continuousOn
    have hy₀_not : y₀ ∉ lrgmmFrontier S L := fun hmem ↦ by
      have h0 := Metric.infDist_zero_of_mem hmem; linarith [hy₀.2]
    have hgap_pos : 0 < lrgmmGap S L y₀ := lt_of_le_of_ne (lrgmmGap_nonneg S L y₀)
      (Ne.symm fun h0 ↦ hy₀_not ((lrgmmGap_eq_zero_iff S L y₀).mp h0))
    refine ⟨lrgmmGap S L y₀, hgap_pos, fun y hy hlt ↦ ?_⟩
    by_contra hge; push Not at hge
    exact absurd (hmin ⟨hy, hge⟩) (not_le_of_gt hlt)

/-- Repaired continuity argument (`lem:continuity_argument`, `supp:732-745`) on a compact set `K`
for arbitrary varying frontier index sets `L n : Set κ`. -/
theorem tendsto_infDist_lrgmmFrontier_of_isCompact {κ E : Type*} [Finite κ] [Nonempty κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : κ → Submodule ℝ E) [∀ k, (S k).HasOrthogonalProjection]
    {K : Set E} (hK : IsCompact K) (L : ℕ → Set κ) {x : ℕ → E}
    (hxK : ∀ n, x n ∈ K) (hgap : Tendsto (fun n ↦ lrgmmGap S (L n) (x n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Metric.infDist (x n) (lrgmmFrontier S (L n))) atTop (𝓝 0) := by
  classical
  have : Fintype (Set κ) := Fintype.ofFinite (Set κ)
  rw [Metric.tendsto_atTop]; intro ε hε
  choose δ hδ_pos hδ_spec using fun A : Set κ ↦ exists_gap_pos_of_isCompact S hK A hε
  set δ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hδ_min_pos : 0 < δ_min := by rw [Finset.lt_inf'_iff]; exact fun A _ ↦ hδ_pos A
  obtain ⟨N, hN⟩ := (hgap.eventually (Iio_mem_nhds hδ_min_pos)).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist_lt := hδ_spec (L n) (x n) (hxK n)
    ((hN n hn).trans_le (Finset.inf'_le δ (Finset.mem_univ (L n))))
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]

/-- Sphere-normalized continuity argument (`lem:continuity_argument` on `Metric.sphere 0 1`). -/
theorem tendsto_infDist_lrgmmFrontier_sphere {κ E : Type*} [Finite κ] [Nonempty κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : κ → Submodule ℝ E) (L : ℕ → Set κ) {x : ℕ → E} (hx0 : ∀ n, x n ≠ 0)
    (hgap : Tendsto (fun n ↦ lrgmmGap S (L n) ((‖x n‖)⁻¹ • x n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Metric.infDist ((‖x n‖)⁻¹ • x n) (lrgmmFrontier S (L n))) atTop (𝓝 0) := by
  refine tendsto_infDist_lrgmmFrontier_of_isCompact S (isCompact_sphere (0 : E) 1) L
    (fun n ↦ ?_) hgap
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
    (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hx0 n))]

end FrontierAndContinuity

/-! ## Global Convergence for LR-GMM (`sec:LR-GMM-theory`, `supp:750-878`) -/

section GlobalConvergenceGMM

private theorem tendsto_zero_of_sublinear_recurrence {u a b : ℕ → ℝ} {r : ℝ}
    (hu : ∀ n, 0 ≤ u n) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hrec : ∀ n, u (n + 1) ≤ (r + a n) * u n + b n) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let ρ : ℝ := (1 + r) / 2
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hε2 : 0 < (1 - ρ) * (ε / 2) := mul_pos (sub_pos.mpr hρ1) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ :=
    (ha.eventually (Iio_mem_nhds (by dsimp [ρ]; linarith : 0 < ρ - r))).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := (hb.eventually (Iio_mem_nhds hε2)).exists_forall_of_atTop
  set N : ℕ := max N₁ N₂
  have hstep : ∀ k : ℕ, u (N + k) ≤ ρ ^ k * u N + ε / 2 := fun k ↦ by
    induction k with
    | zero => simp; linarith
    | succ k ih =>
        have h_le : r + a (N + k) ≤ ρ := by linarith [hN₁ (N + k) (by omega)]
        have h_b : b (N + k) ≤ (1 - ρ) * (ε / 2) := (hN₂ (N + k) (by omega)).le
        have h1 := hrec (N + k)
        have h2 : (r + a (N + k)) * u (N + k) ≤ ρ * (ρ ^ k * u N + ε / 2) :=
          (mul_le_mul_of_nonneg_right h_le (hu (N + k))).trans (mul_le_mul_of_nonneg_left ih hρ0)
        rw [← Nat.add_assoc]
        calc u (N + k + 1) ≤ ρ * (ρ ^ k * u N + ε / 2) + (1 - ρ) * (ε / 2) := by linarith
          _ = ρ ^ (k + 1) * u N + ε / 2 := by rw [pow_succ']; ring
  have hpow_lim : Tendsto (fun k ↦ ρ ^ k * u N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (u N)
  obtain ⟨K, hK⟩ := (hpow_lim.eventually (Iio_mem_nhds (half_pos hε))).exists_forall_of_atTop
  refine ⟨N + K, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu _)]; linarith [hstep k, hK k (by omega)]

private theorem norm_lrgmmProjOp_sub_metricProj_le {κ E : Type*} [Fintype κ] [Nonempty κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (π : κ → ℝ) (hπ : ∀ j, 0 < π j) (S : κ → Submodule ℝ E)
    {P_S : E → E} {β t : ℝ}
    (hP_lip : VariationalAnalysis.IsRestrictedLipschitz (lrgmmSubspaceUnion S) P_S β)
    (ht : 0 < t) (z : E) : ‖lrgmmProjOp π S t z - P_S z‖ ≤ (1 + β) * ‖z‖ := by
  have h1t_pos : 0 < 1 + t := by linarith
  have hP_norm : ‖lrgmmProjOp π S t z‖ ≤ ‖z‖ := by
    rw [lrgmmProjOp_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t_pos.le)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith))).trans ?_
    calc ‖∑ l : κ, lrgmmWeight π S l z t • (S l).starProjection z‖
        ≤ ∑ l : κ, lrgmmWeight π S l z t * ‖(S l).starProjection z‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (lrgmmWeight_nonneg S l z (fun j ↦ (hπ j).le) ht)])
      _ ≤ ∑ l : κ, lrgmmWeight π S l z t * ‖z‖ := Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_left (norm_starProjection_le_norm (S l) z)
            (lrgmmWeight_nonneg S l z (fun j ↦ (hπ j).le) ht)
      _ = ‖z‖ := by rw [← Finset.sum_mul, sum_lrgmmWeight_eq_one S z (fun j ↦ (hπ j).le)
          ⟨Classical.arbitrary κ, hπ _⟩ ht, one_mul]
  have hPS_norm : ‖P_S z‖ ≤ β * ‖z‖ := by
    simpa [dist_eq_norm] using hP_lip.dist_le z (zero_mem_lrgmmSubspaceUnion S)
  exact (norm_sub_le _ _).trans (by linarith)

private theorem four_mul_log_inv_le_eight_sqrt {s : ℝ} (hs0 : 0 < s) :
    4 * s * Real.log (1 / s) ≤ 8 * Real.sqrt s := by
  have hlog : Real.log (1 / s) = 2 * Real.log (1 / Real.sqrt s) := by
    rw [show 1 / s = (1 / Real.sqrt s) ^ 2 by rw [div_pow, one_pow, Real.sq_sqrt hs0.le],
      Real.log_pow]; norm_num
  have hlog_le := (Real.log_le_sub_one_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hs0))).trans
    (sub_le_self _ zero_le_one)
  have hmul : s * (1 / Real.sqrt s) = Real.sqrt s := by
    rw [one_div, mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hs0).ne', Real.mul_self_sqrt hs0.le]
  calc 4 * s * Real.log (1 / s) = 8 * (s * Real.log (1 / Real.sqrt s)) := by rw [hlog]; ring
    _ ≤ 8 * (s * (1 / Real.sqrt s)) := by gcongr
    _ = 8 * Real.sqrt s := by rw [hmul]

/-- Global convergence theorem (`th:global_convergence_gmm`, `sec-theory.tex:165-170`,
`supp:750-878`): from any initialization `x₀ : E` and any positive vanishing noise schedule
`σ n → 0` (without assuming monotonicity), the LR-GMM GPGD-VP iterates converge to `xHat` at the
combined geometric-and-schedule rate. -/
theorem global_convergence_gmm {κ E F : Type*} [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (π : κ → ℝ) (hπ : ∀ j, 0 < π j) (S : κ → Submodule ℝ E) {r : ℕ}
    (hr : ∀ l, Module.finrank ℝ (S l) = r)
    {P_S : E → E} (hP : VariationalAnalysis.IsMetricProj (lrgmmSubspaceUnion S) P_S)
    {β δ : ℝ} (hP_lip : VariationalAnalysis.IsRestrictedLipschitz (lrgmmSubspaceUnion S) P_S β)
    (A : E →L[ℝ] F) (μ : ℝ)
    (hδ : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) (lrgmmSubspaceUnion S) δ)
    (hdb : δ * β < 1) {xHat : E} (hxHat : xHat ∈ lrgmmSubspaceUnion S)
    (hk_uniq : ∃! k : κ, xHat ∈ S k) (x₀ : E)
    {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n) (hσ_lim : Tendsto σ atTop (𝓝 0)) :
    let x := gpgdVPIterates (fun n ↦ lrgmmProjOp π S (σ n ^ 2)) A μ (A xHat) x₀
    ∃ c > 0, ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ‖x n - xHat‖ ≤
        C * ((δ * β) ^ ((n : ℝ) / 2) +
          (Finset.Icc (n / 2) n).sup' (Finset.nonempty_Icc.mpr (Nat.div_le_self n 2))
            (fun l ↦ Real.exp (-c / σ l ^ 2) + σ l ^ 2)) := by
  classical
  intro x
  by_cases hsub : Subsingleton E
  · refine ⟨1, one_pos, 1, one_pos, 0, fun n _ ↦ ?_⟩
    rw [Subsingleton.elim (x n) xHat, sub_self, norm_zero, one_mul]
    have hne : (Finset.Icc (n / 2) n).Nonempty := Finset.nonempty_Icc.mpr (Nat.div_le_self n 2)
    have hsup_nn : 0 ≤ (Finset.Icc (n / 2) n).sup' hne
        (fun l ↦ Real.exp (-1 / σ l ^ 2) + σ l ^ 2) :=
      le_trans (by positivity) (Finset.le_sup' (fun l ↦ Real.exp (-1 / σ l ^ 2) + σ l ^ 2)
        (Finset.mem_Icc.mpr ⟨Nat.div_le_self n 2, le_rfl⟩))
    exact add_nonneg (Real.rpow_nonneg (mul_nonneg hδ.nonneg hP_lip.nonneg) _) hsup_nn
  rw [not_subsingleton_iff_nontrivial] at hsub
  have : Nonempty κ := ⟨hk_uniq.exists.choose⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  set e₀ : E := (‖v₀‖)⁻¹ • v₀
  have he₀_sphere : e₀ ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  set P : ℕ → E → E := fun n ↦ lrgmmProjOp π S (σ n ^ 2)
  set L_A : ℝ := ‖ContinuousLinearMap.id ℝ E - gpgdOperator A μ‖
  set M_π := ∑ l : κ, π l / Finset.univ.inf' Finset.univ_nonempty π
  have hπMin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty π := by
    rw [Finset.lt_inf'_iff]; exact fun j _ ↦ hπ j
  have hM_nn : 0 ≤ M_π := Finset.sum_nonneg fun l _ ↦ div_nonneg (hπ l).le hπMin_pos.le
  choose k_min hk_min_mem hk_min_eq using fun n ↦ Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : κ ↦ ‖x n - (S j).starProjection (x n)‖ ^ 2)
  let L_n : ℕ → Set κ := fun n ↦ {l : κ |
    ‖x n - (S l).starProjection (x n)‖ ^ 2 - ‖x n - (S (k_min n)).starProjection (x n)‖ ^ 2 <
      4 * σ n ^ 2 * Real.log (1 / σ n)}
  let cond : ℕ → Prop := fun n ↦ Real.sqrt (σ n) < ‖x n‖ ∧ σ n < 1
  let u' : ℕ → E := fun n ↦ if cond n then (‖x n‖)⁻¹ • x n else e₀
  let L' : ℕ → Set κ := fun n ↦ if cond n then L_n n else ∅
  have hu'_sphere : ∀ n, u' n ∈ Metric.sphere (0 : E) 1 := fun n ↦ by
    dsimp only [u']; split_ifs with hc
    · have hxn0 : x n ≠ 0 := norm_pos_iff.mp (lt_trans (Real.sqrt_pos.mpr (hσ_pos n)) hc.1)
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxn0)]
    · exact he₀_sphere
  have hgap_le : ∀ n, lrgmmGap S (L' n) (u' n) ≤ 8 * Real.sqrt (σ n) := fun n ↦ by
    dsimp only [u', L']; split_ifs with hc
    · have hlog_nn : 0 ≤ Real.log (1 / σ n) :=
        Real.log_nonneg ((one_le_div (hσ_pos n)).mpr hc.2.le)
      have hmin_eq : ⨅ j : κ, ‖x n - (S j).starProjection (x n)‖ ^ 2 =
          ‖x n - (S (k_min n)).starProjection (x n)‖ ^ 2 :=
        le_antisymm (ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; positivity⟩ (k_min n))
          (le_ciInf fun j ↦ (hk_min_eq n) ▸ Finset.inf'_le _ (Finset.mem_univ j))
      have hgap_x : lrgmmGap S (L_n n) (x n) ≤ 4 * σ n ^ 2 * Real.log (1 / σ n) := by
        rw [lrgmmGap_def]; refine Real.sSup_le ?_ (by positivity)
        rintro _ ⟨l, hl, rfl⟩; rw [hmin_eq]; exact hl.le
      have hσ_lt_sq : σ n < ‖x n‖ ^ 2 := (Real.sq_sqrt (hσ_pos n).le).symm.trans_lt
        (pow_lt_pow_left₀ hc.1 (Real.sqrt_nonneg _) two_ne_zero)
      rw [lrgmmGap_smul]
      calc ((‖x n‖)⁻¹) ^ 2 * lrgmmGap S (L_n n) (x n)
          ≤ (‖x n‖ ^ 2)⁻¹ * (4 * σ n ^ 2 * Real.log (1 / σ n)) := by
            rw [inv_pow]; exact mul_le_mul_of_nonneg_left hgap_x (by positivity)
        _ ≤ (σ n)⁻¹ * (4 * σ n ^ 2 * Real.log (1 / σ n)) :=
            mul_le_mul_of_nonneg_right (inv_anti₀ (hσ_pos n) hσ_lt_sq.le) (by positivity)
        _ = 4 * σ n * Real.log (1 / σ n) := by field_simp [(hσ_pos n).ne']
        _ ≤ 8 * Real.sqrt (σ n) := four_mul_log_inv_le_eight_sqrt (hσ_pos n)
    · rw [show lrgmmGap S ∅ e₀ = 0 by simp [lrgmmGap_def]]; positivity
  have hsqrt_lim : Tendsto (fun n ↦ Real.sqrt (σ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hσ_lim
  have hd_lim : Tendsto (fun n ↦ Metric.infDist (u' n) (lrgmmFrontier S (L' n))) atTop (𝓝 0) :=
    tendsto_infDist_lrgmmFrontier_of_isCompact S (isCompact_sphere (0 : E) 1) L' hu'_sphere
      (squeeze_zero (fun n ↦ lrgmmGap_nonneg S (L' n) (u' n)) hgap_le
        (by simpa using hsqrt_lim.const_mul 8))
  choose w hw using fun n ↦ VariationalAnalysis.nonempty_nearestPts_of_isClosed
    ⟨0, zero_mem_lrgmmFrontier S (L' n)⟩ (isClosed_lrgmmFrontier S (L' n)) (u' n)
  set d : ℕ → ℝ := fun n ↦ Metric.infDist (u' n) (lrgmmFrontier S (L' n))
  have hw_dist : ∀ n, ‖u' n - w n‖ = d n := fun n ↦ by
    simpa [dist_eq_norm] using (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.mp (hw n)).2
  set U : ℕ → ℝ := fun n ↦ if σ n < 1 then δ * (M_π * σ n + (2 + β) * d n) else 0
  set W : ℕ → ℝ := fun n ↦
    if σ n < 1 then max (L_A * (1 + β) * Real.sqrt (σ n)) ((U n + δ * σ n ^ 2) * ‖xHat‖)
    else ‖x (n + 1) - xHat‖
  have hU_nn : ∀ n, 0 ≤ U n := fun n ↦ by
    dsimp only [U]; split_ifs
    · have h2β : 0 ≤ 2 + β := by linarith [hP_lip.nonneg]
      exact mul_nonneg hδ.nonneg (add_nonneg (mul_nonneg hM_nn (hσ_pos n).le)
        (mul_nonneg h2β Metric.infDist_nonneg))
    · exact le_rfl
  have hU_lim : Tendsto U atTop (𝓝 0) :=
    (by simpa using ((tendsto_const_nhds.mul hσ_lim).add
      (tendsto_const_nhds.mul hd_lim)).const_mul δ :
      Tendsto (fun n ↦ δ * (M_π * σ n + (2 + β) * d n)) atTop (𝓝 0)).congr'
      ((hσ_lim.eventually (Iio_mem_nhds zero_lt_one)).mono fun n hn ↦ by simp [U, hn])
  have hW_lim : Tendsto W atTop (𝓝 0) :=
    (by simpa using (hsqrt_lim.const_mul (L_A * (1 + β))).max (((hU_lim.add
      ((by simpa using hσ_lim.pow 2 : Tendsto (fun n ↦ σ n ^ 2) atTop (𝓝 0)).const_mul δ)).mul_const
      ‖xHat‖)) :
      Tendsto (fun n ↦ max (L_A * (1 + β) * Real.sqrt (σ n)) ((U n + δ * σ n ^ 2) * ‖xHat‖))
        atTop (𝓝 0)).congr'
      ((hσ_lim.eventually (Iio_mem_nhds zero_lt_one)).mono fun n hn ↦ by simp [W, hn])
  have hrec : ∀ n, ‖x (n + 1) - xHat‖ ≤ (δ * β + U n) * ‖x n - xHat‖ + W n := fun n ↦ by
    by_cases hσ1 : σ n < 1
    · have hU_eq : U n = δ * (M_π * σ n + (2 + β) * d n) := by simp [U, hσ1]
      have hW_eq : W n = max (L_A * (1 + β) * Real.sqrt (σ n))
          ((U n + δ * σ n ^ 2) * ‖xHat‖) := by simp [W, hσ1]
      by_cases hnorm : Real.sqrt (σ n) < ‖x n‖
      · have hcond : cond n := ⟨hnorm, hσ1⟩
        have hL'_eq : L' n = L_n n := by simp [L', hcond]
        have hu'_eq : u' n = (‖x n‖)⁻¹ • x n := by simp [u', hcond]
        set v : E := ‖x n‖ • w n
        have hxn0 : x n ≠ 0 := norm_pos_iff.mp (lt_trans (Real.sqrt_pos.mpr (hσ_pos n)) hnorm)
        have hxv_norm : ‖x n - v‖ = ‖x n‖ * d n := by
          rw [show x n - v = ‖x n‖ • (u' n - w n) by
              rw [hu'_eq, smul_sub, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hxn0),
                one_smul],
            norm_smul, Real.norm_of_nonneg (norm_nonneg _), hw_dist n]
        have hF := bound_iterates_F_norm π hπ S hP hP_lip A μ hδ hxHat (L_n n)
          (smul_mem_lrgmmFrontier (hL'_eq ▸ (hw n).1) ‖x n‖) (sq_pos_of_pos (hσ_pos n)) (x n)
        dsimp only at hF; rw [hxv_norm] at hF
        have htail := bound_tail_omega π hπ S hr (L_n n) (k_min n) (x n) (sq_pos_of_pos (hσ_pos n))
          (α := 4 * σ n ^ 2 * Real.log (1 / σ n)) fun l hl ↦ by
            by_contra hlt; push Not at hlt; exact hl hlt
        have hsum_div : ∑ l ∈ Finset.univ.filter (· ∉ L_n n), π l / π (k_min n) ≤ M_π :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ ↦
            div_nonneg (hπ l).le (hπ _).le).trans (Finset.sum_le_sum fun l _ ↦
              div_le_div_of_nonneg_left (hπ l).le hπMin_pos (Finset.inf'_le π (Finset.mem_univ _)))
        have hexp_le : Real.exp (-(4 * σ n ^ 2 * Real.log (1 / σ n)) /
            (2 * σ n ^ 2 * (1 + σ n ^ 2))) ≤ σ n := by
          have hlog_nn : 0 ≤ Real.log (1 / σ n) :=
            Real.log_nonneg ((one_le_div (hσ_pos n)).mpr hσ1.le)
          refine (exp_neg_div_two_mul_le (by positivity) (sq_pos_of_pos (hσ_pos n))
            (by nlinarith [hσ_pos n, hσ1])).trans ?_
          rw [show -(4 * σ n ^ 2 * Real.log (1 / σ n)) / (4 * σ n ^ 2) =
              -Real.log (1 / σ n) by field_simp [(hσ_pos n).ne'],
            Real.exp_neg, Real.exp_log (one_div_pos.mpr (hσ_pos n)), one_div, inv_inv]
        have h1 : ‖x n‖ * δ * ∑ l ∈ Finset.univ.filter (· ∉ L_n n),
            lrgmmWeight π S l (x n) (σ n ^ 2) ≤ ‖x n‖ * δ * (M_π * σ n) :=
          mul_le_mul_of_nonneg_left
            (htail.trans (mul_le_mul hsum_div hexp_le (Real.exp_nonneg _) hM_nn))
            (mul_nonneg (norm_nonneg _) hδ.nonneg)
        have h2 : ‖x n‖ * U n ≤ (‖x n - xHat‖ + ‖xHat‖) * U n := mul_le_mul_of_nonneg_right
          (by simpa using norm_add_le (x n - xHat) xHat) (hU_nn n)
        have hstep_eq : x (n + 1) = lrgmmProjOp π S (σ n ^ 2) (x n) -
            μ • ContinuousLinearMap.adjoint A (A (lrgmmProjOp π S (σ n ^ 2) (x n)) - A xHat) := by
          dsimp only [x]; rw [gpgdVPIterates_succ]
        calc ‖x (n + 1) - xHat‖
            ≤ δ * β * ‖x n - xHat‖ + ‖x n‖ * δ * (M_π * σ n) +
                δ * (2 + β) * (‖x n‖ * d n) + δ * σ n ^ 2 * ‖xHat‖ := by
              rw [hstep_eq]; linarith
          _ = δ * β * ‖x n - xHat‖ + ‖x n‖ * U n + δ * σ n ^ 2 * ‖xHat‖ := by rw [hU_eq]; ring
          _ ≤ (δ * β + U n) * ‖x n - xHat‖ + (U n + δ * σ n ^ 2) * ‖xHat‖ := by linarith
          _ ≤ (δ * β + U n) * ‖x n - xHat‖ + W n := add_le_add le_rfl (hW_eq ▸ le_max_right _ _)
      · push Not at hnorm
        have hstep := bound_iterates_gen2_step P A μ x₀ hP_lip hδ hxHat n
        have hperr := norm_lrgmmProjOp_sub_metricProj_le π hπ S hP_lip (sq_pos_of_pos (hσ_pos n))
          (x n)
        have hperr' : L_A * ‖P n (x n) - P_S (x n)‖ ≤ L_A * (1 + β) * Real.sqrt (σ n) := by
          have h1 := mul_le_mul_of_nonneg_left (hperr.trans (mul_le_mul_of_nonneg_left hnorm
            (by linarith [hP_lip.nonneg]))) (norm_nonneg (ContinuousLinearMap.id ℝ E -
            gpgdOperator A μ))
          linarith
        have hdb_le := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a := δ * β) (hU_nn n))
          (norm_nonneg (x n - xHat))
        have hW_l : L_A * (1 + β) * Real.sqrt (σ n) ≤ W n := hW_eq ▸ le_max_left _ _
        linarith
    · simp only [U, W, hσ1, ↓reduceIte, add_zero]
      exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg hδ.nonneg hP_lip.nonneg) (norm_nonneg _))
  have hx_norm_lim : Tendsto (fun n ↦ ‖x n - xHat‖) atTop (𝓝 0) :=
    tendsto_zero_of_sublinear_recurrence (fun _ ↦ norm_nonneg _)
      (mul_nonneg hδ.nonneg hP_lip.nonneg) hdb hU_lim hW_lim hrec
  obtain ⟨η, hη, C₀, hC₀, hball⟩ := exists_ball_subset_lrgmmAwayFromFrontier S hk_uniq
  obtain ⟨N₁, hN₁⟩ := (hx_norm_lim.eventually (Iio_mem_nhds hC₀)).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ :=
    ((hσ_lim.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le).exists_forall_of_atTop
  obtain ⟨R₀, hR₀⟩ := hx_norm_lim.bddAbove_range
  set B₀ : ℝ := max 0 R₀ + ‖xHat‖
  have hB₀_nn : 0 ≤ B₀ := add_nonneg (le_max_left _ _) (norm_nonneg _)
  have hx_bdd : ∀ n, ‖x n‖ ≤ B₀ := fun n ↦ by
    linarith [show ‖x n‖ ≤ ‖x n - xHat‖ + ‖xHat‖ by simpa using norm_add_le (x n - xHat) xHat,
      hR₀ ⟨n, rfl⟩, le_max_right (0 : ℝ) R₀]
  set K₀ : ℝ := max (2 * M_π) 1
  have hK₀_nn : 0 ≤ K₀ := le_trans zero_le_one (le_max_right _ _)
  set c : ℝ := η / 4
  have hc_pos : 0 < c := by positivity
  have hu_tail : ∀ n ≥ max N₁ N₂,
      ‖P n (x n) - P_S (x n)‖ ≤ K₀ * B₀ * (Real.exp (-c / σ n ^ 2) + σ n ^ 2) := fun n hn ↦ by
    have hball_n : x n ∈ Metric.ball xHat C₀ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hN₁ n (le_trans (le_max_left _ _) hn)
    have hpt := lrgmmProjOp_sub_metricProj_norm_le_of_le_one π hπ S hr hP hη
      (sq_pos_of_pos (hσ_pos n)) (by nlinarith [hσ_pos n, hN₂ n (le_trans (le_max_right _ _) hn)])
      (hball hball_n)
    dsimp only at hpt
    rw [show Real.exp (-η / (4 * σ n ^ 2)) = Real.exp (-c / σ n ^ 2) by
      congr 1; dsimp only [c]; ring] at hpt
    exact (hpt.trans (mul_le_mul_of_nonneg_left (hx_bdd n) (by positivity))).trans_eq (by ring)
  have hu_lim : Tendsto (fun n ↦ ‖P n (x n) - P_S (x n)‖) atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun n ↦ σ n ^ 2) atTop (𝓝 0) := by simpa using hσ_lim.pow 2
    have hinv := Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hsq_lim,
      Eventually.of_forall fun n ↦ sq_pos_of_pos (hσ_pos n)⟩)
    have hexp_lim : Tendsto (fun n ↦ Real.exp (-c / σ n ^ 2)) atTop (𝓝 0) := by
      rw [show (fun n ↦ Real.exp (-c / σ n ^ 2)) = fun n ↦ Real.exp (-c * (σ n ^ 2)⁻¹) from
        funext fun n ↦ by rw [div_eq_mul_inv]]
      exact Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos) hinv)
    have hsum_lim : Tendsto (fun n ↦ K₀ * B₀ * (Real.exp (-c / σ n ^ 2) + σ n ^ 2))
        atTop (𝓝 0) := by simpa using (hexp_lim.add hsq_lim).const_mul (K₀ * B₀)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨max N₁ N₂, hu_tail⟩)
  obtain ⟨C_v, hC_v, hconv⟩ := conv_var_proj P A μ x₀ hP_lip hδ hxHat hdb hu_lim
  refine ⟨c, hc_pos, max C_v 1 * max 1 (K₀ * B₀),
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
    2 * max N₁ N₂, fun n hn ↦ ?_⟩
  have hne : (Finset.Icc (n / 2) n).Nonempty := Finset.nonempty_Icc.mpr (Nat.div_le_self n 2)
  have hsup_le : (Finset.Icc (n / 2) n).sup' hne (fun l ↦ ‖P l (x l) - P_S (x l)‖) ≤
      max 1 (K₀ * B₀) * (Finset.Icc (n / 2) n).sup' hne
        (fun l ↦ Real.exp (-c / σ l ^ 2) + σ l ^ 2) := by
    rw [Finset.sup'_le_iff]; intro l hl
    exact (hu_tail l (by have := (Finset.mem_Icc.mp hl).1; omega)).trans
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ Real.exp (-c / σ j ^ 2) + σ j ^ 2) hl)
        (by positivity)))
  have h1_le : (δ * β) ^ ((n : ℝ) / 2) ≤ max 1 (K₀ * B₀) * (δ * β) ^ ((n : ℝ) / 2) :=
    le_mul_of_one_le_left
      (Real.rpow_nonneg (mul_nonneg hδ.nonneg hP_lip.nonneg) _) (le_max_left _ _)
  have hC_rhs_nn : 0 ≤ max 1 (K₀ * B₀) * ((δ * β) ^ ((n : ℝ) / 2) +
      (Finset.Icc (n / 2) n).sup' hne (fun l ↦ Real.exp (-c / σ l ^ 2) + σ l ^ 2)) :=
    mul_nonneg (by positivity) (add_nonneg
      (Real.rpow_nonneg (mul_nonneg hδ.nonneg hP_lip.nonneg) _)
      (le_trans (by positivity) (Finset.le_sup' (fun l ↦ Real.exp (-c / σ l ^ 2) + σ l ^ 2)
        (Finset.mem_Icc.mpr ⟨Nat.div_le_self n 2, le_rfl⟩))))
  calc ‖x n - xHat‖
      ≤ C_v * ((δ * β) ^ ((n : ℝ) / 2) + (Finset.Icc (n / 2) n).sup' hne
          (fun l ↦ ‖P l (x l) - P_S (x l)‖)) := hconv n
    _ ≤ C_v * (max 1 (K₀ * B₀) * ((δ * β) ^ ((n : ℝ) / 2) + (Finset.Icc (n / 2) n).sup' hne
          (fun l ↦ Real.exp (-c / σ l ^ 2) + σ l ^ 2))) :=
        mul_le_mul_of_nonneg_left ((add_le_add h1_le hsup_le).trans_eq (by ring)) hC_v
    _ ≤ max C_v 1 * max 1 (K₀ * B₀) * ((δ * β) ^ ((n : ℝ) / 2) + (Finset.Icc (n / 2) n).sup' hne
          (fun l ↦ Real.exp (-c / σ l ^ 2) + σ l ^ 2)) :=
        (mul_le_mul_of_nonneg_right (le_max_left C_v 1) hC_rhs_nn).trans_eq (by ring)

/-- Geometric noise schedule corollary (`sec-theory.tex:174`): when `σ n = σ₀ q^n`
(`0 < σ₀`, `0 < q < 1`), global LR-GMM convergence holds with explicit geometric rate
`max (√(δ β)) q < 1`. -/
theorem global_convergence_gmm_geometric {κ E F : Type*} [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (π : κ → ℝ) (hπ : ∀ j, 0 < π j) (S : κ → Submodule ℝ E) {r : ℕ}
    (hr : ∀ l, Module.finrank ℝ (S l) = r)
    {P_S : E → E} (hP : VariationalAnalysis.IsMetricProj (lrgmmSubspaceUnion S) P_S)
    {β δ : ℝ} (hP_lip : VariationalAnalysis.IsRestrictedLipschitz (lrgmmSubspaceUnion S) P_S β)
    (A : E →L[ℝ] F) (μ : ℝ)
    (hδ : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) (lrgmmSubspaceUnion S) δ)
    (hdb : δ * β < 1) {xHat : E} (hxHat : xHat ∈ lrgmmSubspaceUnion S)
    (hk_uniq : ∃! k : κ, xHat ∈ S k) (x₀ : E)
    {σ₀ q : ℝ} (hσ₀ : 0 < σ₀) (hq0 : 0 < q) (hq1 : q < 1) :
    let x := gpgdVPIterates (fun n ↦ lrgmmProjOp π S (infGeomSchedule σ₀ q n ^ 2)) A μ
      (A xHat) x₀
    max (Real.sqrt (δ * β)) q < 1 ∧
      ∃ C' ≥ 0, ∀ n : ℕ, ‖x n - xHat‖ ≤ C' * (max (Real.sqrt (δ * β)) q) ^ n := by
  intro x
  set γ : ℝ := max (Real.sqrt (δ * β)) q
  have hdb_nn : 0 ≤ δ * β := mul_nonneg hδ.nonneg hP_lip.nonneg
  have hγ_lt : γ < 1 := max_lt ((Real.sqrt_lt_sqrt hdb_nn hdb).trans_eq Real.sqrt_one) hq1
  have hγ_pos : 0 < γ := lt_of_lt_of_le hq0 (le_max_right _ _)
  refine ⟨hγ_lt, ?_⟩
  have hσ_pos : ∀ n, 0 < infGeomSchedule σ₀ q n := fun n ↦ by
    rw [infGeomSchedule_apply]; exact mul_pos hσ₀ (pow_pos hq0 n)
  have hσ_lim : Tendsto (infGeomSchedule σ₀ q) atTop (𝓝 0) := by
    simpa [infGeomSchedule_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul σ₀
  obtain ⟨c, hc, C, hC, n₀, hn₀⟩ := global_convergence_gmm π hπ S hr hP hP_lip A μ hδ hdb
    hxHat hk_uniq x₀ hσ_pos hσ_lim
  set K₁ : ℝ := C * (1 + (c⁻¹ + 1) * σ₀ ^ 2 * q⁻¹)
  set C' : ℝ := K₁ + ∑ i ∈ Finset.range n₀, ‖x i - xHat‖ / γ ^ i
  refine ⟨C', add_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
    div_nonneg (norm_nonneg _) (pow_nonneg hγ_pos.le i)), fun n ↦ ?_⟩
  rcases lt_or_ge n n₀ with hn | hn
  · have hterm := Finset.single_le_sum (f := fun i ↦ ‖x i - xHat‖ / γ ^ i)
      (fun i _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hγ_pos.le i)) (Finset.mem_range.mpr hn)
    exact ((div_le_iff₀ (pow_pos hγ_pos n)).mp hterm).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (pow_nonneg hγ_pos.le n))
  · have hrpow_le : (δ * β) ^ ((n : ℝ) / 2) ≤ γ ^ n := by
      rw [show (δ * β) ^ ((n : ℝ) / 2) = (Real.sqrt (δ * β)) ^ n by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((δ * β) ^ ((1 : ℝ) / 2)) n,
          ← Real.rpow_mul hdb_nn]; congr 1; ring]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) n
    have hne : (Finset.Icc (n / 2) n).Nonempty := Finset.nonempty_Icc.mpr (Nat.div_le_self n 2)
    have hsup_le : (Finset.Icc (n / 2) n).sup' hne
        (fun l ↦ Real.exp (-c / infGeomSchedule σ₀ q l ^ 2) + infGeomSchedule σ₀ q l ^ 2) ≤
        ((c⁻¹ + 1) * σ₀ ^ 2 * q⁻¹) * γ ^ n := by
      rw [Finset.sup'_le_iff]; intro l hl
      have hl_ge : n / 2 ≤ l := (Finset.mem_Icc.mp hl).1
      set s := infGeomSchedule σ₀ q l
      have hexp_le : Real.exp (-c / s ^ 2) ≤ c⁻¹ * s ^ 2 := by
        rw [show -c / s ^ 2 = -(c / s ^ 2) by ring, Real.exp_neg]
        exact (inv_anti₀ (div_pos hc (sq_pos_of_pos (hσ_pos l)))
          (by linarith [Real.add_one_le_exp (c / s ^ 2)])).trans_eq
          (by rw [inv_div, div_eq_mul_inv, mul_comm])
      have hpow_le : q ^ (2 * l) ≤ q⁻¹ * γ ^ n := by
        calc q ^ (2 * l) = q⁻¹ * q ^ (2 * l + 1) := by
              rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hq0.ne', one_mul]
          _ ≤ q⁻¹ * q ^ n := mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hq0.le hq1.le (by omega : n ≤ 2 * l + 1))
              (inv_nonneg.mpr hq0.le)
          _ ≤ q⁻¹ * γ ^ n := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hq0.le (le_max_right _ _) n) (inv_nonneg.mpr hq0.le)
      have hs2_le : s ^ 2 ≤ σ₀ ^ 2 * q⁻¹ * γ ^ n := by
        rw [show s ^ 2 = σ₀ ^ 2 * q ^ (2 * l) by
          dsimp only [s]; rw [infGeomSchedule_apply, mul_pow, ← pow_mul, mul_comm l 2], mul_assoc]
        exact mul_le_mul_of_nonneg_left hpow_le (sq_nonneg σ₀)
      linarith [mul_le_mul_of_nonneg_left hs2_le (by positivity : 0 ≤ c⁻¹ + 1)]
    have hK₁_le := mul_le_mul_of_nonneg_left (add_le_add hrpow_le hsup_le) hC.le
    calc ‖x n - xHat‖
        ≤ C * ((δ * β) ^ ((n : ℝ) / 2) + (Finset.Icc (n / 2) n).sup' hne
            (fun l ↦ Real.exp (-c / infGeomSchedule σ₀ q l ^ 2) +
              infGeomSchedule σ₀ q l ^ 2)) := hn₀ n hn
      _ ≤ K₁ * γ ^ n := hK₁_le.trans_eq (by dsimp only [K₁]; ring)
      _ ≤ C' * γ ^ n := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Finset.sum_nonneg
          fun i _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hγ_pos.le i))) (pow_nonneg hγ_pos.le n)

end GlobalConvergenceGMM

end Papers.arxiv_2509_20511
