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
public import PaperLib.Optimization.VariationalAnalysis.RestrictedLipschitz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# General Convergence Results for GPGD-VP

Score-step algebraic equivalence, one-step and unrolled iterate bounds, general convergence under
vanishing projection error, slow convergence, and linear convergence under exponentially decaying
radial operator error for GPGD-VP iterations (all results proved under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2509_20511

open Filter Topology

section ScoreEquivalence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Algebraic identity equating a Tweedie conditional-score step with unit step size to a
generalized projected gradient descent step. -/
theorem scoreStep_eq_gpgdStep (P : E → E) (A : E →L[ℝ] F) (y : F) (x : E) :
    x - (ContinuousLinearMap.adjoint A (A x - y) +
        (ContinuousLinearMap.id ℝ E - (ContinuousLinearMap.adjoint A).comp A) (x - P x)) =
      P x - ContinuousLinearMap.adjoint A (A (P x) - y) := by
  simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_sub]
  abel

/-- Unit-step-size GPGD-VP iterates coincide with the conditional-score gradient iterates using
score direction `P n x - x`. -/
theorem gpgdVPIterates_one_eq_score_step (P : ℕ → E → E) (A : E →L[ℝ] F) (y : F) (x₀ : E)
    (n : ℕ) :
    gpgdVPIterates P A 1 y x₀ (n + 1) =
      gpgdVPIterates P A 1 y x₀ n -
        (ContinuousLinearMap.adjoint A (A (gpgdVPIterates P A 1 y x₀ n) - y) +
          (ContinuousLinearMap.id ℝ E - (ContinuousLinearMap.adjoint A).comp A)
            (gpgdVPIterates P A 1 y x₀ n - P n (gpgdVPIterates P A 1 y x₀ n))) := by
  rw [gpgdVPIterates_succ, one_smul]
  exact (scoreStep_eq_gpgdStep (P n) A y (gpgdVPIterates P A 1 y x₀ n)).symm

end ScoreEquivalence

section GeneralBounds

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- One-step error bound for noiseless GPGD-VP iterates under restricted Lipschitzness of the
limiting projection `P₀` and secant RIC of `gpgdOperator A μ`. -/
theorem bound_iterates_gen2_step {S : Set E} (P : ℕ → E → E) {P₀ : E → E}
    (A : E →L[ℝ] F) (μ : ℝ) (x₀ : E) {xHat : E} {β δ : ℝ}
    (hP₀ : VariationalAnalysis.IsRestrictedLipschitz S P₀ β)
    (hδ : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) S δ)
    (hxHat : xHat ∈ S) (n : ℕ) :
    ‖gpgdVPIterates P A μ (A xHat) x₀ (n + 1) - xHat‖ ≤
      δ * β * ‖gpgdVPIterates P A μ (A xHat) x₀ n - xHat‖ +
        ‖ContinuousLinearMap.id ℝ E - gpgdOperator A μ‖ *
          ‖P n (gpgdVPIterates P A μ (A xHat) x₀ n) -
            P₀ (gpgdVPIterates P A μ (A xHat) x₀ n)‖ := by
  set x := gpgdVPIterates P A μ (A xHat) x₀
  set B := ContinuousLinearMap.id ℝ E - gpgdOperator A μ
  have hsub : x (n + 1) - xHat = B (P₀ (x n) - xHat) + B (P n (x n) - P₀ (x n)) := by
    rw [gpgdVPIterates_succ_sub_op P A μ rfl x₀ n, ← map_add]
    congr 1
    abel
  have hric : ‖B (P₀ (x n) - xHat)‖ ≤ δ * ‖P₀ (x n) - xHat‖ := by
    have hneg : B (P₀ (x n) - xHat) = -((gpgdOperator A μ - ContinuousLinearMap.id ℝ E)
        (P₀ (x n) - xHat)) := by
      simp [B]
    rw [hneg, norm_neg]
    exact hδ.bound (hP₀.apply_mem (x n)) hxHat
  have hlip : ‖P₀ (x n) - xHat‖ ≤ β * ‖x n - xHat‖ := by
    simpa [dist_eq_norm] using hP₀.dist_le (x n) hxHat
  calc ‖x (n + 1) - xHat‖
      = ‖B (P₀ (x n) - xHat) + B (P n (x n) - P₀ (x n))‖ := by rw [hsub]
    _ ≤ ‖B (P₀ (x n) - xHat)‖ + ‖B (P n (x n) - P₀ (x n))‖ := norm_add_le _ _
    _ ≤ δ * (β * ‖x n - xHat‖) + ‖B‖ * ‖P n (x n) - P₀ (x n)‖ :=
        add_le_add (hric.trans (mul_le_mul_of_nonneg_left hlip hδ.nonneg)) (B.le_opNorm _)
    _ = δ * β * ‖x n - xHat‖ + ‖B‖ * ‖P n (x n) - P₀ (x n)‖ := by ring

/-- Unrolled iterate error bound for noiseless GPGD-VP iterates. -/
theorem bound_iterates_gen2 {S : Set E} (P : ℕ → E → E) {P₀ : E → E}
    (A : E →L[ℝ] F) (μ : ℝ) (x₀ : E) {xHat : E} {β δ : ℝ}
    (hP₀ : VariationalAnalysis.IsRestrictedLipschitz S P₀ β)
    (hδ : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) S δ)
    (hxHat : xHat ∈ S) (n : ℕ) :
    ‖gpgdVPIterates P A μ (A xHat) x₀ n - xHat‖ ≤
      (δ * β) ^ n * ‖x₀ - xHat‖ +
        ‖ContinuousLinearMap.id ℝ E - gpgdOperator A μ‖ *
          ∑ l ∈ Finset.range n, (δ * β) ^ (n - l - 1) *
            ‖P l (gpgdVPIterates P A μ (A xHat) x₀ l) -
              P₀ (gpgdVPIterates P A μ (A xHat) x₀ l)‖ := by
  set x := gpgdVPIterates P A μ (A xHat) x₀
  set L := ‖ContinuousLinearMap.id ℝ E - gpgdOperator A μ‖
  set u : ℕ → ℝ := fun l ↦ ‖P l (x l) - P₀ (x l)‖
  have hdb_nonneg : 0 ≤ δ * β := mul_nonneg hδ.nonneg hP₀.nonneg
  induction n with
  | zero => simp [x]
  | succ n ih =>
      have hstep := bound_iterates_gen2_step P A μ x₀ hP₀ hδ hxHat n
      have hmul := mul_le_mul_of_nonneg_left ih hdb_nonneg
      have hsum_eq :
          (δ * β) * ∑ l ∈ Finset.range n, (δ * β) ^ (n - l - 1) * u l =
            ∑ l ∈ Finset.range n, (δ * β) ^ (n + 1 - l - 1) * u l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl_lt : l < n := Finset.mem_range.mp hl
        have hexp : n + 1 - l - 1 = (n - l - 1) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      have hlast : u n = (δ * β) ^ (n + 1 - n - 1) * u n := by simp
      calc ‖x (n + 1) - xHat‖
          ≤ (δ * β) * ‖x n - xHat‖ + L * u n := hstep
        _ ≤ (δ * β) * ((δ * β) ^ n * ‖x₀ - xHat‖ +
              L * ∑ l ∈ Finset.range n, (δ * β) ^ (n - l - 1) * u l) + L * u n :=
            add_le_add hmul le_rfl
        _ = (δ * β) ^ (n + 1) * ‖x₀ - xHat‖ +
              L * (∑ l ∈ Finset.range n, (δ * β) ^ (n + 1 - l - 1) * u l +
                (δ * β) ^ (n + 1 - n - 1) * u n) := by
            rw [mul_add, ← mul_assoc, ← pow_succ', mul_left_comm (δ * β) L, hsum_eq, ← hlast]
            ring
        _ = (δ * β) ^ (n + 1) * ‖x₀ - xHat‖ +
              L * ∑ l ∈ Finset.range (n + 1), (δ * β) ^ (n + 1 - l - 1) * u l := by
            rw [Finset.sum_range_succ]

private theorem gpgdVPIterates_add (P : ℕ → E → E) (A : E →L[ℝ] F) (μ : ℝ) (y : F) (x₀ : E)
    (n₀ m : ℕ) :
    gpgdVPIterates P A μ y x₀ (n₀ + m) =
      gpgdVPIterates (fun k ↦ P (n₀ + k)) A μ y (gpgdVPIterates P A μ y x₀ n₀) m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [← Nat.add_assoc, gpgdVPIterates_succ, gpgdVPIterates_succ, ih]

private theorem sum_pow_sub_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ l ∈ Finset.range n, r ^ (n - l - 1) ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom : ∀ k : ℕ, (∑ j ∈ Finset.range k, r ^ j) * (1 - r) = 1 - r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        ring
  have hsum : ∑ l ∈ Finset.range n, r ^ (n - l - 1) = ∑ j ∈ Finset.range n, r ^ j := by
    simpa [Nat.sub_sub, add_comm] using Finset.sum_range_reflect (fun j ↦ r ^ j) n
  rw [hsum, ← one_div, le_div_iff₀ h1r, hgeom n]
  linarith [pow_nonneg hr0 n]

private theorem pow_sub_div_le_rpow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    r ^ (n - n / 2) ≤ r ^ ((n : ℝ) / 2) := by
  have hle : (n : ℝ) / 2 ≤ ((n - n / 2 : ℕ) : ℝ) := by
    have hnat : n ≤ 2 * (n - n / 2) := by omega
    have hcast : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  rw [← Real.rpow_natCast r (n - n / 2)]
  exact Real.rpow_le_rpow_of_exponent_ge' hr0 hr1 (by positivity) hle

private theorem rpow_half_le_pow_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    r ^ ((n : ℝ) / 2) ≤ r ^ (n / 2) := by
  have hle : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
    have hnat : 2 * (n / 2) ≤ n := by omega
    have hcast : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    linarith
  rw [← Real.rpow_natCast r (n / 2)]
  exact Real.rpow_le_rpow_of_exponent_ge' hr0 hr1 (by positivity) hle

/-- General convergence bound for GPGD-VP iterates under vanishing projection error along the
trajectory. -/
theorem conv_var_proj {S : Set E} (P : ℕ → E → E) {P₀ : E → E}
    (A : E →L[ℝ] F) (μ : ℝ) (x₀ : E) {xHat : E} {β δ : ℝ}
    (hP₀ : VariationalAnalysis.IsRestrictedLipschitz S P₀ β)
    (hδ : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) S δ)
    (hxHat : xHat ∈ S) (hdb : δ * β < 1)
    (hu : Tendsto (fun n ↦ ‖P n (gpgdVPIterates P A μ (A xHat) x₀ n) -
        P₀ (gpgdVPIterates P A μ (A xHat) x₀ n)‖) atTop (𝓝 0)) :
    ∃ C ≥ 0, ∀ n : ℕ,
      ‖gpgdVPIterates P A μ (A xHat) x₀ n - xHat‖ ≤
        C * ((δ * β) ^ ((n : ℝ) / 2) +
          (Finset.Icc (n / 2) n).sup' (Finset.nonempty_Icc.mpr (Nat.div_le_self n 2))
            fun l ↦ ‖P l (gpgdVPIterates P A μ (A xHat) x₀ l) -
              P₀ (gpgdVPIterates P A μ (A xHat) x₀ l)‖) := by
  set x := gpgdVPIterates P A μ (A xHat) x₀
  set L := ‖ContinuousLinearMap.id ℝ E - gpgdOperator A μ‖
  set u : ℕ → ℝ := fun l ↦ ‖P l (x l) - P₀ (x l)‖
  have hdb_nonneg : 0 ≤ δ * β := mul_nonneg hδ.nonneg hP₀.nonneg
  have h1db_pos : 0 < 1 - δ * β := sub_pos.mpr hdb
  obtain ⟨C', hC'⟩ := hu.bddAbove_range
  have hC'_nonneg : 0 ≤ C' := (norm_nonneg _).trans (hC' ⟨0, rfl⟩)
  set D := ‖x₀ - xHat‖ + L * C' * (1 - δ * β)⁻¹
  have hD_nonneg : 0 ≤ D := by positivity
  have hbound : ∀ k : ℕ, ‖x k - xHat‖ ≤ D := by
    intro k
    have hk := bound_iterates_gen2 P A μ x₀ hP₀ hδ hxHat k
    have hpow : (δ * β) ^ k * ‖x₀ - xHat‖ ≤ ‖x₀ - xHat‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hdb_nonneg hdb.le)
    have hsum : ∑ l ∈ Finset.range k, (δ * β) ^ (k - l - 1) * u l ≤
        C' * (1 - δ * β)⁻¹ := by
      calc ∑ l ∈ Finset.range k, (δ * β) ^ (k - l - 1) * u l
          ≤ ∑ l ∈ Finset.range k, (δ * β) ^ (k - l - 1) * C' :=
            Finset.sum_le_sum fun l _ ↦
              mul_le_mul_of_nonneg_left (hC' ⟨l, rfl⟩) (pow_nonneg hdb_nonneg _)
        _ = (∑ l ∈ Finset.range k, (δ * β) ^ (k - l - 1)) * C' :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (1 - δ * β)⁻¹ * C' :=
            mul_le_mul_of_nonneg_right (sum_pow_sub_le_inv hdb_nonneg hdb k) hC'_nonneg
        _ = C' * (1 - δ * β)⁻¹ := mul_comm _ _
    have hLsum : L * ∑ l ∈ Finset.range k, (δ * β) ^ (k - l - 1) * u l ≤
        L * C' * (1 - δ * β)⁻¹ := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    exact hk.trans (add_le_add hpow hLsum)
  set C := max D (L * (1 - δ * β)⁻¹)
  refine ⟨C, le_trans hD_nonneg (le_max_left _ _), fun n ↦ ?_⟩
  set n₀ := n / 2
  set m := n - n₀
  have hne : (Finset.Icc (n / 2) n).Nonempty := Finset.nonempty_Icc.mpr (Nat.div_le_self n 2)
  set M_n := (Finset.Icc (n / 2) n).sup' hne u
  have hMn_nonneg : 0 ≤ M_n :=
    (norm_nonneg _).trans (Finset.le_sup' u (Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_le_self n 2⟩))
  have hshift := bound_iterates_gen2 (fun k ↦ P (n₀ + k)) A μ (x n₀) hP₀ hδ hxHat m
  have hn_eq : n₀ + m = n := Nat.add_sub_of_le (Nat.div_le_self n 2)
  have hiter_eq : ∀ k : ℕ,
      gpgdVPIterates (fun j ↦ P (n₀ + j)) A μ (A xHat) (x n₀) k = x (n₀ + k) :=
    fun k ↦ (gpgdVPIterates_add P A μ (A xHat) x₀ n₀ k).symm
  simp_rw [hiter_eq, hn_eq] at hshift
  have hterm1 : (δ * β) ^ m * ‖x n₀ - xHat‖ ≤ C * (δ * β) ^ ((n : ℝ) / 2) := by
    calc (δ * β) ^ m * ‖x n₀ - xHat‖
        ≤ (δ * β) ^ m * D := mul_le_mul_of_nonneg_left (hbound n₀) (pow_nonneg hdb_nonneg _)
      _ ≤ (δ * β) ^ ((n : ℝ) / 2) * D :=
          mul_le_mul_of_nonneg_right (pow_sub_div_le_rpow hdb_nonneg hdb.le n) hD_nonneg
      _ ≤ (δ * β) ^ ((n : ℝ) / 2) * C :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg hdb_nonneg _)
      _ = C * (δ * β) ^ ((n : ℝ) / 2) := mul_comm _ _
  have hsum2 : ∑ l ∈ Finset.range m, (δ * β) ^ (m - l - 1) * u (n₀ + l) ≤
      (1 - δ * β)⁻¹ * M_n := by
    calc ∑ l ∈ Finset.range m, (δ * β) ^ (m - l - 1) * u (n₀ + l)
        ≤ ∑ l ∈ Finset.range m, (δ * β) ^ (m - l - 1) * M_n := by
          refine Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left ?_
            (pow_nonneg hdb_nonneg _)
          have hl_lt : l < m := Finset.mem_range.mp hl
          refine Finset.le_sup' u (Finset.mem_Icc.mpr ⟨Nat.le_add_right n₀ l, ?_⟩)
          omega
      _ = (∑ l ∈ Finset.range m, (δ * β) ^ (m - l - 1)) * M_n := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 - δ * β)⁻¹ * M_n :=
          mul_le_mul_of_nonneg_right (sum_pow_sub_le_inv hdb_nonneg hdb m) hMn_nonneg
  have hterm2 : L * ∑ l ∈ Finset.range m, (δ * β) ^ (m - l - 1) * u (n₀ + l) ≤ C * M_n := by
    calc L * ∑ l ∈ Finset.range m, (δ * β) ^ (m - l - 1) * u (n₀ + l)
        ≤ L * ((1 - δ * β)⁻¹ * M_n) := mul_le_mul_of_nonneg_left hsum2 (norm_nonneg _)
      _ = (L * (1 - δ * β)⁻¹) * M_n := by ring
      _ ≤ C * M_n := mul_le_mul_of_nonneg_right (le_max_right _ _) hMn_nonneg
  calc ‖x n - xHat‖
      ≤ (δ * β) ^ m * ‖x n₀ - xHat‖ +
          L * ∑ l ∈ Finset.range m, (δ * β) ^ (m - l - 1) * u (n₀ + l) := hshift
    _ ≤ C * (δ * β) ^ ((n : ℝ) / 2) + C * M_n := add_le_add hterm1 hterm2
    _ = C * ((δ * β) ^ ((n : ℝ) / 2) + M_n) := by ring

/-- Convergence of GPGD-VP iterates to `xHat` under vanishing projection error along the
trajectory. -/
theorem slow_convergence {S : Set E} (P : ℕ → E → E) {P₀ : E → E}
    (A : E →L[ℝ] F) (μ : ℝ) (x₀ : E) {xHat : E} {β δ : ℝ}
    (hP₀ : VariationalAnalysis.IsRestrictedLipschitz S P₀ β)
    (hδ : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) S δ)
    (hxHat : xHat ∈ S) (hdb : δ * β < 1)
    (hu : Tendsto (fun n ↦ ‖P n (gpgdVPIterates P A μ (A xHat) x₀ n) -
        P₀ (gpgdVPIterates P A μ (A xHat) x₀ n)‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖gpgdVPIterates P A μ (A xHat) x₀ n - xHat‖) atTop (𝓝 0) := by
  set x := gpgdVPIterates P A μ (A xHat) x₀
  set u : ℕ → ℝ := fun l ↦ ‖P l (x l) - P₀ (x l)‖
  obtain ⟨C, -, hC⟩ := conv_var_proj P A μ x₀ hP₀ hδ hxHat hdb hu
  have hdb_nonneg : 0 ≤ δ * β := mul_nonneg hδ.nonneg hP₀.nonneg
  have hdiv_tendsto : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨2 * b, fun n hn ↦ by omega⟩
  have hpow_tendsto : Tendsto (fun n : ℕ ↦ (δ * β) ^ (n / 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hdb_nonneg hdb).comp hdiv_tendsto
  have hrpow_tendsto : Tendsto (fun n : ℕ ↦ (δ * β) ^ ((n : ℝ) / 2)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_tendsto
      (fun n ↦ Real.rpow_nonneg hdb_nonneg _)
      (fun n ↦ rpow_half_le_pow_div hdb_nonneg hdb.le n)
  have hsup_tendsto :
      Tendsto (fun n : ℕ ↦
          (Finset.Icc (n / 2) n).sup' (Finset.nonempty_Icc.mpr (Nat.div_le_self n 2)) u)
        atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendsto_atTop] at hu
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨2 * N, fun n hn ↦ ?_⟩
    have hne : (Finset.Icc (n / 2) n).Nonempty := Finset.nonempty_Icc.mpr (Nat.div_le_self n 2)
    have hsup_nonneg : 0 ≤ (Finset.Icc (n / 2) n).sup' hne u :=
      (norm_nonneg _).trans (Finset.le_sup' u (Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_le_self n 2⟩))
    have hsup_lt : (Finset.Icc (n / 2) n).sup' hne u < ε := by
      rw [Finset.sup'_lt_iff]
      intro l hl
      have hl_ge : N ≤ l := by
        have := (Finset.mem_Icc.mp hl).1
        omega
      have hu_lt := hN l hl_ge
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hu_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
    exact hsup_lt
  have hrhs_tendsto :
      Tendsto (fun n : ℕ ↦
          C * ((δ * β) ^ ((n : ℝ) / 2) +
            (Finset.Icc (n / 2) n).sup' (Finset.nonempty_Icc.mpr (Nat.div_le_self n 2)) u))
        atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hrpow_tendsto.add hsup_tendsto)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tendsto
    (fun n ↦ norm_nonneg _) hC

/-- Topological convergence `x n → xHat` corresponding to `slow_convergence`. -/
theorem slow_convergence_tendsto {S : Set E} (P : ℕ → E → E) {P₀ : E → E}
    (A : E →L[ℝ] F) (μ : ℝ) (x₀ : E) {xHat : E} {β δ : ℝ}
    (hP₀ : VariationalAnalysis.IsRestrictedLipschitz S P₀ β)
    (hδ : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) S δ)
    (hxHat : xHat ∈ S) (hdb : δ * β < 1)
    (hu : Tendsto (fun n ↦ ‖P n (gpgdVPIterates P A μ (A xHat) x₀ n) -
        P₀ (gpgdVPIterates P A μ (A xHat) x₀ n)‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ gpgdVPIterates P A μ (A xHat) x₀ n) atTop (𝓝 xHat) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (slow_convergence P A μ x₀ hP₀ hδ hxHat hdb hu)

/-- Linear convergence of GPGD-VP iterates under an exponentially decaying radial projection-error
bound `‖P n z - P₀ z‖ ≤ M * exp (-c * n) * ‖z‖`. -/
theorem linear_convergence_of_radialBound {S : Set E} (P : ℕ → E → E) {P₀ : E → E}
    (A : E →L[ℝ] F) (μ : ℝ) (x₀ : E) {xHat : E} {β δ M c : ℝ}
    (hP₀ : VariationalAnalysis.IsRestrictedLipschitz S P₀ β)
    (hδ : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) S δ)
    (hxHat : xHat ∈ S) (hdb : δ * β < 1) (hc : 0 < c)
    (hop : ∀ n : ℕ, ∀ z : E, ‖P n z - P₀ z‖ ≤ M * Real.exp (-c * (n : ℝ)) * ‖z‖) :
    ∃ C ≥ 0, ∃ D ≥ 0, ∀ n : ℕ,
      ‖gpgdVPIterates P A μ (A xHat) x₀ n - xHat‖ ≤
        C * (δ * β) ^ ((n : ℝ) / 2) + D * Real.exp (-(c / 2) * (n : ℝ)) := by
  set x := gpgdVPIterates P A μ (A xHat) x₀
  set L := ‖ContinuousLinearMap.id ℝ E - gpgdOperator A μ‖
  have hL_nonneg : 0 ≤ L := norm_nonneg _
  set M' := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right _ _
  have hLM'_nonneg : 0 ≤ L * M' := mul_nonneg hL_nonneg hM'_nonneg
  have hop' : ∀ n : ℕ, ∀ z : E, ‖P n z - P₀ z‖ ≤ M' * Real.exp (-c * (n : ℝ)) * ‖z‖ := by
    intro n z
    exact (hop n z).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)) (norm_nonneg z))
  have hdb_nonneg : 0 ≤ δ * β := mul_nonneg hδ.nonneg hP₀.nonneg
  set ρ := (1 + δ * β) / 2 with hρ_def
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hgap : 0 < ρ - δ * β := by linarith
  have hexp_tendsto : Tendsto (fun n : ℕ ↦ L * M' * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ -c * (n : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
  rw [Metric.tendsto_atTop] at hexp_tendsto
  obtain ⟨n₁, hn₁⟩ := hexp_tendsto (ρ - δ * β) hgap
  set a := L * M' * ‖xHat‖
  have ha_nonneg : 0 ≤ a := mul_nonneg hLM'_nonneg (norm_nonneg _)
  set B := max ‖x n₁ - xHat‖ (a / (1 - ρ))
  have htail : ∀ k : ℕ, ‖x (n₁ + k) - xHat‖ ≤ B := by
    intro k
    induction k with
    | zero =>
        rw [Nat.add_zero]
        exact le_max_left _ _
    | succ k ih =>
        have hstep := bound_iterates_gen2_step P A μ x₀ hP₀ hδ hxHat (n₁ + k)
        have hnorm_x : ‖x (n₁ + k)‖ ≤ ‖x (n₁ + k) - xHat‖ + ‖xHat‖ := by
          simpa using norm_add_le (x (n₁ + k) - xHat) xHat
        have hexp_le : L * M' * Real.exp (-c * ((n₁ + k : ℕ) : ℝ)) ≤ ρ - δ * β := by
          have hdist := hn₁ (n₁ + k) (Nat.le_add_right n₁ k)
          have hnonneg : 0 ≤ L * M' * Real.exp (-c * ((n₁ + k : ℕ) : ℝ)) :=
            mul_nonneg hLM'_nonneg (Real.exp_nonneg _)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hdist
          exact hdist.le
        have hexp_one : Real.exp (-c * ((n₁ + k : ℕ) : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
            (Nat.cast_nonneg _))
        have hstep1 : ‖x (n₁ + k + 1) - xHat‖ ≤
            δ * β * ‖x (n₁ + k) - xHat‖ +
              L * (M' * Real.exp (-c * ((n₁ + k : ℕ) : ℝ)) * ‖x (n₁ + k)‖) :=
          hstep.trans (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (hop' (n₁ + k) (x (n₁ + k))) hL_nonneg))
        have hstep2 :
            δ * β * ‖x (n₁ + k) - xHat‖ +
              L * (M' * Real.exp (-c * ((n₁ + k : ℕ) : ℝ)) * ‖x (n₁ + k)‖) ≤
            δ * β * ‖x (n₁ + k) - xHat‖ +
              L * M' * Real.exp (-c * ((n₁ + k : ℕ) : ℝ)) *
                (‖x (n₁ + k) - xHat‖ + ‖xHat‖) := by
          refine add_le_add le_rfl ?_
          rw [← mul_assoc L (M' * Real.exp (-c * ((n₁ + k : ℕ) : ℝ))), ← mul_assoc L M']
          exact mul_le_mul_of_nonneg_left hnorm_x
            (mul_nonneg hLM'_nonneg (Real.exp_nonneg _))
        have hstep' : ‖x (n₁ + k + 1) - xHat‖ ≤ ρ * ‖x (n₁ + k) - xHat‖ + a := by
          calc ‖x (n₁ + k + 1) - xHat‖
              ≤ δ * β * ‖x (n₁ + k) - xHat‖ +
                  L * M' * Real.exp (-c * ((n₁ + k : ℕ) : ℝ)) *
                    (‖x (n₁ + k) - xHat‖ + ‖xHat‖) := hstep1.trans hstep2
            _ = (δ * β + L * M' * Real.exp (-c * ((n₁ + k : ℕ) : ℝ))) * ‖x (n₁ + k) - xHat‖ +
                  L * M' * Real.exp (-c * ((n₁ + k : ℕ) : ℝ)) * ‖xHat‖ := by ring
            _ ≤ ρ * ‖x (n₁ + k) - xHat‖ + a := by
                refine add_le_add
                  (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) ?_
                exact mul_le_mul_of_nonneg_right
                  (mul_le_of_le_one_right hLM'_nonneg hexp_one) (norm_nonneg _)
        have ha_le : a ≤ (1 - ρ) * B := by
          rw [← div_le_iff₀' h1ρ]
          exact le_max_right _ _
        calc ‖x (n₁ + (k + 1)) - xHat‖
            = ‖x (n₁ + k + 1) - xHat‖ := by rw [Nat.add_assoc]
          _ ≤ ρ * ‖x (n₁ + k) - xHat‖ + a := hstep'
          _ ≤ ρ * B + (1 - ρ) * B :=
              add_le_add (mul_le_mul_of_nonneg_left ih hρ0) ha_le
          _ = B := by ring
  set B₀ := max B (∑ i ∈ Finset.range n₁, ‖x i - xHat‖)
  have hall : ∀ n : ℕ, ‖x n‖ ≤ B₀ + ‖xHat‖ := by
    intro n
    have hdiff : ‖x n - xHat‖ ≤ B₀ := by
      rcases lt_or_ge n n₁ with hn | hn
      · exact (Finset.single_le_sum (fun i _ ↦ norm_nonneg (x i - xHat))
          (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        exact (htail k).trans (le_max_left _ _)
    have htri : ‖x n‖ ≤ ‖x n - xHat‖ + ‖xHat‖ := by simpa using norm_add_le (x n - xHat) xHat
    exact htri.trans (add_le_add hdiff le_rfl)
  have hB_nonneg : 0 ≤ B₀ + ‖xHat‖ := (norm_nonneg _).trans (hall 0)
  have hu_bound : ∀ n : ℕ,
      ‖P n (x n) - P₀ (x n)‖ ≤ M' * (B₀ + ‖xHat‖) * Real.exp (-c * (n : ℝ)) := by
    intro n
    calc ‖P n (x n) - P₀ (x n)‖
        ≤ M' * Real.exp (-c * (n : ℝ)) * ‖x n‖ := hop' n (x n)
      _ ≤ M' * Real.exp (-c * (n : ℝ)) * (B₀ + ‖xHat‖) :=
          mul_le_mul_of_nonneg_left (hall n) (mul_nonneg hM'_nonneg (Real.exp_nonneg _))
      _ = M' * (B₀ + ‖xHat‖) * Real.exp (-c * (n : ℝ)) := by ring
  have hu_tendsto : Tendsto (fun n : ℕ ↦ ‖P n (x n) - P₀ (x n)‖) atTop (𝓝 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ -c * (n : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_natCast_atTop_atTop
    have hrhs : Tendsto (fun n : ℕ ↦ M' * (B₀ + ‖xHat‖) * Real.exp (-c * (n : ℝ)))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun n ↦ norm_nonneg _) hu_bound
  obtain ⟨C, hC_nonneg, hC⟩ := conv_var_proj P A μ x₀ hP₀ hδ hxHat hdb hu_tendsto
  set K := M' * (B₀ + ‖xHat‖) * Real.exp (c / 2)
  have hK_nonneg : 0 ≤ K := mul_nonneg (mul_nonneg hM'_nonneg hB_nonneg) (Real.exp_nonneg _)
  refine ⟨C, hC_nonneg, C * K, mul_nonneg hC_nonneg hK_nonneg, fun n ↦ ?_⟩
  have hne : (Finset.Icc (n / 2) n).Nonempty := Finset.nonempty_Icc.mpr (Nat.div_le_self n 2)
  have hsup_le :
      (Finset.Icc (n / 2) n).sup' hne (fun l ↦ ‖P l (x l) - P₀ (x l)‖) ≤
        K * Real.exp (-(c / 2) * (n : ℝ)) := by
    rw [Finset.sup'_le_iff]
    intro l hl
    have hl_ge : n / 2 ≤ l := (Finset.mem_Icc.mp hl).1
    have hexp_le : -c * (l : ℝ) ≤ c / 2 + -(c / 2) * (n : ℝ) := by
      have hnat : n ≤ 2 * l + 1 := by omega
      have hcast : (n : ℝ) ≤ 2 * (l : ℝ) + 1 := by exact_mod_cast hnat
      nlinarith
    calc ‖P l (x l) - P₀ (x l)‖
        ≤ M' * (B₀ + ‖xHat‖) * Real.exp (-c * (l : ℝ)) := hu_bound l
      _ ≤ M' * (B₀ + ‖xHat‖) * Real.exp (c / 2 + -(c / 2) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
            (mul_nonneg hM'_nonneg hB_nonneg)
      _ = K * Real.exp (-(c / 2) * (n : ℝ)) := by
          rw [Real.exp_add]
          ring
  calc ‖x n - xHat‖
      ≤ C * ((δ * β) ^ ((n : ℝ) / 2) +
          (Finset.Icc (n / 2) n).sup' hne (fun l ↦ ‖P l (x l) - P₀ (x l)‖)) := hC n
    _ ≤ C * ((δ * β) ^ ((n : ℝ) / 2) + K * Real.exp (-(c / 2) * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hsup_le) hC_nonneg
    _ = C * (δ * β) ^ ((n : ℝ) / 2) + (C * K) * Real.exp (-(c / 2) * (n : ℝ)) := by ring

/-- Linear convergence of GPGD-VP iterates under an exponentially decaying radial operator norm
`radialOpNorm (P n - P₀) ≤ M * exp (-c * n)` with matching origin values `P n 0 = P₀ 0`. -/
theorem linear_convergence_of_radialOpNorm {S : Set E} (P : ℕ → E → E) {P₀ : E → E}
    (A : E →L[ℝ] F) (μ : ℝ) (x₀ : E) {xHat : E} {β δ M c : ℝ}
    (hP₀ : VariationalAnalysis.IsRestrictedLipschitz S P₀ β)
    (hδ : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) S δ)
    (hxHat : xHat ∈ S) (hdb : δ * β < 1) (hc : 0 < c)
    (h0 : ∀ n : ℕ, P n 0 = P₀ 0)
    (hb : ∀ n : ℕ, BddAbove ((fun z ↦ ‖P n z - P₀ z‖ / ‖z‖) '' (Set.univ \ {0})))
    (hop : ∀ n : ℕ, radialOpNorm (fun z ↦ P n z - P₀ z) ≤ M * Real.exp (-c * (n : ℝ))) :
    ∃ C ≥ 0, ∃ D ≥ 0, ∀ n : ℕ,
      ‖gpgdVPIterates P A μ (A xHat) x₀ n - xHat‖ ≤
        C * (δ * β) ^ ((n : ℝ) / 2) + D * Real.exp (-(c / 2) * (n : ℝ)) := by
  refine linear_convergence_of_radialBound (M := M) P A μ x₀ hP₀ hδ hxHat hdb hc fun n z ↦ ?_
  have hf0 : (fun w ↦ P n w - P₀ w) 0 = 0 := sub_eq_zero.mpr (h0 n)
  exact (le_radialOpNorm_mul_of_map_zero hf0 z (hb n)).trans
    (mul_le_mul_of_nonneg_right (hop n) (norm_nonneg z))

end GeneralBounds

end Papers.arxiv_2509_20511
