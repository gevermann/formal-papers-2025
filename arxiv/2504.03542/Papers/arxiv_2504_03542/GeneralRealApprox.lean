module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, Grzegorz Lewicki, "$2$-strong
   uniqueness of a best approximation and of minimal projections in complex polytope norms and
   their duals", arXiv:2504.03542, https://arxiv.org/abs/2504.03542, DOI:
   https://doi.org/10.1016/j.jat.2025.106245. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.StrongUniqueness
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Papers.arxiv_2504_03542.RealSubspaces

import PaperLib.Analysis.PolyhedralBanach.SequenceBall
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-!
# $2$-Strong Uniqueness in Real Subspaces of General Complex Normed Spaces

Formalization of Lemma `lem1` and Theorem `twr2strgeneral` from Section 4a
("$2$-strong uniqueness of a best approximation in real subspaces",
`2StrongUniquenessJATSource.tex`, lines 502–572) of Kobos and Lewicki:
- $2$-strong uniqueness of $0$ as best approximation to $(1, \dots, 1)$ in real subspaces of
  complex $\ell_\infty^n$ (`lem1`);
- General sufficient condition for $2$-strong uniqueness in finite-dimensional subspaces of
  arbitrary complex normed spaces (`twr2strgeneral`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2504_03542

open Set Metric Finset

public section

/-! ### Lemma `lem1`: $2$-strong uniqueness for $(1, \dots, 1)$ in $\ell_\infty^n$ -/

private noncomputable def ofRealPiLi (n : ℕ) : (Fin n → ℝ) →ₗᵢ[ℝ] (Fin n → ℂ) where
  toFun u := fun j ↦ (u j : ℂ)
  map_add' u w := by ext j; simp
  map_smul' r u := by ext j; simp [← algebraMap_smul ℂ]
  norm_map' u := by simp [Pi.norm_def]

/-- Lemma `lem1` (`2StrongUniquenessJATSource.tex`, Lemma `lem1`): if `Y ⊆ ℂ^n` is a real
subspace of complex `ℓ_∞^n` and `0` is the unique best approximation to `x = (1, ..., 1)` in `Y`,
then `0` is a `2`-strongly unique best approximation to `x` in `Y`. -/
theorem lem1 {n : ℕ} (Y : Submodule ℂ (Fin n → ℂ)) (hY : IsRealSubspace Y)
    (huniq : NormedSpace.metricProjSet (Y : Set (Fin n → ℂ)) (fun _ ↦ (1 : ℂ)) = {0}) :
    NormedSpace.IsStronglyUniqueBestApprox 2 (Y : Set (Fin n → ℂ)) (fun _ ↦ (1 : ℂ)) 0 := by
  by_cases hn : n = 0
  · subst hn
    rw [NormedSpace.isStronglyUniqueBestApprox_two_iff]
    refine ⟨Y.zero_mem, 1, zero_lt_one, fun y _ ↦ ?_⟩
    have hx0 : (fun _ : Fin 0 ↦ (1 : ℂ)) = 0 := Subsingleton.elim _ _
    have hy0 : y = 0 := Subsingleton.elim _ _
    simp [hx0, hy0]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let x : Fin n → ℂ := fun _ ↦ 1
  let xR : Fin n → ℝ := fun _ ↦ 1
  have hx_eq : ofRealPiLi n xR = x := by ext j; simp [ofRealPiLi, x, xR]
  have hx_norm : ‖x‖ = 1 := by
    rw [Pi.norm_def]
    have hsup : Finset.univ.sup (fun j : Fin n ↦ ‖x j‖₊) = 1 := by
      refine le_antisymm (Finset.sup_le fun j _ ↦ by simp [x]) ?_
      simpa [x] using Finset.le_sup (f := fun j : Fin n ↦ ‖x j‖₊) (Finset.mem_univ ⟨0, hn_pos⟩)
    simp [hsup]
  have hre_sub_le : ∀ y : Fin n → ℂ, ‖xR - fun j ↦ (y j).re‖ ≤ ‖x - y‖ := fun y ↦ by
    rw [Pi.norm_def, Pi.norm_def, NNReal.coe_le_coe]
    refine Finset.sup_mono_fun fun j _ ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    simpa [x, xR, Real.norm_eq_abs] using Complex.abs_re_le_norm ((1 : ℂ) - y j)
  have h0_mem : (0 : Fin n → ℂ) ∈ NormedSpace.metricProjSet (Y : Set (Fin n → ℂ)) x := by
    rw [huniq]; exact Set.mem_singleton 0
  rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le (Set.Nonempty.of_subtype)] at h0_mem
  have huniqR : NormedSpace.metricProjSet (realSlice Y : Set (Fin n → ℝ)) xR = {0} := by
    ext u
    simp only [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le (Set.Nonempty.of_subtype),
      SetLike.mem_coe, mem_realSlice_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨huY, hmin⟩
      have hu_mem : ofRealPiLi n u ∈ NormedSpace.metricProjSet (Y : Set (Fin n → ℂ)) x := by
        rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le (Set.Nonempty.of_subtype)]
        refine ⟨huY, fun y hy ↦ ?_⟩
        calc ‖x - ofRealPiLi n u‖ = ‖xR - u‖ := by
              rw [← hx_eq, ← map_sub, (ofRealPiLi n).norm_map]
          _ ≤ ‖xR - fun j ↦ (y j).re‖ := hmin _ (hY.vecRe_mem hy)
          _ ≤ ‖x - y‖ := hre_sub_le y
      rw [huniq, Set.mem_singleton_iff] at hu_mem
      exact (ofRealPiLi n).injective (hu_mem.trans (map_zero (ofRealPiLi n)).symm)
    · rintro rfl
      refine ⟨Y.zero_mem, fun w hw ↦ ?_⟩
      have h1 : ‖xR - 0‖ = ‖x - 0‖ := by rw [sub_zero, sub_zero, ← hx_eq, (ofRealPiLi n).norm_map]
      have h2 : ‖xR - w‖ = ‖x - ofRealPiLi n w‖ := by
        rw [← hx_eq, ← map_sub, (ofRealPiLi n).norm_map]
      rw [h1, h2]; exact h0_mem.2 (ofRealPiLi n w) hw
  have h1strong := Submodule.isStronglyUniqueBestApprox_one_of_isPolyhedral
    (NormedSpace.isPolyhedral_pi_real (ι := Fin n)) (realSlice Y) huniqR
  rw [NormedSpace.isStronglyUniqueBestApprox_one_iff] at h1strong
  rcases h1strong with ⟨_, r₀, hr₀_pos, hr₀⟩
  let r₁ : ℝ := min r₀ (1 / 2)
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos (by norm_num)
  have hr₁_lt_one : r₁ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hr₁_le : r₁ ≤ r₀ := min_le_left _ _
  have hxR_norm : ‖xR‖ = 1 := by rw [← hx_eq, (ofRealPiLi n).norm_map] at hx_norm; exact hx_norm
  rw [NormedSpace.isStronglyUniqueBestApprox_two_iff]
  refine ⟨Y.zero_mem, min (r₁ ^ 2 / 2) ((1 - r₁) / 2),
    lt_min (by positivity) (by linarith), fun y hy ↦ ?_⟩
  simp only [sub_zero]; rw [hx_norm, one_pow]
  let yR : Fin n → ℝ := fun j ↦ (y j).re
  have hyR_norm : ‖yR‖ = ‖vecRe y‖ := by
    have : ofRealPiLi n yR = vecRe y := rfl
    rw [← this, (ofRealPiLi n).norm_map]
  have hxy_ge_re : 1 + r₁ * ‖vecRe y‖ ≤ ‖x - y‖ := by
    have hstep1 : 1 + r₁ * ‖yR‖ ≤ ‖xR - yR‖ := calc
      1 + r₁ * ‖yR‖ ≤ ‖xR - 0‖ + r₀ * ‖yR - 0‖ := by rw [sub_zero, sub_zero, hxR_norm]; gcongr
      _ ≤ ‖xR - yR‖ := hr₀ yR (hY.vecRe_mem hy)
    rw [hyR_norm] at hstep1; linarith [hre_sub_le y]
  have hxy_sq_ge : 1 + 2 * r₁ * ‖vecRe y‖ + r₁ ^ 2 * ‖vecRe y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := calc
    1 + 2 * r₁ * ‖vecRe y‖ + r₁ ^ 2 * ‖vecRe y‖ ^ 2 = (1 + r₁ * ‖vecRe y‖) ^ 2 := by ring
    _ ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ (by positivity) hxy_ge_re 2
  by_cases hcase : (r₁ / 2) * ‖y‖ ^ 2 ≤ 2 * ‖vecRe y‖ + r₁ * ‖vecRe y‖ ^ 2
  · have hmin_le : min (r₁ ^ 2 / 2) ((1 - r₁) / 2) ≤ r₁ ^ 2 / 2 := min_le_left _ _
    calc 1 + min (r₁ ^ 2 / 2) ((1 - r₁) / 2) * ‖y‖ ^ 2 ≤ 1 + (r₁ ^ 2 / 2) * ‖y‖ ^ 2 := by gcongr
      _ = 1 + r₁ * ((r₁ / 2) * ‖y‖ ^ 2) := by ring
      _ ≤ 1 + r₁ * (2 * ‖vecRe y‖ + r₁ * ‖vecRe y‖ ^ 2) := by gcongr
      _ = 1 + 2 * r₁ * ‖vecRe y‖ + r₁ ^ 2 * ‖vecRe y‖ ^ 2 := by ring
      _ ≤ ‖x - y‖ ^ 2 := hxy_sq_ge
  · push Not at hcase
    have hre_bound1 : 2 * ‖vecRe y‖ ≤ (r₁ / 2) * ‖y‖ ^ 2 := by
      have : 0 ≤ r₁ * ‖vecRe y‖ ^ 2 := by positivity
      linarith
    have hre_bound2 : ‖vecRe y‖ ^ 2 ≤ (1 / 2) * ‖y‖ ^ 2 := by
      have : 0 ≤ 2 * ‖vecRe y‖ := by positivity
      nlinarith
    obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image Finset.univ (fun k : Fin n ↦ ‖y k‖)
      ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    have hy_eq : ‖y‖ = ‖y j‖ := by
      rw [Pi.norm_def]
      have hsup : Finset.univ.sup (fun k : Fin n ↦ ‖y k‖₊) = ‖y j‖₊ := by
        refine le_antisymm (Finset.sup_le fun k _ ↦ ?_)
          (Finset.le_sup (f := fun k : Fin n ↦ ‖y k‖₊) (Finset.mem_univ j))
        exact_mod_cast hj_max k (Finset.mem_univ k)
      simp [hsup]
    let a : ℝ := (y j).re
    let b : ℝ := (y j).im
    have hyj_sq : ‖y‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [hy_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [a, b, sq]
    have ha_le_re : |a| ≤ ‖vecRe y‖ := by
      simpa [a, vecRe_apply] using norm_le_pi_norm (vecRe y) j
    have ha_sq_le : a ^ 2 ≤ (1 / 2) * ‖y‖ ^ 2 := calc
      a ^ 2 = |a| ^ 2 := (sq_abs a).symm
      _ ≤ ‖vecRe y‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg a) ha_le_re 2
      _ ≤ (1 / 2) * ‖y‖ ^ 2 := hre_bound2
    have hb_sq_ge : (1 / 2) * ‖y‖ ^ 2 ≤ b ^ 2 := by linarith [hyj_sq]
    have hxy_j_sq : 1 - 2 * |a| + b ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have hsq1 : ‖(x - y) j‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (x - y) j) 2
      have hsq2 : ‖(x - y) j‖ ^ 2 = (1 - a) ^ 2 + b ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [x, a, b, sq]
      nlinarith [le_abs_self a, sq_nonneg a]
    have hmin_le : min (r₁ ^ 2 / 2) ((1 - r₁) / 2) ≤ (1 - r₁) / 2 := min_le_right _ _
    calc 1 + min (r₁ ^ 2 / 2) ((1 - r₁) / 2) * ‖y‖ ^ 2
        ≤ 1 + ((1 - r₁) / 2) * ‖y‖ ^ 2 := by gcongr
      _ = 1 - (r₁ / 2) * ‖y‖ ^ 2 + (1 / 2) * ‖y‖ ^ 2 := by ring
      _ ≤ 1 - 2 * |a| + b ^ 2 := by linarith
      _ ≤ ‖x - y‖ ^ 2 := hxy_j_sq

/-! ### Theorem `twr2strgeneral`: General $2$-strong uniqueness theorem -/

/-- The set `E(x) = {f ∈ ext(B_{X^*}) : f(x) = ‖x‖}` of norming extreme functionals of `x`. -/
@[expose] def dualExtremeNormingSet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (x : X) :
    Set (StrongDual ℂ X) :=
  {g ∈ (Metric.closedBall (0 : StrongDual ℂ X) 1).extremePoints ℝ | g x = (‖x‖ : ℂ)}

theorem dualExtremeNormingSet_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (x : X) :
    dualExtremeNormingSet x =
      {g ∈ (Metric.closedBall (0 : StrongDual ℂ X) 1).extremePoints ℝ | g x = (‖x‖ : ℂ)} := rfl

@[simp]
theorem mem_dualExtremeNormingSet_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {g : StrongDual ℂ X} :
    g ∈ dualExtremeNormingSet x ↔
      g ∈ (Metric.closedBall (0 : StrongDual ℂ X) 1).extremePoints ℝ ∧ g x = (‖x‖ : ℂ) := Iff.rfl

/-- `|E|(x) = {f ∈ ext(B_{X^*}) : |f(x)| = ‖x‖}` of modulus-norming extreme functionals. -/
@[expose] def dualExtremeAbsNormingSet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : X) : Set (StrongDual ℂ X) :=
  {g ∈ (Metric.closedBall (0 : StrongDual ℂ X) 1).extremePoints ℝ | ‖g x‖ = ‖x‖}

theorem dualExtremeAbsNormingSet_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : X) :
    dualExtremeAbsNormingSet x =
      {g ∈ (Metric.closedBall (0 : StrongDual ℂ X) 1).extremePoints ℝ | ‖g x‖ = ‖x‖} := rfl

@[simp]
theorem mem_dualExtremeAbsNormingSet_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {g : StrongDual ℂ X} :
    g ∈ dualExtremeAbsNormingSet x ↔
      g ∈ (Metric.closedBall (0 : StrongDual ℂ X) 1).extremePoints ℝ ∧ ‖g x‖ = ‖x‖ := Iff.rfl

/-- `M = sup {‖g x‖ : g ∈ ext(B_{X^*}) \ |E|(x)}` (with `0` when the set is empty). -/
@[expose] noncomputable def dualExtremeSubmaxSup {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (x : X) : ℝ :=
  sSup ((fun g : StrongDual ℂ X ↦ ‖g x‖) ''
    ((Metric.closedBall (0 : StrongDual ℂ X) 1).extremePoints ℝ \ dualExtremeAbsNormingSet x))

theorem dualExtremeSubmaxSup_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (x : X) :
    dualExtremeSubmaxSup x =
      sSup ((fun g : StrongDual ℂ X ↦ ‖g x‖) ''
        ((Metric.closedBall (0 : StrongDual ℂ X) 1).extremePoints ℝ \
          dualExtremeAbsNormingSet x)) := rfl

/-- Evaluation map `z ↦ (f_0(z), ..., f_{N-1}(z)) : X →ₗ[ℂ] (Fin N → ℂ)`. -/
@[expose] def evalTuple {N : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : Fin N → StrongDual ℂ X) : X →ₗ[ℂ] (Fin N → ℂ) where
  toFun z j := f j z
  map_add' z₁ z₂ := by ext j; simp
  map_smul' c z := by ext j; simp

theorem evalTuple_def {N : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : Fin N → StrongDual ℂ X) : ⇑(evalTuple f) = fun z j ↦ f j z := rfl

@[simp]
theorem evalTuple_apply {N : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : Fin N → StrongDual ℂ X) (z : X) (j : Fin N) : evalTuple f z j = f j z := rfl

private lemma norm_le_of_forall_mem_extremePoints_dual_closedBall
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (w : X) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ g ∈ (Metric.closedBall (0 : StrongDual ℂ X) 1).extremePoints ℝ, ‖g w‖ ≤ C) :
    ‖w‖ ≤ C := by
  by_cases hw : w = 0
  · simpa [hw] using hC
  obtain ⟨φ, hφ_norm, hφ_w⟩ := exists_dual_vector ℂ w (norm_ne_zero_iff.mpr hw)
  let Bw : Set (WeakDual ℂ X) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ X) 1
  have hBw_comp : IsCompact Bw := WeakDual.isCompact_closedBall 0 1
  have hBw_conv : Convex ℝ Bw := fun ψ₁ hψ₁ ψ₂ hψ₂ a b ha hb hab ↦ by
    simp only [Bw, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hψ₁ hψ₂ ⊢
    have hlin : WeakDual.toStrongDual (a • ψ₁ + b • ψ₂) =
        (a : ℂ) • WeakDual.toStrongDual ψ₁ + (b : ℂ) • WeakDual.toStrongDual ψ₂ := by
      ext y; rfl
    rw [hlin]
    calc ‖(a : ℂ) • WeakDual.toStrongDual ψ₁ + (b : ℂ) • WeakDual.toStrongDual ψ₂‖
        ≤ ‖(a : ℂ) • WeakDual.toStrongDual ψ₁‖ + ‖(b : ℂ) • WeakDual.toStrongDual ψ₂‖ :=
          norm_add_le _ _
      _ = a * ‖WeakDual.toStrongDual ψ₁‖ + b * ‖WeakDual.toStrongDual ψ₂‖ := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith
  have hKM : closure (convexHull ℝ (Bw.extremePoints ℝ)) = Bw := by
    let : IsScalarTower ℝ ℂ (WeakDual ℂ X) :=
      IsScalarTower.of_algebraMap_smul fun r ψ ↦ by
        exact WeakDual.toStrongDual.injective (by ext y; rfl)
    let : LocallyConvexSpace ℝ (WeakDual ℂ X) :=
      WeakBilin.locallyConvexSpace (B := topDualPairing ℂ X)
    exact closure_convexHull_extremePoints hBw_comp hBw_conv
  let S : Set (WeakDual ℂ X) := {ψ : WeakDual ℂ X | ‖ψ w‖ ≤ C}
  have hS_closed : IsClosed S := isClosed_le (WeakDual.eval_continuous w).norm continuous_const
  have hS_conv : Convex ℝ S := fun ψ₁ hψ₁ ψ₂ hψ₂ a b ha hb hab ↦ by
    simp only [S, Set.mem_ofPred_eq] at hψ₁ hψ₂ ⊢
    change ‖a • ψ₁ w + b • ψ₂ w‖ ≤ C
    calc ‖a • ψ₁ w + b • ψ₂ w‖ ≤ ‖a • ψ₁ w‖ + ‖b • ψ₂ w‖ := norm_add_le _ _
      _ = a * ‖ψ₁ w‖ + b * ‖ψ₂ w‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * C + b * C := by gcongr
      _ = C := by nlinarith
  have hext_sub : Bw.extremePoints ℝ ⊆ S := fun ψ hψ ↦ by
    have hψ_strong : WeakDual.toStrongDual ψ ∈
        (Metric.closedBall (0 : StrongDual ℂ X) 1).extremePoints ℝ := by
      rw [mem_extremePoints_iff_left] at hψ ⊢
      refine ⟨hψ.1, fun g₁ hg₁ g₂ hg₂ hopen ↦ ?_⟩
      let ψ₁ : WeakDual ℂ X := g₁.toWeakDual
      let ψ₂ : WeakDual ℂ X := g₂.toWeakDual
      have hψ₁_mem : ψ₁ ∈ Bw := by
        change WeakDual.toStrongDual ψ₁ ∈ Metric.closedBall (0 : StrongDual ℂ X) 1
        rw [StrongDual.toStrongDual_toWeakDual]; exact hg₁
      have hψ₂_mem : ψ₂ ∈ Bw := by
        change WeakDual.toStrongDual ψ₂ ∈ Metric.closedBall (0 : StrongDual ℂ X) 1
        rw [StrongDual.toStrongDual_toWeakDual]; exact hg₂
      have hopen' : ψ ∈ openSegment ℝ ψ₁ ψ₂ := by
        rcases hopen with ⟨a, b, ha, hb, hab, hcomb⟩
        refine ⟨a, b, ha, hb, hab, WeakDual.toStrongDual.injective ?_⟩
        have hlin : WeakDual.toStrongDual (a • ψ₁ + b • ψ₂) = a • g₁ + b • g₂ := by ext y; rfl
        rw [hlin]; exact hcomb
      have hpair := hψ.2 ψ₁ hψ₁_mem ψ₂ hψ₂_mem hopen'
      calc g₁ = WeakDual.toStrongDual ψ₁ := (StrongDual.toStrongDual_toWeakDual g₁).symm
        _ = WeakDual.toStrongDual ψ := congrArg WeakDual.toStrongDual hpair
    simpa [S, WeakDual.toStrongDual_apply] using h (WeakDual.toStrongDual ψ) hψ_strong
  have hBw_sub_S : Bw ⊆ S := by
    rw [← hKM]; exact hS_closed.closure_subset_iff.mpr (convexHull_min hext_sub hS_conv)
  have hφ_in_Bw : φ.toWeakDual ∈ Bw := by
    simp [Bw, StrongDual.toStrongDual_toWeakDual, hφ_norm]
  have hφ_in_S := hBw_sub_S hφ_in_Bw
  have hφ_val : ‖φ.toWeakDual w‖ = ‖w‖ := by change ‖φ w‖ = ‖w‖; rw [hφ_w]; simp
  change ‖φ.toWeakDual w‖ ≤ C at hφ_in_S; linarith

private noncomputable def unitSmulDualIsometry {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (ζ : ℂ) (hζ : ‖ζ‖ = 1) : StrongDual ℂ X ≃ₗᵢ[ℝ] StrongDual ℂ X where
  toFun g := ζ • g
  map_add' g₁ g₂ := smul_add ζ g₁ g₂
  map_smul' r g := by
    ext y; simp only [RingHom.id_apply, smul_apply, smul_eq_mul]
    rw [← algebraMap_smul ℂ r]; simp [mul_left_comm]
  invFun g := ζ⁻¹ • g
  left_inv g := by
    ext y; have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
    simp only [smul_apply, smul_eq_mul]; rw [← mul_assoc, inv_mul_cancel₀ hζ0, one_mul]
  right_inv g := by
    ext y; have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
    simp only [smul_apply, smul_eq_mul]; rw [← mul_assoc, mul_inv_cancel₀ hζ0, one_mul]
  norm_map' g := by change ‖ζ • g‖ = ‖g‖; rw [norm_smul, hζ, one_mul]

private lemma unitSmulDualIsometry_mem_extremePoints {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {ζ : ℂ} (hζ : ‖ζ‖ = 1) {g : StrongDual ℂ X}
    (hg : g ∈ (Metric.closedBall (0 : StrongDual ℂ X) 1).extremePoints ℝ) :
    unitSmulDualIsometry ζ hζ g ∈
      (Metric.closedBall (0 : StrongDual ℂ X) 1).extremePoints ℝ := by
  let e : StrongDual ℂ X ≃ₗᵢ[ℝ] StrongDual ℂ X := unitSmulDualIsometry (X := X) ζ hζ
  have himg : e.toLinearEquiv '' Metric.closedBall (0 : StrongDual ℂ X) 1 =
      Metric.closedBall (0 : StrongDual ℂ X) 1 := by
    ext φ; simp only [Set.mem_image, LinearIsometryEquiv.coe_toLinearEquiv, mem_closedBall_zero_iff]
    refine ⟨fun ⟨ψ, hψ, h⟩ ↦ ?_, fun hφ ↦ ⟨e.symm φ, ?_, e.apply_symm_apply φ⟩⟩
    · rw [← h]; change ‖e ψ‖ ≤ 1; rwa [e.norm_map]
    · change ‖e.symm φ‖ ≤ 1; rwa [e.symm.norm_map]
  rw [← himg, ← image_extremePoints e.toLinearEquiv (Metric.closedBall (0 : StrongDual ℂ X) 1)]
  exact ⟨g, hg, rfl⟩

private lemma mem_dualExtremeAbsNormingSet_iff_exists_unit_smul
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X} (hx : ‖x‖ ≠ 0)
    {g : StrongDual ℂ X} :
    g ∈ dualExtremeAbsNormingSet x ↔
      ∃ (ζ : ℂ) (g₀ : StrongDual ℂ X), ‖ζ‖ = 1 ∧ g₀ ∈ dualExtremeNormingSet x ∧ g = ζ • g₀ := by
  constructor
  · rintro ⟨hg_ext, hgx⟩
    have hgx0 : g x ≠ 0 := norm_ne_zero_iff.mp (by rw [hgx]; exact hx)
    let ζ : ℂ := g x / (‖x‖ : ℂ)
    have hζ : ‖ζ‖ = 1 := by rw [norm_div, hgx, Complex.norm_real, norm_norm, div_self hx]
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
    let g₀ : StrongDual ℂ X := ζ⁻¹ • g
    have hg₀_ext : g₀ ∈ (Metric.closedBall (0 : StrongDual ℂ X) 1).extremePoints ℝ :=
      unitSmulDualIsometry_mem_extremePoints (ζ := ζ⁻¹) (by rw [norm_inv, hζ, inv_one]) hg_ext
    have hg₀_x : g₀ x = (‖x‖ : ℂ) := by
      change (ζ⁻¹ • g) x = (‖x‖ : ℂ); rw [smul_apply, smul_eq_mul]; dsimp [ζ]
      field_simp [hgx0, hx]
    refine ⟨ζ, g₀, hζ, ⟨hg₀_ext, hg₀_x⟩, ?_⟩
    dsimp [g₀]; rw [smul_smul, mul_inv_cancel₀ hζ0, one_smul]
  · rintro ⟨ζ, g₀, hζ, ⟨hg₀_ext, hg₀_x⟩, rfl⟩
    refine ⟨unitSmulDualIsometry_mem_extremePoints hζ hg₀_ext, ?_⟩
    rw [smul_apply, smul_eq_mul, norm_mul, hζ, one_mul, hg₀_x, Complex.norm_real, norm_norm]

private lemma norm_sub_le_of_dualExtremeNormingSet
    {N : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x u : X} (hx : ‖x‖ ≠ 0) {f : Fin N → StrongDual ℂ X}
    (hf_range : Set.range f = dualExtremeNormingSet x)
    {M : ℝ} (houtside : ∀ g ∈ (Metric.closedBall (0 : StrongDual ℂ X) 1).extremePoints ℝ,
      g ∉ dualExtremeAbsNormingSet x → ‖g x‖ ≤ M)
    (α : ℂ) (hE : ∀ j : Fin N, ‖f j (α • x - u)‖ ≤ ‖x‖)
    (hM_bound : ‖α‖ * M + ‖u‖ ≤ ‖x‖) : ‖α • x - u‖ ≤ ‖x‖ := by
  refine norm_le_of_forall_mem_extremePoints_dual_closedBall _ (norm_nonneg x) fun g hg_ext ↦ ?_
  by_cases hg_abs : g ∈ dualExtremeAbsNormingSet x
  · obtain ⟨ζ, g₀, hζ, hg₀, rfl⟩ :=
      (mem_dualExtremeAbsNormingSet_iff_exists_unit_smul hx).mp hg_abs
    rw [hf_range.symm] at hg₀; rcases hg₀ with ⟨j, rfl⟩
    simpa [smul_apply, smul_eq_mul, norm_mul, hζ] using hE j
  · have hg_ball : ‖g‖ ≤ 1 := by simpa using extremePoints_subset hg_ext
    calc ‖g (α • x - u)‖ = ‖α * g x - g u‖ := by simp [map_sub, map_smul, smul_eq_mul]
      _ ≤ ‖α * g x‖ + ‖g u‖ := norm_sub_le _ _
      _ ≤ ‖α‖ * M + ‖g‖ * ‖u‖ := by
          rw [norm_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (houtside g hg_ext hg_abs) (norm_nonneg α))
            (g.le_opNorm u)
      _ ≤ ‖α‖ * M + 1 * ‖u‖ := by gcongr
      _ ≤ ‖x‖ := by linarith

/-- Theorem `twr2strgeneral` (`2StrongUniquenessJATSource.tex`, Theorem `twr2strgeneral`): if
`Y` is a finite-dimensional subspace of a complex normed space `X`, `0` is the unique best
approximation in `Y` to `x ∈ X \ Y`, `E(x) = {f_0, ..., f_{N-1}}` is finite,
`F(Y ⊔ ℂx) ⊆ ℂ^N` is a real subspace, and
`M = sup_{f ∈ ext(B_{X^*}) \ |E|(x)} |f(x)| < ‖x‖`, then `0` is a `2`-strongly unique best
approximation to `x` in `Y`. -/
theorem twr2strgeneral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (Y : Submodule ℂ X) [FiniteDimensional ℂ Y] {x : X} (hxY : x ∉ Y)
    (huniq : NormedSpace.metricProjSet (Y : Set X) x = {0}) {N : ℕ}
    (f : Fin N → StrongDual ℂ X)
    (hf_range : Set.range f = dualExtremeNormingSet x)
    (hFZ : IsRealSubspace ((Y ⊔ Submodule.span ℂ {x}).map (evalTuple f)))
    (hM : dualExtremeSubmaxSup x < ‖x‖) :
    NormedSpace.IsStronglyUniqueBestApprox 2 (Y : Set X) x 0 := by
  have hx0 : x ≠ 0 := fun h ↦ hxY (h ▸ Y.zero_mem)
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hx_norm_ne : ‖x‖ ≠ 0 := hx_norm_pos.ne'
  let M : ℝ := dualExtremeSubmaxSup x
  have hM_nonneg : 0 ≤ M := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
  have hbdd : BddAbove ((fun g : StrongDual ℂ X ↦ ‖g x‖) ''
      ((Metric.closedBall (0 : StrongDual ℂ X) 1).extremePoints ℝ \
        dualExtremeAbsNormingSet x)) := by
    refine ⟨‖x‖, ?_⟩
    rintro _ ⟨g, ⟨hg_ext, _⟩, rfl⟩
    have hg_ball : ‖g‖ ≤ 1 := by simpa using extremePoints_subset hg_ext
    calc ‖g x‖ ≤ ‖g‖ * ‖x‖ := g.le_opNorm x
      _ ≤ 1 * ‖x‖ := by gcongr
      _ = ‖x‖ := one_mul _
  have houtside_le_M : ∀ g ∈ (Metric.closedBall (0 : StrongDual ℂ X) 1).extremePoints ℝ,
      g ∉ dualExtremeAbsNormingSet x → ‖g x‖ ≤ M := fun g hg_ext hg_not ↦
    le_csSup hbdd (Set.mem_image_of_mem _ ⟨hg_ext, hg_not⟩)
  have hN_ne : N ≠ 0 := by
    intro hN0; subst hN0
    have hE_empty : dualExtremeNormingSet x = ∅ := hf_range ▸ Set.range_eq_empty _
    have habs_empty : dualExtremeAbsNormingSet x = ∅ := by
      ext g; simp only [Set.mem_empty_iff_false, iff_false]; intro hg
      obtain ⟨_, g₀, _, hg₀, _⟩ :=
        (mem_dualExtremeAbsNormingSet_iff_exists_unit_smul hx_norm_ne).mp hg
      rw [hE_empty] at hg₀; exact hg₀
    have hnorm_le : ‖x‖ ≤ M :=
      norm_le_of_forall_mem_extremePoints_dual_closedBall x hM_nonneg fun g hg_ext ↦
        houtside_le_M g hg_ext (by simp [habs_empty])
    linarith
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN_ne⟩⟩
  have hfj_mem : ∀ j : Fin N, f j ∈ dualExtremeNormingSet x := fun j ↦
    hf_range ▸ Set.mem_range_self j
  have hfj_x : ∀ j : Fin N, f j x = (‖x‖ : ℂ) := fun j ↦ (hfj_mem j).2
  have hfj_norm_le : ∀ j : Fin N, ‖f j‖ ≤ 1 := fun j ↦ by
    simpa using extremePoints_subset (hfj_mem j).1
  have h0_proj : ∀ y ∈ Y, ‖x‖ ≤ ‖x - y‖ := by
    have h0_mem : (0 : X) ∈ NormedSpace.metricProjSet (Y : Set X) x := by
      rw [huniq]; exact Set.mem_singleton 0
    rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le (Set.Nonempty.of_subtype)] at h0_mem
    intro y hy; simpa using h0_mem.2 y hy
  let Z : Submodule ℂ X := Y ⊔ Submodule.span ℂ {x}
  have hinjZ : ∀ z ∈ Z, evalTuple f z = 0 → z = 0 := by
    intro z hz hfz; rw [Submodule.mem_sup] at hz
    rcases hz with ⟨y₀, hy₀, w, hw, rfl⟩; rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨a, rfl⟩
    by_cases hy₀_zero : y₀ = 0
    · subst hy₀_zero; rw [zero_add] at hfz ⊢
      have h0 : f ⟨0, Nat.pos_of_ne_zero hN_ne⟩ (a • x) = 0 := congrFun hfz _
      rw [map_smul, smul_eq_mul, hfj_x] at h0
      rcases mul_eq_zero.mp h0 with rfl | hxC
      · simp
      · exact absurd (Complex.ofReal_eq_zero.mp hxC) hx_norm_ne
    · exfalso
      let δ : ℝ := (‖x‖ - M) / (2 * (‖a‖ * M + ‖y₀‖ + 1))
      have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
      have hδ_mul : δ * (‖a‖ * M + ‖y₀‖ + 1) = (‖x‖ - M) / 2 := by
        have hden : ‖a‖ * M + ‖y₀‖ + 1 ≠ 0 := by positivity
        dsimp [δ]; field_simp [hden]
      obtain ⟨t, ht_le_δ, h1at_gt⟩ : ∃ t : ℂ, ‖t‖ ≤ δ ∧ 1 < ‖(1 : ℂ) - a * t‖ := by
        by_cases ha0 : a = 0
        · exfalso
          have hbound : ‖x - (δ : ℂ) • y₀‖ ≤ ‖x‖ := by
            conv_lhs => rw [← one_smul ℂ x]
            refine norm_sub_le_of_dualExtremeNormingSet hx_norm_ne hf_range houtside_le_M 1
              (fun j ↦ ?_) ?_
            · have hfj_y₀ : f j y₀ = 0 := by simpa [ha0] using congrFun hfz j
              simp [one_smul, hfj_x j, hfj_y₀, Complex.norm_real]
            · rw [norm_one, one_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
              have : δ * ‖y₀‖ ≤ δ * (‖a‖ * M + ‖y₀‖ + 1) := by
                gcongr; linarith [mul_nonneg (norm_nonneg a) hM_nonneg]
              linarith
          have hmem : (δ : ℂ) • y₀ ∈ NormedSpace.metricProjSet (Y : Set X) x := by
            rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le (Set.Nonempty.of_subtype)]
            exact ⟨Y.smul_mem _ hy₀, fun y hy ↦ le_trans hbound (h0_proj y hy)⟩
          rw [huniq, Set.mem_singleton_iff] at hmem
          exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hδ_pos.ne') hy₀_zero hmem
        · let t : ℂ := -((δ : ℂ) * star a / (‖a‖ : ℂ))
          have ha_norm_ne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
          have ht_norm : ‖t‖ = δ := by
            simp [t, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le, ha_norm_ne]
          have hat : a * t = -((δ * ‖a‖ : ℝ) : ℂ) := by
            dsimp [t]
            have hmul : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            calc a * -((δ : ℂ) * star a / (‖a‖ : ℂ))
                = -((δ : ℂ) * (a * star a) / (‖a‖ : ℂ)) := by ring
              _ = -((δ : ℂ) * ((‖a‖ ^ 2 : ℝ) : ℂ) / (‖a‖ : ℂ)) := by rw [hmul]
              _ = -((δ * ‖a‖ : ℝ) : ℂ) := by push_cast; field_simp [ha_norm_ne]
          refine ⟨t, ht_norm.le, ?_⟩
          rw [hat, sub_neg_eq_add]
          have hreal : (1 : ℂ) + ((δ * ‖a‖ : ℝ) : ℂ) = ((1 + δ * ‖a‖ : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          linarith [mul_pos hδ_pos (norm_pos_iff.mpr ha0)]
      let α : ℂ := (1 : ℂ) - a * t
      have hα_ne : α ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hdecomp : x - t • (y₀ + a • x) = α • x - t • y₀ := by
        dsimp [α]; rw [smul_add, smul_smul, sub_smul, one_smul, mul_comm a t]; abel
      have hxtz_le : ‖α • x - t • y₀‖ ≤ ‖x‖ := by
        refine norm_sub_le_of_dualExtremeNormingSet hx_norm_ne hf_range houtside_le_M α
          (fun j ↦ ?_) ?_
        · have hfj_z : f j (y₀ + a • x) = 0 := congrFun hfz j
          rw [← hdecomp, map_sub, map_smul, smul_eq_mul, hfj_z, mul_zero, sub_zero,
            hfj_x j, Complex.norm_real, norm_norm]
        · have hα_le : ‖α‖ ≤ 1 + ‖a‖ * ‖t‖ := calc
            ‖(1 : ℂ) - a * t‖ ≤ ‖(1 : ℂ)‖ + ‖a * t‖ := norm_sub_le _ _
            _ = 1 + ‖a‖ * ‖t‖ := by rw [norm_one, norm_mul]
          have h1 : ‖α‖ * M + ‖t • y₀‖ ≤ M + ‖t‖ * (‖a‖ * M + ‖y₀‖) := by
            rw [norm_smul]; nlinarith [norm_nonneg t, norm_nonneg y₀]
          have h2 : ‖t‖ * (‖a‖ * M + ‖y₀‖) ≤ δ * (‖a‖ * M + ‖y₀‖ + 1) :=
            mul_le_mul ht_le_δ (by linarith) (by positivity) hδ_pos.le
          linarith
      have hscaled : ‖x - (α⁻¹ * t) • y₀‖ < ‖x‖ := by
        have h1 : α • (x - (α⁻¹ * t) • y₀) = α • x - t • y₀ := by
          rw [smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul]
        have h3 : ‖α‖ * ‖x - (α⁻¹ * t) • y₀‖ < ‖α‖ * ‖x‖ := calc
          ‖α‖ * ‖x - (α⁻¹ * t) • y₀‖ = ‖α • x - t • y₀‖ := by rw [← norm_smul, h1]
          _ ≤ ‖x‖ := hxtz_le
          _ = 1 * ‖x‖ := (one_mul _).symm
          _ < ‖α‖ * ‖x‖ := mul_lt_mul_of_pos_right h1at_gt hx_norm_pos
        exact lt_of_mul_lt_mul_left h3 (norm_nonneg α)
      linarith [h0_proj ((α⁻¹ * t) • y₀) (Y.smul_mem _ hy₀)]
  have hfx_norm : ‖evalTuple f x‖ = ‖x‖ := by
    rw [Pi.norm_def]
    have hsup : Finset.univ.sup (fun j : Fin N ↦ ‖evalTuple f x j‖₊) = ‖x‖₊ := by
      refine le_antisymm (Finset.sup_le fun j _ ↦ by simp [hfj_x j]) ?_
      simpa [hfj_x] using Finset.le_sup (f := fun j : Fin N ↦ ‖evalTuple f x j‖₊)
        (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hN_ne⟩)
    rw [hsup, coe_nnNorm]
  have hno_close : ∀ y ∈ Y, y ≠ 0 → ‖x‖ < ‖evalTuple f x - evalTuple f y‖ := by
    intro y hy hy0; by_contra hle; push Not at hle
    let t : ℝ := min 1 ((‖x‖ - M) / (2 * (‖y‖ + 1)))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_M : t ≤ (‖x‖ - M) / (2 * (‖y‖ + 1)) := min_le_right _ _
    have hty_le : ‖x - (t : ℂ) • y‖ ≤ ‖x‖ := by
      conv_lhs => rw [← one_smul ℂ x]
      refine norm_sub_le_of_dualExtremeNormingSet hx_norm_ne hf_range houtside_le_M 1
        (fun j ↦ ?_) ?_
      · have hfj_xy : ‖f j x - f j y‖ ≤ ‖x‖ := by
          simpa using le_trans (norm_le_pi_norm (evalTuple f x - evalTuple f y) j) hle
        have hdecomp : f j ((1 : ℂ) • x - (t : ℂ) • y) =
            ((1 - t : ℝ) : ℂ) * f j x + (t : ℂ) * (f j x - f j y) := by
          simp only [one_smul, map_sub, map_smul, smul_eq_mul]; push_cast; ring
        calc ‖f j ((1 : ℂ) • x - (t : ℂ) • y)‖
            ≤ ‖((1 - t : ℝ) : ℂ) * f j x‖ + ‖(t : ℂ) * (f j x - f j y)‖ := by
              rw [hdecomp]; exact norm_add_le _ _
          _ = (1 - t) * ‖x‖ + t * ‖f j x - f j y‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht_pos.le,
                hfj_x j, Complex.norm_real, norm_norm]
          _ ≤ (1 - t) * ‖x‖ + t * ‖x‖ := by gcongr
          _ = ‖x‖ := by ring
      · rw [norm_one, one_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        have hmul : t * (‖y‖ + 1) ≤ (‖x‖ - M) / 2 := calc
          t * (‖y‖ + 1) ≤ ((‖x‖ - M) / (2 * (‖y‖ + 1))) * (‖y‖ + 1) := by gcongr
          _ = (‖x‖ - M) / 2 := by
              have hden : ‖y‖ + 1 ≠ 0 := by positivity
              field_simp [hden]
        linarith
    have hty_mem : (t : ℂ) • y ∈ NormedSpace.metricProjSet (Y : Set X) x := by
      rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le (Set.Nonempty.of_subtype)]
      exact ⟨Y.smul_mem _ hy, fun y' hy' ↦ le_trans hty_le (h0_proj y' hy')⟩
    rw [huniq, Set.mem_singleton_iff] at hty_mem
    exact smul_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne') hy0 hty_mem
  let FY : Submodule ℂ (Fin N → ℂ) := Y.map (evalTuple f)
  let c₀ : ℂ := ((‖x‖⁻¹ : ℝ) : ℂ)
  have hc₀_norm : ‖c₀‖ = ‖x‖⁻¹ := by simp [c₀]
  let x₁ : Fin N → ℂ := fun _ ↦ 1
  have hfx₁ : c₀ • evalTuple f x = x₁ := by
    ext j; simp only [Pi.smul_apply, evalTuple_apply, hfj_x j, smul_eq_mul, x₁, c₀]
    push_cast; field_simp [hx_norm_ne]
  have hx₁_norm : ‖x₁‖ = 1 := by
    rw [Pi.norm_def]
    have hsup : Finset.univ.sup (fun j : Fin N ↦ ‖x₁ j‖₊) = 1 := by
      refine le_antisymm (Finset.sup_le fun j _ ↦ by simp [x₁]) ?_
      have h0 := Finset.le_sup (f := fun j : Fin N ↦ ‖x₁ j‖₊)
        (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hN_ne⟩)
      exact (by simp [x₁] : (1 : NNReal) = ‖x₁ ⟨0, Nat.pos_of_ne_zero hN_ne⟩‖₊).trans_le h0
    rw [hsup, NNReal.coe_one]
  let Y₀ : Submodule ℂ (Fin N → ℂ) := FY.map (c₀ • LinearMap.id)
  have huniq_Y₀ : NormedSpace.metricProjSet (Y₀ : Set (Fin N → ℂ)) x₁ = {0} := by
    ext w
    simp only [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le (Set.Nonempty.of_subtype),
      SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨u, ⟨y, hy, rfl⟩, rfl⟩, hmin⟩
      by_cases hy0 : y = 0
      · simp [hy0]
      · exfalso
        have hle0 := hmin 0 ⟨0, ⟨0, Y.zero_mem, map_zero _⟩, by simp⟩
        change ‖x₁ - c₀ • evalTuple f y‖ ≤ ‖x₁ - 0‖ at hle0
        rw [sub_zero, ← hfx₁, ← smul_sub, norm_smul, norm_smul, hc₀_norm, hfx_norm] at hle0
        have := mul_lt_mul_of_pos_left (hno_close y hy hy0) (inv_pos.mpr hx_norm_pos)
        linarith
    · rintro rfl
      refine ⟨⟨0, ⟨0, Y.zero_mem, map_zero _⟩, by simp⟩, ?_⟩
      rintro _ ⟨u, ⟨y, hy, rfl⟩, rfl⟩
      by_cases hy0 : y = 0
      · subst hy0; simp
      · change ‖x₁ - 0‖ ≤ ‖x₁ - c₀ • evalTuple f y‖
        rw [sub_zero, ← hfx₁, ← smul_sub, norm_smul, norm_smul, hc₀_norm, hfx_norm]
        exact mul_le_mul_of_nonneg_left (hno_close y hy hy0).le (inv_nonneg.mpr hx_norm_pos.le)
  have hY₀_real : IsRealSubspace Y₀ := by
    refine (realcond_one_iff_three Y₀).mpr fun w hw ↦ ?_
    have hw_FZ : w ∈ Z.map (evalTuple f) := by
      rcases hw with ⟨u, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨c₀ • y, Submodule.mem_sup_left (Y.smul_mem c₀ hy), by simp [map_smul]⟩
    rcases hFZ.vecRe_mem hw_FZ with ⟨z, hz, hfz_eq⟩
    change z ∈ Y ⊔ Submodule.span ℂ {x} at hz; rw [Submodule.mem_sup] at hz
    rcases hz with ⟨y₁, hy₁, s, hs, rfl⟩; rw [Submodule.mem_span_singleton] at hs
    rcases hs with ⟨a, rfl⟩
    have h0_mem : (0 : Fin N → ℂ) ∈ NormedSpace.metricProjSet (Y₀ : Set (Fin N → ℂ)) x₁ := by
      rw [huniq_Y₀]; exact Set.mem_singleton 0
    obtain ⟨g, hg_norm, hg_ann, hg_x₁⟩ :=
      (Submodule.mem_metricProjSet_iff_exists_norm_le_one Y₀ x₁ Y₀.zero_mem).mp h0_mem
    simp only [sub_zero, hx₁_norm] at hg_x₁
    have hg_coord_real : ∀ j : Fin N, (g (Pi.single j 1)).im = 0 := by
      have hsum_single : ∑ j : Fin N, g (Pi.single j 1) = 1 := by
        rw [← map_sum]
        have hx₁_sum : (∑ j : Fin N, Pi.single j (1 : ℂ)) = x₁ := by ext k; simp [x₁]
        simp [hx₁_sum, hg_x₁]
      have hsum_abs_le : ∑ j : Fin N, ‖g (Pi.single j 1)‖ ≤ 1 := by
        let u : Fin N → ℂ := fun j ↦
          if g (Pi.single j 1) = 0 then 0
          else star (g (Pi.single j 1)) / (‖g (Pi.single j 1)‖ : ℂ)
        have hu_norm : ‖u‖ ≤ 1 := by
          rw [Pi.norm_def, NNReal.coe_le_one]
          refine Finset.sup_le fun j _ ↦ ?_
          dsimp [u]; split_ifs with h0
          · simp
          · rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
            simp [Complex.norm_real, norm_ne_zero_iff.mpr h0]
        have hgu : g u = ((∑ j : Fin N, ‖g (Pi.single j 1)‖ : ℝ) : ℂ) := by
          have hu_eq : u = ∑ j : Fin N, u j • Pi.single j (1 : ℂ) := by
            ext k; simp [Pi.single_apply]
          rw [hu_eq, map_sum]; push_cast
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, smul_eq_mul]; dsimp [u]; split_ifs with h0
          · simp [h0]
          · rw [div_mul_eq_mul_div, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj,
              Complex.normSq_eq_norm_sq]
            push_cast; field_simp [norm_ne_zero_iff.mpr h0]
        calc ∑ j : Fin N, ‖g (Pi.single j 1)‖ = ‖g u‖ := by
              rw [hgu, Complex.norm_real,
                Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)]
          _ ≤ ‖g‖ * ‖u‖ := g.le_opNorm u
          _ ≤ 1 * 1 := by gcongr
          _ = 1 := one_mul 1
      have hre_eq_norm : ∀ j : Fin N, (g (Pi.single j 1)).re = ‖g (Pi.single j 1)‖ := by
        by_contra hnot; push Not at hnot; rcases hnot with ⟨j₀, hj₀⟩
        have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ Complex.re_le_norm (g (Pi.single j 1)))
          ⟨j₀, Finset.mem_univ j₀, lt_of_le_of_ne (Complex.re_le_norm _) hj₀⟩
        have hre_sum : ∑ j : Fin N, (g (Pi.single j 1)).re = 1 := by
          simpa [Complex.re_sum] using congrArg Complex.re hsum_single
        linarith
      intro j
      have hsq := Complex.normSq_eq_norm_sq (g (Pi.single j 1))
      rw [Complex.normSq_apply, hre_eq_norm j] at hsq; nlinarith
    have hg_vecRe : g (vecRe w) = ((g w).re : ℂ) := by
      have hw_sum : w = ∑ j : Fin N, w j • Pi.single j (1 : ℂ) := by
        ext k; simp [Pi.single_apply]
      have hrew_sum : vecRe w = ∑ j : Fin N, ((w j).re : ℂ) • Pi.single j (1 : ℂ) := by
        ext k; simp [Pi.single_apply]
      have hgw : g w = ∑ j : Fin N, w j * g (Pi.single j 1) := by
        conv_lhs => rw [hw_sum]; simp [map_sum]
      have hgre : g (vecRe w) = ∑ j : Fin N, ((w j).re : ℂ) * g (Pi.single j 1) := by
        conv_lhs => rw [hrew_sum]; simp [map_sum]
      rw [hgre, hgw]; apply Complex.ext
      · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          sub_zero, hg_coord_real, mul_zero]
      · simp [Complex.im_sum, Complex.mul_im, hg_coord_real]
    have hc₀_mul : c₀ * ((‖x‖ : ℝ) : ℂ) = 1 := by
      dsimp [c₀]; push_cast; field_simp [hx_norm_ne]
    have hy₁_Y₀ : evalTuple f y₁ ∈ Y₀ := by
      refine ⟨((‖x‖ : ℝ) : ℂ) • evalTuple f y₁,
        ⟨((‖x‖ : ℝ) : ℂ) • y₁, Y.smul_mem _ hy₁, map_smul _ _ _⟩, ?_⟩
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, hc₀_mul, one_smul]
    have ha_zero : a = 0 := by
      have h1 : g (vecRe w) = g (evalTuple f y₁ + (a * ‖x‖) • x₁) := by
        rw [← hfz_eq, map_add, map_smul]; congr 1; ext j; simp [x₁, hfj_x j, smul_eq_mul]
      rw [hg_vecRe, hg_ann w (SetLike.mem_coe.mpr hw), Complex.zero_re, Complex.ofReal_zero,
        map_add, hg_ann _ (SetLike.mem_coe.mpr hy₁_Y₀), zero_add, map_smul, hg_x₁,
        smul_eq_mul] at h1
      simp at h1; exact h1.resolve_right hx0
    rw [← hfz_eq, ha_zero, zero_smul, add_zero]; exact hy₁_Y₀
  have h2strong_Y₀ := lem1 Y₀ hY₀_real huniq_Y₀
  rw [NormedSpace.isStronglyUniqueBestApprox_two_iff] at h2strong_Y₀
  rcases h2strong_Y₀ with ⟨_, r₀, hr₀_pos, hr₀⟩
  let TY : Y →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun y ↦ evalTuple f y.1,
      map_add' := fun _ _ ↦ by simp,
      map_smul' := fun _ _ ↦ by simp }
  have hTY_inj : Function.Injective TY := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy; rw [LinearMap.mem_ker] at hy; rw [Submodule.mem_bot]
    exact Subtype.ext (hinjZ y.1 (Submodule.mem_sup_left y.2) hy)
  let eTY : Y ≃ₗ[ℂ] LinearMap.range TY := LinearEquiv.ofInjective TY hTY_inj
  let C_inv : ℝ := ‖eTY.symm.toContinuousLinearMap‖
  let c_norm : ℝ := 1 / (C_inv + 1)
  have hc_norm_pos : 0 < c_norm := by positivity
  have hc_norm_bound : ∀ y ∈ Y, c_norm * ‖y‖ ≤ ‖evalTuple f y‖ := fun y hy ↦ by
    let ty : LinearMap.range TY := ⟨evalTuple f y, ⟨⟨y, hy⟩, rfl⟩⟩
    have hy_eq : eTY.symm ty = ⟨y, hy⟩ := LinearEquiv.symm_apply_apply eTY ⟨y, hy⟩
    have hnorm_le : ‖y‖ ≤ C_inv * ‖evalTuple f y‖ := by
      have h1 : ‖(⟨y, hy⟩ : Y)‖ = ‖eTY.symm.toContinuousLinearMap ty‖ := by simp [hy_eq]
      change ‖y‖ = ‖eTY.symm.toContinuousLinearMap ty‖ at h1
      calc ‖y‖ = ‖eTY.symm.toContinuousLinearMap ty‖ := h1
        _ ≤ C_inv * ‖ty‖ := eTY.symm.toContinuousLinearMap.le_opNorm ty
        _ = C_inv * ‖evalTuple f y‖ := rfl
    dsimp [c_norm]; rw [one_div, inv_mul_le_iff₀ (by positivity)]
    linarith [norm_nonneg (evalTuple f y)]
  rw [NormedSpace.isStronglyUniqueBestApprox_two_iff]
  refine ⟨Y.zero_mem, r₀ * c_norm ^ 2, by positivity, fun y hy ↦ ?_⟩
  simp only [sub_zero]
  let w : Fin N → ℂ := c₀ • evalTuple f y
  have hw_ineq := hr₀ w ⟨evalTuple f y, ⟨y, hy, rfl⟩, rfl⟩
  simp only [sub_zero] at hw_ineq; rw [hx₁_norm, one_pow] at hw_ineq
  have hx₁_sub_w : ‖x₁ - w‖ ≤ ‖x‖⁻¹ * ‖x - y‖ := by
    have h1 : x₁ - w = c₀ • evalTuple f (x - y) := by rw [← hfx₁, ← smul_sub, map_sub]
    rw [h1, norm_smul, hc₀_norm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hx_norm_pos.le)
    rw [Pi.norm_def, ← coe_nnNorm, NNReal.coe_le_coe]
    refine Finset.sup_le fun j _ ↦ ?_
    change ‖f j (x - y)‖ ≤ ‖x - y‖
    calc ‖f j (x - y)‖ ≤ ‖f j‖ * ‖x - y‖ := (f j).le_opNorm _
      _ ≤ 1 * ‖x - y‖ := by gcongr; exact hfj_norm_le j
      _ = ‖x - y‖ := one_mul _
  have hw_lower : ‖x‖⁻¹ * (c_norm * ‖y‖) ≤ ‖w‖ := by
    dsimp [w]; rw [norm_smul, hc₀_norm]
    exact mul_le_mul_of_nonneg_left (hc_norm_bound y hy) (inv_nonneg.mpr hx_norm_pos.le)
  have hsq1 : (‖x‖⁻¹ * (c_norm * ‖y‖)) ^ 2 ≤ ‖w‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hw_lower 2
  have hsq2 : ‖x₁ - w‖ ^ 2 ≤ (‖x‖⁻¹ * ‖x - y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hx₁_sub_w 2
  have hcomb : 1 + r₀ * (‖x‖⁻¹ * (c_norm * ‖y‖)) ^ 2 ≤ (‖x‖⁻¹ * ‖x - y‖) ^ 2 := by nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hcomb (sq_nonneg ‖x‖)
  have hlhs : ‖x‖ ^ 2 * (1 + r₀ * (‖x‖⁻¹ * (c_norm * ‖y‖)) ^ 2) =
      ‖x‖ ^ 2 + r₀ * c_norm ^ 2 * ‖y‖ ^ 2 := by field_simp [hx_norm_ne]
  have hrhs : ‖x‖ ^ 2 * (‖x‖⁻¹ * ‖x - y‖) ^ 2 = ‖x - y‖ ^ 2 := by field_simp [hx_norm_ne]
  linarith

end

end Papers.arxiv_2504_03542
