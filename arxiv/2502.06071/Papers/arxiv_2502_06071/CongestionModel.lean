module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryokichi Tanaka, "Cutoff for congestion
   dynamics and related generalized exclusion processes", arXiv:2502.06071,
   https://arxiv.org/abs/2502.06071v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Configuration Space, Gibbs Distribution, and Glauber Congestion Dynamics

This module formalizes the labeled configuration space $\mathcal{S}_n$, Gibbs distribution $\mu_n$,
and Glauber congestion dynamics transition matrix and kernel from Ryokichi Tanaka's paper under
standard Lean axioms.

## Main declarations

* `loadCount`, `ConfigSpace`, `nonempty_configSpace_iff`, `sitePotential`, `gibbsPotential`,
  `gibbsPartition`, `gibbsDist`, `isProbDist_gibbsDist`.
* `glauberMatrix`, `glauberMatrix_apply_of_ne`, `glauberMatrix_apply_diag`,
  `isStochasticMatrix_glauberMatrix`, `glauberKernel`,
  `isReversibleMeasure_glauberMatrix_gibbsDist`, `isStationaryMeasure_glauberMatrix_gibbsDist`,
  `isAperiodic_glauberMatrix`, `isIrreducible_glauberMatrix`, `isPrimitive_glauberMatrix`,
  `eq_gibbsDist_of_isStationaryMeasure_glauberMatrix`, `glauberMaxTvDist`, `glauberMixingTime`.

## Source correspondence

`20250207congestion.tex` (`arXiv:2502.06071`):
* `\label{Sec:introduction}` & `\label{Sec:setting}` (lines 62–131, 284–308).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix NNReal ENNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_06071

/-! ### 1. Configuration Space, Gibbs Distribution, and Glauber Congestion Dynamics -/

/-- Number of players assigned to resource $v$ under configuration $\sigma$. -/
def loadCount {Q n : ℕ} (σ : Fin n → Fin Q) (v : Fin Q) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ σ i = v)).card
/-- Definitional equality for `loadCount`. -/
lemma loadCount_def {Q n : ℕ} :
    loadCount (Q := Q) (n := n) = fun σ v ↦ (Finset.univ.filter (fun i ↦ σ i = v)).card := rfl
/-- Evaluation formula for `loadCount`. -/
lemma loadCount_apply {Q n : ℕ} (σ : Fin n → Fin Q) (v : Fin Q) :
    loadCount σ v = (Finset.univ.filter (fun i : Fin n ↦ σ i = v)).card := rfl

/-- Total load across all $Q$ resources equals the number of players $n$. -/
theorem sum_loadCount {Q n : ℕ} (σ : Fin n → Fin Q) : ∑ v : Fin Q, loadCount σ v = n := by
  simpa [loadCount_apply] using (Finset.card_eq_sum_card_fiberwise
    (f := σ) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm

private lemma loadCount_pos_of_eq {Q n : ℕ} (σ : Fin n → Fin Q) (i : Fin n) :
    1 ≤ loadCount σ (σ i) :=
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

/-- Updating player $i$ to a new resource $w \ne \sigma_i$ increments the load of $w$ by $1$. -/
lemma loadCount_update_target {Q n : ℕ} (σ : Fin n → Fin Q) (i : Fin n) {w : Fin Q}
    (hw : w ≠ σ i) : loadCount (Function.update σ i w) w = loadCount σ w + 1 := by
  classical
  have hmem : i ∉ Finset.univ.filter (fun j : Fin n ↦ σ j = w) := by simp [hw.symm]
  have hset : Finset.univ.filter (fun j : Fin n ↦ Function.update σ i w j = w) =
      insert i (Finset.univ.filter (fun j : Fin n ↦ σ j = w)) := by
    ext j; by_cases hji : j = i
    · subst hji; simp [hw.symm]
    · simp [hji]
  rw [loadCount_apply, hset, Finset.card_insert_of_notMem hmem, loadCount_apply]

/-- Updating player $i$ to a new resource $w \ne \sigma_i$ decrements the load of $\sigma_i$ by $1$.
-/
lemma loadCount_update_source {Q n : ℕ} (σ : Fin n → Fin Q) (i : Fin n) {w : Fin Q}
    (hw : w ≠ σ i) : loadCount (Function.update σ i w) (σ i) + 1 = loadCount σ (σ i) := by
  classical
  have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ σ j = σ i) := by simp
  have hset : Finset.univ.filter (fun j : Fin n ↦ Function.update σ i w j = σ i) =
      (Finset.univ.filter (fun j : Fin n ↦ σ j = σ i)).erase i := by
    ext j; by_cases hji : j = i
    · subst hji; simp [hw]
    · simp [hji]
  rw [loadCount_apply, hset, Finset.card_erase_of_mem hmem, loadCount_apply]
  exact Nat.sub_add_cancel (loadCount_pos_of_eq σ i)

/-- Updating player $i$ to $w$ leaves loads of resources $v \notin \{\sigma_i, w\}$ unchanged. -/
lemma loadCount_update_other {Q n : ℕ} (σ : Fin n → Fin Q) (i : Fin n) {w v : Fin Q}
    (hv_src : v ≠ σ i) (hv_dst : v ≠ w) :
    loadCount (Function.update σ i w) v = loadCount σ v := by
  simp only [loadCount_apply]; refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
  by_cases hji : j = i
  · subst hji; simp [hv_src.symm, hv_dst.symm]
  · simp [hji]

/-- Configuration space $\mathcal{S}_n = \{\sigma \in S^n : \forall v, \xi_v(\sigma) \le \kappa\}$.
-/
def ConfigSpace (Q n κ : ℕ) : Type := {σ : Fin n → Fin Q // ∀ v : Fin Q, loadCount σ v ≤ κ}
/-- Extensionality for `ConfigSpace`. -/
lemma ConfigSpace.ext {Q n κ : ℕ} {σ τ : ConfigSpace Q n κ} (h : σ.1 = τ.1) : σ = τ := Subtype.ext h
instance instFintypeConfigSpace (Q n κ : ℕ) : Fintype (ConfigSpace Q n κ) := Subtype.fintype _
instance instDecidableEqConfigSpace (Q n κ : ℕ) : DecidableEq (ConfigSpace Q n κ) :=
  inferInstanceAs (DecidableEq {σ : Fin n → Fin Q // ∀ v : Fin Q, loadCount σ v ≤ κ})
instance instMeasurableSpaceConfigSpace (Q n κ : ℕ) : MeasurableSpace (ConfigSpace Q n κ) := ⊤
instance instDiscreteMeasurableSpaceConfigSpace (Q n κ : ℕ) :
    DiscreteMeasurableSpace (ConfigSpace Q n κ) := ⟨fun _ ↦ trivial⟩

/-- Every valid configuration witnesses $n \le \kappa Q$. -/
lemma le_mul_of_configSpace {Q n κ : ℕ} (σ : ConfigSpace Q n κ) : n ≤ κ * Q := by
  calc n = ∑ v : Fin Q, loadCount σ.1 v := (sum_loadCount σ.1).symm
    _ ≤ ∑ _ : Fin Q, κ := Finset.sum_le_sum fun v _ ↦ σ.2 v
    _ = κ * Q := by simp [Nat.mul_comm]

/-- Explicit construction of a capacity-respecting configuration whenever $n \le \kappa Q$. -/
theorem nonempty_configSpace_of_le {Q n κ : ℕ} (h : n ≤ κ * Q) : Nonempty (ConfigSpace Q n κ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨⟨Fin.elim0, fun _ ↦ Nat.zero_le _⟩⟩
  · have hκ : 0 < κ := Nat.pos_of_mul_pos_right (lt_of_lt_of_le hn h)
    let σ : Fin n → Fin Q := fun i ↦ ⟨i.1 / κ, (Nat.div_lt_iff_lt_mul hκ).mpr (by linarith [i.2])⟩
    refine ⟨⟨σ, fun v ↦ ?_⟩⟩
    rw [loadCount_apply, ← Fintype.card_coe]
    let f : (Finset.univ.filter (fun i : Fin n ↦ σ i = v)) → Fin κ :=
      fun x ↦ ⟨x.1.1 % κ, Nat.mod_lt _ hκ⟩
    have hinj : Function.Injective f := fun x y hxy ↦ Subtype.ext <| Fin.ext <| by
      have hmod : x.1.1 % κ = y.1.1 % κ := congrArg Fin.val hxy
      have hx : x.1.1 / κ = v.1 := congrArg Fin.val (Finset.mem_filter.mp x.2).2
      have hy : y.1.1 / κ = v.1 := congrArg Fin.val (Finset.mem_filter.mp y.2).2
      calc x.1.1 = κ * (x.1.1 / κ) + x.1.1 % κ := (Nat.div_add_mod x.1.1 κ).symm
        _ = κ * (y.1.1 / κ) + y.1.1 % κ := by rw [hx, hy, hmod]
        _ = y.1.1 := Nat.div_add_mod y.1.1 κ
    simpa using Fintype.card_le_of_injective f hinj

/-- `ConfigSpace Q n κ` is nonempty if and only if $n \le \kappa Q$. -/
theorem nonempty_configSpace_iff {Q n κ : ℕ} : Nonempty (ConfigSpace Q n κ) ↔ n ≤ κ * Q :=
  ⟨fun ⟨σ⟩ ↦ le_mul_of_configSpace σ, nonempty_configSpace_of_le⟩

/-- `ConfigSpace` is nonempty at $n = \lfloor \rho \kappa Q \rfloor$ whenever $\rho \le 1$. -/
theorem nonempty_configSpace_floor {Q κ : ℕ} {ρ : ℝ} (hρ : ρ ≤ 1) :
    Nonempty (ConfigSpace Q ⌊ρ * (κ * Q : ℝ)⌋₊ κ) := by
  refine nonempty_configSpace_of_le ?_
  by_cases hneg : ρ * (κ * Q : ℝ) < 0
  · simp [Nat.floor_of_nonpos hneg.le]
  · push Not at hneg
    exact Nat.floor_le_of_le (by
      calc ρ * (κ * Q : ℝ) ≤ 1 * (κ * Q : ℝ) := mul_le_mul_of_nonneg_right hρ (by positivity)
        _ = ((κ * Q : ℕ) : ℝ) := by push_cast; ring)

/-- Per-site logarithmic congestion increment
$\varphi(s) = \log(\kappa + 1) - \log(\kappa + 1 - s)$. -/
noncomputable def sitePotential (κ s : ℕ) : ℝ :=
  Real.log (κ + 1 : ℝ) - Real.log ((κ + 1 : ℝ) - (s : ℝ))
/-- Definitional equality for `sitePotential`. -/
lemma sitePotential_def (κ s : ℕ) :
    sitePotential κ s = Real.log (κ + 1 : ℝ) - Real.log ((κ + 1 : ℝ) - (s : ℝ)) := rfl
/-- Evaluation formula for `sitePotential`. -/
lemma sitePotential_apply (κ s : ℕ) :
    sitePotential κ s = Real.log (κ + 1 : ℝ) - Real.log ((κ + 1 : ℝ) - (s : ℝ)) := rfl
/-- At occupancy $0$, `sitePotential` vanishes. -/
@[simp, grind =]
lemma sitePotential_zero (κ : ℕ) : sitePotential κ 0 = 0 := by simp [sitePotential_apply]

/-- For $s \le \kappa$, `sitePotential κ s` is nonnegative. -/
lemma sitePotential_nonneg {κ s : ℕ} (hs : s ≤ κ) : 0 ≤ sitePotential κ s := by
  rw [sitePotential_apply, sub_nonneg]
  have hs' : (s : ℝ) ≤ (κ : ℝ) := Nat.cast_le.mpr hs
  exact Real.log_le_log (by linarith) (by linarith)

/-- Exponential of `-sitePotential κ s` for $s \le \kappa$. -/
lemma exp_neg_sitePotential {κ s : ℕ} (hs : s ≤ κ) :
    Real.exp (-sitePotential κ s) = ((κ + 1 : ℝ) - (s : ℝ)) / (κ + 1 : ℝ) := by
  have hs' : (s : ℝ) ≤ (κ : ℝ) := Nat.cast_le.mpr hs
  have hnum : 0 < (κ + 1 : ℝ) - (s : ℝ) := by linarith
  have hden : 0 < (κ + 1 : ℝ) := by positivity
  rw [sitePotential_apply, neg_sub, ← Real.log_div hnum.ne' hden.ne',
    Real.exp_log (div_pos hnum hden)]

/-- Telescoping factorial formula for $\exp(-\sum_{s=0}^m \varphi(s))$ when $m \le \kappa$. -/
theorem exp_neg_sum_sitePotential {κ m : ℕ} (hm : m ≤ κ) :
    Real.exp (-∑ s ∈ Finset.range (m + 1), sitePotential κ s) =
      ((κ + 1 : ℝ) ^ (m + 1))⁻¹ * (((κ + 1).factorial : ℝ) / ((κ - m).factorial : ℝ)) := by
  induction m with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, sitePotential_zero, neg_zero,
      Real.exp_zero, pow_one, Nat.sub_zero, Nat.factorial_succ, Nat.cast_mul]
    have h1 : (κ + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (κ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero κ)
    push_cast; field_simp [h1, h2]
  | succ m ih =>
    have hm_le : m ≤ κ := Nat.le_of_succ_le hm
    rw [Finset.sum_range_succ, neg_add, Real.exp_add, ih hm_le, exp_neg_sitePotential hm]
    have hsub : κ - m = (κ - (m + 1)) + 1 := by omega
    have hfac : ((κ - m).factorial : ℝ) = ((κ - m : ℕ) : ℝ) * ((κ - (m + 1)).factorial : ℝ) := by
      conv_lhs => rw [hsub, Nat.factorial_succ]
      rw [← hsub]; push_cast; ring
    have hcast : (κ + 1 : ℝ) - ((m + 1 : ℕ) : ℝ) = ((κ - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm_le]; push_cast; ring
    have h1 : (κ + 1 : ℝ) ≠ 0 := by positivity
    have h2 : ((κ - (m + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3 : ((κ - m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show κ - m ≠ 0 by omega)
    rw [hcast, hfac]; field_simp [h1, h2, h3]; ring

private lemma exp_neg_sum_sitePotential_simplified {κ m : ℕ} (hm : m ≤ κ) :
    Real.exp (-∑ s ∈ Finset.range (m + 1), sitePotential κ s) =
      ((κ.factorial : ℝ) / (κ + 1 : ℝ) ^ m) * (((κ - m).factorial : ℝ))⁻¹ := by
  rw [exp_neg_sum_sitePotential hm, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h1 : (κ + 1 : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [h1]

/-- Total Gibbs potential $\Phi(\sigma) = \sum_{v \in S} \sum_{s=0}^{\xi_v(\sigma)} \varphi(s)$. -/
noncomputable def gibbsPotential {Q n κ : ℕ} (σ : ConfigSpace Q n κ) : ℝ :=
  ∑ v : Fin Q, ∑ s ∈ Finset.range (loadCount σ.1 v + 1), sitePotential κ s
/-- Definitional equality for `gibbsPotential`. -/
lemma gibbsPotential_def {Q n κ : ℕ} (σ : ConfigSpace Q n κ) :
    gibbsPotential σ = ∑ v : Fin Q, ∑ s ∈ Finset.range (loadCount σ.1 v + 1), sitePotential κ s :=
  rfl

/-- Telescoping factorial formula for the unnormalized Gibbs weight $e^{-\Phi(\sigma)}$. -/
theorem exp_neg_gibbsPotential_eq {Q n κ : ℕ} (σ : ConfigSpace Q n κ) :
    Real.exp (-gibbsPotential σ) =
      ((κ.factorial : ℝ) ^ Q / (κ + 1 : ℝ) ^ n) *
        ∏ v : Fin Q, (((κ - loadCount σ.1 v).factorial : ℝ))⁻¹ := by
  rw [gibbsPotential_def, ← Finset.sum_neg_distrib, Real.exp_sum]
  simp_rw [exp_neg_sum_sitePotential_simplified (σ.2 _), Finset.prod_mul_distrib,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, sum_loadCount]

/-- Partition function $Z_n = \sum_{\sigma \in \mathcal{S}_n} e^{-\Phi(\sigma)}$. -/
noncomputable def gibbsPartition (Q n κ : ℕ) : ℝ :=
  ∑ σ : ConfigSpace Q n κ, Real.exp (-gibbsPotential σ)
/-- Definitional equality for `gibbsPartition`. -/
lemma gibbsPartition_def (Q n κ : ℕ) :
    gibbsPartition Q n κ = ∑ σ : ConfigSpace Q n κ, Real.exp (-gibbsPotential σ) := rfl
/-- Whenever `ConfigSpace Q n κ` is nonempty, $Z_n > 0$. -/
lemma gibbsPartition_pos {Q n κ : ℕ} (h : Nonempty (ConfigSpace Q n κ)) :
    0 < gibbsPartition Q n κ := by
  have := h
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Gibbs distribution $\mu_n(\sigma) = Z_n^{-1} e^{-\Phi(\sigma)}$ on `ConfigSpace Q n κ`. -/
noncomputable def gibbsDist {Q n κ : ℕ} (σ : ConfigSpace Q n κ) : ℝ :=
  Real.exp (-gibbsPotential σ) / gibbsPartition Q n κ
/-- Definitional equality for `gibbsDist`. -/
lemma gibbsDist_def {Q n κ : ℕ} :
    gibbsDist (Q := Q) (n := n) (κ := κ) =
      fun σ ↦ Real.exp (-gibbsPotential σ) / gibbsPartition Q n κ := rfl
/-- Evaluation formula for `gibbsDist`. -/
lemma gibbsDist_apply {Q n κ : ℕ} (σ : ConfigSpace Q n κ) :
    gibbsDist σ = Real.exp (-gibbsPotential σ) / gibbsPartition Q n κ := rfl

/-- Exact factorial-product form of `gibbsDist` after canceling $(\kappa!)^Q / (\kappa + 1)^n$. -/
theorem gibbsDist_eq_inv_factorial_prod {Q n κ : ℕ} (σ : ConfigSpace Q n κ) :
    gibbsDist σ =
      (∏ v : Fin Q, (((κ - loadCount σ.1 v).factorial : ℝ))⁻¹) /
        ∑ τ : ConfigSpace Q n κ, ∏ v : Fin Q, (((κ - loadCount τ.1 v).factorial : ℝ))⁻¹ := by
  rw [gibbsDist_apply, gibbsPartition_def]
  simp_rw [exp_neg_gibbsPotential_eq, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (div_ne_zero
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero κ)))
    (pow_ne_zero _ (by positivity)))

/-- Every configuration in `ConfigSpace Q n κ` has strictly positive Gibbs weight. -/
lemma gibbsDist_pos {Q n κ : ℕ} (σ : ConfigSpace Q n κ) : 0 < gibbsDist σ :=
  div_pos (Real.exp_pos _) (gibbsPartition_pos ⟨σ⟩)

/-- Whenever $n \le \kappa Q$, `gibbsDist` is a probability distribution on `ConfigSpace Q n κ`. -/
theorem isProbDist_gibbsDist {Q n κ : ℕ} (h : n ≤ κ * Q) :
    IsProbDist (gibbsDist (Q := Q) (n := n) (κ := κ)) := by
  refine ⟨fun σ ↦ (gibbsDist_pos σ).le, ?_⟩
  simp only [gibbsDist_apply, ← Finset.sum_div]
  exact div_self (gibbsPartition_pos (nonempty_configSpace_of_le h)).ne'

/-- Single-site Glauber transition matrix on `ConfigSpace Q n κ`. -/
noncomputable def glauberMatrix (Q n κ : ℕ) : Matrix (ConfigSpace Q n κ) (ConfigSpace Q n κ) ℝ :=
  if n = 0 then 1
  else Matrix.of fun σ σ' ↦
    (1 / (n : ℝ)) * ∑ i : Fin n,
      if ∀ j : Fin n, j ≠ i → σ.1 j = σ'.1 j then
        Real.exp (-gibbsPotential σ') /
          ∑ τ : ConfigSpace Q n κ,
            if ∀ j : Fin n, j ≠ i → σ.1 j = τ.1 j then Real.exp (-gibbsPotential τ) else 0
      else 0
/-- Definitional equality for `glauberMatrix`. -/
lemma glauberMatrix_def (Q n κ : ℕ) :
    glauberMatrix Q n κ =
      if n = 0 then 1
      else Matrix.of fun σ σ' ↦
        (1 / (n : ℝ)) * ∑ i : Fin n,
          if ∀ j : Fin n, j ≠ i → σ.1 j = σ'.1 j then
            Real.exp (-gibbsPotential σ') /
              ∑ τ : ConfigSpace Q n κ,
                if ∀ j : Fin n, j ≠ i → σ.1 j = τ.1 j then Real.exp (-gibbsPotential τ) else 0
          else 0 := rfl
/-- At $n = 0$, `glauberMatrix` is the identity matrix. -/
@[simp, grind =]
lemma glauberMatrix_zero (Q κ : ℕ) : glauberMatrix Q 0 κ = 1 := by simp [glauberMatrix_def]

/-- Configuration obtained from `σ` by moving player `i` to resource `w` (valid when `w = σ_i` or
the load of `w` is strictly less than `κ`). -/
def updateConfig {Q n κ : ℕ} (σ : ConfigSpace Q n κ) (i : Fin n) (w : Fin Q)
    (hw : w = σ.1 i ∨ loadCount σ.1 w < κ) : ConfigSpace Q n κ :=
  ⟨Function.update σ.1 i w, fun v ↦ by
    rcases eq_or_ne w (σ.1 i) with rfl | hne
    · simpa [Function.update_eq_self] using σ.2 v
    · have hlt := hw.resolve_left hne
      by_cases hvw : v = w
      · subst hvw; rw [loadCount_update_target σ.1 i hne]; omega
      · by_cases hvs : v = σ.1 i
        · subst hvs; have := loadCount_update_source σ.1 i hne; have := σ.2 (σ.1 i); omega
        · rw [loadCount_update_other σ.1 i hvs hvw]; exact σ.2 v⟩

/-- Coordinate value of `updateConfig`. -/
@[simp, grind =]
lemma updateConfig_val {Q n κ : ℕ} (σ : ConfigSpace Q n κ) (i : Fin n) (w : Fin Q)
    (hw : w = σ.1 i ∨ loadCount σ.1 w < κ) :
    (updateConfig σ i w hw).1 = Function.update σ.1 i w := rfl

private lemma exp_neg_gibbsPotential_update_eq {Q n κ : ℕ} (σ : ConfigSpace Q n κ) (i : Fin n)
    (w : Fin Q) (hw : w ≠ σ.1 i) (hcap : loadCount σ.1 w < κ) :
    Real.exp (-gibbsPotential (updateConfig σ i w (Or.inr hcap))) =
      (((κ - loadCount σ.1 w : ℕ) : ℝ) / (1 + (κ : ℝ) - (loadCount σ.1 (σ.1 i) : ℝ))) *
        Real.exp (-gibbsPotential σ) := by
  classical
  let τ := updateConfig σ i w (Or.inr hcap)
  rw [exp_neg_gibbsPotential_eq τ, exp_neg_gibbsPotential_eq σ]
  have hv₀_le := σ.2 (σ.1 i); have hsrc := loadCount_update_source σ.1 i hw
  have hdst := loadCount_update_target σ.1 i hw
  have hsplit : ∀ f : Fin Q → ℝ, (∏ v : Fin Q, f v) =
      f w * (f (σ.1 i) * ∏ v ∈ (Finset.univ.erase w).erase (σ.1 i), f v) := fun f ↦ by
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ w),
      ← Finset.mul_prod_erase (Finset.univ.erase w) f
        (Finset.mem_erase.mpr ⟨hw.symm, Finset.mem_univ _⟩)]
  have hrest :
      (∏ v ∈ (Finset.univ.erase w).erase (σ.1 i), (((κ - loadCount τ.1 v).factorial : ℝ))⁻¹) =
        ∏ v ∈ (Finset.univ.erase w).erase (σ.1 i), (((κ - loadCount σ.1 v).factorial : ℝ))⁻¹ :=
    Finset.prod_congr rfl fun v hv ↦ by
      change (((κ - loadCount (Function.update σ.1 i w) v).factorial : ℝ))⁻¹ = _
      rw [loadCount_update_other σ.1 i (Finset.mem_erase.mp hv).1
        (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1]
  have hfw : (((κ - loadCount τ.1 w).factorial : ℝ))⁻¹ =
      ((κ - loadCount σ.1 w : ℕ) : ℝ) * (((κ - loadCount σ.1 w).factorial : ℝ))⁻¹ := by
    have h1 : κ - loadCount σ.1 w = (κ - loadCount τ.1 w) + 1 := by
      change κ - loadCount σ.1 w = (κ - loadCount (Function.update σ.1 i w) w) + 1; rw [hdst]; omega
    have hfac : ((κ - loadCount σ.1 w).factorial : ℝ) =
        ((κ - loadCount σ.1 w : ℕ) : ℝ) * ((κ - loadCount τ.1 w).factorial : ℝ) := by
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]; push_cast; ring
    have hne1 : ((κ - loadCount τ.1 w).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((κ - loadCount σ.1 w : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show κ - loadCount σ.1 w ≠ 0 by omega)
    rw [hfac]; field_simp [hne1, hne2]
  have hfs : (((κ - loadCount τ.1 (σ.1 i)).factorial : ℝ))⁻¹ =
      (1 + (κ : ℝ) - (loadCount σ.1 (σ.1 i) : ℝ))⁻¹ *
        (((κ - loadCount σ.1 (σ.1 i)).factorial : ℝ))⁻¹ := by
    have h1 : κ - loadCount τ.1 (σ.1 i) = (κ - loadCount σ.1 (σ.1 i)) + 1 := by
      change κ - loadCount (Function.update σ.1 i w) (σ.1 i) = _; omega
    have hcast : (((κ - loadCount σ.1 (σ.1 i)) + 1 : ℕ) : ℝ) =
        1 + (κ : ℝ) - (loadCount σ.1 (σ.1 i) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hv₀_le]; ring
    rw [h1, Nat.factorial_succ, Nat.cast_mul, hcast, mul_inv]
  rw [hsplit (fun v ↦ (((κ - loadCount τ.1 v).factorial : ℝ))⁻¹),
    hsplit (fun v ↦ (((κ - loadCount σ.1 v).factorial : ℝ))⁻¹), hrest, hfw, hfs]; ring

private lemma update_eq_of_adj {Q n : ℕ} (σ τ : Fin n → Fin Q) (i : Fin n)
    (hadj : ∀ j : Fin n, j ≠ i → σ j = τ j) : Function.update σ i (τ i) = τ := by
  ext j; by_cases hji : j = i
  · subst hji; simp
  · simp [hji, hadj j hji]

private lemma sum_fiber_exp_neg_gibbsPotential {Q n κ : ℕ} (σ : ConfigSpace Q n κ) (i : Fin n) :
    (∑ τ : ConfigSpace Q n κ,
        if ∀ j : Fin n, j ≠ i → σ.1 j = τ.1 j then Real.exp (-gibbsPotential τ) else 0) =
      Real.exp (-gibbsPotential σ) *
        ((1 + (κ * Q : ℝ) - (n : ℝ)) / (1 + (κ : ℝ) - (loadCount σ.1 (σ.1 i) : ℝ))) := by
  classical
  have hden_pos : 0 < 1 + (κ : ℝ) - (loadCount σ.1 (σ.1 i) : ℝ) := by
    have : (loadCount σ.1 (σ.1 i) : ℝ) ≤ (κ : ℝ) := Nat.cast_le.mpr (σ.2 _); linarith
  let S_valid := Finset.univ.filter (fun w : Fin Q ↦ w = σ.1 i ∨ loadCount σ.1 w < κ)
  let term : Fin Q → ℝ := fun w ↦
    if w = σ.1 i then Real.exp (-gibbsPotential σ)
    else (((κ - loadCount σ.1 w : ℕ) : ℝ) / (1 + (κ : ℝ) - (loadCount σ.1 (σ.1 i) : ℝ))) *
      Real.exp (-gibbsPotential σ)
  have hbij : (∑ τ : ConfigSpace Q n κ,
      if ∀ j : Fin n, j ≠ i → σ.1 j = τ.1 j then Real.exp (-gibbsPotential τ) else 0) =
      ∑ w ∈ S_valid, term w := by
    rw [← Finset.sum_filter]; symm
    refine Finset.sum_bij (fun w hw ↦ updateConfig σ i w (Finset.mem_filter.mp hw).2)
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hji ↦ by simp [updateConfig, hji]⟩)
      (fun _ _ _ _ heq ↦ by simpa [updateConfig] using congrFun (congrArg Subtype.val heq) i)
      (fun τ hτ ↦ ?_) (fun w hw ↦ ?_)
    · have hadj := (Finset.mem_filter.mp hτ).2
      refine ⟨τ.1 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Subtype.ext (update_eq_of_adj σ.1 τ.1 i hadj)⟩
      by_cases hw : τ.1 i = σ.1 i
      · exact Or.inl hw
      · refine Or.inr ?_
        have h1 := loadCount_update_target σ.1 i hw
        rw [update_eq_of_adj σ.1 τ.1 i hadj] at h1; have := τ.2 (τ.1 i); omega
    · dsimp only [term]
      by_cases heq : w = σ.1 i
      · rw [ite_eq_left heq]
        refine congrArg (fun x ↦ Real.exp (-gibbsPotential x)) (Subtype.ext (funext fun j ↦ ?_))
        by_cases hji : j = i
        · subst hji; simp [updateConfig, heq]
        · simp [updateConfig, hji]
      · rw [ite_eq_right heq]
        exact (exp_neg_gibbsPotential_update_eq σ i w heq
          ((Finset.mem_filter.mp hw).2.resolve_left heq)).symm
  have hfull : ∑ w ∈ S_valid, term w = ∑ w : Fin Q, term w :=
    Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ by
      simp only [S_valid, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hw
      simp [term, hw.1, le_antisymm (σ.2 w) hw.2]
  rw [hbij, hfull, ← Finset.add_sum_erase Finset.univ term (Finset.mem_univ (σ.1 i))]
  have hv₀_term : term (σ.1 i) = Real.exp (-gibbsPotential σ) := by simp [term]
  have herase : ∑ w ∈ Finset.univ.erase (σ.1 i), term w =
      (Real.exp (-gibbsPotential σ) / (1 + (κ : ℝ) - (loadCount σ.1 (σ.1 i) : ℝ))) *
        ∑ w ∈ Finset.univ.erase (σ.1 i), ((κ - loadCount σ.1 w : ℕ) : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w hw ↦ ?_
    simp only [term, ite_eq_right (Finset.mem_erase.mp hw).1]; ring
  have htot : (1 + (κ : ℝ) - (loadCount σ.1 (σ.1 i) : ℝ)) +
      ∑ w ∈ Finset.univ.erase (σ.1 i), ((κ - loadCount σ.1 w : ℕ) : ℝ) =
      1 + (κ * Q : ℝ) - (n : ℝ) := by
    rw [Finset.sum_congr rfl fun w (_ : w ∈ Finset.univ.erase (σ.1 i)) ↦ Nat.cast_sub (σ.2 w)]
    have hall := Finset.add_sum_erase Finset.univ
      (fun w : Fin Q ↦ (κ : ℝ) - (loadCount σ.1 w : ℝ)) (Finset.mem_univ (σ.1 i))
    have hsum_all : ∑ w : Fin Q, ((κ : ℝ) - (loadCount σ.1 w : ℝ)) = (κ * Q : ℝ) - (n : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Nat.cast_sum, sum_loadCount]; ring
    linarith
  rw [hv₀_term, herase]
  have hcomb : Real.exp (-gibbsPotential σ) +
      Real.exp (-gibbsPotential σ) / (1 + (κ : ℝ) - (loadCount σ.1 (σ.1 i) : ℝ)) *
        ∑ w ∈ Finset.univ.erase (σ.1 i), ((κ - loadCount σ.1 w : ℕ) : ℝ) =
      (Real.exp (-gibbsPotential σ) / (1 + (κ : ℝ) - (loadCount σ.1 (σ.1 i) : ℝ))) *
        ((1 + (κ : ℝ) - (loadCount σ.1 (σ.1 i) : ℝ)) +
          ∑ w ∈ Finset.univ.erase (σ.1 i), ((κ - loadCount σ.1 w : ℕ) : ℝ)) := by
    field_simp [hden_pos.ne']
  rw [hcomb, htot]; ring

/-- Off-diagonal leftover transition formula: when $\sigma \ne \sigma'$ agree outside player $i$,
`glauberMatrix Q n κ σ σ'` equals $(\kappa - \xi_{\sigma'_i}(\sigma)) / (n(1 + \kappa Q - n))$. -/
theorem glauberMatrix_apply_of_ne {Q n κ : ℕ} (hn : 0 < n) {σ σ' : ConfigSpace Q n κ}
    (hne : σ ≠ σ') (i : Fin n) (hadj : ∀ j : Fin n, j ≠ i → σ.1 j = σ'.1 j) :
    glauberMatrix Q n κ σ σ' =
      ((κ - loadCount σ.1 (σ'.1 i) : ℕ) : ℝ) / ((n : ℝ) * (1 + (κ * Q : ℝ) - (n : ℝ))) := by
  rw [glauberMatrix_def, ite_eq_right hn.ne', Matrix.of_apply]
  have huniq : ∀ i' : Fin n, i' ≠ i → ¬ (∀ j : Fin n, j ≠ i' → σ.1 j = σ'.1 j) :=
    fun i' hi' h' ↦ hne (Subtype.ext (funext fun j ↦
      if hji : j = i then hji ▸ h' i hi'.symm else hadj j hji))
  rw [Fintype.sum_eq_single i (fun i' hi' ↦ ite_eq_right (huniq i' hi')), ite_eq_left hadj,
    sum_fiber_exp_neg_gibbsPotential σ i]
  have hvi_ne : σ'.1 i ≠ σ.1 i := fun heq ↦ hne (Subtype.ext (funext fun j ↦
    if hji : j = i then hji ▸ heq.symm else hadj j hji))
  have hupd := update_eq_of_adj σ.1 σ'.1 i hadj
  have hcap : loadCount σ.1 (σ'.1 i) < κ := by
    have h1 := loadCount_update_target σ.1 i hvi_ne; rw [hupd] at h1; have := σ'.2 (σ'.1 i); omega
  conv_lhs => rw [show σ' = updateConfig σ i (σ'.1 i) (Or.inr hcap) from Subtype.ext hupd.symm]
  rw [exp_neg_gibbsPotential_update_eq σ i (σ'.1 i) hvi_ne hcap]
  have hexp : Real.exp (-gibbsPotential σ) ≠ 0 := (Real.exp_pos _).ne'
  have hden1 : 1 + (κ : ℝ) - (loadCount σ.1 (σ.1 i) : ℝ) ≠ 0 := by
    have : (loadCount σ.1 (σ.1 i) : ℝ) ≤ (κ : ℝ) := Nat.cast_le.mpr (σ.2 _); linarith
  have hden2 : 1 + (κ * Q : ℝ) - (n : ℝ) ≠ 0 := by
    have : (n : ℝ) ≤ (κ * Q : ℝ) := by exact_mod_cast le_mul_of_configSpace σ
    linarith
  have hn_cast : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hexp, hden1, hden2, hn_cast]

/-- When $\sigma \ne \sigma'$ differ in at least two coordinates, `glauberMatrix Q n κ σ σ' = 0`. -/
theorem glauberMatrix_apply_of_not_adj {Q n κ : ℕ} {σ σ' : ConfigSpace Q n κ} (hne : σ ≠ σ')
    (h : ¬ ∃ i : Fin n, ∀ j : Fin n, j ≠ i → σ.1 j = σ'.1 j) :
    glauberMatrix Q n κ σ σ' = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (Subtype.ext (funext fun j ↦ Fin.elim0 j)) hne
  · rw [glauberMatrix_def, ite_eq_right hn.ne', Matrix.of_apply]; push Not at h
    have hzero : ∀ i : Fin n,
        (if ∀ j : Fin n, j ≠ i → σ.1 j = σ'.1 j then
          Real.exp (-gibbsPotential σ') / ∑ τ : ConfigSpace Q n κ,
            if ∀ j : Fin n, j ≠ i → σ.1 j = τ.1 j then Real.exp (-gibbsPotential τ) else 0
        else 0) = 0 := fun i ↦ by
      obtain ⟨j, hji, hjne⟩ := h i; exact ite_eq_right fun hall ↦ hjne (hall j hji)
    simp [hzero]

/-- Diagonal holding probability formula for `glauberMatrix` when $0 < n$. -/
theorem glauberMatrix_apply_diag {Q n κ : ℕ} (hn : 0 < n) (σ : ConfigSpace Q n κ) :
    glauberMatrix Q n κ σ σ =
      ∑ i : Fin n, (1 + (κ : ℝ) - (loadCount σ.1 (σ.1 i) : ℝ)) /
        ((n : ℝ) * (1 + (κ * Q : ℝ) - (n : ℝ))) := by
  rw [glauberMatrix_def, ite_eq_right hn.ne', Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ite_eq_left (fun _ _ ↦ rfl), sum_fiber_exp_neg_gibbsPotential σ i]
  have hexp : Real.exp (-gibbsPotential σ) ≠ 0 := (Real.exp_pos _).ne'
  have hden1 : 1 + (κ : ℝ) - (loadCount σ.1 (σ.1 i) : ℝ) ≠ 0 := by
    have : (loadCount σ.1 (σ.1 i) : ℝ) ≤ (κ : ℝ) := Nat.cast_le.mpr (σ.2 _); linarith
  have hden2 : 1 + (κ * Q : ℝ) - (n : ℝ) ≠ 0 := by
    have : (n : ℝ) ≤ (κ * Q : ℝ) := by exact_mod_cast le_mul_of_configSpace σ
    linarith
  have hn_cast : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hexp, hden1, hden2, hn_cast]

/-- `glauberMatrix Q n κ` is row-stochastic for all $Q, n, \kappa$. -/
theorem isStochasticMatrix_glauberMatrix (Q n κ : ℕ) :
    IsStochasticMatrix (glauberMatrix Q n κ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [glauberMatrix_zero] using isStochasticMatrix_one
  · refine ⟨fun σ σ' ↦ ?_, fun σ ↦ ?_⟩
    · rw [glauberMatrix_def, ite_eq_right hn.ne', Matrix.of_apply]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
      split_ifs
      · exact div_nonneg (Real.exp_pos _).le
          (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
      · exact le_rfl
    · rw [glauberMatrix_def, ite_eq_right hn.ne']
      simp only [Matrix.of_apply]; rw [← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∀ i : Fin n,
          (∑ σ' : ConfigSpace Q n κ,
              if ∀ j : Fin n, j ≠ i → σ.1 j = σ'.1 j then
                Real.exp (-gibbsPotential σ') / ∑ τ : ConfigSpace Q n κ,
                  if ∀ j : Fin n, j ≠ i → σ.1 j = τ.1 j then Real.exp (-gibbsPotential τ) else 0
              else 0) = 1 := fun i ↦ by
        let D := ∑ τ : ConfigSpace Q n κ,
          if ∀ j : Fin n, j ≠ i → σ.1 j = τ.1 j then Real.exp (-gibbsPotential τ) else 0
        have hD_pos : 0 < D := Finset.sum_pos' (fun _ _ ↦ by split_ifs <;> positivity)
          ⟨σ, Finset.mem_univ σ, by simp [Real.exp_pos]⟩
        have hpull : (∑ σ' : ConfigSpace Q n κ,
            if ∀ j : Fin n, j ≠ i → σ.1 j = σ'.1 j then Real.exp (-gibbsPotential σ') / D
            else 0) = D / D := by
          symm; rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
        exact hpull.trans (div_self hD_pos.ne')
      simp_rw [hinner]; simp [hn.ne']

private lemma mem_rowStochastic_toNNReal {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) :
    (Matrix.of fun x y ↦ Real.toNNReal (P x y)) ∈ Matrix.rowStochastic ℝ≥0 S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ by positivity, fun x ↦ NNReal.eq ?_⟩
  rw [NNReal.coe_sum, NNReal.coe_one, ← hP.row_sum x]
  exact Finset.sum_congr rfl fun y _ ↦ Real.coe_toNNReal _ (hP.nonneg x y)

/-- Finite Markov kernel associated to `glauberMatrix Q n κ`. -/
noncomputable def glauberKernel (Q n κ : ℕ) : Kernel (ConfigSpace Q n κ) (ConfigSpace Q n κ) :=
  Matrix.rowStochastic.toKernel
    ⟨Matrix.of fun x y ↦ Real.toNNReal (glauberMatrix Q n κ x y),
      by exact mem_rowStochastic_toNNReal (isStochasticMatrix_glauberMatrix Q n κ)⟩
instance instIsMarkovKernelGlauberKernel (Q n κ : ℕ) : IsMarkovKernel (glauberKernel Q n κ) := by
  unfold glauberKernel; infer_instance

/-- Singleton transition probability of `glauberKernel Q n κ`. -/
lemma glauberKernel_apply_singleton (Q n κ : ℕ) (σ σ' : ConfigSpace Q n κ) :
    glauberKernel Q n κ σ {σ'} = ENNReal.ofReal (glauberMatrix Q n κ σ σ') := by
  simp [glauberKernel, ENNReal.ofReal]

/-- Detailed balance: `glauberMatrix Q n κ` is reversible with respect to `gibbsDist`. -/
theorem isReversibleMeasure_glauberMatrix_gibbsDist (Q n κ : ℕ) :
    IsReversibleMeasure (glauberMatrix Q n κ) (gibbsDist (Q := Q) (n := n) (κ := κ)) := by
  intro σ σ'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have heq : σ = σ' := Subtype.ext (funext fun j ↦ Fin.elim0 j); subst heq; rfl
  · simp only [gibbsDist_apply, glauberMatrix_def, ite_eq_right hn.ne', Matrix.of_apply]
    have hsum :
        Real.exp (-gibbsPotential σ) * (∑ i : Fin n,
          if ∀ j : Fin n, j ≠ i → σ.1 j = σ'.1 j then
            Real.exp (-gibbsPotential σ') / ∑ τ : ConfigSpace Q n κ,
              if ∀ j : Fin n, j ≠ i → σ.1 j = τ.1 j then Real.exp (-gibbsPotential τ) else 0
          else 0) =
        Real.exp (-gibbsPotential σ') * (∑ i : Fin n,
          if ∀ j : Fin n, j ≠ i → σ'.1 j = σ.1 j then
            Real.exp (-gibbsPotential σ) / ∑ τ : ConfigSpace Q n κ,
              if ∀ j : Fin n, j ≠ i → σ'.1 j = τ.1 j then Real.exp (-gibbsPotential τ) else 0
          else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiff : (∀ j : Fin n, j ≠ i → σ.1 j = σ'.1 j) ↔ (∀ j : Fin n, j ≠ i → σ'.1 j = σ.1 j) :=
        ⟨fun h j hj ↦ (h j hj).symm, fun h j hj ↦ (h j hj).symm⟩
      by_cases hadj : ∀ j : Fin n, j ≠ i → σ.1 j = σ'.1 j
      · rw [ite_eq_left hadj, ite_eq_left (hiff.mp hadj)]
        have hfib : (∑ τ : ConfigSpace Q n κ,
            if ∀ j : Fin n, j ≠ i → σ.1 j = τ.1 j then Real.exp (-gibbsPotential τ) else 0) =
            ∑ τ : ConfigSpace Q n κ,
            if ∀ j : Fin n, j ≠ i → σ'.1 j = τ.1 j then Real.exp (-gibbsPotential τ) else 0 :=
          Finset.sum_congr rfl fun τ _ ↦ by
            have htr : (∀ j : Fin n, j ≠ i → σ.1 j = τ.1 j) ↔
                (∀ j : Fin n, j ≠ i → σ'.1 j = τ.1 j) :=
              ⟨fun h j hj ↦ (hadj j hj).symm.trans (h j hj),
               fun h j hj ↦ (hadj j hj).trans (h j hj)⟩
            simp only [htr]
        rw [hfib]; ring
      · rw [ite_eq_right hadj, ite_eq_right (mt hiff.mpr hadj), mul_zero, mul_zero]
    calc (Real.exp (-gibbsPotential σ) / gibbsPartition Q n κ) * (1 / (n : ℝ) * ∑ i : Fin n, _)
        = (1 / (gibbsPartition Q n κ * (n : ℝ))) *
            (Real.exp (-gibbsPotential σ) * ∑ i : Fin n, _) := by ring
      _ = (1 / (gibbsPartition Q n κ * (n : ℝ))) *
            (Real.exp (-gibbsPotential σ') * ∑ i : Fin n, _) := by rw [hsum]
      _ = _ := by ring

/-- `gibbsDist` is a stationary distribution of `glauberMatrix Q n κ`. -/
theorem isStationaryMeasure_glauberMatrix_gibbsDist (Q n κ : ℕ) :
    IsStationaryMeasure (glauberMatrix Q n κ) (gibbsDist (Q := Q) (n := n) (κ := κ)) :=
  (isReversibleMeasure_glauberMatrix_gibbsDist Q n κ).isStationaryMeasure
    (isStochasticMatrix_glauberMatrix Q n κ)

/-- Every state has strictly positive holding probability under `glauberMatrix Q n κ`. -/
theorem glauberMatrix_diag_pos {Q n κ : ℕ} (σ : ConfigSpace Q n κ) :
    0 < glauberMatrix Q n κ σ σ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [glauberMatrix_zero]
  · rw [glauberMatrix_apply_diag hn σ]
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine Finset.sum_pos (fun i _ ↦ div_pos ?_ (mul_pos (Nat.cast_pos.mpr hn) ?_))
      Finset.univ_nonempty
    · have : (loadCount σ.1 (σ.1 i) : ℝ) ≤ (κ : ℝ) := Nat.cast_le.mpr (σ.2 _); linarith
    · have : (n : ℝ) ≤ (κ * Q : ℝ) := by exact_mod_cast le_mul_of_configSpace σ
      linarith

private lemma pow_diag_pos_of_diag_pos {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hnn : ∀ x y, 0 ≤ P x y) (hdiag : ∀ x, 0 < P x x) (x : S) (k : ℕ) : 0 < (P ^ k) x x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos ih (hdiag x))
      (Finset.single_le_sum (fun y _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hnn k x y) (hnn y x))
        (Finset.mem_univ x))

/-- `glauberMatrix Q n κ` is aperiodic. -/
theorem isAperiodic_glauberMatrix (Q n κ : ℕ) : (glauberMatrix Q n κ).IsAperiodic :=
  fun σ ↦ ⟨0, fun k _ ↦ pow_diag_pos_of_diag_pos
    (isStochasticMatrix_glauberMatrix Q n κ).nonneg glauberMatrix_diag_pos σ k⟩

/-- Configuration obtained by swapping the resources assigned to players $i$ and $j$. -/
def swapConfig {Q n κ : ℕ} (σ : ConfigSpace Q n κ) (i j : Fin n) : ConfigSpace Q n κ :=
  ⟨σ.1 ∘ Equiv.swap i j, fun v ↦ by
    have heq : loadCount (σ.1 ∘ Equiv.swap i j) v = loadCount σ.1 v := by
      simp only [loadCount_apply, Function.comp_apply]
      exact Finset.card_bij (fun a _ ↦ Equiv.swap i j a)
        (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ _ _ h ↦ (Equiv.swap i j).injective h)
        (fun b hb ↦ ⟨Equiv.swap i j b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa using (Finset.mem_filter.mp hb).2⟩, Equiv.swap_apply_self i j b⟩)
    rw [heq]; exact σ.2 v⟩

private lemma swapConfig_comm {Q n κ : ℕ} (σ : ConfigSpace Q n κ) (i j : Fin n) :
    swapConfig σ i j = swapConfig σ j i := Subtype.ext (by simp [swapConfig, Equiv.swap_comm])

private lemma exists_loadCount_lt_of_lt {Q n κ : ℕ} (h : n < κ * Q) (σ : ConfigSpace Q n κ) :
    ∃ w : Fin Q, loadCount σ.1 w < κ := by
  by_contra! hall
  have hle : κ * Q ≤ n := calc
    κ * Q = ∑ _ : Fin Q, κ := by simp [Nat.mul_comm]
    _ ≤ ∑ w : Fin Q, loadCount σ.1 w := Finset.sum_le_sum fun w _ ↦ hall w
    _ = n := sum_loadCount σ.1
  omega

private lemma glauberMatrix_updateConfig_pos {Q n κ : ℕ} (σ : ConfigSpace Q n κ) (i : Fin n)
    (w : Fin Q) (hw : w = σ.1 i ∨ loadCount σ.1 w < κ) :
    0 < glauberMatrix Q n κ σ (updateConfig σ i w hw) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
  by_cases hsame : σ = updateConfig σ i w hw
  · rw [← hsame]; exact glauberMatrix_diag_pos σ
  · have hadj : ∀ j : Fin n, j ≠ i → σ.1 j = (updateConfig σ i w hw).1 j := fun j hji ↦ by
      simp [updateConfig, hji]
    rw [glauberMatrix_apply_of_ne hn hsame i hadj]
    have hw_ne : w ≠ σ.1 i := fun heq ↦ hsame (Subtype.ext (by simp [updateConfig, heq]))
    have hlt : loadCount σ.1 w < κ := hw.resolve_left hw_ne
    have hσ'i : (updateConfig σ i w hw).1 i = w := by simp [updateConfig]
    rw [hσ'i]
    have : (n : ℝ) ≤ (κ * Q : ℝ) := by exact_mod_cast le_mul_of_configSpace σ
    exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt hlt)
      (mul_pos (Nat.cast_pos.mpr hn) (by linarith))

private lemma pow_step_pos {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hnn : ∀ x y, 0 ≤ P x y) {a b c : S} {k : ℕ} (hab : 0 < P a b) (hbc : 0 < (P ^ k) b c) :
    0 < (P ^ (k + 1)) a c := by
  rw [pow_succ', Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos hab hbc)
    (Finset.single_le_sum (fun y _ ↦ mul_nonneg (hnn a y) (Matrix.pow_apply_nonneg hnn k y c))
      (Finset.mem_univ b))

private lemma swapConfig_two_step_pos {Q n κ : ℕ} (σ : ConfigSpace Q n κ) {i j : Fin n}
    (hval : σ.1 i ≠ σ.1 j) (hw_lt : loadCount σ.1 (σ.1 j) < κ) :
    0 < (glauberMatrix Q n κ ^ 3) σ (swapConfig σ i j) := by
  have hnn := (isStochasticMatrix_glauberMatrix Q n κ).nonneg
  have hij : i ≠ j := fun heq ↦ hval (congrArg σ.1 heq)
  let σ₁ := updateConfig σ i (σ.1 j) (Or.inr hw_lt)
  have hlt2 : loadCount σ₁.1 (σ.1 i) < κ := by
    have hs := loadCount_update_source σ.1 i (Ne.symm hval)
    change loadCount (Function.update σ.1 i (σ.1 j)) (σ.1 i) < κ; have := σ.2 (σ.1 i); omega
  let σ₂ := updateConfig σ₁ j (σ.1 i) (Or.inr hlt2)
  have heq : σ₂ = swapConfig σ i j := Subtype.ext (funext fun m ↦ by
    simp only [σ₂, σ₁, updateConfig, swapConfig, Function.comp_apply]
    by_cases hmj : m = j
    · subst hmj; simp
    · by_cases hmi : m = i
      · subst hmi; simp [hij]
      · simp [hmi, hmj, Equiv.swap_apply_of_ne_of_ne hmi hmj])
  rw [← heq]
  exact pow_step_pos hnn (glauberMatrix_updateConfig_pos σ i (σ.1 j) (Or.inr hw_lt))
    (pow_step_pos hnn (glauberMatrix_updateConfig_pos σ₁ j (σ.1 i) (Or.inr hlt2))
      (by simpa [pow_one] using glauberMatrix_diag_pos σ₂))

/-- When $n < \kappa Q$, exchanging the resources of any two players $i, j$ has strictly positive
$3$-step transition probability under `glauberMatrix Q n κ`. -/
theorem glauberMatrix_pow_three_swapConfig_pos {Q n κ : ℕ} (h : n < κ * Q)
    (σ : ConfigSpace Q n κ) (i j : Fin n) :
    0 < (glauberMatrix Q n κ ^ 3) σ (swapConfig σ i j) := by
  have hnn := (isStochasticMatrix_glauberMatrix Q n κ).nonneg
  by_cases hval : σ.1 i = σ.1 j
  · have hsame : swapConfig σ i j = σ := Subtype.ext (funext fun m ↦ by
      simp only [swapConfig, Function.comp_apply]
      by_cases hmi : m = i <;> [subst hmi; by_cases hmj : m = j]
      · simp [hval]
      · subst hmj; simp [hval]
      · simp [Equiv.swap_apply_of_ne_of_ne hmi hmj])
    rw [hsame]; exact pow_diag_pos_of_diag_pos hnn glauberMatrix_diag_pos σ 3
  · have hij : i ≠ j := fun heq ↦ hval (congrArg σ.1 heq)
    obtain ⟨w, hw_lt⟩ := exists_loadCount_lt_of_lt h σ
    by_cases hwj : w = σ.1 j
    · subst hwj; exact swapConfig_two_step_pos σ hval hw_lt
    · by_cases hwi : w = σ.1 i
      · subst hwi; rw [swapConfig_comm]; exact swapConfig_two_step_pos σ (Ne.symm hval) hw_lt
      · let σ₁ := updateConfig σ i w (Or.inr hw_lt)
        have hlt2 : loadCount σ₁.1 (σ.1 i) < κ := by
          have hs := loadCount_update_source σ.1 i hwi
          change loadCount (Function.update σ.1 i w) (σ.1 i) < κ; have := σ.2 (σ.1 i); omega
        let σ₂ := updateConfig σ₁ j (σ.1 i) (Or.inr hlt2)
        have hσ₁j : σ₁.1 j = σ.1 j := by simp [σ₁, updateConfig, hij.symm]
        have hlt3 : loadCount σ₂.1 (σ.1 j) < κ := by
          have hs := loadCount_update_source σ₁.1 j (hσ₁j ▸ hval)
          rw [hσ₁j] at hs
          have hoth : loadCount σ₁.1 (σ.1 j) = loadCount σ.1 (σ.1 j) :=
            loadCount_update_other σ.1 i (Ne.symm hval) (Ne.symm hwj)
          have hcap_j := σ.2 (σ.1 j)
          change loadCount (Function.update σ₁.1 j (σ.1 i)) (σ.1 j) < κ; omega
        let σ₃ := updateConfig σ₂ i (σ.1 j) (Or.inr hlt3)
        have heq : σ₃ = swapConfig σ i j := Subtype.ext (funext fun m ↦ by
          simp only [σ₃, σ₂, σ₁, updateConfig, swapConfig, Function.comp_apply]
          by_cases hmi : m = i
          · subst hmi; simp
          · by_cases hmj : m = j
            · subst hmj; simp [hij.symm]
            · simp [hmi, hmj, Equiv.swap_apply_of_ne_of_ne hmi hmj])
        rw [← heq]
        exact pow_step_pos hnn (glauberMatrix_updateConfig_pos σ i w (Or.inr hw_lt))
          (pow_step_pos hnn (glauberMatrix_updateConfig_pos σ₁ j (σ.1 i) (Or.inr hlt2))
            (by simpa [pow_one] using glauberMatrix_updateConfig_pos σ₂ i (σ.1 j) (Or.inr hlt3)))

private def hammingConfig {Q n κ : ℕ} (σ τ : ConfigSpace Q n κ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ σ.1 i ≠ τ.1 i)).card

private lemma exists_pow_pos_glauberMatrix {Q n κ : ℕ} (h : n < κ * Q) :
    ∀ d : ℕ, ∀ σ τ : ConfigSpace Q n κ, hammingConfig σ τ ≤ d →
      ∃ k : ℕ, 0 < k ∧ 0 < (glauberMatrix Q n κ ^ k) σ τ
  | 0, σ, τ, hd => by
    have heq : σ = τ := Subtype.ext (funext fun i ↦ by
      by_contra hne
      have : 0 < hammingConfig σ τ :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
      omega)
    subst heq; exact ⟨1, Nat.one_pos, by simpa [pow_one] using glauberMatrix_diag_pos σ⟩
  | d + 1, σ, τ, hd => by
    have hnn := (isStochasticMatrix_glauberMatrix Q n κ).nonneg
    by_cases hzero : hammingConfig σ τ = 0
    · exact exists_pow_pos_glauberMatrix h 0 σ τ (by omega)
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
      have hne_i : σ.1 i ≠ τ.1 i := (Finset.mem_filter.mp hi).2
      let v := τ.1 i
      by_cases hcap : loadCount σ.1 v < κ
      · let σ₁ := updateConfig σ i v (Or.inr hcap)
        have hdec : hammingConfig σ₁ τ < hammingConfig σ τ := Finset.card_lt_card
          ⟨fun m hm ↦ by
            have hm' : σ₁.1 m ≠ τ.1 m := (Finset.mem_filter.mp hm).2
            have hmi : m ≠ i := by intro rfl; simp [σ₁, updateConfig, v] at hm'
            simp only [σ₁, updateConfig, Function.update_apply, hmi, ↓reduceIte] at hm'
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm'⟩,
           fun hsub ↦ by
            have := (Finset.mem_filter.mp (hsub hi)).2; simp [σ₁, updateConfig, v] at this⟩
        obtain ⟨k, _, hk⟩ := exists_pow_pos_glauberMatrix h d σ₁ τ (by omega)
        exact ⟨k + 1, by omega, pow_step_pos hnn
          (glauberMatrix_updateConfig_pos σ i v (Or.inr hcap)) hk⟩
      · push Not at hcap
        have hcap_eq : loadCount σ.1 v = κ := le_antisymm (σ.2 v) hcap
        have hexists_j : ∃ j : Fin n, σ.1 j = v ∧ τ.1 j ≠ v := by
          by_contra! hall
          have hsub : Finset.univ.filter (fun m : Fin n ↦ σ.1 m = v) ⊂
              Finset.univ.filter (fun m : Fin n ↦ τ.1 m = v) :=
            ⟨fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ m,
              hall m (Finset.mem_filter.mp hm).2⟩, fun hss ↦ hne_i
              (Finset.mem_filter.mp (hss (by simp [v]))).2⟩
          have hlt := Finset.card_lt_card hsub; have hτv := τ.2 v
          rw [loadCount_apply] at hcap_eq hτv; omega
        obtain ⟨j, hjσ, hjτ⟩ := hexists_j
        let σ₁ := swapConfig σ i j
        have hdec : hammingConfig σ₁ τ < hammingConfig σ τ := Finset.card_lt_card
          ⟨fun m hm ↦ by
            have hm' : σ₁.1 m ≠ τ.1 m := (Finset.mem_filter.mp hm).2
            by_cases hmi : m = i
            · subst hmi; simp [σ₁, swapConfig, hjσ, v] at hm'
            · by_cases hmj : m = j
              · subst hmj
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hjσ]; exact hjτ.symm⟩
              · simp only [σ₁, swapConfig, Function.comp_apply,
                  Equiv.swap_apply_of_ne_of_ne hmi hmj] at hm'
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm'⟩,
           fun hsub ↦ by
            have := (Finset.mem_filter.mp (hsub hi)).2; simp [σ₁, swapConfig, hjσ, v] at this⟩
        obtain ⟨k, _, hk⟩ := exists_pow_pos_glauberMatrix h d σ₁ τ (by omega)
        refine ⟨3 + k, by omega, ?_⟩
        rw [pow_add, Matrix.mul_apply]
        exact lt_of_lt_of_le (mul_pos (glauberMatrix_pow_three_swapConfig_pos h σ i j) hk)
          (Finset.single_le_sum (fun y _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hnn 3 σ y)
            (Matrix.pow_apply_nonneg hnn k y τ)) (Finset.mem_univ σ₁))

/-- Whenever $n < \kappa Q$, `glauberMatrix Q n κ` is irreducible on `ConfigSpace Q n κ`. -/
theorem isIrreducible_glauberMatrix {Q n κ : ℕ} (h : n < κ * Q) :
    (glauberMatrix Q n κ).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (isStochasticMatrix_glauberMatrix Q n κ).nonneg]
  exact fun σ τ ↦ exists_pow_pos_glauberMatrix h (hammingConfig σ τ) σ τ le_rfl

/-- Whenever $n < \kappa Q$, `glauberMatrix Q n κ` is primitive. -/
theorem isPrimitive_glauberMatrix {Q n κ : ℕ} (h : n < κ * Q) :
    (glauberMatrix Q n κ).IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mpr
    ⟨isIrreducible_glauberMatrix h, isAperiodic_glauberMatrix Q n κ⟩

private lemma eq_of_isPrimitive_stationary {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hprim : P.IsPrimitive) (hstoch : IsStochasticMatrix P)
    {π ν : S → ℝ} (hπ_stat : IsStationaryMeasure P π) (hπ_prob : IsProbDist π)
    (hν_stat : IsStationaryMeasure P ν) (hν_prob : IsProbDist ν) : ν = π := by
  have htend := hprim.tendsto_maxTvDist hstoch hπ_stat hπ_prob
  have hconst : ∀ t : ℕ, tvDistVec ν π ≤ P.maxTvDist π t := fun t ↦ by
    rw [← hν_stat.pow t]; exact Matrix.tvDistVec_vecMul_pow_le_maxTvDist P π t hν_prob
  exact tvDistVec_eq_zero_iff.mp
    (le_antisymm (ge_of_tendsto htend (Eventually.of_forall hconst)) (tvDistVec_nonneg _ _))

/-- Uniqueness of the stationary probability distribution of `glauberMatrix` when $n < \kappa Q$. -/
theorem eq_gibbsDist_of_isStationaryMeasure_glauberMatrix {Q n κ : ℕ} (h : n < κ * Q)
    {ν : ConfigSpace Q n κ → ℝ} (hstat : IsStationaryMeasure (glauberMatrix Q n κ) ν)
    (hprob : IsProbDist ν) : ν = gibbsDist (Q := Q) (n := n) (κ := κ) :=
  eq_of_isPrimitive_stationary (isPrimitive_glauberMatrix h)
    (isStochasticMatrix_glauberMatrix Q n κ) (isStationaryMeasure_glauberMatrix_gibbsDist Q n κ)
    (isProbDist_gibbsDist h.le) hstat hprob

/-- Worst-case total variation distance of the Glauber congestion dynamics at step $t$. -/
noncomputable def glauberMaxTvDist (Q n κ t : ℕ) : ℝ :=
  (glauberMatrix Q n κ).maxTvDist (gibbsDist (Q := Q) (n := n) (κ := κ)) t
/-- Evaluation formula for `glauberMaxTvDist`. -/
lemma glauberMaxTvDist_def (Q n κ t : ℕ) : glauberMaxTvDist Q n κ t =
    (glauberMatrix Q n κ).maxTvDist (gibbsDist (Q := Q) (n := n) (κ := κ)) t := rfl
/-- Worst-case total variation mixing time $T^{\mathrm{mix}}(\varepsilon)$ of Glauber dynamics. -/
noncomputable def glauberMixingTime (Q n κ : ℕ) (ε : ℝ) : ℕ :=
  (glauberMatrix Q n κ).mixingTime (gibbsDist (Q := Q) (n := n) (κ := κ)) ε
/-- Evaluation formula for `glauberMixingTime`. -/
lemma glauberMixingTime_def (Q n κ : ℕ) (ε : ℝ) : glauberMixingTime Q n κ ε =
    (glauberMatrix Q n κ).mixingTime (gibbsDist (Q := Q) (n := n) (κ := κ)) ε := rfl

/-- When $n < \kappa Q$, `glauberMaxTvDist Q n κ t` converges to $0$ as $t \to \infty$. -/
theorem tendsto_glauberMaxTvDist {Q n κ : ℕ} (h : n < κ * Q) :
    Tendsto (glauberMaxTvDist Q n κ) atTop (𝓝 0) :=
  (isPrimitive_glauberMatrix h).tendsto_maxTvDist (isStochasticMatrix_glauberMatrix Q n κ)
    (isStationaryMeasure_glauberMatrix_gibbsDist Q n κ) (isProbDist_gibbsDist h.le)

/-- For $n < \kappa Q$ and $\varepsilon > 0$, `glauberMaxTvDist` at `glauberMixingTime` is at
most $\varepsilon$. -/
theorem glauberMaxTvDist_glauberMixingTime_le {Q n κ : ℕ} (h : n < κ * Q) {ε : ℝ} (hε : 0 < ε) :
    glauberMaxTvDist Q n κ (glauberMixingTime Q n κ ε) ≤ ε :=
  (isPrimitive_glauberMatrix h).maxTvDist_mixingTime_le (isStochasticMatrix_glauberMatrix Q n κ)
    (isStationaryMeasure_glauberMatrix_gibbsDist Q n κ) (isProbDist_gibbsDist h.le) hε


end Papers.arxiv_2502_06071
