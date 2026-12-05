module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliezer da Silva, Arto Klami, Diego
   Mesquita, Iñigo Urteaga, "On the Identifiability of Tensor Ranks via Prior Predictive
   Matching", arXiv:2510.14523 (v2), https://arxiv.org/abs/2510.14523. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14523.TensorRing
public import PaperLib.LinearAlgebra.Matrix.CirculantDFT

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tensor Ring Identifiability and Circulant DFT Invertibility

Formalizes the rank identifiability analysis and circulant DFT invertibility (`thm:TR-ident`)
from Appendix A.4 (`app:tensor_ring`) and Appendix B.1 of
*On the Identifiability of Tensor Ranks via Prior Predictive Matching* (`arXiv:2510.14523v2`):

* Sharp direct TR rank identifiability (`trXi`, `tr_xi_eq_rank`) and diagonal log-linear recovery
  (`trDirectDesignMatrix`, `trDirectLogLinearSystem`, `trDirectReducedLogLinearSystem`,
  `tr_direct_log_rank_unique`), showing `ξ_p = r_p` directly for all `M ≥ 3`.
* Circulant matrix DFT eigenvalue formula `λ_k = 1 + 2i sin(2πk/M)`, invertibility for all
  `M ≥ 3`, and closed-form Fourier inversion (`trCirculantFirstRow`, `trCirculantMatrix`,
  `trCirculantEigenvalue_eq`, `trCirculantMatrix_det_ne_zero`, `trCirculantMatrix_isUnit`,
  `thm_TR_ident`, `trCirculantMatrix_dft_solve`, `trCirculantEigenvalue_three`).

Disproofs and the `StandardBorelSpace` joint non-vacuity witness live in
`Papers.arxiv_2510_14523.TensorRingWitness`.
-/

public section

namespace Papers.arxiv_2510_14523

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

/-! ### 1. Sharp Direct TR Rank Identifiability (`ξ_p = r_p`) and Log-Linear System -/

section TRIdentifiability

/-- Direct TR rank statistic `ξ_p = (E[Y])^2 * v_{p, p+1} / (v_p * v_{p+1})`. -/
noncomputable def trXi (eY v_p v_pp1 v_adj : ℝ) : ℝ :=
  eY ^ 2 * v_adj / (v_p * v_pp1)

theorem trXi_def : trXi = fun eY v_p v_pp1 v_adj ↦ eY ^ 2 * v_adj / (v_p * v_pp1) := by rfl

@[simp, grind =]
theorem trXi_apply (eY v_p v_pp1 v_adj : ℝ) :
    trXi eY v_p v_pp1 v_adj = eY ^ 2 * v_adj / (v_p * v_pp1) := by rfl

private lemma tr_three_distinct {M : ℕ} [NeZero M] (hM : 3 ≤ M) (p : Fin M) :
    p ≠ p + 1 ∧ p - 1 ≠ p ∧ p - 1 ≠ p + 1 := by
  have h10 : (1 : Fin M) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    change 1 % M = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have h11 : (1 : Fin M) + 1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < M),
      Nat.mod_eq_of_lt (by omega : 2 < M)] at hv
    omega
  refine ⟨fun h ↦ h10 (add_left_cancel (by rw [add_zero]; exact h.symm)),
    fun h ↦ h10 (add_left_cancel (by rw [add_zero]; exact (sub_eq_iff_eq_add.mp h).symm)),
    fun h ↦ ?_⟩
  have h' := sub_eq_iff_eq_add.mp h
  rw [add_assoc] at h'
  exact h11 (add_left_cancel (h'.symm.trans (add_zero p).symm))

private lemma prod_sdiff_insert_eq {M : ℕ} (S : Finset (Fin M)) {a : Fin M} (ha : a ∉ S)
    (f : Fin M → ℝ) :
    ∏ k ∈ Finset.univ \ S, f k = f a * ∏ k ∈ Finset.univ \ insert a S, f k := by
  have hset : Finset.univ \ S = insert a (Finset.univ \ insert a S) := by
    ext k; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and]
    by_cases hka : k = a <;> simp [hka, ha]
  rw [hset, Finset.prod_insert (by simp)]

/-- **Sharp Direct TR Rank Identifiability**: for all `M ≥ 3` and every mode `p : Fin M`, the
moment ratio `ξ_p = (E[Y])^2 * v_{p, p+1} / (v_p * v_{p+1})` equals `r_p` directly (without
circulant inversion). -/
theorem tr_xi_eq_rank {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M] (hM : 3 ≤ M) {N r : Fin M → ℕ}
    {θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ} {μ σSq : Fin M → ℝ}
    {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
    (hθ : IsTRPrior P N r θ μ σSq) (hobs : IsCondObsTensor P (trRate θ) Y φ)
    (hN : ∀ m, 2 ≤ N m) (hr : ∀ k, 0 < r k) (hμ : ∀ k, μ k ≠ 0) (p : Fin M)
    (hσp : σSq p ≠ 0) (hσpp1 : σSq (p + 1) ≠ 0) (i₀ : TensorIndex N)
    (C_obs : Finset (Fin M) → ℝ)
    (hC : ∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
      C_obs T = cov[Y i, Y j; P]) :
    trXi (∫ ω, Y i₀ ω ∂P) (pureTerm C_obs {p}) (pureTerm C_obs {p + 1})
      (pureTerm C_obs {p, p + 1}) = (r p : ℝ) := by
  obtain ⟨hp_pp1, hm1_p, hm1_pp1⟩ := tr_three_distinct hM p
  rw [trXi_apply, tr_obsMean_sq hθ hobs i₀,
    tr_obsPureTerm_singleton_true hM hθ hobs hN C_obs hC p,
    tr_obsPureTerm_singleton_true hM hθ hobs hN C_obs hC (p + 1),
    tr_obsPureTerm_adj_true hM hθ hobs hN C_obs hC p,
    add_sub_cancel_right]
  have hmean_split : (∏ k : Fin M, (r k : ℝ) * μ k) ^ 2 =
      (∏ k : Fin M, (r k : ℝ) ^ 2) * ∏ k : Fin M, μ k ^ 2 := by
    rw [Finset.prod_mul_distrib, mul_pow, Finset.prod_pow, Finset.prod_pow]
  let S₃ : Finset (Fin M) := {p - 1, p, p + 1}
  have hr_univ : ∏ k : Fin M, (r k : ℝ) ^ 2 =
      (r (p - 1) : ℝ) ^ 2 * (r p : ℝ) ^ 2 * (r (p + 1) : ℝ) ^ 2 *
        ∏ k ∈ Finset.univ \ S₃, (r k : ℝ) ^ 2 := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S₃)]
    have hm1_notin : p - 1 ∉ ({p, p + 1} : Finset (Fin M)) := by simp [hm1_p, hm1_pp1]
    rw [show S₃ = insert (p - 1) {p, p + 1} from rfl, Finset.prod_insert hm1_notin,
      Finset.prod_pair hp_pp1]
    ring
  have hr_left : ∏ k ∈ Finset.univ \ ({p - 1, p} : Finset (Fin M)), (r k : ℝ) ^ 2 =
      (r (p + 1) : ℝ) ^ 2 * ∏ k ∈ Finset.univ \ S₃, (r k : ℝ) ^ 2 := by
    have hnotin : p + 1 ∉ ({p - 1, p} : Finset (Fin M)) := by
      simp [hm1_pp1.symm, hp_pp1.symm]
    rw [prod_sdiff_insert_eq ({p - 1, p} : Finset (Fin M)) hnotin]
    have hset : insert (p + 1) ({p - 1, p} : Finset (Fin M)) = S₃ := by
      ext k; simp [S₃]; tauto
    rw [hset]
  have hr_right : ∏ k ∈ Finset.univ \ ({p, p + 1} : Finset (Fin M)), (r k : ℝ) ^ 2 =
      (r (p - 1) : ℝ) ^ 2 * ∏ k ∈ Finset.univ \ S₃, (r k : ℝ) ^ 2 := by
    have hnotin : p - 1 ∉ ({p, p + 1} : Finset (Fin M)) := by simp [hm1_p, hm1_pp1]
    exact prod_sdiff_insert_eq ({p, p + 1} : Finset (Fin M)) hnotin _
  have hμ_univ : ∏ k : Fin M, μ k ^ 2 =
      μ p ^ 2 * μ (p + 1) ^ 2 * ∏ k ∈ Finset.univ \ ({p, p + 1} : Finset (Fin M)), μ k ^ 2 := by
    rw [← Finset.prod_sdiff (Finset.subset_univ ({p, p + 1} : Finset (Fin M))),
      Finset.prod_pair hp_pp1]
    ring
  have hμ_p : ∏ k ∈ Finset.univ \ ({p} : Finset (Fin M)), μ k ^ 2 =
      μ (p + 1) ^ 2 * ∏ k ∈ Finset.univ \ ({p, p + 1} : Finset (Fin M)), μ k ^ 2 := by
    have hset : insert (p + 1) ({p} : Finset (Fin M)) = {p, p + 1} := by
      ext k; simp [or_comm]
    rw [prod_sdiff_insert_eq ({p} : Finset (Fin M)) (Finset.notMem_singleton.mpr hp_pp1.symm),
      hset]
  have hμ_pp1 : ∏ k ∈ Finset.univ \ ({p + 1} : Finset (Fin M)), μ k ^ 2 =
      μ p ^ 2 * ∏ k ∈ Finset.univ \ ({p, p + 1} : Finset (Fin M)), μ k ^ 2 := by
    exact prod_sdiff_insert_eq ({p + 1} : Finset (Fin M)) (Finset.notMem_singleton.mpr hp_pp1) _
  rw [hmean_split, hr_univ, hr_left, hr_right, hμ_univ, hμ_p, hμ_pp1]
  have hr0 : ∀ k, (r k : ℝ) ≠ 0 := fun k ↦ Nat.cast_ne_zero.mpr (hr k).ne'
  have hr_rest : (∏ k ∈ Finset.univ \ S₃, (r k : ℝ) ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero 2 (hr0 k)
  have hμ_rest : (∏ k ∈ Finset.univ \ ({p, p + 1} : Finset (Fin M)), μ k ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero 2 (hμ k)
  have hμp := hμ p; have hμpp1 := hμ (p + 1)
  have hr_m1 := hr0 (p - 1); have hr_p := hr0 p; have hr_pp1 := hr0 (p + 1)
  dsimp only [S₃] at hr_rest
  dsimp only [S₃]
  field_simp

/-- Design matrix for the `(1 + 2M) × (M + 2M)` TR log-linear system encoding `(E[Y])^2`,
`v_{p}`, and `v_{p, p+1}` for all `p : Fin M`. -/
def trDirectDesignMatrix (M : ℕ) [NeZero M] :
    Matrix (Fin (1 + M + M)) (Fin M ⊕ Fin (M + M)) ℝ :=
  Matrix.of fun row col ↦
    if row.1 = 0 then
      Sum.elim (fun _ ↦ (2 : ℝ)) (Fin.addCases (fun _ ↦ 1) (fun _ ↦ 0)) col
    else if h1 : row.1 < 1 + M then
      let p : Fin M := ⟨row.1 - 1, by have := NeZero.pos M; omega⟩
      Sum.elim (fun ℓ ↦ (trAlpha {p} ℓ : ℝ))
        (Fin.addCases (fun m ↦ if m = p then 0 else 1) (fun m ↦ if m = p then 1 else 0)) col
    else
      let p : Fin M := ⟨row.1 - (1 + M), by have := row.2; omega⟩
      Sum.elim (fun ℓ ↦ (trAlpha {p, p + 1} ℓ : ℝ))
        (Fin.addCases (fun m ↦ if m = p ∨ m = p + 1 then 0 else 1)
          (fun m ↦ if m = p ∨ m = p + 1 then 1 else 0)) col

theorem trDirectDesignMatrix_def (M : ℕ) [NeZero M] :
    trDirectDesignMatrix M = Matrix.of fun row col ↦
      if row.1 = 0 then
        Sum.elim (fun _ ↦ (2 : ℝ)) (Fin.addCases (fun _ ↦ 1) (fun _ ↦ 0)) col
      else if h1 : row.1 < 1 + M then
        let p : Fin M := ⟨row.1 - 1, by have := NeZero.pos M; omega⟩
        Sum.elim (fun ℓ ↦ (trAlpha {p} ℓ : ℝ))
          (Fin.addCases (fun m ↦ if m = p then 0 else 1) (fun m ↦ if m = p then 1 else 0)) col
      else
        let p : Fin M := ⟨row.1 - (1 + M), by have := row.2; omega⟩
        Sum.elim (fun ℓ ↦ (trAlpha {p, p + 1} ℓ : ℝ))
          (Fin.addCases (fun m ↦ if m = p ∨ m = p + 1 then 0 else 1)
            (fun m ↦ if m = p ∨ m = p + 1 then 1 else 0)) col := by rfl

@[simp, grind =]
theorem trDirectDesignMatrix_apply (M : ℕ) [NeZero M] (row : Fin (1 + M + M))
    (col : Fin M ⊕ Fin (M + M)) :
    trDirectDesignMatrix M row col =
      if row.1 = 0 then
        Sum.elim (fun _ ↦ (2 : ℝ)) (Fin.addCases (fun _ ↦ 1) (fun _ ↦ 0)) col
      else if h1 : row.1 < 1 + M then
        let p : Fin M := ⟨row.1 - 1, by have := NeZero.pos M; omega⟩
        Sum.elim (fun ℓ ↦ (trAlpha {p} ℓ : ℝ))
          (Fin.addCases (fun m ↦ if m = p then 0 else 1) (fun m ↦ if m = p then 1 else 0)) col
      else
        let p : Fin M := ⟨row.1 - (1 + M), by have := row.2; omega⟩
        Sum.elim (fun ℓ ↦ (trAlpha {p, p + 1} ℓ : ℝ))
          (Fin.addCases (fun m ↦ if m = p ∨ m = p + 1 then 0 else 1)
            (fun m ↦ if m = p ∨ m = p + 1 then 1 else 0)) col := by rfl

/-- Nuisance log-moment vector `(log(μ_0^2), ..., log(σ_0^2), ...)` for TR. -/
noncomputable def trDirectLogNuisance {M : ℕ} (μ σSq : Fin M → ℝ) : Fin (M + M) → ℝ :=
  Fin.addCases (fun m ↦ Real.log (μ m ^ 2)) (fun m ↦ Real.log (σSq m))

theorem trDirectLogNuisance_def {M : ℕ} (μ σSq : Fin M → ℝ) :
    trDirectLogNuisance μ σSq =
      Fin.addCases (fun m ↦ Real.log (μ m ^ 2)) (fun m ↦ Real.log (σSq m)) := by rfl

@[simp, grind =]
theorem trDirectLogNuisance_apply {M : ℕ} (μ σSq : Fin M → ℝ) (k : Fin (M + M)) :
    trDirectLogNuisance μ σSq k =
      Fin.addCases (fun m ↦ Real.log (μ m ^ 2)) (fun m ↦ Real.log (σSq m)) k := by rfl

/-- Observable log-moment right-hand side vector for `trDirectLogLinearSystem`. -/
noncomputable def trDirectLogRhs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {M : ℕ}
    [NeZero M] {N : Fin M → ℕ} (Y : TensorIndex N → Ω → ℝ) (i₀ : TensorIndex N)
    (C_obs : Finset (Fin M) → ℝ) : Fin (1 + M + M) → ℝ :=
  fun row ↦
    if row.1 = 0 then Real.log ((∫ ω, Y i₀ ω ∂P) ^ 2)
    else if h1 : row.1 < 1 + M then
      Real.log (pureTerm C_obs {⟨row.1 - 1, by have := NeZero.pos M; omega⟩})
    else
      let p : Fin M := ⟨row.1 - (1 + M), by have := row.2; omega⟩
      Real.log (pureTerm C_obs {p, p + 1})

theorem trDirectLogRhs_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {M : ℕ}
    [NeZero M] {N : Fin M → ℕ} (Y : TensorIndex N → Ω → ℝ) (i₀ : TensorIndex N)
    (C_obs : Finset (Fin M) → ℝ) :
    trDirectLogRhs P Y i₀ C_obs = fun row ↦
      if row.1 = 0 then Real.log ((∫ ω, Y i₀ ω ∂P) ^ 2)
      else if h1 : row.1 < 1 + M then
        Real.log (pureTerm C_obs {⟨row.1 - 1, by have := NeZero.pos M; omega⟩})
      else
        let p : Fin M := ⟨row.1 - (1 + M), by have := row.2; omega⟩
        Real.log (pureTerm C_obs {p, p + 1}) := by rfl

@[simp, grind =]
theorem trDirectLogRhs_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {M : ℕ}
    [NeZero M] {N : Fin M → ℕ} (Y : TensorIndex N → Ω → ℝ) (i₀ : TensorIndex N)
    (C_obs : Finset (Fin M) → ℝ) (row : Fin (1 + M + M)) :
    trDirectLogRhs P Y i₀ C_obs row =
      if row.1 = 0 then Real.log ((∫ ω, Y i₀ ω ∂P) ^ 2)
      else if h1 : row.1 < 1 + M then
        Real.log (pureTerm C_obs {⟨row.1 - 1, by have := NeZero.pos M; omega⟩})
      else
        let p : Fin M := ⟨row.1 - (1 + M), by have := row.2; omega⟩
        Real.log (pureTerm C_obs {p, p + 1}) := by rfl

/-- Elimination matrix `M × (1 + 2M)` extracting
`log ξ_p = log((E[Y])^2) - log v_p - log v_{p+1} + log v_{p, p+1}` for each mode `p : Fin M`. -/
def trDirectElimMatrix (M : ℕ) [NeZero M] : Matrix (Fin M) (Fin (1 + M + M)) ℝ :=
  Matrix.of fun p row ↦
    (if row = ⟨0, by omega⟩ then (1 : ℝ) else 0) -
    (if row = ⟨1 + p.1, by omega⟩ then 1 else 0) -
    (if row = ⟨1 + (p + 1).1, by have := (p + 1).2; omega⟩ then 1 else 0) +
    (if row = ⟨1 + M + p.1, by omega⟩ then 1 else 0)

theorem trDirectElimMatrix_def (M : ℕ) [NeZero M] :
    trDirectElimMatrix M = Matrix.of fun p row ↦
      (if row = ⟨0, by omega⟩ then (1 : ℝ) else 0) -
      (if row = ⟨1 + p.1, by omega⟩ then 1 else 0) -
      (if row = ⟨1 + (p + 1).1, by have := (p + 1).2; omega⟩ then 1 else 0) +
      (if row = ⟨1 + M + p.1, by omega⟩ then 1 else 0) := by rfl

@[simp, grind =]
theorem trDirectElimMatrix_apply (M : ℕ) [NeZero M] (p : Fin M) (row : Fin (1 + M + M)) :
    trDirectElimMatrix M p row =
      (if row = ⟨0, by omega⟩ then (1 : ℝ) else 0) -
      (if row = ⟨1 + p.1, by omega⟩ then 1 else 0) -
      (if row = ⟨1 + (p + 1).1, by have := (p + 1).2; omega⟩ then 1 else 0) +
      (if row = ⟨1 + M + p.1, by omega⟩ then 1 else 0) := by rfl

private lemma sum_ite_not_mem_eq {M : ℕ} (S : Finset (Fin M)) (g : Fin M → ℝ) :
    ∑ m : Fin M, (if m ∈ S then (0 : ℝ) else 1) * g m = ∑ m ∈ Finset.univ \ S, g m := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m ↦ m ∈ S)]
  have h1 : (∑ m ∈ Finset.univ.filter (fun m ↦ m ∈ S),
      (if m ∈ S then (0 : ℝ) else 1) * g m) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by simp [(Finset.mem_filter.mp hm).2]
  have h2 : Finset.univ.filter (fun m : Fin M ↦ m ∉ S) = Finset.univ \ S := by ext m; simp
  rw [h1, zero_add, h2]
  exact Finset.sum_congr rfl fun m hm ↦ by simp [(Finset.mem_sdiff.mp hm).2]

private lemma sum_ite_mem_eq {M : ℕ} (S : Finset (Fin M)) (g : Fin M → ℝ) :
    ∑ m : Fin M, (if m ∈ S then (1 : ℝ) else 0) * g m = ∑ m ∈ S, g m := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m ↦ m ∈ S)]
  have h2 : (∑ m ∈ Finset.univ.filter (fun m ↦ m ∉ S),
      (if m ∈ S then (1 : ℝ) else 0) * g m) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by simp [(Finset.mem_filter.mp hm).2]
  have h1 : Finset.univ.filter (fun m : Fin M ↦ m ∈ S) = S := by ext m; simp
  rw [h2, add_zero, h1]
  exact Finset.sum_congr rfl fun m hm ↦ by simp [hm]

private lemma log_trMonomial {M : ℕ} [NeZero M] {r : Fin M → ℕ} {μ σSq : Fin M → ℝ}
    {S : Finset (Fin M)} (hr : ∀ ℓ, 0 < r ℓ) (hμ : ∀ p, μ p ≠ 0) (hσ : ∀ p ∈ S, σSq p ≠ 0) :
    Real.log (trMonomial r μ σSq S) =
      ∑ ℓ : Fin M, (trAlpha S ℓ : ℝ) * Real.log (r ℓ) +
        (∑ p ∈ S, Real.log (σSq p)) + ∑ p ∈ Finset.univ \ S, Real.log (μ p ^ 2) := by
  have hr_ne : ∀ ℓ, (r ℓ : ℝ) ^ trAlpha S ℓ ≠ 0 :=
    fun ℓ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr (hr ℓ).ne')
  have hσ_ne : (∏ p ∈ S, σSq p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hσ
  have hμ_ne : (∏ p ∈ Finset.univ \ S, μ p ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero 2 (hμ p)
  rw [trMonomial_def, Real.log_mul (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ hr_ne ℓ)
      hσ_ne) hμ_ne,
    Real.log_mul (Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ hr_ne ℓ) hσ_ne,
    Real.log_prod (fun ℓ _ ↦ hr_ne ℓ), Real.log_prod hσ,
    Real.log_prod (fun p _ ↦ pow_ne_zero 2 (hμ p))]
  simp [Real.log_pow]

private lemma trDirectElim_mul_apply {M : ℕ} [NeZero M] (p : Fin M)
    (col : Fin M ⊕ Fin (M + M)) :
    (trDirectElimMatrix M * trDirectDesignMatrix M) p col =
      trDirectDesignMatrix M ⟨0, by omega⟩ col -
        trDirectDesignMatrix M ⟨1 + p.1, by omega⟩ col -
        trDirectDesignMatrix M ⟨1 + (p + 1).1, by have := (p + 1).2; omega⟩ col +
        trDirectDesignMatrix M ⟨1 + M + p.1, by omega⟩ col := by
  rw [Matrix.mul_apply]
  simp only [trDirectElimMatrix_apply, add_mul, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

section TRDirectIdent

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {M : ℕ} [NeZero M] (hM : 3 ≤ M) {N r : Fin M → ℕ}
  (hN : ∀ m, 2 ≤ N m) (hr : ∀ k, 0 < r k) {θ : (p : Fin M) → TRCoreIdx r N p → Ω → ℝ}
  {μ σSq : Fin M → ℝ} {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
  (hθ : IsTRPrior P N r θ μ σSq) (hobs : IsCondObsTensor P (trRate θ) Y φ)
  (hμ : ∀ k, μ k ≠ 0) (hσ : ∀ k, σSq k ≠ 0) (i₀ : TensorIndex N)
  (C_obs : Finset (Fin M) → ℝ)
  (hC : ∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
    C_obs T = cov[Y i, Y j; P])
include hM hN hr hθ hobs hμ hσ i₀ C_obs hC

/-- Explicit `LogLinearSystem (1 + M + M) M (M + M)` for the TR model. -/
noncomputable def trDirectLogLinearSystem : LogLinearSystem (1 + M + M) M (M + M) where
  A := trDirectDesignMatrix M
  logRanks := fun ℓ ↦ Real.log (r ℓ : ℝ)
  logNuisance := trDirectLogNuisance μ σSq
  rhs := trDirectLogRhs P Y i₀ C_obs
  eq_rhs := by
    ext row
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_add]
    simp only [trDirectDesignMatrix_apply, trDirectLogRhs_apply]
    by_cases h0 : row.1 = 0
    · simp only [h0, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, trDirectLogNuisance_apply,
        Fin.addCases_left, Fin.addCases_right, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
      have hsq : (∏ k : Fin M, (r k : ℝ) * μ k) ^ 2 =
          (∏ k : Fin M, (r k : ℝ) ^ 2) * ∏ k : Fin M, μ k ^ 2 := by
        rw [Finset.prod_mul_distrib, mul_pow, Finset.prod_pow, Finset.prod_pow]
      have hr2 : ∀ k : Fin M, (r k : ℝ) ^ 2 ≠ 0 :=
        fun k ↦ pow_ne_zero 2 (Nat.cast_ne_zero.mpr (hr k).ne')
      have hμ2 : ∀ k : Fin M, μ k ^ 2 ≠ 0 := fun k ↦ pow_ne_zero 2 (hμ k)
      rw [tr_obsMean_sq hθ hobs i₀, hsq,
        Real.log_mul (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hr2 k)
          (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hμ2 k),
        Real.log_prod (fun k _ ↦ hr2 k), Real.log_prod (fun k _ ↦ hμ2 k)]
      simp [Real.log_pow]
    · by_cases h1 : row.1 < 1 + M
      · let p : Fin M := ⟨row.1 - 1, by have := NeZero.pos M; omega⟩
        simp only [h0, ↓reduceIte, h1, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr,
          trDirectLogNuisance_apply, Fin.addCases_left, Fin.addCases_right]
        change (∑ x : Fin M, (trAlpha {p} x : ℝ) * Real.log (r x : ℝ)) +
            ((∑ x : Fin M, (if x = p then 0 else 1) * Real.log (μ x ^ 2)) +
              ∑ x : Fin M, (if x = p then 1 else 0) * Real.log (σSq x)) =
          Real.log (pureTerm C_obs {p})
        have hsub : ({p} : Finset (Fin M)) ⊂ Finset.univ :=
          Finset.ssubset_univ_iff.mpr fun heq ↦ by
            have hc := congrArg Finset.card heq; simp at hc; omega
        rw [tr_pureTerm_obs hθ hobs hN (Finset.singleton_nonempty p) hsub C_obs
            (fun T hT ↦ hC T (lt_of_le_of_lt hT hsub)),
          log_trMonomial hr hμ (fun q _ ↦ hσ q)]
        have hs1 := sum_ite_not_mem_eq ({p} : Finset (Fin M)) (fun m ↦ Real.log (μ m ^ 2))
        have hs2 := sum_ite_mem_eq ({p} : Finset (Fin M)) (fun m ↦ Real.log (σSq m))
        simp only [Finset.mem_singleton] at hs1 hs2
        rw [hs1, hs2]; ring
      · let p : Fin M := ⟨row.1 - (1 + M), by have := row.2; omega⟩
        simp only [h0, ↓reduceIte, h1, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr,
          trDirectLogNuisance_apply, Fin.addCases_left, Fin.addCases_right]
        change (∑ x : Fin M, (trAlpha {p, p + 1} x : ℝ) * Real.log (r x : ℝ)) +
            ((∑ x : Fin M, (if x = p ∨ x = p + 1 then 0 else 1) * Real.log (μ x ^ 2)) +
              ∑ x : Fin M, (if x = p ∨ x = p + 1 then 1 else 0) * Real.log (σSq x)) =
          Real.log (pureTerm C_obs {p, p + 1})
        have hp_pp1 := (tr_three_distinct hM p).1
        have hsub : ({p, p + 1} : Finset (Fin M)) ⊂ Finset.univ :=
          Finset.ssubset_univ_iff.mpr fun heq ↦ by
            have hc := congrArg Finset.card heq
            rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hp_pp1] at hc; omega
        rw [tr_pureTerm_obs hθ hobs hN (Finset.insert_nonempty p {p + 1}) hsub C_obs
            (fun T hT ↦ hC T (lt_of_le_of_lt hT hsub)),
          log_trMonomial hr hμ (fun q _ ↦ hσ q)]
        have hs1 := sum_ite_not_mem_eq ({p, p + 1} : Finset (Fin M)) (fun m ↦ Real.log (μ m ^ 2))
        have hs2 := sum_ite_mem_eq ({p, p + 1} : Finset (Fin M)) (fun m ↦ Real.log (σSq m))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs1 hs2
        rw [hs1, hs2]; ring

@[simp] theorem trDirectLogLinearSystem_A :
    (trDirectLogLinearSystem hM hN hr hθ hobs hμ hσ i₀ C_obs hC).A =
      trDirectDesignMatrix M := by rfl

@[simp] theorem trDirectLogLinearSystem_logRanks :
    (trDirectLogLinearSystem hM hN hr hθ hobs hμ hσ i₀ C_obs hC).logRanks =
      fun ℓ ↦ Real.log (r ℓ : ℝ) := by rfl

@[simp] theorem trDirectLogLinearSystem_logNuisance :
    (trDirectLogLinearSystem hM hN hr hθ hobs hμ hσ i₀ C_obs hC).logNuisance =
      trDirectLogNuisance μ σSq := by rfl

@[simp] theorem trDirectLogLinearSystem_rhs :
    (trDirectLogLinearSystem hM hN hr hθ hobs hμ hσ i₀ C_obs hC).rhs =
      trDirectLogRhs P Y i₀ C_obs := by rfl

/-- Reduced diagonal log-linear system for TR obtained by `trDirectElimMatrix`. -/
noncomputable def trDirectReducedLogLinearSystem :
    ReducedLogLinearSystem
      (trDirectLogLinearSystem hM hN hr hθ hobs hμ hσ i₀ C_obs hC) M where
  elim := trDirectElimMatrix M
  elim_nuisance := by
    intro p k
    rw [trDirectLogLinearSystem_A hM hN hr hθ hobs hμ hσ i₀ C_obs hC, trDirectElim_mul_apply]
    simp only [trDirectDesignMatrix_apply, ↓reduceIte,
      show 1 + p.1 ≠ 0 from (Nat.add_pos_left Nat.one_pos _).ne',
      show 1 + p.1 < 1 + M from by have := p.2; omega,
      show 1 + (p + 1).1 ≠ 0 from (Nat.add_pos_left Nat.one_pos _).ne',
      show 1 + (p + 1).1 < 1 + M from by have := (p + 1).2; omega,
      show 1 + M + p.1 ≠ 0 from by omega, show ¬ (1 + M + p.1 < 1 + M) from by omega,
      ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inr]
    have hp0 : (⟨p.1, p.2⟩ : Fin M) = p := Fin.ext rfl
    have hp1 : (⟨(p + 1).1, (p + 1).2⟩ : Fin M) = p + 1 := Fin.ext rfl
    have hM1 : M ≠ 1 := by omega
    rw [hp0, hp1]
    rcases Nat.lt_or_ge k.1 M with hlt | hge
    · obtain ⟨m, rfl⟩ : ∃ m : Fin M, k = Fin.castAdd M m := ⟨⟨k.1, hlt⟩, Fin.ext rfl⟩
      simp only [Fin.addCases_left]
      by_cases hmp : m = p <;> by_cases hmp1 : m = p + 1 <;> simp [hmp, hmp1, hM1]
    · obtain ⟨m, rfl⟩ : ∃ m : Fin M, k = Fin.natAdd M m :=
        ⟨⟨k.1 - M, by have := k.2; omega⟩, Fin.ext (by simp; omega)⟩
      simp only [Fin.addCases_right]
      by_cases hmp : m = p <;> by_cases hmp1 : m = p + 1 <;> simp [hmp, hmp1, hM1]

@[simp] theorem trDirectReducedLogLinearSystem_elim :
    (trDirectReducedLogLinearSystem hM hN hr hθ hobs hμ hσ i₀ C_obs hC).elim =
      trDirectElimMatrix M := by rfl

/-- The reduced TR log-rank matrix equals the `M × M` identity matrix. -/
theorem trDirectReducedMatrix_eq_one :
    (trDirectReducedLogLinearSystem hM hN hr hθ hobs hμ hσ i₀ C_obs hC).reducedMatrix = 1 := by
  ext p ℓ
  rw [ReducedLogLinearSystem.reducedMatrix_apply,
    trDirectReducedLogLinearSystem_elim hM hN hr hθ hobs hμ hσ i₀ C_obs hC,
    trDirectLogLinearSystem_A hM hN hr hθ hobs hμ hσ i₀ C_obs hC, trDirectElim_mul_apply]
  simp only [trDirectDesignMatrix_apply, ↓reduceIte,
    show 1 + p.1 ≠ 0 from (Nat.add_pos_left Nat.one_pos _).ne',
    show 1 + p.1 < 1 + M from by have := p.2; omega,
    show 1 + (p + 1).1 ≠ 0 from (Nat.add_pos_left Nat.one_pos _).ne',
    show 1 + (p + 1).1 < 1 + M from by have := (p + 1).2; omega,
    show 1 + M + p.1 ≠ 0 from by omega, show ¬ (1 + M + p.1 < 1 + M) from by omega,
    ↓reduceDIte, Nat.add_sub_cancel_left, Sum.elim_inl]
  have hp0 : (⟨p.1, p.2⟩ : Fin M) = p := Fin.ext rfl
  have hp1 : (⟨(p + 1).1, (p + 1).2⟩ : Fin M) = p + 1 := Fin.ext rfl
  rw [hp0, hp1, Matrix.one_apply]
  obtain ⟨hp_pp1, hm1_p, hm1_pp1⟩ := tr_three_distinct hM p
  have hM1 : M ≠ 1 := by omega
  by_cases hℓp : ℓ = p
  · subst hℓp
    have hp1_ne : ℓ + 1 ≠ ℓ := hp_pp1.symm
    simp [trAlpha_def, hp1_ne]; norm_num
  · have hℓp1 : ℓ + 1 ≠ p + 1 := fun h ↦ hℓp (add_right_cancel h)
    by_cases hℓm1 : ℓ = p - 1
    · subst hℓm1
      have h1 : p - 1 + 1 = p := sub_add_cancel p 1
      simp [trAlpha_def, hℓp, hm1_pp1, h1, hM1, hm1_p.symm]
    · have hℓ_ne_p : ℓ + 1 ≠ p := fun h ↦ hℓm1 (eq_sub_of_add_eq h)
      by_cases hℓpp1 : ℓ = p + 1
      · subst hℓpp1
        simp [trAlpha_def, hℓp, hℓp1, hℓ_ne_p, hM1]
      · simp [trAlpha_def, hℓp, Ne.symm hℓp, hℓp1, hℓ_ne_p, hℓpp1]

/-- The reduced TR log-rank matrix has injective `mulVec`. -/
theorem trDirectReducedMatrix_injective :
    Function.Injective (trDirectReducedLogLinearSystem
      hM hN hr hθ hobs hμ hσ i₀ C_obs hC).reducedMatrix.mulVec := by
  rw [trDirectReducedMatrix_eq_one]
  intro x y hxy
  simpa only [Matrix.one_mulVec] using hxy

/-- Uniqueness of all `M` TR ranks `(r_0, ..., r_{M-1})` from the direct diagonal log-linear
system via `identifiable_of_reduced_injective`. -/
theorem tr_direct_log_rank_unique {x_r' : Fin M → ℝ} {x_nuis' : Fin (M + M) → ℝ}
    (hsol : trDirectDesignMatrix M *ᵥ Sum.elim x_r' x_nuis' = trDirectLogRhs P Y i₀ C_obs) :
    (∀ p : Fin M, x_r' p = Real.log (r p : ℝ)) ∧
      (∀ p : Fin M, Real.exp (x_r' p) = (r p : ℝ)) := by
  rw [← trDirectLogLinearSystem_A hM hN hr hθ hobs hμ hσ i₀ C_obs hC,
    ← trDirectLogLinearSystem_rhs hM hN hr hθ hobs hμ hσ i₀ C_obs hC] at hsol
  have hid := identifiable_of_reduced_injective
    (trDirectReducedLogLinearSystem hM hN hr hθ hobs hμ hσ i₀ C_obs hC)
    (trDirectReducedMatrix_injective hM hN hr hθ hobs hμ hσ i₀ C_obs hC) hsol
  refine ⟨fun p ↦ congrFun hid.1 p, fun p ↦ ?_⟩
  rw [hid.2 p, trDirectLogLinearSystem_logRanks]
  exact Real.exp_log (Nat.cast_pos.mpr (hr p))

end TRDirectIdent

end TRIdentifiability

/-! ### 2. Circulant Matrix Invertibility via DFT (`thm:TR-ident`) -/

section TRCirculantDFT

/-- First row of the paper's TR circulant matrix `C` (`(1, -1, 0, ..., 0, 1)` for `M ≥ 3`). -/
def trCirculantFirstRow (M : ℕ) [NeZero M] : Fin M → ℝ :=
  fun j ↦ (if j = 0 then (1 : ℝ) else 0) - (if j = 1 then 1 else 0) + (if j = -1 then 1 else 0)

theorem trCirculantFirstRow_def (M : ℕ) [NeZero M] :
    trCirculantFirstRow M = fun j ↦
      (if j = 0 then (1 : ℝ) else 0) - (if j = 1 then 1 else 0) +
        (if j = -1 then 1 else 0) := by rfl

@[simp, grind =]
theorem trCirculantFirstRow_apply (M : ℕ) [NeZero M] (j : Fin M) :
    trCirculantFirstRow M j =
      (if j = 0 then (1 : ℝ) else 0) - (if j = 1 then 1 else 0) +
        (if j = -1 then 1 else 0) := by rfl

theorem trCirculantFirstRow_eq_ite {M : ℕ} [NeZero M] (hM : 3 ≤ M) (j : Fin M) :
    trCirculantFirstRow M j =
      if j = 0 then 1 else if j = 1 then -1 else if j = -1 then 1 else 0 := by
  have h01 : (1 : Fin M) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h; change 1 % M = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have h1m1 : (1 : Fin M) ≠ -1 := fun h ↦ by
    have h11 : (1 : Fin M) + 1 = 0 :=
      (congrArg ((1 : Fin M) + ·) h).trans (add_neg_cancel 1)
    have hv := congrArg Fin.val h11
    rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < M),
      Nat.mod_eq_of_lt (by omega : 2 < M)] at hv
    omega
  have h0m1 : (-1 : Fin M) ≠ 0 := neg_ne_zero.mpr h01
  by_cases h0 : j = 0
  · subst h0; simp [h01.symm, h0m1.symm]
  · by_cases h1 : j = 1
    · subst h1; simp [h01, h1m1]
    · by_cases hm1 : j = -1
      · subst hm1; simp [h0m1, h1m1.symm]
      · simp [h0, h1, hm1]

/-- The `M × M` circulant matrix `C` with first row `(1, -1, 0, ..., 0, 1)`. -/
def trCirculantMatrix (M : ℕ) [NeZero M] : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.rowCirculant (trCirculantFirstRow M)

theorem trCirculantMatrix_def (M : ℕ) [NeZero M] :
    trCirculantMatrix M = Matrix.rowCirculant (trCirculantFirstRow M) := by rfl

@[simp, grind =]
theorem trCirculantMatrix_apply (M : ℕ) [NeZero M] (p q : Fin M) :
    trCirculantMatrix M p q = trCirculantFirstRow M (q - p) := by rfl

/-- Action of `trCirculantMatrix M` on any vector `x`:
`(C *ᵥ x) p = x p + x (p - 1) - x (p + 1)` (`eq:TR-circulant-eq`). -/
theorem trCirculantMatrix_mulVec_apply {M : ℕ} [NeZero M] (x : Fin M → ℝ) (p : Fin M) :
    (trCirculantMatrix M *ᵥ x) p = x p + x (p - 1) - x (p + 1) := by
  rw [Matrix.mulVec, dotProduct]
  simp_rw [trCirculantMatrix_apply, trCirculantFirstRow_apply, add_mul, sub_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  let e : Fin M ≃ Fin M := Equiv.subRight p
  rw [← Equiv.sum_comp e.symm (fun q ↦ if q - p = 0 then x q else 0),
    ← Equiv.sum_comp e.symm (fun q ↦ if q - p = 1 then x q else 0),
    ← Equiv.sum_comp e.symm (fun q ↦ if q - p = -1 then x q else 0)]
  simp only [e, Equiv.subRight_symm_apply, add_sub_cancel_right]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, zero_add]
  rw [add_comm 1 p, add_comm (-1) p, ← sub_eq_add_neg]; ring

/-- Closed-form DFT eigenvalue formula for `trCirculantMatrix M` (`thm:TR-ident`):
`λ_k = 1 + 2i sin(2πk/M)`. -/
theorem trCirculantEigenvalue_eq {M : ℕ} [NeZero M] (hM : 2 ≤ M) (k : Fin M) :
    Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ trCirculantFirstRow M) k =
      1 + 2 * Complex.I * Real.sin (2 * Real.pi * (k : ℝ) / (M : ℝ)) := by
  have hvec : Complex.ofReal ∘ trCirculantFirstRow M =
      Pi.single 0 (1 : ℂ) - Pi.single 1 1 + Pi.single (-1) 1 := by
    ext j
    simp [Function.comp_apply, trCirculantFirstRow_apply, Pi.single_apply, eq_comm]
    split_ifs <;> norm_num
  rw [hvec, Matrix.dftCirculantEigenvalue_add, Matrix.dftCirculantEigenvalue_sub,
    Matrix.dftCirculantEigenvalue_single_zero, Matrix.dftCirculantEigenvalue_single,
    Matrix.dftCirculantEigenvalue_single, one_mul, one_mul]
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h1val : ((1 : Fin M) : ℂ) = 1 := by
    have h1 : (1 : Fin M).1 = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt hM
    exact_mod_cast h1
  have hm1val : ((-1 : Fin M) : ℂ) = (M : ℂ) - 1 := by
    have hm1 : (-1 : Fin M).1 = M - 1 := by
      rw [Fin.val_neg', Fin.val_one', Nat.mod_eq_of_lt hM, Nat.mod_eq_of_lt (by omega)]
    rw [hm1, Nat.cast_sub (by omega), Nat.cast_one]
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / (M : ℝ)
  have hexp1 : Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((1 : Fin M) : ℂ) / (M : ℂ)) =
      Complex.exp ((-θ : ℝ) * Complex.I) := by
    rw [h1val]; congr 1; push_cast [θ]; ring
  have hexpm1 : Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((-1 : Fin M) : ℂ) / (M : ℂ)) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [hm1val, show -2 * Real.pi * Complex.I * (k : ℂ) * ((M : ℂ) - 1) / (M : ℂ) =
        (θ : ℂ) * Complex.I + ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast [θ]; field_simp [hMne]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp1, hexpm1, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Every DFT eigenvalue of `trCirculantMatrix M` is nonzero since `Re(λ_k) = 1 ≠ 0`. -/
theorem trCirculantEigenvalue_ne_zero {M : ℕ} [NeZero M] (hM : 2 ≤ M) (k : Fin M) :
    Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ trCirculantFirstRow M) k ≠ 0 := by
  rw [trCirculantEigenvalue_eq hM k]
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.I_re,
    mul_zero, Complex.im_ofNat, Complex.I_im, sub_zero, zero_mul, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re] at hre
  norm_num at hre

/-- Determinant of `trCirculantMatrix M` is nonzero for all `M ≥ 2` (in particular `M ≥ 3`). -/
theorem trCirculantMatrix_det_ne_zero {M : ℕ} [NeZero M] (hM : 2 ≤ M) :
    (trCirculantMatrix M).det ≠ 0 := by
  intro hdet
  have hdetC : ((trCirculantMatrix M).map Complex.ofReal).det = 0 := by
    have hmap : ((trCirculantMatrix M).map Complex.ofReal).det =
        Complex.ofReal (trCirculantMatrix M).det :=
      ((Complex.ofRealHom).map_det (trCirculantMatrix M)).symm
    rw [hmap, hdet, Complex.ofReal_zero]
  rw [trCirculantMatrix_def, Matrix.map_rowCirculant,
    Matrix.det_rowCirculant_eq_prod_dftCirculantEigenvalue] at hdetC
  rcases Finset.prod_eq_zero_iff.mp hdetC with ⟨k, _, hk⟩
  exact trCirculantEigenvalue_ne_zero hM k hk

/-- `trCirculantMatrix M` is a unit in `Matrix (Fin M) (Fin M) ℝ` for all `M ≥ 2`. -/
theorem trCirculantMatrix_isUnit {M : ℕ} [NeZero M] (hM : 2 ≤ M) :
    IsUnit (trCirculantMatrix M) :=
  ⟨⟨trCirculantMatrix M, (trCirculantMatrix M)⁻¹,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (trCirculantMatrix_det_ne_zero hM)),
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (trCirculantMatrix_det_ne_zero hM))⟩, rfl⟩

/-- `mulVec` by `trCirculantMatrix M` is injective for all `M ≥ 2`. -/
theorem trCirculantMatrix_mulVec_injective {M : ℕ} [NeZero M] (hM : 2 ≤ M) :
    Function.Injective (trCirculantMatrix M).mulVec := by
  intro x y hxy
  have hx : x = (trCirculantMatrix M)⁻¹ *ᵥ ((trCirculantMatrix M) *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
      (trCirculantMatrix_det_ne_zero hM)), Matrix.one_mulVec]
  have hy : y = (trCirculantMatrix M)⁻¹ *ᵥ ((trCirculantMatrix M) *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
      (trCirculantMatrix_det_ne_zero hM)), Matrix.one_mulVec]
  rw [hx, hy, hxy]

/-- **Circulant Linear System Invertibility (`thm:TR-ident`)**: for every `M ≥ 3` and every
right-hand side `ψ : Fin M → ℝ`, `C *ᵥ x = ψ` has a unique solution `x = C⁻¹ *ᵥ ψ`. -/
theorem thm_TR_ident {M : ℕ} [NeZero M] (hM : 3 ≤ M) (ψ : Fin M → ℝ) :
    ∃! x : Fin M → ℝ, trCirculantMatrix M *ᵥ x = ψ := by
  refine ⟨(trCirculantMatrix M)⁻¹ *ᵥ ψ, ?_, fun y hy ↦ ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (trCirculantMatrix_det_ne_zero (by omega))), Matrix.one_mulVec]
  · exact trCirculantMatrix_mulVec_injective (by omega)
      (by rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
        (trCirculantMatrix_det_ne_zero (by omega))), Matrix.one_mulVec])

/-- Explicit `M = 3` DFT eigenvalues noted in `app:TR-details`: `1, 1 + i√3, 1 - i√3`. -/
theorem trCirculantEigenvalue_three :
    Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ trCirculantFirstRow 3) 0 = 1 ∧
    Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ trCirculantFirstRow 3) 1 =
      1 + Complex.I * Real.sqrt 3 ∧
    Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ trCirculantFirstRow 3) 2 =
      1 - Complex.I * Real.sqrt 3 := by
  rw [trCirculantEigenvalue_eq (by omega) 0, trCirculantEigenvalue_eq (by omega) 1,
    trCirculantEigenvalue_eq (by omega) 2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  refine ⟨by simp, ?_, ?_⟩
  · have hsin : Real.sin (2 * Real.pi * 1 / 3) = Real.sqrt 3 / 2 := by
      rw [show (2 * Real.pi * 1 / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [hsin]; push_cast; ring
  · have hsin : Real.sin (2 * Real.pi * 2 / 3) = -(Real.sqrt 3 / 2) := by
      rw [show (2 * Real.pi * 2 / 3 : ℝ) = Real.pi + Real.pi / 3 by ring,
        Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_three]
      ring
    rw [hsin]; push_cast; ring

/-- Explicit Fourier-domain closed-form inversion of `trCirculantMatrix M` (`app:tensor_ring`):
dividing the Fourier transform of `ψ` componentwise by `λ_k` and applying inverse DFT solves
`C *ᵥ x = ψ`. -/
theorem trCirculantMatrix_dft_solve {M : ℕ} [NeZero M] (hM : 2 ≤ M) (ψ : Fin M → ℂ) :
    (trCirculantMatrix M).map Complex.ofReal *ᵥ
      (Matrix.dftMatrix M *ᵥ (fun k ↦ ((Matrix.dftMatrix M)ᴴ *ᵥ ψ) k /
        Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ trCirculantFirstRow M) k)) = ψ := by
  rw [trCirculantMatrix_def, Matrix.rowCirculant_ofReal_map_eq_dftMatrix_mul_diagonal,
    Matrix.mulVec_mulVec, Matrix.mul_assoc (_ * _), Matrix.dftMatrix_conjTranspose_mul_self,
    Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hdiag : Matrix.diagonal
      (Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ trCirculantFirstRow M)) *ᵥ
        (fun k ↦ ((Matrix.dftMatrix M)ᴴ *ᵥ ψ) k /
          Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ trCirculantFirstRow M) k) =
      (Matrix.dftMatrix M)ᴴ *ᵥ ψ := by
    ext k
    rw [Matrix.mulVec_diagonal]
    exact mul_div_cancel₀ _ (trCirculantEigenvalue_ne_zero hM k)
  rw [hdiag, Matrix.mulVec_mulVec, Matrix.dftMatrix_mul_conjTranspose_self, Matrix.one_mulVec]

end TRCirculantDFT

end Papers.arxiv_2510_14523
