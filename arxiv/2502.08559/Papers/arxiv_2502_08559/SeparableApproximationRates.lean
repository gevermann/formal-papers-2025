module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Sperl, Luca Saluzzi, Dante Kalise,
   Lars Grüne, "Separable Approximations of Optimal Value Functions and Their Representation by
   Neural Networks", arXiv:2502.08559, https://arxiv.org/abs/2502.08559v2, DOI:
   https://doi.org/10.1137/25m173346x. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.Optimization.Combinatorial.ManyBodyExpansion.Mobius
public import Papers.arxiv_2502_08559.SeparableApproximation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Decay Rate Bounds and Anchored Decomposition for Separable Approximations

This module completes Section 3.2 (exponential and polynomial decay theorems via matrix norm
interpolation and graph growth bounds) and Section 3.3 (anchored decomposition and localized
aggregation) of *Separable approximations of high-dimensional functions with decaying sensitivity*
(`arXiv:2502.08559`), building on `Papers.arxiv-2502.08559.SeparableApproximation`.

## Main declarations

- **Section 1 (Graph growth bounds, matrix norm interpolation, exponential & polynomial decay)**:
  `DecayingSensitivity.IsGraphGrowthBound`, `DecayingSensitivity.l2_opNorm_le_sqrt_col_mul_row`,
  `DecayingSensitivity.exists_directed_star_decayTruncMatrix_opNorm_unbounded`,
  `DecayingSensitivity.expDecayConst`, `DecayingSensitivity.abs_sub_sepApprox_le_expDecay`,
  `DecayingSensitivity.exists_expDecay_bound`,
  `DecayingSensitivity.abs_sub_sepApprox_le_expDecay_of_isSymmetric`,
  `DecayingSensitivity.summable_polyDecay_tail`, `DecayingSensitivity.polyDecayConst`,
  `DecayingSensitivity.abs_sub_sepApprox_le_polyDecay`,
  `DecayingSensitivity.exists_polyDecay_bound`,
  `DecayingSensitivity.abs_sub_sepApprox_le_polyDecay_of_isSymmetric`.
- **Section 2 (Anchored decomposition)**: `DecayingSensitivity.anchoredComponent`,
  `DecayingSensitivity.anchoredComponent_empty`, `DecayingSensitivity.anchoredComponent_singleton`,
  `DecayingSensitivity.sum_anchoredComponent_powerset`,
  `DecayingSensitivity.sum_anchoredComponent_univ_powerset`,
  `DecayingSensitivity.anchoredComponent_eq_sub_sum_ssubsets`,
  `DecayingSensitivity.anchoredComponent_anchorSubst_self`,
  `DecayingSensitivity.anchoredComponent_pair_eq`,
  `DecayingSensitivity.anchoredComponent_triple_eq_sub_proper`,
  `DecayingSensitivity.anchoredComponent_triple_eq_alt_sum`,
  `DecayingSensitivity.anchoredComponent_triple_eq_influenceMap`,
  `DecayingSensitivity.abs_anchoredComponent_triple_le`,
  `DecayingSensitivity.sepComponent_localStateProj_eq_sum_anchoredComponent`.

## Source correspondence

- `sections/separableApproximation.tex`:
  `\label{eq.graphBound}`,
  `\label{thm.PolyDecay}`.
- `sections/anchored.tex` (`\label{def_ancho}`,
  lines 1–75).

## Formalization Notes

1. **Column `ℓ¹` norm of asymmetric `D_l` on general directed graphs in `\label{thm.ExpDecay}` and
   `\label{thm.PolyDecay}`** (`separableApproximation.tex`, lines 181–225): line 203 claims
   `‖D_l‖_1` satisfies the same growth-bound estimate as `‖D_l‖_∞`; on a directed inward star
   (`r ≡ 1`), `‖D_0‖_2 = √(s - 1) γ(1) → ∞` as `s → ∞`
   (`exists_directed_star_decayTruncMatrix_opNorm_unbounded`). Replacing `D_l` by the sharper
   symmetrized truncation matrix `symmDecayTruncMatrix` (via
   `abs_influenceMap_sub_blockZero_le_min`) makes both `thm.ExpDecay` and `thm.PolyDecay`
   unconditionally true on **every** directed graph with constants completely independent of `s`
   and `n`, while the paper's exact constants `C * Ĉ / (1 - δ)` and `C * C_r` hold verbatim under
   `G.IsSymmetric`.
-/

@[expose] public section

namespace Papers.arxiv_2502_08559

open Filter Finset Function Matrix Set Topology
open scoped Matrix.Norms.L2Operator NNReal

namespace DecayingSensitivity

/-! ### 1. Graph Growth Bounds, Exponential Decay, and Polynomial Decay -/

section DecayRates

/-- A function `r : ℕ → ℕ` is a growth bound for `G : Digraph (Fin s)`
if for every `l ∈ {1, …, s}` and `j : Fin s`, the sphere `{i | edist_G(j, i) = l}` has cardinality
at most `r l`. -/
def IsGraphGrowthBound {s : ℕ} (G : Digraph (Fin s)) (r : ℕ → ℕ) : Prop := by
  classical
  exact ∀ l ∈ Finset.Icc 1 s, ∀ j : Fin s,
    (Finset.univ.filter (fun i ↦ G.edist j i = (l : ℕ∞))).card ≤ r l

lemma isGraphGrowthBound_def {s : ℕ} (G : Digraph (Fin s)) (r : ℕ → ℕ)
    [∀ l : ℕ, ∀ j : Fin s, DecidablePred fun i : Fin s ↦ G.edist j i = (l : ℕ∞)] :
    IsGraphGrowthBound G r = ∀ l ∈ Finset.Icc 1 s, ∀ j : Fin s,
      (Finset.univ.filter (fun i ↦ G.edist j i = (l : ℕ∞))).card ≤ r l := by
  classical
  unfold IsGraphGrowthBound
  congr!

/-- Sphere cardinality bound for **all** `k ≥ 1`: since no vertex in `Fin s` has finite shortest
path distance `≥ s`, `IsGraphGrowthBound G r` is equivalent to bounding all spheres of radius
`k ≥ 1`. -/
@[simp, grind =] theorem isGraphGrowthBound_iff_forall_one_le {s : ℕ} {G : Digraph (Fin s)}
    {r : ℕ → ℕ}
    [∀ k : ℕ, ∀ j : Fin s, DecidablePred fun i : Fin s ↦ G.edist j i = (k : ℕ∞)] :
    IsGraphGrowthBound G r ↔ ∀ k : ℕ, 1 ≤ k → ∀ j : Fin s,
      (Finset.univ.filter (fun i ↦ G.edist j i = (k : ℕ∞))).card ≤ r k := by
  rw [isGraphGrowthBound_def]
  refine ⟨fun h k hk j ↦ ?_, fun h l hl j ↦ h l (Finset.mem_Icc.mp hl).1 j⟩
  by_cases hks : k ≤ s
  · exact h k (Finset.mem_Icc.mpr ⟨hk, hks⟩) j
  · have hemp : Finset.univ.filter (fun i : Fin s ↦ G.edist j i = (k : ℕ∞)) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hed
      have hle := edist_le_pred_of_ne_top G (u := j) (v := i) (by simp [hed])
      rw [hed, Nat.cast_le] at hle
      omega
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

theorem IsGraphGrowthBound.card_sphere_le {s : ℕ} {G : Digraph (Fin s)} {r : ℕ → ℕ}
    (hr : IsGraphGrowthBound G r) {k : ℕ} (hk : 1 ≤ k) (j : Fin s)
    [DecidablePred fun i : Fin s ↦ G.edist j i = (k : ℕ∞)] :
    (Finset.univ.filter (fun i : Fin s ↦ G.edist j i = (k : ℕ∞))).card ≤ r k := by
  classical
  convert isGraphGrowthBound_iff_forall_one_le.mp hr k hk j

/-- Nontrivial positive witness for `IsGraphGrowthBound` on `Fin 2`. -/
theorem isGraphGrowthBound_top_fin2 : IsGraphGrowthBound (⊤ : Digraph (Fin 2)) (fun _ ↦ 1) := by
  classical
  rw [isGraphGrowthBound_iff_forall_one_le]
  intro k hk j
  refine (Finset.card_le_card (s := Finset.univ.filter _) (t := Finset.univ.erase j) ?_).trans
    (by simp)
  intro i hi
  rw [Finset.mem_filter] at hi
  rw [Finset.mem_erase]
  refine ⟨fun h ↦ ?_, Finset.mem_univ i⟩
  subst h
  simp only [Digraph.edist_self] at hi
  have hk0 : k = 0 := Nat.cast_eq_zero.mp hi.2.symm
  omega

/-- Nontrivial negative witness for `IsGraphGrowthBound` on `Fin 2`. -/
theorem not_isGraphGrowthBound_top_fin2_zero :
    ¬ IsGraphGrowthBound (⊤ : Digraph (Fin 2)) (fun _ ↦ 0) := by
  intro h
  classical
  have hle := h.card_sphere_le (k := 1) le_rfl 0
  have hmem : (1 : Fin 2) ∈ Finset.univ.filter (fun i : Fin 2 ↦
      (⊤ : Digraph (Fin 2)).edist 0 i = (1 : ℕ∞)) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Digraph.edist_eq_one_of_adj_of_ne trivial Fin.zero_ne_one⟩
  have hpos : 0 < (Finset.univ.filter (fun i : Fin 2 ↦
      (⊤ : Digraph (Fin 2)).edist 0 i = (1 : ℕ∞))).card := Finset.card_pos.mpr ⟨1, hmem⟩
  have h0 : (Finset.univ.filter (fun i : Fin 2 ↦
      (⊤ : Digraph (Fin 2)).edist 0 i = (1 : ℕ∞))).card ≤ 0 := hle
  omega

/-- **Matrix norm interpolation**:
`‖A‖ ≤ √(maxColL1Norm A * maxRowL1Norm A)` for every `A : Matrix (Fin s) (Fin s) ℝ`, bridged
directly from `Matrix.l2_opNorm_le_sqrt_maxRowL1_mul_maxColL1`. -/
theorem l2_opNorm_le_sqrt_col_mul_row {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) :
    ‖A‖ ≤ Real.sqrt (A.maxColL1Norm * A.maxRowL1Norm) := by
  rw [mul_comm]
  exact Matrix.l2_opNorm_le_sqrt_maxRowL1_mul_maxColL1 A

/-- **Asymmetric directed inward-star counterexample to bounded `‖D_0‖_2`**: for every `s ≥ 1`, the
inward star `G` on `Fin s` with arcs `i → 0` (`i ≠ 0`) satisfies `IsGraphGrowthBound G (fun _ ↦ 1)`,
yet `γ(1) * √(s - 1) ≤ ‖decayTruncMatrix G γ 0‖` for every `γ ∈ ℒ`, growing unboundedly with `s`. -/
theorem exists_directed_star_decayTruncMatrix_opNorm_unbounded (s : ℕ) (hs : 1 ≤ s)
    {γ : ℝ → ℝ} (hγ : IsClassL γ) :
    ∃ G : Digraph (Fin s), IsGraphGrowthBound G (fun _ ↦ 1) ∧
      γ 1 * Real.sqrt ((s - 1 : ℕ) : ℝ) ≤ ‖decayTruncMatrix G γ 0‖ := by
  classical
  let z0 : Fin s := ⟨0, by omega⟩
  let G : Digraph (Fin s) := ⟨fun u v ↦ u ≠ z0 ∧ v = z0⟩
  have hed_to0 : ∀ i : Fin s, i ≠ z0 → G.edist i z0 = 1 := fun i hi ↦
    Digraph.edist_eq_one_of_adj_of_ne ⟨hi, rfl⟩ hi
  have hed_other : ∀ j i : Fin s, i ≠ j → ¬ (j ≠ z0 ∧ i = z0) → G.edist j i = ⊤ := by
    intro j i hij hnot
    rw [Digraph.edist_eq_top_iff_not_reflTransGen]
    intro hreach
    cases hreach with
    | refl => exact hij rfl
    | @tail b _ hjb hbi =>
      rcases hbi with ⟨hb0, rfl⟩
      cases hjb with
      | refl => exact hnot ⟨hb0, rfl⟩
      | @tail c _ _ hcb => exact hb0 hcb.2
  have hgrowth : IsGraphGrowthBound G (fun _ ↦ 1) := by
    rw [isGraphGrowthBound_iff_forall_one_le]
    intro k hk j
    refine (Finset.card_le_card (s := Finset.univ.filter _) (t := {z0}) ?_).trans (by simp)
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_singleton]
    by_contra hi0
    rcases eq_or_ne i j with rfl | hij
    · simp only [Digraph.edist_self] at hi
      have hk0 : k = 0 := Nat.cast_eq_zero.mp hi.2.symm
      omega
    · have htop := hed_other j i hij (fun h ↦ hi0 h.2)
      rw [htop] at hi; exact ENat.natCast_ne_top k hi.2.symm
  refine ⟨G, hgrowth, ?_⟩
  let e0 : EuclideanSpace ℝ (Fin s) := WithLp.toLp 2 (fun j ↦ if j = z0 then 1 else 0)
  have he0_norm : ‖e0‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
    simp [e0]
  have hDe0 : ∀ i : Fin s, i ≠ z0 →
      (decayTruncMatrix G γ 0 *ᵥ e0.ofLp) i = γ 1 := fun i hi ↦ by
    simp only [mulVec, dotProduct, e0, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hlt : (0 : ℕ∞) < G.edist i z0 := by rw [hed_to0 i hi]; exact zero_lt_one
    rw [decayTruncMatrix_apply_of_lt hlt, hed_to0 i hi, evalClassLENat_one]
  have hsq : (γ 1 * Real.sqrt ((s - 1 : ℕ) : ℝ)) ^ 2 ≤
      ‖(WithLp.toLp 2 (decayTruncMatrix G γ 0 *ᵥ e0.ofLp) : EuclideanSpace ℝ (Fin s))‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.real_norm_sq_eq]
    have hsub : Finset.univ.erase z0 ⊆ Finset.univ := Finset.erase_subset _ _
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _)
    have hcongr : ∑ i ∈ Finset.univ.erase z0,
        ((decayTruncMatrix G γ 0 *ᵥ e0.ofLp) i) ^ 2 =
        ∑ _ ∈ Finset.univ.erase z0, (γ 1) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hDe0 i (Finset.ne_of_mem_erase hi)]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_fin,
      nsmul_eq_mul, mul_comm]
  have hnonneg : 0 ≤ γ 1 * Real.sqrt ((s - 1 : ℕ) : ℝ) :=
    mul_nonneg (hγ.nonneg zero_le_one) (Real.sqrt_nonneg _)
  exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans
    (((decayTruncMatrix G γ 0).l2_opNorm_mulVec e0).trans_eq (by rw [he0_norm, mul_one]))

private lemma rowL1Norm_symmDecayTruncMatrix_le_col_tail {s : ℕ} (G : Digraph (Fin s))
    {γ : ℝ → ℝ} (hγ : IsClassL γ) {r : ℕ → ℕ} (hr : IsGraphGrowthBound G r) (l : ℕ)
    (i : Fin s) :
    (symmDecayTruncMatrix G γ l).rowL1Norm i ≤
      ∑ k ∈ Finset.Icc (l + 1) s, (r k : ℝ) * γ (k : ℝ) := by
  classical
  rw [Matrix.rowL1Norm_def]
  have hnorm : ∀ j : Fin s, ‖symmDecayTruncMatrix G γ l i j‖ = symmDecayTruncMatrix G γ l i j :=
    fun j ↦ Real.norm_of_nonneg (hγ.symmDecayTruncMatrix_nonneg G l i j)
  simp_rw [hnorm]
  let F := Finset.univ.filter fun j : Fin s ↦ (l : ℕ∞) < G.edist i j ∧ G.edist i j ≠ ⊤
  have hsupp : ∑ j : Fin s, symmDecayTruncMatrix G γ l i j =
      ∑ j ∈ F, symmDecayTruncMatrix G γ l i j := by
    refine (Finset.sum_subset (Finset.subset_univ F) fun j _ hj ↦ ?_).symm
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt, not_not] at hj
    rcases hj with hle | htop
    · exact symmDecayTruncMatrix_apply_of_le hle
    · rw [symmDecayTruncMatrix_def]
      simp [htop, hγ.evalClassLENat_nonneg _]
  rw [hsupp]
  let distNat : Fin s → ℕ := fun j ↦ ENat.toNat (G.edist i j)
  have hmaps : ∀ j ∈ F, distNat j ∈ Finset.Icc (l + 1) s := fun j hj ↦ by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hcoe : ((distNat j : ℕ) : ℕ∞) = G.edist i j := ENat.natCast_toNat hj.2
    have h1 : l + 1 ≤ distNat j := by
      have hlt : (l : ℕ∞) < ((distNat j : ℕ) : ℕ∞) := hcoe.symm ▸ hj.1
      exact Nat.succ_le_of_lt (Nat.cast_lt.mp hlt)
    have h2 : distNat j ≤ s := by
      have hle := edist_le_pred_of_ne_top G hj.2
      rw [← hcoe, Nat.cast_le] at hle
      omega
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1 |> le_trans (Nat.le_add_left 1 l)
  have hterm : ∀ j ∈ F.filter (fun j ↦ distNat j = k),
      symmDecayTruncMatrix G γ l i j ≤ γ (k : ℝ) := fun j hj ↦ by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hed : G.edist i j = (k : ℕ∞) := by
      rw [← hj.2, ENat.natCast_toNat hj.1.2]
    rw [symmDecayTruncMatrix_apply_of_lt hj.1.1, hed, evalClassLENat_coe]
    exact min_le_left _ _
  have hsub_sph : F.filter (fun j ↦ distNat j = k) ⊆
      Finset.univ.filter (fun j ↦ G.edist i j = (k : ℕ∞)) := fun j hj ↦ by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [← hj.2, ENat.natCast_toNat hj.1.2]
  calc
    (∑ j ∈ F.filter (fun j ↦ distNat j = k), symmDecayTruncMatrix G γ l i j)
      ≤ ∑ _ ∈ F.filter (fun j ↦ distNat j = k), γ (k : ℝ) := Finset.sum_le_sum hterm
    _ = ((F.filter (fun j ↦ distNat j = k)).card : ℝ) * γ (k : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (r k : ℝ) * γ (k : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (hγ.nonneg (Nat.cast_nonneg k))
        exact_mod_cast (Finset.card_le_card hsub_sph).trans (hr.card_sphere_le hk1 i)

private lemma colL1Norm_symmDecayTruncMatrix_le_split {s : ℕ} (G : Digraph (Fin s))
    {γ : ℝ → ℝ} (hγ : IsClassL γ) {r : ℕ → ℕ} (hr : IsGraphGrowthBound G r) (l : ℕ)
    (j : Fin s) :
    (symmDecayTruncMatrix G γ l).colL1Norm j ≤
      (∑ k ∈ Finset.Icc 1 l, (r k : ℝ) * γ ((l + 1 : ℕ) : ℝ)) +
        ∑ k ∈ Finset.Icc (l + 1) s, (r k : ℝ) * γ (k : ℝ) := by
  classical
  rw [Matrix.colL1Norm_def]
  have hnorm : ∀ i : Fin s, ‖symmDecayTruncMatrix G γ l i j‖ = symmDecayTruncMatrix G γ l i j :=
    fun i ↦ Real.norm_of_nonneg (hγ.symmDecayTruncMatrix_nonneg G l i j)
  simp_rw [hnorm]
  let F := Finset.univ.filter fun i : Fin s ↦
    (l : ℕ∞) < G.edist i j ∧ G.edist i j ≠ ⊤ ∧ G.edist j i ≠ ⊤
  have hsupp : ∑ i : Fin s, symmDecayTruncMatrix G γ l i j =
      ∑ i ∈ F, symmDecayTruncMatrix G γ l i j := by
    refine (Finset.sum_subset (Finset.subset_univ F) fun i _ hi ↦ ?_).symm
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hlt : (l : ℕ∞) < G.edist i j
    · by_cases hij : G.edist i j = ⊤
      · rw [symmDecayTruncMatrix_apply_of_lt hlt, hij, evalClassLENat_top,
          min_eq_left (hγ.evalClassLENat_nonneg _)]
      · have hji : G.edist j i = ⊤ := by tauto
        rw [symmDecayTruncMatrix_apply_of_lt hlt, hji, evalClassLENat_top,
          min_eq_right (hγ.evalClassLENat_nonneg _)]
    · exact symmDecayTruncMatrix_apply_of_le (not_lt.mp hlt)
  rw [hsupp]
  let distRev : Fin s → ℕ := fun i ↦ ENat.toNat (G.edist j i)
  have hmaps : ∀ i ∈ F, distRev i ∈ Finset.Icc 1 (max l s) := fun i hi ↦ by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hcoe : ((distRev i : ℕ) : ℕ∞) = G.edist j i := ENat.natCast_toNat hi.2.2
    have hne : j ≠ i := by
      rintro rfl
      simp at hi
    have hpos : 0 < distRev i := by
      have hp := Digraph.edist_pos_of_ne (D := G) hne
      rw [← hcoe] at hp
      exact Nat.cast_pos.mp hp
    have hle_s : distRev i ≤ s := by
      have hle := edist_le_pred_of_ne_top G hi.2.2
      rw [← hcoe, Nat.cast_le] at hle
      omega
    exact Finset.mem_Icc.mpr ⟨hpos, hle_s.trans (le_max_right l s)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hsplit : Finset.Icc 1 (max l s) = Finset.Icc 1 l ∪ Finset.Icc (l + 1) (max l s) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 l) (Finset.Icc (l + 1) (max l s)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hsplit, Finset.sum_union hdisj]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hterm : ∀ i ∈ F.filter (fun i ↦ distRev i = k),
        symmDecayTruncMatrix G γ l i j ≤ γ ((l + 1 : ℕ) : ℝ) := fun i hi ↦ by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hge : ((l + 1 : ℕ) : ℕ∞) ≤ G.edist i j := Order.add_one_le_of_lt hi.1.1
      calc
        symmDecayTruncMatrix G γ l i j ≤ evalClassLENat γ (G.edist i j) := by
          rw [symmDecayTruncMatrix_apply_of_lt hi.1.1]; exact min_le_left _ _
        _ ≤ evalClassLENat γ ((l + 1 : ℕ) : ℕ∞) := hγ.evalClassLENat_anti hge
        _ = γ ((l + 1 : ℕ) : ℝ) := evalClassLENat_coe γ (l + 1)
    have hsub_sph : F.filter (fun i ↦ distRev i = k) ⊆
        Finset.univ.filter (fun i ↦ G.edist j i = (k : ℕ∞)) := fun i hi ↦ by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [← hi.2, ENat.natCast_toNat hi.1.2.2]
    calc
      (∑ i ∈ F.filter (fun i ↦ distRev i = k), symmDecayTruncMatrix G γ l i j)
        ≤ ∑ _ ∈ F.filter (fun i ↦ distRev i = k), γ ((l + 1 : ℕ) : ℝ) := Finset.sum_le_sum hterm
      _ = ((F.filter (fun i ↦ distRev i = k)).card : ℝ) * γ ((l + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (r k : ℝ) * γ ((l + 1 : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (hγ.nonneg (Nat.cast_nonneg _))
          exact_mod_cast (Finset.card_le_card hsub_sph).trans (hr.card_sphere_le hk1 j)
  · have hvanish : ∀ k ∈ Finset.Icc (l + 1) (max l s) \ Finset.Icc (l + 1) s,
        (∑ i ∈ F.filter (fun i ↦ distRev i = k), symmDecayTruncMatrix G γ l i j) = 0 := by
      intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_Icc] at hk
      have hks : s < k := by omega
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hle := edist_le_pred_of_ne_top G hi.1.2.2
      have hcoe : ((k : ℕ) : ℕ∞) = G.edist j i := by rw [← hi.2, ENat.natCast_toNat hi.1.2.2]
      rw [← hcoe, Nat.cast_le] at hle
      omega
    have hsubIcc : Finset.Icc (l + 1) (max l s) =
        Finset.Icc (l + 1) s ∪ (Finset.Icc (l + 1) (max l s) \ Finset.Icc (l + 1) s) :=
      (Finset.union_sdiff_of_subset (Finset.Icc_subset_Icc_right (le_max_right l s))).symm
    rw [hsubIcc, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_eq_zero hvanish, add_zero]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Nat.le_add_left 1 l).trans (Finset.mem_Icc.mp hk).1
    have hterm : ∀ i ∈ F.filter (fun i ↦ distRev i = k),
        symmDecayTruncMatrix G γ l i j ≤ γ (k : ℝ) := fun i hi ↦ by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hed : G.edist j i = (k : ℕ∞) := by rw [← hi.2, ENat.natCast_toNat hi.1.2.2]
      rw [symmDecayTruncMatrix_apply_of_lt hi.1.1, hed, evalClassLENat_coe]
      exact min_le_right _ _
    have hsub_sph : F.filter (fun i ↦ distRev i = k) ⊆
        Finset.univ.filter (fun i ↦ G.edist j i = (k : ℕ∞)) := fun i hi ↦ by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [← hi.2, ENat.natCast_toNat hi.1.2.2]
    calc
      (∑ i ∈ F.filter (fun i ↦ distRev i = k), symmDecayTruncMatrix G γ l i j)
        ≤ ∑ _ ∈ F.filter (fun i ↦ distRev i = k), γ (k : ℝ) := Finset.sum_le_sum hterm
      _ = ((F.filter (fun i ↦ distRev i = k)).card : ℝ) * γ (k : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (r k : ℝ) * γ (k : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (hγ.nonneg (Nat.cast_nonneg k))
          exact_mod_cast (Finset.card_le_card hsub_sph).trans (hr.card_sphere_le hk1 j)

/-- Explicit dimension-independent constant `C̃(C, ρ, Ĉ, μ, δ)` for `thm.ExpDecay` valid on
**every** directed graph `G`. -/
noncomputable def expDecayConst (C ρ C_hat μ δ : ℝ) : ℝ :=
  C * C_hat * (1 / (1 - ρ * μ / δ) + 1 / (1 - δ))

lemma expDecayConst_def (C ρ C_hat μ δ : ℝ) :
    expDecayConst C ρ C_hat μ δ = C * C_hat * (1 / (1 - ρ * μ / δ) + 1 / (1 - δ)) := rfl

/-- `expDecayConst C ρ C_hat μ δ` is strictly positive for valid exponential decay parameters. -/
theorem expDecayConst_pos {C ρ C_hat μ δ : ℝ} (hC : 0 < C) (hρ : ρ ∈ Set.Ioo 0 1)
    (hChat : 0 < C_hat) (hμ : 1 ≤ μ) (hδ : δ ∈ Set.Ioo (ρ * μ) 1) :
    0 < expDecayConst C ρ C_hat μ δ := by
  rw [expDecayConst_def]
  have hδ_pos : 0 < δ := (mul_pos hρ.1 (zero_lt_one.trans_le hμ)).trans hδ.1
  have hq : ρ * μ / δ < 1 := (div_lt_one hδ_pos).mpr hδ.1
  have h1 : 0 < 1 - ρ * μ / δ := sub_pos.mpr hq
  have h2 : 0 < 1 - δ := sub_pos.mpr hδ.2
  positivity

private lemma nat_mul_pow_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    (m : ℝ) * q ^ m ≤ 1 / (1 - q) := by
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  rw [le_div_iff₀ h1mq]
  have hgeom : (∑ j ∈ Finset.range m, q ^ j) * (1 - q) = 1 - q ^ m := by
    simpa using geom_sum_mul_neg q m
  have hm_le : (m : ℝ) * q ^ m ≤ ∑ j ∈ Finset.range m, q ^ j := by
    calc
      (m : ℝ) * q ^ m = ∑ _ ∈ Finset.range m, q ^ m := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range m, q ^ j := Finset.sum_le_sum fun j hj ↦
          pow_le_pow_of_le_one hq0 hq1.le (Finset.mem_range.mp hj).le
  calc
    (m : ℝ) * q ^ m * (1 - q) ≤ (∑ j ∈ Finset.range m, q ^ j) * (1 - q) :=
        mul_le_mul_of_nonneg_right hm_le h1mq.le
    _ = 1 - q ^ m := hgeom
    _ ≤ 1 := sub_le_self 1 (pow_nonneg hq0 m)

/-- **Exponential Decay (`\label{thm.ExpDecay}`, explicit constant on arbitrary directed graphs)**:
on any block-zero-closed domain `Ω` and **any** directed graph `G : Digraph (Fin s)`, exponential
sensitivity `γ(τ) = C * ρ ^ τ` combined with growth bound `r k ≤ Ĉ * μ ^ k` yields
`|V x - sepApprox G V l x - V 0| ≤ expDecayConst C ρ C_hat μ δ * δ ^ (l + 1) * ‖x‖ ^ 2` with
`expDecayConst C ρ C_hat μ δ > 0` independent of `s` and `n`. -/
theorem abs_sub_sepApprox_le_expDecay {s : ℕ} {n : Fin s → ℕ} {G : Digraph (Fin s)}
    {Ω : Set (AgentState n)} (hΩ : IsBlockZeroClosed Ω) {C ρ C_hat μ δ : ℝ}
    (hC : 0 < C) (hρ : ρ ∈ Set.Ioo 0 1) (hChat : 0 < C_hat) (hμ : 1 ≤ μ)
    (hδ : δ ∈ Set.Ioo (ρ * μ) 1) {r : ℕ → ℕ} (hr : IsGraphGrowthBound G r)
    (hr_exp : ∀ k : ℕ, (r k : ℝ) ≤ C_hat * μ ^ k) {V : AgentState n → ℝ}
    (hV : HasDecayingSensitivity G Ω (fun τ ↦ C * ρ ^ τ) V) (l : ℕ)
    {x : AgentState n} (hx : x ∈ Ω) :
    |V x - sepApprox G V l x - V 0| ≤
      expDecayConst C ρ C_hat μ δ * δ ^ (l + 1) * ‖x‖ ^ 2 := by
  let γ : ℝ → ℝ := fun τ ↦ C * ρ ^ τ
  have hγ : IsClassL γ := hV.isClassL
  have hδ_pos : 0 < δ := (mul_pos hρ.1 (zero_lt_one.trans_le hμ)).trans hδ.1
  have hq0 : 0 ≤ ρ * μ / δ := div_nonneg (mul_nonneg hρ.1.le (zero_le_one.trans hμ)) hδ_pos.le
  have hq1 : ρ * μ / δ < 1 := (div_lt_one hδ_pos).mpr hδ.1
  have htail : (∑ k ∈ Finset.Icc (l + 1) s, (r k : ℝ) * γ (k : ℝ)) ≤
      C * C_hat * (1 / (1 - δ)) * δ ^ (l + 1) := by
    have hterm : ∀ k ∈ Finset.Icc (l + 1) s, (r k : ℝ) * γ (k : ℝ) ≤ C * C_hat * δ ^ k := by
      intro k _
      have hγk : γ (k : ℝ) = C * ρ ^ k := by simp [γ]
      rw [hγk]
      have hrm : (r k : ℝ) * (C * ρ ^ k) ≤ C * C_hat * (ρ * μ) ^ k := by
        calc
          (r k : ℝ) * (C * ρ ^ k) ≤ (C_hat * μ ^ k) * (C * ρ ^ k) :=
              mul_le_mul_of_nonneg_right (hr_exp k) (mul_nonneg hC.le (pow_nonneg hρ.1.le k))
          _ = C * C_hat * (ρ * μ) ^ k := by rw [mul_pow]; ring
      exact hrm.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hρ.1.le (zero_le_one.trans hμ)) hδ.1.le k) (by positivity))
    calc
      (∑ k ∈ Finset.Icc (l + 1) s, (r k : ℝ) * γ (k : ℝ))
        ≤ ∑ k ∈ Finset.Icc (l + 1) s, C * C_hat * δ ^ k := Finset.sum_le_sum hterm
      _ = C * C_hat * ∑ k ∈ Finset.Icc (l + 1) s, δ ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ C * C_hat * ((1 / (1 - δ)) * δ ^ (l + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          by_cases hls : l + 1 ≤ s
          · have hbij : (∑ k ∈ Finset.Icc (l + 1) s, δ ^ k) =
                (∑ m ∈ Finset.range (s - l), δ ^ m) * δ ^ (l + 1) := by
              rw [Finset.sum_mul]
              refine Finset.sum_bij (fun k _ ↦ k - (l + 1)) ?_ ?_ ?_ ?_
              · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
              · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
              · intro m hm; rw [Finset.mem_range] at hm
                exact ⟨l + 1 + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro k hk; rw [Finset.mem_Icc] at hk
                rw [← pow_add, show k - (l + 1) + (l + 1) = k by omega]
            rw [hbij]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hδ_pos.le _)
            have h1md : 0 < 1 - δ := sub_pos.mpr hδ.2
            rw [le_div_iff₀ h1md]
            have hg : (∑ m ∈ Finset.range (s - l), δ ^ m) * (1 - δ) = 1 - δ ^ (s - l) := by
              simpa using geom_sum_mul_neg δ (s - l)
            rw [hg]
            exact sub_le_self 1 (pow_nonneg hδ_pos.le _)
          · rw [Finset.Icc_eq_empty hls, Finset.sum_empty]
            have h1md : 0 < 1 - δ := sub_pos.mpr hδ.2
            positivity
      _ = C * C_hat * (1 / (1 - δ)) * δ ^ (l + 1) := by ring
  have hhead : (∑ k ∈ Finset.Icc 1 l, (r k : ℝ) * γ ((l + 1 : ℕ) : ℝ)) ≤
      C * C_hat * (1 / (1 - ρ * μ / δ)) * δ ^ (l + 1) := by
    have hγl : γ ((l + 1 : ℕ) : ℝ) = C * ρ ^ (l + 1) := by
      simp only [γ, Nat.cast_add, Nat.cast_one]
      rw [← Real.rpow_natCast ρ (l + 1), Nat.cast_add, Nat.cast_one]
    rw [hγl]
    have hterm : ∀ k ∈ Finset.Icc 1 l,
        (r k : ℝ) * (C * ρ ^ (l + 1)) ≤ C * C_hat * (ρ * μ) ^ (l + 1) := fun k hk ↦ by
      have hkl : k ≤ l + 1 := (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ l)
      have hmu : μ ^ k ≤ μ ^ (l + 1) := pow_le_pow_right₀ hμ hkl
      calc
        (r k : ℝ) * (C * ρ ^ (l + 1)) ≤ (C_hat * μ ^ k) * (C * ρ ^ (l + 1)) :=
            mul_le_mul_of_nonneg_right (hr_exp k) (mul_nonneg hC.le (pow_nonneg hρ.1.le _))
        _ ≤ (C_hat * μ ^ (l + 1)) * (C * ρ ^ (l + 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmu hChat.le)
              (mul_nonneg hC.le (pow_nonneg hρ.1.le _))
        _ = C * C_hat * (ρ * μ) ^ (l + 1) := by rw [mul_pow]; ring
    have hcard : (Finset.Icc 1 l).card ≤ l + 1 := by simp
    have hrm_eq : (ρ * μ) ^ (l + 1) = (ρ * μ / δ) ^ (l + 1) * δ ^ (l + 1) := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hδ_pos.ne')]
    have hpos_rm : 0 ≤ C * C_hat * (ρ * μ) ^ (l + 1) := by
      have hrm0 : 0 ≤ ρ * μ := mul_nonneg hρ.1.le (zero_le_one.trans hμ)
      exact mul_nonneg (mul_nonneg hC.le hChat.le) (pow_nonneg hrm0 _)
    calc
      (∑ k ∈ Finset.Icc 1 l, (r k : ℝ) * (C * ρ ^ (l + 1)))
        ≤ ∑ _ ∈ Finset.Icc 1 l, C * C_hat * (ρ * μ) ^ (l + 1) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 l).card : ℝ) * (C * C_hat * (ρ * μ) ^ (l + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((l + 1 : ℕ) : ℝ) * (C * C_hat * (ρ * μ) ^ (l + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hpos_rm
      _ = C * C_hat * (((l + 1 : ℕ) : ℝ) * (ρ * μ / δ) ^ (l + 1)) * δ ^ (l + 1) := by
          rw [hrm_eq]; ring
      _ ≤ C * C_hat * (1 / (1 - ρ * μ / δ)) * δ ^ (l + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hδ_pos.le _)
          exact mul_le_mul_of_nonneg_left
            (nat_mul_pow_le_inv_one_sub hq0 hq1 (l + 1)) (mul_nonneg hC.le hChat.le)
  let B := expDecayConst C ρ C_hat μ δ * δ ^ (l + 1)
  have hB0 : 0 ≤ B := mul_nonneg (expDecayConst_pos hC hρ hChat hμ hδ).le (pow_nonneg hδ_pos.le _)
  have hmat : ‖symmDecayTruncMatrix G γ l‖ ≤ B := by
    refine Matrix.l2_opNorm_le_of_rowL1_of_colL1 _ hB0 (fun i ↦ ?_) (fun j ↦ ?_)
    · refine (rowL1Norm_symmDecayTruncMatrix_le_col_tail G hγ hr l i).trans ?_
      refine htail.trans ?_
      have hBeq : B = C * C_hat * (1 / (1 - ρ * μ / δ)) * δ ^ (l + 1) +
          C * C_hat * (1 / (1 - δ)) * δ ^ (l + 1) := by
        dsimp only [B]; rw [expDecayConst_def]; ring
      have hpos1 : 0 ≤ C * C_hat * (1 / (1 - ρ * μ / δ)) * δ ^ (l + 1) := by
        have : 0 < 1 - ρ * μ / δ := sub_pos.mpr hq1
        positivity
      linarith
    · refine (colL1Norm_symmDecayTruncMatrix_le_split G hγ hr l j).trans ?_
      calc
        (∑ k ∈ Finset.Icc 1 l, (r k : ℝ) * γ ((l + 1 : ℕ) : ℝ)) +
            ∑ k ∈ Finset.Icc (l + 1) s, (r k : ℝ) * γ (k : ℝ)
          ≤ C * C_hat * (1 / (1 - ρ * μ / δ)) * δ ^ (l + 1) +
              C * C_hat * (1 / (1 - δ)) * δ ^ (l + 1) := add_le_add hhead htail
        _ = B := by dsimp only [B]; rw [expDecayConst_def]; ring
  calc
    |V x - sepApprox G V l x - V 0|
      ≤ ‖x‖ ^ 2 * ‖symmDecayTruncMatrix G γ l‖ :=
        abs_sub_sepApprox_le_symmDecayTruncMatrix hV hΩ l hx
    _ ≤ ‖x‖ ^ 2 * B := mul_le_mul_of_nonneg_left hmat (sq_nonneg ‖x‖)
    _ = expDecayConst C ρ C_hat μ δ * δ ^ (l + 1) * ‖x‖ ^ 2 := by ring

/-- **Exponential Decay (`\label{thm.ExpDecay}`, uniform dimension-independent existential form)**:
`C̃ > 0` depends only on `(C, ρ, Ĉ, μ, δ)` and is quantified **before** `s`, `n`, `G`, `Ω`, `r`,
`V`, `l`, and `x`. -/
theorem exists_expDecay_bound {C ρ C_hat μ δ : ℝ} (hC : 0 < C) (hρ : ρ ∈ Set.Ioo 0 1)
    (hChat : 0 < C_hat) (hμ : 1 ≤ μ) (hδ : δ ∈ Set.Ioo (ρ * μ) 1) :
    ∃ C_tilde > 0, ∀ (s : ℕ) (n : Fin s → ℕ) (G : Digraph (Fin s)) (Ω : Set (AgentState n)),
      IsBlockZeroClosed Ω → ∀ r : ℕ → ℕ, IsGraphGrowthBound G r →
      (∀ k : ℕ, (r k : ℝ) ≤ C_hat * μ ^ k) →
      ∀ V : AgentState n → ℝ, HasDecayingSensitivity G Ω (fun τ ↦ C * ρ ^ τ) V →
      ∀ l : ℕ, ∀ x ∈ Ω,
        |V x - sepApprox G V l x - V 0| ≤ C_tilde * δ ^ (l + 1) * ‖x‖ ^ 2 :=
  ⟨expDecayConst C ρ C_hat μ δ, expDecayConst_pos hC hρ hChat hμ hδ,
    fun _ _ _ _ hΩ _ hr hr_exp _ hV l _ hx ↦
      abs_sub_sepApprox_le_expDecay hΩ hC hρ hChat hμ hδ hr hr_exp hV l hx⟩

/-- **Symmetric-digraph Exponential Decay (`\label{thm.ExpDecay}` with exact paper constant
`C * Ĉ / (1 - δ)`)**: when `G.IsSymmetric`, `D_l` is symmetric so the head column term vanishes and
`C̃ = C * C_hat / (1 - δ)`. -/
theorem abs_sub_sepApprox_le_expDecay_of_isSymmetric {s : ℕ} {n : Fin s → ℕ}
    {G : Digraph (Fin s)} (hG : G.IsSymmetric) {Ω : Set (AgentState n)} (hΩ : IsBlockZeroClosed Ω)
    {C ρ C_hat μ δ : ℝ} (hC : 0 < C) (hρ : ρ ∈ Set.Ioo 0 1) (hChat : 0 < C_hat) (hμ : 1 ≤ μ)
    (hδ : δ ∈ Set.Ioo (ρ * μ) 1) {r : ℕ → ℕ} (hr : IsGraphGrowthBound G r)
    (hr_exp : ∀ k : ℕ, (r k : ℝ) ≤ C_hat * μ ^ k) {V : AgentState n → ℝ}
    (hV : HasDecayingSensitivity G Ω (fun τ ↦ C * ρ ^ τ) V) (l : ℕ)
    {x : AgentState n} (hx : x ∈ Ω) :
    |V x - sepApprox G V l x - V 0| ≤
      (C * C_hat / (1 - δ)) * δ ^ (l + 1) * ‖x‖ ^ 2 := by
  let γ : ℝ → ℝ := fun τ ↦ C * ρ ^ τ
  have hγ : IsClassL γ := hV.isClassL
  have hδ_pos : 0 < δ := (mul_pos hρ.1 (zero_lt_one.trans_le hμ)).trans hδ.1
  have hMsymm : (symmDecayTruncMatrix G γ l).IsSymm := by
    rw [symmDecayTruncMatrix_eq_decayTruncMatrix_of_isSymmetric hG]
    classical
    ext i j
    have hed : G.edist j i = G.edist i j := by
      rw [← G.edist_reverse i j, Digraph.isSymmetric_iff_reverse_eq.mp hG]
    rw [decayTruncMatrix_def]
    simp [hed]
  have hrow_all : ∀ i : Fin s,
      (symmDecayTruncMatrix G γ l).rowL1Norm i ≤ (C * C_hat / (1 - δ)) * δ ^ (l + 1) := fun i ↦ by
    refine (rowL1Norm_symmDecayTruncMatrix_le_col_tail G hγ hr l i).trans ?_
    have hterm : ∀ k ∈ Finset.Icc (l + 1) s, (r k : ℝ) * γ (k : ℝ) ≤ C * C_hat * δ ^ k := by
      intro k _
      have hγk : γ (k : ℝ) = C * ρ ^ k := by simp [γ]
      rw [hγk]
      calc
        (r k : ℝ) * (C * ρ ^ k) ≤ (C_hat * μ ^ k) * (C * ρ ^ k) :=
            mul_le_mul_of_nonneg_right (hr_exp k) (mul_nonneg hC.le (pow_nonneg hρ.1.le k))
        _ = C * C_hat * (ρ * μ) ^ k := by rw [mul_pow]; ring
        _ ≤ C * C_hat * δ ^ k := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg hρ.1.le (zero_le_one.trans hμ)) hδ.1.le k)
            (by positivity)
    calc
      (∑ k ∈ Finset.Icc (l + 1) s, (r k : ℝ) * γ (k : ℝ))
        ≤ C * C_hat * ∑ k ∈ Finset.Icc (l + 1) s, δ ^ k := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (C * C_hat / (1 - δ)) * δ ^ (l + 1) := by
          have h1md : 0 < 1 - δ := sub_pos.mpr hδ.2
          rw [div_mul_eq_mul_div, le_div_iff₀ h1md, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          by_cases hls : l + 1 ≤ s
          · have hbij : (∑ k ∈ Finset.Icc (l + 1) s, δ ^ k) =
                (∑ m ∈ Finset.range (s - l), δ ^ m) * δ ^ (l + 1) := by
              rw [Finset.sum_mul]
              refine Finset.sum_bij (fun k _ ↦ k - (l + 1)) ?_ ?_ ?_ ?_
              · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
              · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
              · intro m hm; rw [Finset.mem_range] at hm
                exact ⟨l + 1 + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro k hk; rw [Finset.mem_Icc] at hk
                rw [← pow_add, show k - (l + 1) + (l + 1) = k by omega]
            rw [hbij]
            calc
              (∑ m ∈ Finset.range (s - l), δ ^ m) * δ ^ (l + 1) * (1 - δ)
                = ((∑ m ∈ Finset.range (s - l), δ ^ m) * (1 - δ)) * δ ^ (l + 1) := by ring
              _ ≤ 1 * δ ^ (l + 1) := by
                  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hδ_pos.le _)
                  have hg : (∑ m ∈ Finset.range (s - l), δ ^ m) * (1 - δ) = 1 - δ ^ (s - l) := by
                    simpa using geom_sum_mul_neg δ (s - l)
                  rw [hg]; exact sub_le_self 1 (pow_nonneg hδ_pos.le _)
              _ = δ ^ (l + 1) := one_mul _
          · rw [Finset.Icc_eq_empty hls, Finset.sum_empty, zero_mul]
            exact pow_nonneg hδ_pos.le _
  have hB0 : 0 ≤ (C * C_hat / (1 - δ)) * δ ^ (l + 1) := by
    have : 0 < 1 - δ := sub_pos.mpr hδ.2
    positivity
  have hmat : ‖symmDecayTruncMatrix G γ l‖ ≤ (C * C_hat / (1 - δ)) * δ ^ (l + 1) :=
    (Matrix.l2_opNorm_le_maxRowL1_of_isSymm hMsymm).trans
      ((Matrix.maxRowL1Norm_le_iff _).mpr ⟨hB0, hrow_all⟩)
  calc
    |V x - sepApprox G V l x - V 0|
      ≤ ‖x‖ ^ 2 * ‖symmDecayTruncMatrix G γ l‖ :=
        abs_sub_sepApprox_le_symmDecayTruncMatrix hV hΩ l hx
    _ ≤ ‖x‖ ^ 2 * ((C * C_hat / (1 - δ)) * δ ^ (l + 1)) :=
        mul_le_mul_of_nonneg_left hmat (sq_nonneg ‖x‖)
    _ = (C * C_hat / (1 - δ)) * δ ^ (l + 1) * ‖x‖ ^ 2 := by ring

/-- Summability guard for the polynomial tail series `∑_{m=0}^∞ (m + l + 2)^{-α + β}` whenever
`β < α - 1`. -/
theorem summable_polyDecay_tail {α β : ℝ} (hβ : β < α - 1) (l : ℕ) :
    Summable (fun m : ℕ ↦ ((m + (l + 2) : ℕ) : ℝ) ^ (-α + β)) := by
  have hp : -α + β < -1 := by linarith
  exact (Real.summable_nat_rpow.mpr hp).comp_injective (add_left_injective (l + 2))

private lemma rpow_one_sub_le_mul_tsum {p : ℝ} (hp : 1 < p) (N : ℕ) :
    (N : ℝ) ^ (1 - p) ≤ (p - 1) * ∑' m : ℕ, ((m + N : ℕ) : ℝ) ^ (-p) := by
  by_cases hN0 : N = 0
  · subst hN0
    have hp_neg : 1 - p ≠ 0 := by linarith
    simp only [CharP.cast_eq_zero, Real.zero_rpow hp_neg]
    exact mul_nonneg (sub_pos.mpr hp).le
      (tsum_nonneg fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ (1 - p) - ((k + 1 : ℕ) : ℝ) ^ (1 - p) ≤ (p - 1) * (k : ℝ) ^ (-p) := by
    intro k hk
    let f : ℝ → ℝ := fun t ↦ t ^ (1 - p)
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    have hab : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
    have hcont : ContinuousOn f (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      refine ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ?_
      have : (k : ℝ) ≤ t := (Set.mem_Icc.mp ht).1
      linarith
    have hderiv : ∀ t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt f ((1 - p) * t ^ (-p)) t := fun t ht ↦ by
      have ht_pos : 0 < t := hk_pos.trans ht.1
      have h0 := Real.hasDerivAt_rpow_const (x := t) (p := 1 - p) (Or.inl ht_pos.ne')
      rwa [show (1 - p) - 1 = -p by ring] at h0
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f
      (fun t ↦ (1 - p) * t ^ (-p)) hab hcont hderiv
    have hdiff : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hdiff, div_one] at hslope
    have hξ_pos : 0 < ξ := hk_pos.trans hξ.1
    have hξ_rpow : ξ ^ (-p) ≤ (k : ℝ) ^ (-p) := by
      rw [Real.rpow_neg hξ_pos.le, Real.rpow_neg hk_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hk_pos p)
        (Real.rpow_le_rpow hk_pos.le hξ.1.le (by linarith))
    calc
      (k : ℝ) ^ (1 - p) - ((k + 1 : ℕ) : ℝ) ^ (1 - p) = -(f ((k + 1 : ℕ) : ℝ) - f (k : ℝ)) := by
        simp [f]
      _ = (p - 1) * ξ ^ (-p) := by rw [← hslope]; ring
      _ ≤ (p - 1) * (k : ℝ) ^ (-p) := mul_le_mul_of_nonneg_left hξ_rpow hp1.le
  have hsum_range : ∀ M : ℕ,
      (N : ℝ) ^ (1 - p) - ((M + N : ℕ) : ℝ) ^ (1 - p) ≤
        (p - 1) * ∑ m ∈ Finset.range M, ((m + N : ℕ) : ℝ) ^ (-p) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add]
      have h1 : 1 ≤ M + N := by omega
      have hs := hstep (M + N) h1
      have hcast : ((M + N + 1 : ℕ) : ℝ) = ((M + 1 + N : ℕ) : ℝ) := by congr 1; omega
      rw [hcast] at hs
      linarith
  have hsum : Summable (fun m : ℕ ↦ ((m + N : ℕ) : ℝ) ^ (-p)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).comp_injective (add_left_injective N)
  have htend_rhs : Tendsto (fun M : ℕ ↦ (p - 1) * ∑ m ∈ Finset.range M, ((m + N : ℕ) : ℝ) ^ (-p))
      atTop (𝓝 ((p - 1) * ∑' m : ℕ, ((m + N : ℕ) : ℝ) ^ (-p))) :=
    hsum.hasSum.tendsto_sum_nat.const_mul (p - 1)
  have htend_zero : Tendsto (fun M : ℕ ↦ ((M + N : ℕ) : ℝ) ^ (1 - p)) atTop (𝓝 0) := by
    have hneg : 1 - p = -(p - 1) := by ring
    simp_rw [hneg, Nat.cast_add]
    exact (tendsto_rpow_neg_atTop hp1).comp
      (tendsto_atTop_add_const_right atTop (N : ℝ) tendsto_natCast_atTop_atTop)
  have htend_lhs : Tendsto (fun M : ℕ ↦ (N : ℝ) ^ (1 - p) - ((M + N : ℕ) : ℝ) ^ (1 - p))
      atTop (𝓝 ((N : ℝ) ^ (1 - p) - 0)) := tendsto_const_nhds.sub htend_zero
  rw [sub_zero] at htend_lhs
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hsum_range)

/-- Explicit dimension-independent constant `C̃(C, α, C_r, β)` for `thm.PolyDecay` valid on
**every** directed graph `G` and every real growth exponent `β < α - 1`. -/
noncomputable def polyDecayConst (C α C_r β : ℝ) : ℝ :=
  if 0 ≤ β then
    C * C_r * (α - β - 1 + 1)
  else
    C * C_r * ((Nat.ceil (C_r ^ (-1 / β)) + 1 : ℕ) *
      ((Nat.ceil (C_r ^ (-1 / β)) + 2 : ℕ) : ℝ) ^ (-β) + 1)

lemma polyDecayConst_def (C α C_r β : ℝ) :
    polyDecayConst C α C_r β =
      if 0 ≤ β then
        C * C_r * (α - β - 1 + 1)
      else
        C * C_r * ((Nat.ceil (C_r ^ (-1 / β)) + 1 : ℕ) *
          ((Nat.ceil (C_r ^ (-1 / β)) + 2 : ℕ) : ℝ) ^ (-β) + 1) := rfl

/-- `polyDecayConst C α C_r β` is strictly positive whenever `0 < C`, `0 < C_r`, and `β < α - 1`. -/
theorem polyDecayConst_pos {C α C_r β : ℝ} (hC : 0 < C) (hCr : 0 < C_r) (hβ : β < α - 1) :
    0 < polyDecayConst C α C_r β := by
  rw [polyDecayConst_def]
  split_ifs with hb
  · have : 0 < α - β - 1 := by linarith
    positivity
  · positivity

/-- **Polynomial Decay (`\label{thm.PolyDecay}`, explicit constant on arbitrary directed graphs)**:
on any block-zero-closed domain `Ω` and **any** directed graph `G : Digraph (Fin s)`, polynomial
sensitivity `γ(τ) = C * (τ + 1) ^ (-α)` combined with growth bound
`r k ≤ C_r * (k + 1) ^ β` (`β < α - 1`) yields
`|V x - sepApprox G V l x - V 0| ≤ polyDecayConst C α C_r β * ‖x‖ ^ 2 *`
`∑' m, (m + l + 2) ^ (-α + β)`.
-/
theorem abs_sub_sepApprox_le_polyDecay {s : ℕ} {n : Fin s → ℕ} {G : Digraph (Fin s)}
    {Ω : Set (AgentState n)} (hΩ : IsBlockZeroClosed Ω) {C α C_r β : ℝ}
    (hC : 0 < C) (hCr : 0 < C_r) (hβ : β < α - 1) {r : ℕ → ℕ}
    (hr : IsGraphGrowthBound G r)
    (hr_poly : ∀ k : ℕ, 1 ≤ k → (r k : ℝ) ≤ C_r * ((k : ℝ) + 1) ^ β)
    {V : AgentState n → ℝ} (hV : HasDecayingSensitivity G Ω (fun τ ↦ C * (τ + 1) ^ (-α)) V)
    (l : ℕ) {x : AgentState n} (hx : x ∈ Ω) :
    |V x - sepApprox G V l x - V 0| ≤
      polyDecayConst C α C_r β * ‖x‖ ^ 2 *
        ∑' m : ℕ, ((m + (l + 2) : ℕ) : ℝ) ^ (-α + β) := by
  let γ : ℝ → ℝ := fun τ ↦ C * (τ + 1) ^ (-α)
  have hγ : IsClassL γ := hV.isClassL
  let T : ℝ := ∑' m : ℕ, ((m + (l + 2) : ℕ) : ℝ) ^ (-α + β)
  have hsum : Summable (fun m : ℕ ↦ ((m + (l + 2) : ℕ) : ℝ) ^ (-α + β)) :=
    summable_polyDecay_tail hβ l
  have hT_nonneg : 0 ≤ T := tsum_nonneg fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have htail : (∑ k ∈ Finset.Icc (l + 1) s, (r k : ℝ) * γ (k : ℝ)) ≤ C * C_r * T := by
    have hterm : ∀ k ∈ Finset.Icc (l + 1) s,
        (r k : ℝ) * γ (k : ℝ) ≤ C * C_r * ((k + 1 : ℕ) : ℝ) ^ (-α + β) := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Nat.le_add_left 1 l).trans (Finset.mem_Icc.mp hk).1
      have hk_pos : 0 < (k : ℝ) + 1 := by positivity
      have hcast : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := (Nat.cast_add_one k).symm
      calc
        (r k : ℝ) * γ (k : ℝ) ≤ (C_r * ((k : ℝ) + 1) ^ β) * (C * ((k : ℝ) + 1) ^ (-α)) :=
            mul_le_mul_of_nonneg_right (hr_poly k hk1) (hγ.nonneg (Nat.cast_nonneg k))
        _ = C * C_r * (((k : ℝ) + 1) ^ β * ((k : ℝ) + 1) ^ (-α)) := by ring
        _ = C * C_r * ((k + 1 : ℕ) : ℝ) ^ (-α + β) := by
            rw [← Real.rpow_add hk_pos, add_comm β (-α), hcast]
    calc
      (∑ k ∈ Finset.Icc (l + 1) s, (r k : ℝ) * γ (k : ℝ))
        ≤ C * C_r * ∑ k ∈ Finset.Icc (l + 1) s, ((k + 1 : ℕ) : ℝ) ^ (-α + β) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ C * C_r * T := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          by_cases hls : l + 1 ≤ s
          · have hbij : (∑ k ∈ Finset.Icc (l + 1) s, ((k + 1 : ℕ) : ℝ) ^ (-α + β)) =
                ∑ m ∈ Finset.range (s - l), ((m + (l + 2) : ℕ) : ℝ) ^ (-α + β) := by
              refine Finset.sum_bij (fun k _ ↦ k - (l + 1)) ?_ ?_ ?_ ?_
              · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
              · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
              · intro m hm; rw [Finset.mem_range] at hm
                exact ⟨m + (l + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro k hk; rw [Finset.mem_Icc] at hk
                congr 2; omega
            rw [hbij]
            exact hsum.sum_le_tsum (Finset.range (s - l))
              (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
          · rw [Finset.Icc_eq_empty hls, Finset.sum_empty]
            exact hT_nonneg
  have hmat : ‖symmDecayTruncMatrix G γ l‖ ≤ polyDecayConst C α C_r β * T := by
    have hB0 : 0 ≤ polyDecayConst C α C_r β * T :=
      mul_nonneg (polyDecayConst_pos hC hCr hβ).le hT_nonneg
    refine Matrix.l2_opNorm_le_of_rowL1_of_colL1 _ hB0 (fun i ↦ ?_) (fun j ↦ ?_)
    · refine (rowL1Norm_symmDecayTruncMatrix_le_col_tail G hγ hr l i).trans (htail.trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ hT_nonneg
      rw [polyDecayConst_def]
      split_ifs with hb
      · have : 0 < α - β - 1 := by linarith
        nlinarith [mul_pos hC hCr]
      · have hpos : 0 ≤ ((Nat.ceil (C_r ^ (-1 / β)) + 1 : ℕ) : ℝ) *
            ((Nat.ceil (C_r ^ (-1 / β)) + 2 : ℕ) : ℝ) ^ (-β) := by positivity
        nlinarith [mul_pos hC hCr]
    · by_cases hb : 0 ≤ β
      · have hhead : (∑ k ∈ Finset.Icc 1 l, (r k : ℝ) * γ ((l + 1 : ℕ) : ℝ)) ≤
            C * C_r * (α - β - 1) * T := by
          have hl2_pos : 0 < ((l + 2 : ℕ) : ℝ) := by positivity
          have hγl : γ ((l + 1 : ℕ) : ℝ) = C * ((l + 2 : ℕ) : ℝ) ^ (-α) := by
            simp only [γ]
            congr 2
            exact_mod_cast (show (l + 1 : ℕ) + 1 = l + 2 by omega)
          rw [hγl]
          have hterm : ∀ k ∈ Finset.Icc 1 l,
              (r k : ℝ) * (C * ((l + 2 : ℕ) : ℝ) ^ (-α)) ≤
                C * C_r * ((l + 2 : ℕ) : ℝ) ^ (β - α) := fun k hk ↦ by
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hkl : (k : ℝ) + 1 ≤ ((l + 2 : ℕ) : ℝ) := by
              have hk_le : k ≤ l := (Finset.mem_Icc.mp hk).2
              push_cast; linarith [show (k : ℝ) ≤ (l : ℝ) by exact_mod_cast hk_le]
            have hrp : ((k : ℝ) + 1) ^ β ≤ ((l + 2 : ℕ) : ℝ) ^ β :=
              Real.rpow_le_rpow (by positivity) hkl hb
            calc
              (r k : ℝ) * (C * ((l + 2 : ℕ) : ℝ) ^ (-α))
                ≤ (C_r * ((k : ℝ) + 1) ^ β) * (C * ((l + 2 : ℕ) : ℝ) ^ (-α)) :=
                    mul_le_mul_of_nonneg_right (hr_poly k hk1) (by positivity)
              _ ≤ (C_r * ((l + 2 : ℕ) : ℝ) ^ β) * (C * ((l + 2 : ℕ) : ℝ) ^ (-α)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp hCr.le)
                      (by positivity)
              _ = C * C_r * (((l + 2 : ℕ) : ℝ) ^ β * ((l + 2 : ℕ) : ℝ) ^ (-α)) := by ring
              _ = C * C_r * ((l + 2 : ℕ) : ℝ) ^ (β - α) := by
                    rw [← Real.rpow_add hl2_pos, sub_eq_add_neg]
          have hcard : ((Finset.Icc 1 l).card : ℝ) ≤ ((l + 2 : ℕ) : ℝ) := by
            have hc : (Finset.Icc 1 l).card ≤ l + 2 := by simp
            exact_mod_cast hc
          have hmvt := rpow_one_sub_le_mul_tsum (p := α - β) (by linarith) (l + 2)
          have hexp1 : 1 + (β - α) = 1 - (α - β) := by ring
          have hexp2 : -(α - β) = -α + β := by ring
          simp_rw [hexp2] at hmvt
          calc
            (∑ k ∈ Finset.Icc 1 l, (r k : ℝ) * (C * ((l + 2 : ℕ) : ℝ) ^ (-α)))
              ≤ ∑ _ ∈ Finset.Icc 1 l, C * C_r * ((l + 2 : ℕ) : ℝ) ^ (β - α) :=
                  Finset.sum_le_sum hterm
            _ = ((Finset.Icc 1 l).card : ℝ) * (C * C_r * ((l + 2 : ℕ) : ℝ) ^ (β - α)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((l + 2 : ℕ) : ℝ) * (C * C_r * ((l + 2 : ℕ) : ℝ) ^ (β - α)) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = C * C_r * (((l + 2 : ℕ) : ℝ) ^ (1 : ℝ) * ((l + 2 : ℕ) : ℝ) ^ (β - α)) := by
                rw [Real.rpow_one]; ring
            _ = C * C_r * ((l + 2 : ℕ) : ℝ) ^ (1 - (α - β)) := by
                rw [← Real.rpow_add hl2_pos, hexp1]
            _ ≤ C * C_r * ((α - β - 1) * T) :=
                mul_le_mul_of_nonneg_left hmvt (by positivity)
            _ = C * C_r * (α - β - 1) * T := by ring
        refine (colL1Norm_symmDecayTruncMatrix_le_split G hγ hr l j).trans ?_
        calc
          (∑ k ∈ Finset.Icc 1 l, (r k : ℝ) * γ ((l + 1 : ℕ) : ℝ)) +
              ∑ k ∈ Finset.Icc (l + 1) s, (r k : ℝ) * γ (k : ℝ)
            ≤ C * C_r * (α - β - 1) * T + C * C_r * T := add_le_add hhead htail
          _ = polyDecayConst C α C_r β * T := by
              simp only [polyDecayConst_def, hb, ↓reduceIte]; ring
      · have hb_neg : β < 0 := not_le.mp hb
        let K₀ : ℕ := Nat.ceil (C_r ^ (-1 / β)) + 1
        have hr_zero : ∀ k : ℕ, K₀ ≤ k → r k = 0 := fun k hk ↦ by
          have hk1 : 1 ≤ k := (Nat.le_add_left 1 _).trans hk
          have hk_gt : C_r ^ (-1 / β) < (k : ℝ) + 1 := by
            have hle_ceil : C_r ^ (-1 / β) ≤ (Nat.ceil (C_r ^ (-1 / β)) : ℝ) := Nat.le_ceil _
            have hk_cast : (Nat.ceil (C_r ^ (-1 / β)) : ℝ) + 1 ≤ (k : ℝ) := by
              have hhk : Nat.ceil (C_r ^ (-1 / β)) + 1 ≤ k := hk
              exact_mod_cast hhk
            linarith
          have hneg_β : 0 < -β := neg_pos.mpr hb_neg
          have hpow_gt : C_r < ((k : ℝ) + 1) ^ (-β) := by
            have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hCr.le _) hk_gt hneg_β
            rw [← Real.rpow_mul hCr.le,
              show (-1 / β) * (-β) = 1 by field_simp [hb_neg.ne], Real.rpow_one] at h1
            exact h1
          have hlt1 : C_r * ((k : ℝ) + 1) ^ β < 1 := by
            rw [show β = -(-β) by ring, Real.rpow_neg (by positivity)]
            exact (mul_inv_lt_iff₀ (Real.rpow_pos_of_pos (by positivity) (-β))).mpr
              (by simpa using hpow_gt)
          have hr_lt : (r k : ℝ) < 1 := (hr_poly k hk1).trans_lt hlt1
          have hr_nat : r k < 1 := by exact_mod_cast hr_lt
          omega
        by_cases hlK : K₀ ≤ l
        · have hcol0 : (symmDecayTruncMatrix G γ l).colL1Norm j = 0 := by
            classical
            rw [Matrix.colL1Norm_def]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            rw [norm_eq_zero]
            by_cases hlt : (l : ℕ∞) < G.edist i j
            · by_cases hij_top : G.edist i j = ⊤
              · rw [symmDecayTruncMatrix_apply_of_lt hlt, hij_top, evalClassLENat_top,
                  min_eq_left (hγ.evalClassLENat_nonneg _)]
              · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hij_top
                have hlt_d : (l : ℕ∞) < (d : ℕ∞) := by rw [hd]; exact hlt
                have hdl : l < d := Nat.cast_lt.mp hlt_d
                have hd1 : 1 ≤ d := by omega
                have hmem : j ∈ Finset.univ.filter (fun v ↦ G.edist i v = (d : ℕ∞)) := by
                  rw [Finset.mem_filter]
                  exact ⟨Finset.mem_univ j, hd.symm⟩
                have hpos : 1 ≤ (Finset.univ.filter (fun v ↦ G.edist i v = (d : ℕ∞))).card :=
                  Finset.card_pos.mpr ⟨j, hmem⟩
                have hcard_le := isGraphGrowthBound_iff_forall_one_le.mp hr d hd1 i
                have hrd0 : r d = 0 := hr_zero d (by omega)
                omega
            · exact symmDecayTruncMatrix_apply_of_le (not_lt.mp hlt)
          rw [hcol0]; exact hB0
        · have hl_lt : l < K₀ := not_le.mp hlK
          have hfirst_le_T : ((l + 2 : ℕ) : ℝ) ^ (-α + β) ≤ T := by
            have h0 := hsum.le_tsum 0 (fun m _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
            simpa [T] using h0
          have hhead : (∑ k ∈ Finset.Icc 1 l, (r k : ℝ) * γ ((l + 1 : ℕ) : ℝ)) ≤
              C * C_r * ((K₀ : ℝ) * ((K₀ + 1 : ℕ) : ℝ) ^ (-β)) * T := by
            have hl2_pos : 0 < ((l + 2 : ℕ) : ℝ) := by positivity
            have hγl : γ ((l + 1 : ℕ) : ℝ) = C * ((l + 2 : ℕ) : ℝ) ^ (-α) := by
              simp only [γ]; congr 2; exact_mod_cast (show (l + 1 : ℕ) + 1 = l + 2 by omega)
            rw [hγl]
            have hrk_le : ∀ k ∈ Finset.Icc 1 l, (r k : ℝ) ≤ C_r := fun k hk ↦ by
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hle1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
                have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
                linarith
              have h1 : ((k : ℝ) + 1) ^ β ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos hle1 hb_neg.le
              exact (hr_poly k hk1).trans (mul_le_of_le_one_right hCr.le h1)
            have hcard_K : ((Finset.Icc 1 l).card : ℝ) ≤ (K₀ : ℝ) := by
              have hc : (Finset.Icc 1 l).card ≤ K₀ := by simp; omega
              exact_mod_cast hc
            have hl2_le_K : ((l + 2 : ℕ) : ℝ) ^ (-β) ≤ ((K₀ + 1 : ℕ) : ℝ) ^ (-β) :=
              Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show l + 2 ≤ K₀ + 1 by omega))
                (by linarith)
            have hsplit_pow : ((l + 2 : ℕ) : ℝ) ^ (-α) =
                ((l + 2 : ℕ) : ℝ) ^ (-β) * ((l + 2 : ℕ) : ℝ) ^ (-α + β) := by
              rw [← Real.rpow_add hl2_pos]; ring_nf
            calc
              (∑ k ∈ Finset.Icc 1 l, (r k : ℝ) * (C * ((l + 2 : ℕ) : ℝ) ^ (-α)))
                ≤ ∑ _ ∈ Finset.Icc 1 l, C_r * (C * ((l + 2 : ℕ) : ℝ) ^ (-α)) :=
                    Finset.sum_le_sum fun k hk ↦
                      mul_le_mul_of_nonneg_right (hrk_le k hk) (by positivity)
              _ = ((Finset.Icc 1 l).card : ℝ) * (C * C_r * ((l + 2 : ℕ) : ℝ) ^ (-α)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; ring
              _ ≤ (K₀ : ℝ) * (C * C_r * (((K₀ + 1 : ℕ) : ℝ) ^ (-β) * T)) := by
                  refine mul_le_mul hcard_K ?_ (by positivity) (by positivity)
                  rw [hsplit_pow]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul hl2_le_K hfirst_le_T (by positivity) (by positivity))
                    (by positivity)
              _ = C * C_r * ((K₀ : ℝ) * ((K₀ + 1 : ℕ) : ℝ) ^ (-β)) * T := by ring
          refine (colL1Norm_symmDecayTruncMatrix_le_split G hγ hr l j).trans ?_
          have hK_eq : K₀ + 1 = Nat.ceil (C_r ^ (-1 / β)) + 2 := by omega
          calc
            (∑ k ∈ Finset.Icc 1 l, (r k : ℝ) * γ ((l + 1 : ℕ) : ℝ)) +
                ∑ k ∈ Finset.Icc (l + 1) s, (r k : ℝ) * γ (k : ℝ)
              ≤ C * C_r * ((K₀ : ℝ) * ((K₀ + 1 : ℕ) : ℝ) ^ (-β)) * T + C * C_r * T :=
                  add_le_add hhead htail
            _ = polyDecayConst C α C_r β * T := by
                  simp only [polyDecayConst_def, hb, ↓reduceIte, ← hK_eq]
                  dsimp only [K₀]
                  ring
  calc
    |V x - sepApprox G V l x - V 0|
      ≤ ‖x‖ ^ 2 * ‖symmDecayTruncMatrix G γ l‖ :=
        abs_sub_sepApprox_le_symmDecayTruncMatrix hV hΩ l hx
    _ ≤ ‖x‖ ^ 2 * (polyDecayConst C α C_r β * T) :=
        mul_le_mul_of_nonneg_left hmat (sq_nonneg ‖x‖)
    _ = polyDecayConst C α C_r β * ‖x‖ ^ 2 * T := by ring

/-- **Polynomial Decay (`\label{thm.PolyDecay}`, uniform dimension-independent existential form)**:
for any big-`O` growth bound `r k ≤ C_r * k ^ β` (`k ≥ 1`, `β < α - 1`), there exists `C̃ > 0`
quantified **before** `s`, `n`, `G`, `Ω`, `V`, `l`, and `x` bounding the truncation error. -/
theorem exists_polyDecay_bound {C α C_r β : ℝ} (hC : 0 < C) (hCr : 0 < C_r)
    (hβ : β < α - 1) :
    ∃ C_tilde > 0, ∀ (s : ℕ) (n : Fin s → ℕ) (G : Digraph (Fin s)) (Ω : Set (AgentState n)),
      IsBlockZeroClosed Ω → ∀ r : ℕ → ℕ, IsGraphGrowthBound G r →
      (∀ k : ℕ, 1 ≤ k → (r k : ℝ) ≤ C_r * (k : ℝ) ^ β) →
      ∀ V : AgentState n → ℝ,
        HasDecayingSensitivity G Ω (fun τ ↦ C * (τ + 1) ^ (-α)) V →
      ∀ l : ℕ, ∀ x ∈ Ω,
        |V x - sepApprox G V l x - V 0| ≤
          C_tilde * ‖x‖ ^ 2 * ∑' m : ℕ, ((m + (l + 2) : ℕ) : ℝ) ^ (-α + β) := by
  let C_r' : ℝ := C_r * (2 : ℝ) ^ |β|
  have hCr' : 0 < C_r' := mul_pos hCr (Real.rpow_pos_of_pos zero_lt_two |β|)
  refine ⟨polyDecayConst C α C_r' β, polyDecayConst_pos hC hCr' hβ,
    fun s n G Ω hΩ r hr hr_O V hV l x hx ↦ ?_⟩
  refine abs_sub_sepApprox_le_polyDecay hΩ hC hCr' hβ hr (fun k hk ↦ ?_) hV l hx
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hratio : (k : ℝ) ^ β ≤ (2 : ℝ) ^ |β| * ((k : ℝ) + 1) ^ β := by
    rcases le_or_gt 0 β with hb | hb
    · have h1 : (k : ℝ) ^ β ≤ ((k : ℝ) + 1) ^ β :=
        Real.rpow_le_rpow hk_pos.le (by linarith) hb
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ |β| :=
        Real.one_le_rpow (by norm_num) (abs_nonneg β)
      calc
        (k : ℝ) ^ β = 1 * (k : ℝ) ^ β := (one_mul _).symm
        _ ≤ (2 : ℝ) ^ |β| * ((k : ℝ) + 1) ^ β := mul_le_mul h2 h1 (by positivity) (by positivity)
    · have hk2 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hneg : -β = |β| := (abs_of_neg hb).symm
      have h1 : ((k : ℝ) + 1) ^ (-β) ≤ (2 : ℝ) ^ (-β) * (k : ℝ) ^ (-β) := by
        rw [← Real.mul_rpow zero_le_two hk_pos.le]
        exact Real.rpow_le_rpow (by positivity) hk2 (by linarith)
      have h2 : (k : ℝ) ^ β ≤ (2 : ℝ) ^ (-β) * ((k : ℝ) + 1) ^ β := by
        have hk_inv : (k : ℝ) ^ β = (((k : ℝ) ^ (-β)))⁻¹ := by
          rw [← Real.rpow_neg hk_pos.le, neg_neg]
        have hk1_inv : ((k : ℝ) + 1) ^ β = ((((k : ℝ) + 1) ^ (-β)))⁻¹ := by
          rw [← Real.rpow_neg (by positivity), neg_neg]
        rw [hk_inv, hk1_inv, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hk_pos (-β)),
          mul_comm _ ((((k : ℝ) + 1) ^ (-β)))⁻¹, mul_assoc, ← div_eq_inv_mul,
          one_le_div (Real.rpow_pos_of_pos (by positivity) (-β))]
        exact h1
      rwa [hneg] at h2
  calc
    (r k : ℝ) ≤ C_r * (k : ℝ) ^ β := hr_O k hk
    _ ≤ C_r * ((2 : ℝ) ^ |β| * ((k : ℝ) + 1) ^ β) := mul_le_mul_of_nonneg_left hratio hCr.le
    _ = C_r' * ((k : ℝ) + 1) ^ β := by ring

/-- **Symmetric-digraph Polynomial Decay (`\label{thm.PolyDecay}` with exact paper constant
`C * C_r`)**: when `G.IsSymmetric`, `r k ≤ C_r * (k + 1) ^ β` yields exact constant `C * C_r`. -/
theorem abs_sub_sepApprox_le_polyDecay_of_isSymmetric {s : ℕ} {n : Fin s → ℕ}
    {G : Digraph (Fin s)} (hG : G.IsSymmetric) {Ω : Set (AgentState n)} (hΩ : IsBlockZeroClosed Ω)
    {C α C_r β : ℝ} (hC : 0 < C) (hCr : 0 < C_r) (hβ : β < α - 1) {r : ℕ → ℕ}
    (hr : IsGraphGrowthBound G r)
    (hr_poly : ∀ k : ℕ, 1 ≤ k → (r k : ℝ) ≤ C_r * ((k : ℝ) + 1) ^ β)
    {V : AgentState n → ℝ} (hV : HasDecayingSensitivity G Ω (fun τ ↦ C * (τ + 1) ^ (-α)) V)
    (l : ℕ) {x : AgentState n} (hx : x ∈ Ω) :
    |V x - sepApprox G V l x - V 0| ≤
      (C * C_r) * ‖x‖ ^ 2 * ∑' m : ℕ, ((m + (l + 2) : ℕ) : ℝ) ^ (-α + β) := by
  let γ : ℝ → ℝ := fun τ ↦ C * (τ + 1) ^ (-α)
  have hγ : IsClassL γ := hV.isClassL
  let T : ℝ := ∑' m : ℕ, ((m + (l + 2) : ℕ) : ℝ) ^ (-α + β)
  have hsum : Summable (fun m : ℕ ↦ ((m + (l + 2) : ℕ) : ℝ) ^ (-α + β)) :=
    summable_polyDecay_tail hβ l
  have hT_nonneg : 0 ≤ T := tsum_nonneg fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hMsymm : (symmDecayTruncMatrix G γ l).IsSymm := by
    rw [symmDecayTruncMatrix_eq_decayTruncMatrix_of_isSymmetric hG]
    classical
    ext i j
    have hed : G.edist j i = G.edist i j := by
      rw [← G.edist_reverse i j, Digraph.isSymmetric_iff_reverse_eq.mp hG]
    rw [decayTruncMatrix_def]
    simp [hed]
  have hrow_all : ∀ i : Fin s, (symmDecayTruncMatrix G γ l).rowL1Norm i ≤ C * C_r * T := fun i ↦ by
    refine (rowL1Norm_symmDecayTruncMatrix_le_col_tail G hγ hr l i).trans ?_
    have hterm : ∀ k ∈ Finset.Icc (l + 1) s,
        (r k : ℝ) * γ (k : ℝ) ≤ C * C_r * ((k + 1 : ℕ) : ℝ) ^ (-α + β) := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Nat.le_add_left 1 l).trans (Finset.mem_Icc.mp hk).1
      have hk_pos : 0 < (k : ℝ) + 1 := by positivity
      have hcast : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := (Nat.cast_add_one k).symm
      calc
        (r k : ℝ) * γ (k : ℝ) ≤ (C_r * ((k : ℝ) + 1) ^ β) * (C * ((k : ℝ) + 1) ^ (-α)) :=
            mul_le_mul_of_nonneg_right (hr_poly k hk1) (hγ.nonneg (Nat.cast_nonneg k))
        _ = C * C_r * (((k : ℝ) + 1) ^ β * ((k : ℝ) + 1) ^ (-α)) := by ring
        _ = C * C_r * ((k + 1 : ℕ) : ℝ) ^ (-α + β) := by
            rw [← Real.rpow_add hk_pos, add_comm β (-α), hcast]
    calc
      (∑ k ∈ Finset.Icc (l + 1) s, (r k : ℝ) * γ (k : ℝ))
        ≤ C * C_r * ∑ k ∈ Finset.Icc (l + 1) s, ((k + 1 : ℕ) : ℝ) ^ (-α + β) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ C * C_r * T := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          by_cases hls : l + 1 ≤ s
          · have hbij : (∑ k ∈ Finset.Icc (l + 1) s, ((k + 1 : ℕ) : ℝ) ^ (-α + β)) =
                ∑ m ∈ Finset.range (s - l), ((m + (l + 2) : ℕ) : ℝ) ^ (-α + β) := by
              refine Finset.sum_bij (fun k _ ↦ k - (l + 1)) ?_ ?_ ?_ ?_
              · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
              · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
              · intro m hm; rw [Finset.mem_range] at hm
                exact ⟨m + (l + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro k hk; rw [Finset.mem_Icc] at hk; congr 2; omega
            rw [hbij]
            exact hsum.sum_le_tsum (Finset.range (s - l))
              (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
          · rw [Finset.Icc_eq_empty hls, Finset.sum_empty]; exact hT_nonneg
  have hmat : ‖symmDecayTruncMatrix G γ l‖ ≤ C * C_r * T :=
    (Matrix.l2_opNorm_le_maxRowL1_of_isSymm hMsymm).trans
      ((Matrix.maxRowL1Norm_le_iff _).mpr ⟨by positivity, hrow_all⟩)
  calc
    |V x - sepApprox G V l x - V 0|
      ≤ ‖x‖ ^ 2 * ‖symmDecayTruncMatrix G γ l‖ :=
        abs_sub_sepApprox_le_symmDecayTruncMatrix hV hΩ l hx
    _ ≤ ‖x‖ ^ 2 * (C * C_r * T) := mul_le_mul_of_nonneg_left hmat (sq_nonneg ‖x‖)
    _ = (C * C_r) * ‖x‖ ^ 2 * T := by ring

end DecayRates

/-! ### 2. Anchored Decomposition (`sections/anchored.tex`) -/

section AnchoredDecomposition
variable {s : ℕ} {n : Fin s → ℕ}

/-- Anchored decomposition term `f_{u, c}(x)` with anchor `c ∈ AgentState n` and active subsystem
subset `u ⊆ Fin s`, defined via Boolean-lattice Möbius inversion
`Optimization.ManyBodyExpansion.clusterTerm`. -/
def anchoredComponent (f : AgentState n → ℝ) (c : AgentState n) (u : Finset (Fin s))
    (x : AgentState n) : ℝ :=
  PaperLib.Optimization.ManyBodyExpansion.clusterTerm (fun v ↦ f (anchorSubst v x c)) u

lemma anchoredComponent_def (f : AgentState n → ℝ) (c : AgentState n) (u : Finset (Fin s))
    (x : AgentState n) :
    anchoredComponent f c u x =
      PaperLib.Optimization.ManyBodyExpansion.clusterTerm (fun v ↦ f (anchorSubst v x c)) u := rfl

@[simp, grind =] theorem anchoredComponent_empty (f : AgentState n → ℝ) (c x : AgentState n) :
    anchoredComponent f c ∅ x = f c := by
  simp [anchoredComponent_def]

@[simp, grind =] theorem anchoredComponent_singleton (f : AgentState n → ℝ) (c : AgentState n)
    (i : Fin s) (x : AgentState n) :
    anchoredComponent f c {i} x = f (anchorSubst {i} x c) - f c := by
  simp [anchoredComponent_def]

/-- **Möbius inversion sum on `u.powerset`**: `∑_{v ⊆ u} f_{v, c}(x) = f((x_u; c))`. -/
theorem sum_anchoredComponent_powerset (f : AgentState n → ℝ) (c : AgentState n)
    (u : Finset (Fin s)) (x : AgentState n) :
    (∑ v ∈ u.powerset, anchoredComponent f c v x) = f (anchorSubst u x c) :=
  PaperLib.Optimization.ManyBodyExpansion.sum_clusterTerm_powerset
    (fun v ↦ f (anchorSubst v x c)) u

/-- **Global anchored decomposition (`anchored.tex` eq. (1))**:
`∑_{u ⊆ Fin s} f_{u, c}(x) = f(x)`. -/
theorem sum_anchoredComponent_univ_powerset (f : AgentState n → ℝ) (c x : AgentState n) :
    (∑ u ∈ (Finset.univ : Finset (Fin s)).powerset, anchoredComponent f c u x) = f x := by
  simpa using sum_anchoredComponent_powerset f c Finset.univ x

/-- **Recursive characterization**:
`f_{u, c}(x) = f((x_u; c)) - ∑_{v ⊂ u} f_{v, c}(x)`. -/
theorem anchoredComponent_eq_sub_sum_ssubsets (f : AgentState n → ℝ) (c : AgentState n)
    (u : Finset (Fin s)) (x : AgentState n) :
    anchoredComponent f c u x =
      f (anchorSubst u x c) - ∑ v ∈ u.ssubsets, anchoredComponent f c v x := by
  have hpow : u.ssubsets = u.powerset.erase u := by
    ext v
    simp only [Finset.mem_ssubsets, Finset.mem_erase, Finset.mem_powerset, ssubset_iff_subset_ne,
      and_comm]
  have hadd := Finset.add_sum_erase u.powerset (fun v ↦ anchoredComponent f c v x)
    (Finset.mem_powerset_self u)
  rw [sum_anchoredComponent_powerset, ← hpow] at hadd
  linarith

/-- **Coordinate locality of `anchoredComponent`**: `f_{u, c}(x)` depends on `x` only through
subsystems in `u`. -/
@[simp, grind =] theorem anchoredComponent_anchorSubst_self (f : AgentState n → ℝ)
    (c : AgentState n) (u : Finset (Fin s)) (x : AgentState n) :
    anchoredComponent f c u (anchorSubst u x c) = anchoredComponent f c u x := by
  rw [anchoredComponent_def, anchoredComponent_def,
    PaperLib.Optimization.ManyBodyExpansion.clusterTerm_def,
    PaperLib.Optimization.ManyBodyExpansion.clusterTerm_def]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [Finset.mem_powerset] at hv
  have heq : anchorSubst v (anchorSubst u x c) c = anchorSubst v x c := by
    ext i r
    by_cases hi : i ∈ v
    · simp [hi, hv hi]
    · simp [hi]
  rw [heq]

/-- Two-element anchored component expansion (`anchored.tex` line 42). -/
theorem anchoredComponent_pair_eq (f : AgentState n → ℝ) (c : AgentState n) {i j : Fin s}
    (hij : i ≠ j) (x : AgentState n) :
    anchoredComponent f c {i, j} x =
      f (anchorSubst {i, j} x c) - anchoredComponent f c {i} x -
        anchoredComponent f c {j} x - anchoredComponent f c ∅ x := by
  rw [anchoredComponent_eq_sub_sum_ssubsets]
  have hss : ({i, j} : Finset (Fin s)).ssubsets = {{i}, {j}, ∅} := by
    ext v
    simp only [Finset.mem_ssubsets, ssubset_iff_subset_ne, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hne⟩
      by_cases hi : i ∈ v <;> by_cases hj : j ∈ v
      · exfalso; apply hne; refine Subset.antisymm hsub fun a ha ↦ ?_
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hi
        · exact (Finset.mem_singleton.mp ha') ▸ hj
      · left; refine Subset.antisymm (fun a ha ↦ ?_) (Finset.singleton_subset_iff.mpr hi)
        rcases Finset.mem_insert.mp (hsub ha) with rfl | ha'
        · exact Finset.mem_singleton.mpr rfl
        · exact (hj ((Finset.mem_singleton.mp ha') ▸ ha)).elim
      · right; left; refine Subset.antisymm (fun a ha ↦ ?_) (Finset.singleton_subset_iff.mpr hj)
        rcases Finset.mem_insert.mp (hsub ha) with rfl | ha'
        · exact (hi ha).elim
        · exact Finset.mem_singleton.mpr (Finset.mem_singleton.mp ha')
      · right; right; rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        rcases Finset.mem_insert.mp (hsub ha) with rfl | ha'
        · exact hi ha
        · exact hj ((Finset.mem_singleton.mp ha') ▸ ha)
    · rintro (rfl | rfl | rfl)
      · exact ⟨by simp, fun h ↦ by
          have : j ∈ ({i} : Finset (Fin s)) := h ▸ by simp
          exact hij.symm (Finset.mem_singleton.mp this)⟩
      · exact ⟨by simp, fun h ↦ by
          have : i ∈ ({j} : Finset (Fin s)) := h ▸ by simp
          exact hij (Finset.mem_singleton.mp this)⟩
      · exact ⟨Finset.empty_subset _, fun h ↦
          Finset.notMem_empty i (h.symm ▸ Finset.mem_insert_self i _)⟩
  rw [hss, Finset.sum_insert (by simp [hij]), Finset.sum_insert (by simp), Finset.sum_singleton]
  ring

/-- **Three-element recursive proper-subset expansion** at anchor `0`. -/
theorem anchoredComponent_triple_eq_sub_proper (f : AgentState n → ℝ) {i j k : Fin s}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (x : AgentState n) :
    anchoredComponent f 0 {i, j, k} x =
      f (subsetZero {i, j, k} x) - anchoredComponent f 0 {i, j} x -
        anchoredComponent f 0 {j, k} x - anchoredComponent f 0 {i, k} x -
        anchoredComponent f 0 {i} x - anchoredComponent f 0 {j} x -
        anchoredComponent f 0 {k} x - anchoredComponent f 0 ∅ x := by
  rw [anchoredComponent_eq_sub_sum_ssubsets, anchorSubst_zero]
  have hss : ({i, j, k} : Finset (Fin s)).ssubsets =
      {{i, j}, {j, k}, {i, k}, {i}, {j}, {k}, ∅} := by
    ext v
    simp only [Finset.mem_ssubsets, ssubset_iff_subset_ne, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hne⟩
      have hv_mem : ∀ a ∈ v, a = i ∨ a = j ∨ a = k := fun a ha ↦ by
        simpa using hsub ha
      by_cases hi : i ∈ v <;> by_cases hj : j ∈ v <;> by_cases hk : k ∈ v
      · exfalso; apply hne; refine Subset.antisymm hsub fun a ha ↦ ?_
        rcases Finset.mem_insert.mp ha with rfl | ha1
        · exact hi
        · rcases Finset.mem_insert.mp ha1 with rfl | ha2
          · exact hj
          · exact (Finset.mem_singleton.mp ha2) ▸ hk
      · left; ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ha ↦ (hv_mem a ha).elim Or.inl fun hjk' ↦ hjk'.elim Or.inr
          fun hka ↦ (hk (hka ▸ ha)).elim, by rintro (rfl | rfl) <;> assumption⟩
      · right; right; left; ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ha ↦ (hv_mem a ha).elim Or.inl fun hjk' ↦ hjk'.elim
          (fun hja ↦ (hj (hja ▸ ha)).elim) Or.inr, by rintro (rfl | rfl) <;> assumption⟩
      · right; right; right; left; ext a; simp only [Finset.mem_singleton]
        exact ⟨fun ha ↦ (hv_mem a ha).elim id fun hjk' ↦ hjk'.elim
          (fun hja ↦ (hj (hja ▸ ha)).elim) (fun hka ↦ (hk (hka ▸ ha)).elim),
          by rintro rfl; exact hi⟩
      · right; left; ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ha ↦ (hv_mem a ha).elim (fun hia ↦ (hi (hia ▸ ha)).elim) id,
          by rintro (rfl | rfl) <;> assumption⟩
      · right; right; right; right; left; ext a; simp only [Finset.mem_singleton]
        exact ⟨fun ha ↦ (hv_mem a ha).elim (fun hia ↦ (hi (hia ▸ ha)).elim) fun hjk' ↦
          hjk'.elim id (fun hka ↦ (hk (hka ▸ ha)).elim), by rintro rfl; exact hj⟩
      · right; right; right; right; right; left; ext a; simp only [Finset.mem_singleton]
        exact ⟨fun ha ↦ (hv_mem a ha).elim (fun hia ↦ (hi (hia ▸ ha)).elim) fun hjk' ↦
          hjk'.elim (fun hja ↦ (hj (hja ▸ ha)).elim) id, by rintro rfl; exact hk⟩
      · right; right; right; right; right; right; ext a; simp only [Finset.notMem_empty, iff_false]
        intro ha; rcases hv_mem a ha with rfl | rfl | rfl <;> contradiction
    · have hnot_k_ij : k ∉ ({i, j} : Finset (Fin s)) := by simp [hik.symm, hjk.symm]
      have hnot_i_jk : i ∉ ({j, k} : Finset (Fin s)) := by simp [hij, hik]
      have hnot_j_ik : j ∉ ({i, k} : Finset (Fin s)) := by simp [hij.symm, hjk]
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨fun a ha ↦ by simp at ha ⊢; tauto, fun h ↦ hnot_k_ij (h ▸ by simp)⟩
      · exact ⟨fun a ha ↦ by simp at ha ⊢; tauto, fun h ↦ hnot_i_jk (h ▸ by simp)⟩
      · exact ⟨fun a ha ↦ by simp at ha ⊢; tauto, fun h ↦ hnot_j_ik (h ▸ by simp)⟩
      · exact ⟨by simp, fun h ↦ hij.symm (Finset.mem_singleton.mp (h ▸ by simp))⟩
      · exact ⟨by simp, fun h ↦ hij (Finset.mem_singleton.mp (h ▸ by simp))⟩
      · exact ⟨by simp, fun h ↦ hik (Finset.mem_singleton.mp (h ▸ by simp))⟩
      · exact ⟨Finset.empty_subset _, fun h ↦
          Finset.notMem_empty i (h.symm ▸ Finset.mem_insert_self i _)⟩
  have hn1 : ({i, j} : Finset (Fin s)) ∉
      ({{j, k}, {i, k}, {i}, {j}, {k}, ∅} : Finset (Finset (Fin s))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, by simp⟩
    · have : i ∈ ({j, k} : Finset (Fin s)) := h ▸ by simp
      simp [hij, hik] at this
    · have : j ∈ ({i, k} : Finset (Fin s)) := h ▸ by simp
      simp [hij.symm, hjk] at this
    · have : j ∈ ({i} : Finset (Fin s)) := h ▸ by simp
      exact hij.symm (Finset.mem_singleton.mp this)
    · have : i ∈ ({j} : Finset (Fin s)) := h ▸ by simp
      exact hij (Finset.mem_singleton.mp this)
    · have : i ∈ ({k} : Finset (Fin s)) := h ▸ by simp
      exact hik (Finset.mem_singleton.mp this)
  have hn2 : ({j, k} : Finset (Fin s)) ∉
      ({{i, k}, {i}, {j}, {k}, ∅} : Finset (Finset (Fin s))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, by simp⟩
    · have : j ∈ ({i, k} : Finset (Fin s)) := h ▸ by simp
      simp [hij.symm, hjk] at this
    · have : j ∈ ({i} : Finset (Fin s)) := h ▸ by simp
      exact hij.symm (Finset.mem_singleton.mp this)
    · have : k ∈ ({j} : Finset (Fin s)) := h ▸ by simp
      exact hjk.symm (Finset.mem_singleton.mp this)
    · have : j ∈ ({k} : Finset (Fin s)) := h ▸ by simp
      exact hjk (Finset.mem_singleton.mp this)
  have hn3 : ({i, k} : Finset (Fin s)) ∉
      ({{i}, {j}, {k}, ∅} : Finset (Finset (Fin s))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, by simp⟩
    · have : k ∈ ({i} : Finset (Fin s)) := h ▸ by simp
      exact hik.symm (Finset.mem_singleton.mp this)
    · have : i ∈ ({j} : Finset (Fin s)) := h ▸ by simp
      exact hij (Finset.mem_singleton.mp this)
    · have : i ∈ ({k} : Finset (Fin s)) := h ▸ by simp
      exact hik (Finset.mem_singleton.mp this)
  rw [hss, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3,
    Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  ring

/-- **Three-element alternating evaluation expansion (`anchored.tex` line 49)** at anchor `0`. -/
theorem anchoredComponent_triple_eq_alt_sum (f : AgentState n → ℝ) {i j k : Fin s}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (x : AgentState n) :
    anchoredComponent f 0 {i, j, k} x =
      f (subsetZero {i, j, k} x) - f (subsetZero {i, j} x) - f (subsetZero {j, k} x) -
        f (subsetZero {i, k} x) + f (subsetZero {i} x) + f (subsetZero {j} x) +
        f (subsetZero {k} x) - f 0 := by
  rw [anchoredComponent_triple_eq_sub_proper f hij hjk hik x,
    anchoredComponent_pair_eq f 0 hij x, anchoredComponent_pair_eq f 0 hjk x,
    anchoredComponent_pair_eq f 0 hik x]
  simp only [anchoredComponent_singleton, anchoredComponent_empty, anchorSubst_zero]
  ring

/-- **Four-term `influenceMap` (`g_k, g_i`) representation (`anchored.tex` line 53)** at anchor `0`:
`f_{{i, j, k}, 0}(x) = g_k(x_{{i, j, k}}) - g_k(x_{{j, k}}) - g_i(x_{{i, k}}) + g_i(x_{{i}})`.
-/
theorem anchoredComponent_triple_eq_influenceMap (f : AgentState n → ℝ) {i j k : Fin s}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (x : AgentState n) :
    anchoredComponent f 0 {i, j, k} x =
      influenceMap f k (subsetZero {i, j, k} x) - influenceMap f k (subsetZero {j, k} x) -
        influenceMap f i (subsetZero {i, k} x) + influenceMap f i (subsetZero {i} x) := by
  rw [anchoredComponent_triple_eq_alt_sum f hij hjk hik x]
  simp only [influenceMap_def, blockZero_subsetZero]
  have he1 : ({i, j, k} : Finset (Fin s)).erase k = {i, j} := by
    ext a; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hne, h⟩ ↦ h.elim Or.inl fun h2 ↦ h2.elim Or.inr (fun hk ↦ (hne hk).elim),
      by rintro (rfl | rfl); exacts [⟨hik, by simp⟩, ⟨hjk, by simp⟩]⟩
  have he2 : ({j, k} : Finset (Fin s)).erase k = {j} := by
    ext a; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hne, h⟩ ↦ h.elim id (fun hk ↦ (hne hk).elim), by rintro rfl; exact ⟨hjk, by simp⟩⟩
  have he3 : ({i, k} : Finset (Fin s)).erase i = {k} := by
    ext a; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hne, h⟩ ↦ h.elim (fun hi ↦ (hne hi).elim) id,
      by rintro rfl; exact ⟨hik.symm, by simp⟩⟩
  have he4 : ({i} : Finset (Fin s)).erase i = ∅ := Finset.erase_singleton i
  rw [he1, he2, he3, he4, subsetZero_empty]
  ring

/-- **Three-element decaying sensitivity bound (`anchored.tex` line 58)**: on any block-zero-closed
domain `Ω` and **any** directed graph `G`, `HasDecayingSensitivity G Ω γ f` implies
`|anchoredComponent f 0 {i, j, k} x| ≤ 2 * evalClassLENat γ (G.edist i k) * ‖x k‖ * ‖x i‖`
(bounding independent of the intermediate node `j`!). -/
theorem abs_anchoredComponent_triple_le {G : Digraph (Fin s)} {Ω : Set (AgentState n)}
    (hΩ : IsBlockZeroClosed Ω) {γ : ℝ → ℝ} {f : AgentState n → ℝ}
    (hf : HasDecayingSensitivity G Ω γ f) {i j k : Fin s}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {x : AgentState n} (hx : x ∈ Ω) :
    |anchoredComponent f 0 {i, j, k} x| ≤
      2 * evalClassLENat γ (G.edist i k) * ‖x k‖ * ‖x i‖ := by
  rw [anchoredComponent_triple_eq_influenceMap f hij hjk hik x]
  have herase_ijk : ({i, j, k} : Finset (Fin s)).erase i = {j, k} := by
    ext a; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hne, h⟩ ↦ h.elim (fun hi ↦ (hne hi).elim) id,
      by rintro (rfl | rfl); exacts [⟨hij.symm, by simp⟩, ⟨hik.symm, by simp⟩]⟩
  have herase_ik : ({i, k} : Finset (Fin s)).erase k = {i} := by
    ext a; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hne, h⟩ ↦ h.elim id (fun hk ↦ (hne hk).elim), by rintro rfl; exact ⟨hik, by simp⟩⟩
  have herase_i : ({i, k} : Finset (Fin s)).erase i = {k} := by
    ext a; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hne, h⟩ ↦ h.elim (fun hi ↦ (hne hi).elim) id,
      by rintro rfl; exact ⟨hik.symm, by simp⟩⟩
  have hcomm : influenceMap f i (subsetZero {i, k} x) - influenceMap f i (subsetZero {i} x) =
      influenceMap f k (subsetZero {i, k} x) - influenceMap f k (subsetZero {k} x) := by
    have hc := influenceMap_sub_blockZero_comm f k i (subsetZero {i, k} x)
    rw [blockZero_subsetZero, blockZero_subsetZero, herase_ik, herase_i] at hc
    exact hc
  have h1 : |influenceMap f k (subsetZero {i, j, k} x) - influenceMap f k (subsetZero {j, k} x)| ≤
      evalClassLENat γ (G.edist i k) * ‖x k‖ * ‖x i‖ := by
    have hmem1 : subsetZero {i, j, k} x ∈ Ω := hΩ.subsetZero_mem hx _
    have hupd : updateBlock (subsetZero {i, j, k} x) i 0 = subsetZero {j, k} x := by
      rw [updateBlock_zero_eq_blockZero, blockZero_subsetZero, herase_ijk]
    have hstep := hf.abs_influenceMap_sub_le hik hmem1 (z_i := 0)
      (by rw [hupd]; exact hΩ.subsetZero_mem hx _)
    rw [hupd, subsetZero_apply_of_mem (by simp), subsetZero_apply_of_mem (by simp), sub_zero]
      at hstep
    exact hstep
  have h2 : |influenceMap f i (subsetZero {i, k} x) - influenceMap f i (subsetZero {i} x)| ≤
      evalClassLENat γ (G.edist i k) * ‖x k‖ * ‖x i‖ := by
    rw [hcomm]
    have hmem1 : subsetZero {i, k} x ∈ Ω := hΩ.subsetZero_mem hx _
    have hupd : updateBlock (subsetZero {i, k} x) i 0 = subsetZero {k} x := by
      rw [updateBlock_zero_eq_blockZero, blockZero_subsetZero, herase_i]
    have hstep := hf.abs_influenceMap_sub_le hik hmem1 (z_i := 0)
      (by rw [hupd]; exact hΩ.subsetZero_mem hx _)
    rw [hupd, subsetZero_apply_of_mem (by simp), subsetZero_apply_of_mem (by simp), sub_zero]
      at hstep
    exact hstep
  calc
    |influenceMap f k (subsetZero {i, j, k} x) - influenceMap f k (subsetZero {j, k} x) -
        influenceMap f i (subsetZero {i, k} x) + influenceMap f i (subsetZero {i} x)|
      = |(influenceMap f k (subsetZero {i, j, k} x) - influenceMap f k (subsetZero {j, k} x)) -
          (influenceMap f i (subsetZero {i, k} x) - influenceMap f i (subsetZero {i} x))| := by
          ring_nf
    _ ≤ |influenceMap f k (subsetZero {i, j, k} x) - influenceMap f k (subsetZero {j, k} x)| +
          |influenceMap f i (subsetZero {i, k} x) - influenceMap f i (subsetZero {i} x)| :=
          abs_sub _ _
    _ ≤ evalClassLENat γ (G.edist i k) * ‖x k‖ * ‖x i‖ +
          evalClassLENat γ (G.edist i k) * ‖x k‖ * ‖x i‖ := add_le_add h1 h2
    _ = 2 * evalClassLENat γ (G.edist i k) * ‖x k‖ * ‖x i‖ := by ring

/-- **Exact localized aggregation identity (`anchored.tex` lines 65–72)**:
`sepComponent G V l j (localStateProj G n l j x)` equals the sum of `anchoredComponent V 0 u x`
over all subsets `u ⊆ forwardNeighborhood G l j` containing `j`. -/
theorem sepComponent_localStateProj_eq_sum_anchoredComponent (G : Digraph (Fin s))
    (V : AgentState n → ℝ) (l : ℕ) (j : Fin s) (x : AgentState n) :
    sepComponent G V l j (localStateProj G n l j x) =
      ∑ u ∈ (forwardNeighborhood G l j).powerset.filter (fun u ↦ j ∈ u),
        anchoredComponent V 0 u x := by
  let U := forwardNeighborhood G l j
  have hjU : j ∈ U := self_mem_forwardNeighborhood G l j
  have hpart : U.powerset =
      U.powerset.filter (fun u ↦ j ∈ u) ∪ (U.erase j).powerset := by
    ext u
    simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_filter, Finset.subset_erase]
    exact ⟨fun hu ↦ by by_cases hj : j ∈ u <;> [exact Or.inl ⟨hu, hj⟩; exact Or.inr ⟨hu, hj⟩],
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (U.powerset.filter (fun u ↦ j ∈ u)) (U.erase j).powerset := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (Finset.subset_erase.mp (Finset.mem_powerset.mp hu2)).2 (Finset.mem_filter.mp hu1).2
  have hsumU := sum_anchoredComponent_powerset V 0 U x
  have hsumErase := sum_anchoredComponent_powerset V 0 (U.erase j) x
  rw [anchorSubst_zero] at hsumU hsumErase
  rw [hpart, Finset.sum_union hdisj, hsumErase] at hsumU
  rw [sepComponent_localStateProj, influenceMap_def, blockZero_subsetZero]
  linarith

end AnchoredDecomposition

end DecayingSensitivity

end Papers.arxiv_2502_08559
