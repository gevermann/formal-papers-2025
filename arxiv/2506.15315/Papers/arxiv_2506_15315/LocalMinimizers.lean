module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Gagneux, Mathurin Massias, and Emmanuel
   Soubies, "Proximal Operators of Sorted Nonconvex Penalties", arXiv:2506.15315 (v1),
   https://arxiv.org/abs/2506.15315v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15315.NonconvexPooling
public import Papers.arxiv_2506_15315.ScalarExamples

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.VecNotation

/-!
# Characterization of Local Minimizers and PAV Local Convergence

Formalization of Section IV-B of
`arXiv:2506.15315v1`: the necessary and sufficient maximal-block characterization of local
minimizers `localMinSet` of Problem `(P_p)`, convergence of the PAV algorithm with `nonconvChi` to
a local minimizer, and genuine-carrier boundary counterexamples for `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2506_15315.IsLocalMinMaximalBlock`,
  `Papers.arxiv_2506_15315.mem_localMinSet_iff`
* `Papers.arxiv_2506_15315.pavSplitInv_implies_strictMono_strictAnti`,
  `Papers.arxiv_2506_15315.pavAlgo_nonconvChi_mem_localMinSet`
* `Papers.arxiv_2506_15315.zero_block_not_localMinSet_logSum_counterexample`,
  `Papers.arxiv_2506_15315.degenerate_tie_not_localMinSet_lq_counterexample`

## Source correspondence

Read against `TSP_clean.tex` (`arXiv:2506.15315v1`):

* `\label{theorem:ell_q_local}`: `IsLocalMinMaximalBlock`, `mem_localMinSet_iff`.
* `\label{thm:PAV_loc_cv}`: `pavSplitInv_implies_strictMono_strictAnti`,
  `pavAlgo_nonconvChi_mem_localMinSet`.

## Formalization Notes

In `\label{theorem:ell_q_local}`: (a) on a maximal zero block, local optimality holds iff `0` is a
local minimizer of every prefix `F_{q:j}` (`zero_block_not_localMinSet_logSum_counterexample`);
(b) on a positive maximal block, `(10) ∨ (11)` alone admits degenerate ties at a local maximum of
`F_{q:j}` (`degenerate_tie_not_localMinSet_lq_counterexample`), resolved by the *"Moreover"*
monotonicity clause of `\label{theorem:ell_q_local}` (ii), which `HasPAVSplitInv` guarantees
unconditionally for PAV outputs (`pavSplitInv_implies_strictMono_strictAnti`).
-/

public section

open Filter Finset Function Set Topology

namespace Papers.arxiv_2506_15315

/-! ### 3. Characterization of Local Minimizers and PAV Convergence -/

section LocalMinCharacterization

variable {p : ℕ}

private lemma strictMonoOn_blockNonconvObj_iff_scalarProxObj {ψ₀ : ℝ → ℝ} {lam y : Fin p → ℝ}
    {B : Block p} {s : Set ℝ} :
    StrictMonoOn (blockNonconvObj ψ₀ lam y B) s ↔
      StrictMonoOn (scalarProxObj ψ₀ (blockAvg lam B) (blockAvg y B)) s := by
  simp only [StrictMonoOn, blockNonconvObj_lt_iff]

/-- On any block `P`, `0` is a local minimizer of `blockNonconvObj` on `[0, ∞)` if and only if
`blockNonconvObj` is strictly increasing on `[0, ζ]` for some `ζ > 0`. -/
theorem isLocalMinOn_blockNonconvObj_zero_iff_exists_strictMonoOn {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam y : Fin p → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    (hy_nn : ∀ i, 0 ≤ y i) (P : Block p) :
    IsLocalMinOn (blockNonconvObj ψ₀ lam y P) (Set.Ici 0) 0 ↔
      ∃ ζ > 0, StrictMonoOn (blockNonconvObj ψ₀ lam y P) (Set.Icc 0 ζ) := by
  constructor
  · intro hmin
    have hlam0 : 0 ≤ blockAvg lam P := blockAvg_nonneg P fun i _ ↦ hlam_nn i
    have hy0 : 0 ≤ blockAvg y P := blockAvg_nonneg P fun i _ ↦ hy_nn i
    rcases hlam0.eq_or_lt with h0 | hpos
    · have hy_eq : blockAvg y P = 0 := by
        rcases hy0.eq_or_lt with hy_z | hy_pos
        · exact hy_z.symm
        · exfalso
          have hχ : nonconvChi ψ₀ lam y P = blockAvg y P := by
            simp [nonconvChi_def, ← h0, max_eq_left hy_pos.le]
          have hanti := strictAntiOn_blockNonconvObj_Icc_inflectionPoint_nonconvChi hψ hlam_nn
            (hχ.symm ▸ hy_pos)
          rw [← h0, inflectionPoint_zero, hχ] at hanti
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
            (eventually_nhdsWithin_iff.mp hmin)
          let u := min (blockAvg y P / 2) (δ / 2)
          have hu_pos : 0 < u := lt_min (by linarith) (by linarith)
          have hge := hδ (by
            rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
            exact (min_le_right _ _).trans_lt (by linarith)) hu_pos.le
          have hlt := hanti ⟨le_rfl, hy_pos.le⟩
            ⟨hu_pos.le, (min_le_left _ _).trans (by linarith)⟩ hu_pos
          linarith
      have hχ0 : nonconvChi ψ₀ lam y P = 0 := by simp [nonconvChi_def, ← h0, hy_eq]
      exact ⟨1, one_pos, (strictMonoOn_and_deriv_nonneg_of_nonconvChi_eq_zero hψ hlam_nn hχ0).1
        |>.mono Icc_subset_Ici_self⟩
    · rcases (isLocalMinOn_zero_iff hψ hpos).mp
          (isLocalMinOn_blockNonconvObj_iff_scalarProxObj.mp hmin) with hle | hlt
      · have hχ0 : nonconvChi ψ₀ lam y P = 0 := by
          simp [nonconvChi_def, hpos, not_lt.mpr hle]
        exact ⟨1, one_pos, (strictMonoOn_and_deriv_nonneg_of_nonconvChi_eq_zero hψ hlam_nn hχ0).1
          |>.mono Icc_subset_Ici_self⟩
      · have hne_bot : derivZeroLim ψ₀ ≠ ⊥ := fun h ↦
          not_le_of_gt EReal.bot_lt_zero (h ▸ derivZeroLim_nonneg hψ)
        have hdiv : ((blockAvg y P / blockAvg lam P : ℝ) : EReal) < derivZeroLim ψ₀ := by
          rcases eq_or_ne (derivZeroLim ψ₀) ⊤ with htop | hntop
          · exact htop ▸ EReal.coe_lt_top _
          · rw [← EReal.coe_toReal hntop hne_bot] at hlt ⊢
            rw [← EReal.coe_mul, EReal.coe_lt_coe_iff] at hlt
            rwa [EReal.coe_lt_coe_iff, div_lt_iff₀ hpos, mul_comm]
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
          (eventually_nhdsWithin_iff.mp
            ((tendsto_derivZeroLim hψ).eventually (Ioi_mem_nhds hdiv)))
        refine ⟨δ / 2, by linarith, strictMonoOn_blockNonconvObj_iff_scalarProxObj.mpr ?_⟩
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 (δ / 2))
          ((continuousOn_scalarProxObj hψ _ _).mono Icc_subset_Ici_self) ?_
        rw [interior_Icc]; intro z hz; rw [deriv_scalarProxObj_eq hψ _ _ hz.1]
        have hd := EReal.coe_lt_coe_iff.mp
          (hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hz.1]; linarith [hz.2]) hz.1)
        rw [div_lt_iff₀ hpos, mul_comm] at hd
        rw [scalarProxDeriv_eq]; linarith [hz.1]
  · rintro ⟨ζ, hζ, hmono⟩
    change ∀ᶠ z in 𝓝[≥] (0 : ℝ), blockNonconvObj ψ₀ lam y P 0 ≤ blockNonconvObj ψ₀ lam y P z
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hζ] with z hz_lt hz_nn
    exact hmono.monotoneOn ⟨le_rfl, hζ.le⟩ ⟨hz_nn, hz_lt.le⟩ hz_nn

/-- When `derivZeroLim ψ₀ = ⊤` (e.g., `lqKernel q` for `0 < q < 1`), `0` is automatically a local
minimizer on `[0, ∞)` of every block `P` with `0 < blockAvg lam P`. -/
theorem isLocalMinOn_blockNonconvObj_zero_of_derivZeroLim_eq_top {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) (htop : derivZeroLim ψ₀ = ⊤)
    {lam : Fin p → ℝ} (y : Fin p → ℝ) {P : Block p} (hlam : 0 < blockAvg lam P) :
    IsLocalMinOn (blockNonconvObj ψ₀ lam y P) (Set.Ici 0) 0 := by
  rw [isLocalMinOn_blockNonconvObj_iff_scalarProxObj, isLocalMinOn_zero_iff hψ hlam]
  right
  rw [htop, EReal.coe_mul_top_of_pos hlam]
  exact EReal.coe_lt_top _

/-- Maximal-block local optimality conditions for a block `B` of `u : Fin p → ℝ` in Problem `(P_p)`:
- if `u B.loFin = 0`, `0` is a local minimizer on `[0, ∞)` of every prefix sub-block `[B.lo, j]`
  (`B.lo ≤ j ≤ B.hi`);
- if `0 < u B.loFin`, `u B.loFin = nonconvChi ψ₀ lam y B`, and for every split `j`
  (`B.lo ≤ j < B.hi`) into `B₁ = B.leftSplit j hq hj` and `B₂ = B.rightSplit j hq hj`, either
  `(10)` `nonconvChi B₁ ≤ u B.loFin ≤ nonconvChi B₂` or
  `(11)` `nonconvChi B₁ ≥ nonconvChi B₂ ≥ u B.loFin` holds, and `F_{B₁}` is strictly increasing on
  `[u B.loFin, u B.loFin + ζ]` while `F_{B₂}` is strictly decreasing on
  `[u B.loFin - ζ, u B.loFin]` for some `ζ > 0`. -/
def IsLocalMinMaximalBlock (ψ₀ : ℝ → ℝ) (lam y u : Fin p → ℝ) (B : Block p) : Prop :=
  (u B.loFin = 0 →
    ∀ (j : ℕ) (hq : B.lo ≤ j) (hj : j ≤ B.hi),
      IsLocalMinOn (blockNonconvObj ψ₀ lam y ⟨B.lo, j, hq, lt_of_le_of_lt hj B.hi_lt⟩)
        (Set.Ici 0) 0) ∧
  (0 < u B.loFin →
    u B.loFin = nonconvChi ψ₀ lam y B ∧
    ∀ (j : ℕ) (hq : B.lo ≤ j) (hj : j < B.hi),
      ((nonconvChi ψ₀ lam y (B.leftSplit j hq hj) ≤ u B.loFin ∧
          u B.loFin ≤ nonconvChi ψ₀ lam y (B.rightSplit j hq hj)) ∨
        (nonconvChi ψ₀ lam y (B.rightSplit j hq hj) ≤
            nonconvChi ψ₀ lam y (B.leftSplit j hq hj) ∧
          u B.loFin ≤ nonconvChi ψ₀ lam y (B.rightSplit j hq hj))) ∧
      ∃ ζ > 0,
        StrictMonoOn (blockNonconvObj ψ₀ lam y (B.leftSplit j hq hj))
          (Set.Icc (u B.loFin) (u B.loFin + ζ)) ∧
        StrictAntiOn (blockNonconvObj ψ₀ lam y (B.rightSplit j hq hj))
          (Set.Icc (u B.loFin - ζ) (u B.loFin)))

theorem isLocalMinMaximalBlock_def (ψ₀ : ℝ → ℝ) (lam y u : Fin p → ℝ) (B : Block p) :
    IsLocalMinMaximalBlock ψ₀ lam y u B ↔
      (u B.loFin = 0 →
        ∀ (j : ℕ) (hq : B.lo ≤ j) (hj : j ≤ B.hi),
          IsLocalMinOn (blockNonconvObj ψ₀ lam y ⟨B.lo, j, hq, lt_of_le_of_lt hj B.hi_lt⟩)
            (Set.Ici 0) 0) ∧
      (0 < u B.loFin →
        u B.loFin = nonconvChi ψ₀ lam y B ∧
        ∀ (j : ℕ) (hq : B.lo ≤ j) (hj : j < B.hi),
          ((nonconvChi ψ₀ lam y (B.leftSplit j hq hj) ≤ u B.loFin ∧
              u B.loFin ≤ nonconvChi ψ₀ lam y (B.rightSplit j hq hj)) ∨
            (nonconvChi ψ₀ lam y (B.rightSplit j hq hj) ≤
                nonconvChi ψ₀ lam y (B.leftSplit j hq hj) ∧
              u B.loFin ≤ nonconvChi ψ₀ lam y (B.rightSplit j hq hj))) ∧
          ∃ ζ > 0,
            StrictMonoOn (blockNonconvObj ψ₀ lam y (B.leftSplit j hq hj))
              (Set.Icc (u B.loFin) (u B.loFin + ζ)) ∧
            StrictAntiOn (blockNonconvObj ψ₀ lam y (B.rightSplit j hq hj))
              (Set.Icc (u B.loFin - ζ) (u B.loFin))) := by
  rw [IsLocalMinMaximalBlock]

/-- Under `IsLocalMinMaximalBlock` and `0 ≤ u B.loFin`, `u B.loFin` equals either `nonconvChi` or
`0` (`\label{theorem:ell_q_local}` (i)). -/
theorem IsLocalMinMaximalBlock.eq_nonconvChi_or_zero {ψ₀ : ℝ → ℝ} {lam y u : Fin p → ℝ}
    {B : Block p} (h : IsLocalMinMaximalBlock ψ₀ lam y u B) (hnn : 0 ≤ u B.loFin) :
    u B.loFin = nonconvChi ψ₀ lam y B ∨ u B.loFin = 0 := by
  rw [isLocalMinMaximalBlock_def] at h
  rcases hnn.eq_or_lt with h0 | hpos
  · exact Or.inr h0.symm
  · exact Or.inl (h.2 hpos).1

/-- Under `IsLocalMinMaximalBlock` and `0 < u B.loFin`, every right split satisfies
`u B.loFin ≤ nonconvChi ψ₀ lam y (B.rightSplit j hq hj)`. -/
theorem IsLocalMinMaximalBlock.le_rightSplit_of_pos {ψ₀ : ℝ → ℝ} {lam y u : Fin p → ℝ}
    {B : Block p} (h : IsLocalMinMaximalBlock ψ₀ lam y u B) (hpos : 0 < u B.loFin)
    (j : ℕ) (hq : B.lo ≤ j) (hj : j < B.hi) :
    u B.loFin ≤ nonconvChi ψ₀ lam y (B.rightSplit j hq hj) := by
  rw [isLocalMinMaximalBlock_def] at h
  rcases ((h.2 hpos).2 j hq hj).1 with ⟨_, hle⟩ | ⟨_, hle⟩ <;> exact hle

private noncomputable def perturbBlock (u : EuclideanSpace ℝ (Fin p)) (C : Block p) (t : ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun i ↦ if i ∈ C.finset then t else u i)

private lemma perturbBlock_mem_cone {u : EuclideanSpace ℝ (Fin p)} (hu : u ∈ nonnegAntitoneCone p)
    (C : Block p) {t : ℝ} (ht_nn : 0 ≤ t)
    (hprev : ∀ _h : 0 < C.lo,
      t ≤ u ⟨C.lo - 1, lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt C.lo_le_hi C.hi_lt)⟩)
    (hnext : ∀ h : C.hi + 1 < p, u ⟨C.hi + 1, h⟩ ≤ t) :
    perturbBlock u C t ∈ nonnegAntitoneCone p := by
  have huK := mem_nonnegAntitoneCone_iff.mp hu
  rw [mem_nonnegAntitoneCone_iff]
  refine ⟨fun i k hik ↦ ?_, fun i ↦ ?_⟩
  · dsimp [perturbBlock]
    by_cases hi : i ∈ C.finset <;> by_cases hk : k ∈ C.finset
    · simp [hi, hk]
    · simp only [hi, hk, ↓reduceIte]
      rw [Block.mem_finset_iff] at hi hk
      have hgt : C.hi < k.val := by have : i.val ≤ k.val := hik; omega
      have hbd : C.hi + 1 < p := lt_of_le_of_lt hgt k.isLt
      exact (huK.1 (show (⟨C.hi + 1, hbd⟩ : Fin p) ≤ k from hgt)).trans (hnext hbd)
    · simp only [hi, hk, ↓reduceIte]
      rw [Block.mem_finset_iff] at hi hk
      have hlt : i.val < C.lo := by have : i.val ≤ k.val := hik; omega
      have hpos : 0 < C.lo := lt_of_le_of_lt (Nat.zero_le _) hlt
      exact (hprev hpos).trans (huK.1 (show i ≤ ⟨C.lo - 1, _⟩ by change i.val ≤ C.lo - 1; omega))
    · simp only [hi, hk, ↓reduceIte]; exact huK.1 hik
  · dsimp [perturbBlock]
    split_ifs; exacts [ht_nn, huK.2 i]

private lemma nonconvProxObj_perturbBlock_sub {ψ₀ : ℝ → ℝ} {lam : Fin p → ℝ}
    {y u : EuclideanSpace ℝ (Fin p)} {C : Block p} {uVal : ℝ}
    (huC : ∀ i ∈ C.finset, u i = uVal) (t : ℝ) :
    nonconvProxObj ψ₀ lam y (perturbBlock u C t) - nonconvProxObj ψ₀ lam y u =
      blockNonconvObj ψ₀ lam (fun i ↦ y i) C t -
        blockNonconvObj ψ₀ lam (fun i ↦ y i) C uVal := by
  rw [nonconvProxObj_eq_sum_scalarProxObj, nonconvProxObj_eq_sum_scalarProxObj,
    ← Finset.sum_sub_distrib, blockNonconvObj_eq_sum_scalarProxObj,
    blockNonconvObj_eq_sum_scalarProxObj, ← Finset.sum_sub_distrib]
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin p)), i ∉ C.finset →
      scalarProxObj ψ₀ (lam i) (y i) (perturbBlock u C t i) -
        scalarProxObj ψ₀ (lam i) (y i) (u i) = 0 := by
    intro i _ hi
    rw [Block.mem_finset_iff] at hi
    simp [perturbBlock, hi]
  rw [← Finset.sum_subset (Finset.subset_univ C.finset) hsub]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Block.mem_finset_iff] at hi
  have hpi : perturbBlock u C t i = t := by simp [perturbBlock, hi]
  rw [hpi, huC i ((Block.mem_finset_iff C i).mpr hi)]

private lemma dist_perturbBlock_lt {u : EuclideanSpace ℝ (Fin p)} {C : Block p} {uVal : ℝ}
    (huC : ∀ i ∈ C.finset, u i = uVal) {t r : ℝ} (hr : 0 < r)
    (ht : |t - uVal| < r / ((C.finset.card : ℝ) + 1)) :
    dist (perturbBlock u C t) u < r := by
  rw [dist_eq_norm]
  have hsq : ‖perturbBlock u C t - u‖ ^ 2 < r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin p, ‖(perturbBlock u C t - u) i‖ ^ 2 =
        (C.finset.card : ℝ) * (t - uVal) ^ 2 := by
      have h0 : ∀ i ∈ (Finset.univ : Finset (Fin p)), i ∉ C.finset →
          ‖(perturbBlock u C t - u) i‖ ^ 2 = 0 := by
        intro i _ hi
        rw [Block.mem_finset_iff] at hi
        simp [perturbBlock, hi]
      rw [← Finset.sum_subset (Finset.subset_univ C.finset) h0]
      have h1 : ∀ i ∈ C.finset, ‖(perturbBlock u C t - u) i‖ ^ 2 = (t - uVal) ^ 2 := fun i hi ↦ by
        have hi' := (Block.mem_finset_iff C i).mp hi
        have hpi : perturbBlock u C t i = t := by simp [perturbBlock, hi']
        rw [PiLp.sub_apply, hpi, huC i hi, Real.norm_eq_abs, sq_abs]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    have hc_nn : (0 : ℝ) ≤ C.finset.card := Nat.cast_nonneg _
    have hc_pos : (0 : ℝ) < (C.finset.card : ℝ) + 1 := by linarith
    have hmul : (t - uVal) ^ 2 ≤ (r / ((C.finset.card : ℝ) + 1)) ^ 2 := by
      rw [← sq_abs (t - uVal)]
      exact pow_le_pow_left₀ (abs_nonneg _) ht.le 2
    have h1 : (C.finset.card : ℝ) * (t - uVal) ^ 2 ≤
        (C.finset.card : ℝ) * (r / ((C.finset.card : ℝ) + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_left hmul hc_nn
    have h2 : (C.finset.card : ℝ) * (r / ((C.finset.card : ℝ) + 1)) ^ 2 < r ^ 2 := by
      rw [div_pow, mul_div_assoc', div_lt_iff₀ (pow_pos hc_pos 2)]
      have hcard_lt : (C.finset.card : ℝ) < ((C.finset.card : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [pow_pos hr 2]
    exact h1.trans_lt h2
  nlinarith [norm_nonneg (perturbBlock u C t - u)]

private lemma exists_strictAntiOn_and_le_nonconvChi_of_left_min {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam y : Fin p → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    {B : Block p} {uVal δ : ℝ} (hu_pos : 0 < uVal) (hδ : 0 < δ)
    (hmin : ∀ t ∈ Set.Icc (uVal - δ) uVal,
      blockNonconvObj ψ₀ lam y B uVal ≤ blockNonconvObj ψ₀ lam y B t) :
    uVal ≤ nonconvChi ψ₀ lam y B ∧
      ∃ ζ > 0, StrictAntiOn (blockNonconvObj ψ₀ lam y B) (Set.Icc (uVal - ζ) uVal) := by
  have hle_χ : uVal ≤ nonconvChi ψ₀ lam y B := by
    by_contra hgt; push Not at hgt
    let t := max (nonconvChi ψ₀ lam y B) (uVal - δ / 2)
    have ht_lt : t < uVal := max_lt hgt (by linarith)
    have ht_mem : t ∈ Set.Icc (uVal - δ) uVal :=
      ⟨by linarith [le_max_right (nonconvChi ψ₀ lam y B) (uVal - δ / 2)], ht_lt.le⟩
    exact not_lt_of_ge (hmin t ht_mem)
      (strictMonoOn_blockNonconvObj_Ici_nonconvChi hψ hlam_nn y B
        (le_max_left _ _) hgt.le ht_lt)
  refine ⟨hle_χ, ?_⟩
  have hχ_pos : 0 < nonconvChi ψ₀ lam y B := hu_pos.trans_le hle_χ
  let m := inflectionPoint ψ₀ (blockAvg lam B)
  by_cases hm_lt : m < uVal
  · refine ⟨(uVal - m) / 2, by linarith,
      (strictAntiOn_blockNonconvObj_Icc_inflectionPoint_nonconvChi hψ hlam_nn hχ_pos).mono ?_⟩
    exact fun z hz ↦ ⟨by linarith [hz.1], hz.2.trans hle_χ⟩
  · push Not at hm_lt
    have hm_pos : 0 < m := hu_pos.trans_le hm_lt
    have hlam_pos : 0 < blockAvg lam B := by
      by_contra hnp
      rw [show m = 0 from inflectionPoint_of_nonpos (not_lt.mp hnp)] at hm_pos
      exact lt_irrefl 0 hm_pos
    have hs_neg : scalarProxDeriv ψ₀ (blockAvg lam B) (blockAvg y B) uVal < 0 := by
      by_contra hge; push Not at hge
      have hmono : StrictMonoOn (scalarProxObj ψ₀ (blockAvg lam B) (blockAvg y B))
          (Set.Icc (uVal / 2) uVal) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
          ((continuousOn_scalarProxObj hψ _ _).mono fun z hz ↦ (by linarith [hz.1] : 0 ≤ z)) ?_
        rw [interior_Icc]; intro z hz
        have hz_pos : 0 < z := by linarith [hz.1]
        rw [deriv_scalarProxObj_eq hψ _ _ hz_pos]
        exact hge.trans_lt (scalarProxDeriv_strictAntiOn_Ioc hψ hlam_pos _
          ⟨hz_pos, hz.2.le.trans hm_lt⟩ ⟨hu_pos, hm_lt⟩ hz.2)
      let t := max (uVal / 2) (uVal - δ / 2)
      have ht_lt : t < uVal := max_lt (by linarith) (by linarith)
      have ht_mem : t ∈ Set.Icc (uVal - δ) uVal :=
        ⟨by linarith [le_max_right (uVal / 2) (uVal - δ / 2)], ht_lt.le⟩
      exact not_lt_of_ge (blockNonconvObj_le_iff.mp (hmin t ht_mem))
        (hmono ⟨le_max_left _ _, ht_lt.le⟩ ⟨by linarith, le_rfl⟩ ht_lt)
    have hcont := (continuousOn_scalarProxDeriv hψ (blockAvg lam B) (blockAvg y B)).continuousAt
      (Ioi_mem_nhds hu_pos)
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (Iio_mem_nhds hs_neg))
    let ζ := min (uVal / 2) (ε / 2)
    have hζ_pos : 0 < ζ := lt_min (by linarith) (by linarith)
    refine ⟨ζ, hζ_pos, ?_⟩
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((continuousOn_blockNonconvObj hψ lam y B).mono
        fun z hz ↦ (by linarith [hz.1, min_le_left (uVal / 2) (ε / 2)] : 0 ≤ z)) ?_
    rw [interior_Icc]; intro z hz
    have hz_pos : 0 < z := by linarith [hz.1, min_le_left (uVal / 2) (ε / 2)]
    rw [deriv_blockNonconvObj_eq hψ lam y B hz_pos, blockNonconvDeriv_eq_card_mul_scalarProxDeriv]
    have hc : (0 : ℝ) < B.finset.card := by exact_mod_cast B.card_pos
    refine mul_neg_of_pos_of_neg hc (hε ?_)
    rw [Real.dist_eq, abs_of_neg (by linarith [hz.2])]
    linarith [hz.1, min_le_right (uVal / 2) (ε / 2)]

private lemma exists_strictMonoOn_of_right_min {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam y : Fin p → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    {B : Block p} {uVal δ : ℝ} (hu_pos : 0 < uVal) (hδ : 0 < δ)
    (hmin : ∀ t ∈ Set.Icc uVal (uVal + δ),
      blockNonconvObj ψ₀ lam y B uVal ≤ blockNonconvObj ψ₀ lam y B t) :
    ∃ ζ > 0, StrictMonoOn (blockNonconvObj ψ₀ lam y B) (Set.Icc uVal (uVal + ζ)) := by
  by_cases hle_χ : nonconvChi ψ₀ lam y B ≤ uVal
  · exact ⟨1, one_pos, (strictMonoOn_blockNonconvObj_Ici_nonconvChi hψ hlam_nn y B).mono
      fun z hz ↦ hle_χ.trans hz.1⟩
  · push Not at hle_χ
    have hχ_pos : 0 < nonconvChi ψ₀ lam y B := hu_pos.trans hle_χ
    let m := inflectionPoint ψ₀ (blockAvg lam B)
    have hu_lt_m : uVal < m := by
      by_contra hge_m; push Not at hge_m
      let t := min (nonconvChi ψ₀ lam y B) (uVal + δ / 2)
      have ht_gt : uVal < t := lt_min hle_χ (by linarith)
      have ht_mem : t ∈ Set.Icc uVal (uVal + δ) :=
        ⟨ht_gt.le, by linarith [min_le_right (nonconvChi ψ₀ lam y B) (uVal + δ / 2)]⟩
      exact not_lt_of_ge (hmin t ht_mem)
        (strictAntiOn_blockNonconvObj_Icc_inflectionPoint_nonconvChi hψ hlam_nn hχ_pos
          ⟨hge_m, hle_χ.le⟩ ⟨hge_m.trans ht_gt.le, min_le_left _ _⟩ ht_gt)
    have hm_pos : 0 < m := hu_pos.trans hu_lt_m
    have hlam_pos : 0 < blockAvg lam B := by
      by_contra hnp
      rw [show m = 0 from inflectionPoint_of_nonpos (not_lt.mp hnp)] at hm_pos
      exact lt_irrefl 0 hm_pos
    have hs_pos : 0 < scalarProxDeriv ψ₀ (blockAvg lam B) (blockAvg y B) uVal := by
      by_contra hnp; push Not at hnp
      have hanti : StrictAntiOn (scalarProxObj ψ₀ (blockAvg lam B) (blockAvg y B))
          (Set.Icc uVal m) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
          ((continuousOn_scalarProxObj hψ _ _).mono fun z hz ↦ (hu_pos.trans_le hz.1).le) ?_
        rw [interior_Icc]; intro z hz
        have hz_pos : 0 < z := hu_pos.trans hz.1
        rw [deriv_scalarProxObj_eq hψ _ _ hz_pos]
        exact (scalarProxDeriv_strictAntiOn_Ioc hψ hlam_pos _
          ⟨hu_pos, hu_lt_m.le⟩ ⟨hz_pos, hz.2.le⟩ hz.1).trans_le hnp
      let t := min m (uVal + δ / 2)
      have ht_gt : uVal < t := lt_min hu_lt_m (by linarith)
      have ht_mem : t ∈ Set.Icc uVal (uVal + δ) :=
        ⟨ht_gt.le, by linarith [min_le_right m (uVal + δ / 2)]⟩
      exact not_lt_of_ge (blockNonconvObj_le_iff.mp (hmin t ht_mem))
        (hanti ⟨le_rfl, hu_lt_m.le⟩ ⟨ht_gt.le, min_le_left _ _⟩ ht_gt)
    have hcont := (continuousOn_scalarProxDeriv hψ (blockAvg lam B) (blockAvg y B)).continuousAt
      (Ioi_mem_nhds hu_pos)
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (Ioi_mem_nhds hs_pos))
    let ζ := ε / 2
    have hζ_pos : 0 < ζ := by dsimp [ζ]; linarith
    refine ⟨ζ, hζ_pos, ?_⟩
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((continuousOn_blockNonconvObj hψ lam y B).mono fun z hz ↦ (hu_pos.trans_le hz.1).le) ?_
    rw [interior_Icc]; intro z hz
    have hz_pos : 0 < z := hu_pos.trans hz.1
    rw [deriv_blockNonconvObj_eq hψ lam y B hz_pos, blockNonconvDeriv_eq_card_mul_scalarProxDeriv]
    have hc : (0 : ℝ) < B.finset.card := by exact_mod_cast B.card_pos
    refine mul_pos hc (hε ?_)
    rw [Real.dist_eq, abs_of_pos (by linarith [hz.1])]
    have hz_lt : z < uVal + ζ := hz.2
    dsimp [ζ] at hz_lt; linarith

private lemma prefix_abel_telescope (ψ₀ : ℝ → ℝ) (lam y w : Fin p → ℝ) (c : ℝ) (q : ℕ) :
    ∀ (d : ℕ) (hqd : q + d < p),
      ∑ i ∈ (⟨q, q + d, Nat.le_add_right q d, hqd⟩ : Block p).finset,
          (scalarProxObj ψ₀ (lam i) (y i) (w i) - scalarProxObj ψ₀ (lam i) (y i) c) =
        (∑ t : Fin d,
          (blockNonconvObj ψ₀ lam y ⟨q, q + t.val, Nat.le_add_right _ _, by omega⟩
              (w ⟨q + t.val, by omega⟩) -
            blockNonconvObj ψ₀ lam y ⟨q, q + t.val, Nat.le_add_right _ _, by omega⟩
              (w ⟨q + t.val + 1, by omega⟩))) +
        (blockNonconvObj ψ₀ lam y ⟨q, q + d, Nat.le_add_right q d, hqd⟩ (w ⟨q + d, hqd⟩) -
          blockNonconvObj ψ₀ lam y ⟨q, q + d, Nat.le_add_right q d, hqd⟩ c)
  | 0, hqd => by
    have hsing : (⟨q, q + 0, Nat.le_add_right q 0, hqd⟩ : Block p) =
        Block.singleton ⟨q, hqd⟩ := Block.ext rfl (Nat.add_zero q)
    rw [hsing]; simp [blockNonconvObj_eq_sum_scalarProxObj]
  | d + 1, hqd => by
    have hqd' : q + d < p := by omega
    let B_prev : Block p := ⟨q, q + d, Nat.le_add_right q d, hqd'⟩
    let B_last : Block p := Block.singleton ⟨q + (d + 1), hqd⟩
    have hadj : B_prev.hi + 1 = B_last.lo := by dsimp [B_prev, B_last]; omega
    have hmerge : (⟨q, q + (d + 1), Nat.le_add_right _ _, hqd⟩ : Block p) =
        B_prev.merge B_last hadj := Block.ext rfl rfl
    rw [hmerge, B_prev.finset_merge B_last hadj,
      Finset.sum_union (B_prev.disjoint_finset_of_adj B_last hadj),
      prefix_abel_telescope ψ₀ lam y w c q d hqd', Fin.sum_univ_castSucc]
    simp only [B_last, Block.finset_singleton, Finset.sum_singleton,
      blockNonconvObj_merge ψ₀ lam y B_prev B_last hadj,
      blockNonconvObj_eq_sum_scalarProxObj ψ₀ lam y (Block.singleton _)]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hidx : (⟨q + d + 1, by omega⟩ : Fin p) = ⟨q + (d + 1), hqd⟩ := by
      apply Fin.ext; dsimp; omega
    rw [hidx]
    ring

private lemma suffix_abel_telescope (ψ₀ : ℝ → ℝ) (lam y w : Fin p → ℝ) (c : ℝ) :
    ∀ (d m : ℕ) (hmd : m + d < p),
      ∑ i ∈ (⟨m, m + d, Nat.le_add_right m d, hmd⟩ : Block p).finset,
          (scalarProxObj ψ₀ (lam i) (y i) (w i) - scalarProxObj ψ₀ (lam i) (y i) c) =
        (blockNonconvObj ψ₀ lam y ⟨m, m + d, Nat.le_add_right m d, hmd⟩
            (w ⟨m, by omega⟩) -
          blockNonconvObj ψ₀ lam y ⟨m, m + d, Nat.le_add_right m d, hmd⟩ c) +
        ∑ t : Fin d,
          (blockNonconvObj ψ₀ lam y ⟨m + t.val + 1, m + d, by omega, hmd⟩
              (w ⟨m + t.val + 1, by omega⟩) -
            blockNonconvObj ψ₀ lam y ⟨m + t.val + 1, m + d, by omega, hmd⟩
              (w ⟨m + t.val, by omega⟩))
  | 0, m, hmd => by
    have hsing : (⟨m, m + 0, Nat.le_add_right m 0, hmd⟩ : Block p) =
        Block.singleton ⟨m, hmd⟩ := Block.ext rfl (Nat.add_zero m)
    rw [hsing]; simp [blockNonconvObj_eq_sum_scalarProxObj]
  | d + 1, m, hmd => by
    have hm1d : (m + 1) + d < p := by omega
    let B_first : Block p := Block.singleton ⟨m, by omega⟩
    let B_rest : Block p := ⟨m + 1, (m + 1) + d, Nat.le_add_right _ _, hm1d⟩
    have hadj : B_first.hi + 1 = B_rest.lo := rfl
    have hmerge : (⟨m, m + (d + 1), Nat.le_add_right _ _, hmd⟩ : Block p) =
        B_first.merge B_rest hadj := Block.ext rfl (by dsimp [B_first, B_rest]; omega)
    rw [hmerge, B_first.finset_merge B_rest hadj,
      Finset.sum_union (B_first.disjoint_finset_of_adj B_rest hadj),
      suffix_abel_telescope ψ₀ lam y w c d (m + 1) hm1d, Fin.sum_univ_succ]
    simp only [B_first, Block.finset_singleton, Finset.sum_singleton,
      blockNonconvObj_merge ψ₀ lam y B_first B_rest hadj,
      blockNonconvObj_eq_sum_scalarProxObj ψ₀ lam y (Block.singleton _)]
    simp only [Fin.val_zero, Fin.val_succ, add_zero]
    have hsum_eq :
        (∑ x : Fin d,
          (blockNonconvObj ψ₀ lam y ⟨m + 1 + x.val + 1, m + 1 + d, by omega, hm1d⟩
              (w ⟨m + 1 + x.val + 1, by omega⟩) -
            blockNonconvObj ψ₀ lam y ⟨m + 1 + x.val + 1, m + 1 + d, by omega, hm1d⟩
              (w ⟨m + 1 + x.val, by omega⟩))) =
        ∑ x : Fin d,
          (blockNonconvObj ψ₀ lam y ⟨m + (x.val + 1) + 1, m + (d + 1), by omega, hmd⟩
              (w ⟨m + (x.val + 1) + 1, by omega⟩) -
            blockNonconvObj ψ₀ lam y ⟨m + (x.val + 1) + 1, m + (d + 1), by omega, hmd⟩
              (w ⟨m + (x.val + 1), by omega⟩)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hi1 : (⟨m + 1 + x.val + 1, by omega⟩ : Fin p) = ⟨m + (x.val + 1) + 1, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      have hi2 : (⟨m + 1 + x.val, by omega⟩ : Fin p) = ⟨m + (x.val + 1), by omega⟩ := by
        apply Fin.ext; dsimp; omega
      have hb : (⟨m + 1 + x.val + 1, m + 1 + d, by omega, hm1d⟩ : Block p) =
          ⟨m + (x.val + 1) + 1, m + (d + 1), by omega, hmd⟩ := by
        ext <;> dsimp <;> omega
      rw [hb, hi1, hi2]
    have hbr : (⟨m + 1, m + (d + 1), by omega, hmd⟩ : Block p) = B_rest :=
      Block.ext rfl (by dsimp [B_rest]; omega)
    rw [hsum_eq, hbr]
    ring

private lemma prefix_sum_nonneg_of_mono {ψ₀ : ℝ → ℝ} {lam y v : Fin p → ℝ}
    (hv_anti : Antitone v) {q k : ℕ} (hqk : q ≤ k) (hk : k < p) {c ζ : ℝ}
    (hv_lo : c ≤ v ⟨k, hk⟩) (hv_hi : v ⟨q, lt_of_le_of_lt hqk hk⟩ ≤ c + ζ)
    (hmono : ∀ (j : ℕ) (hqj : q ≤ j) (_hjk : j < k),
      MonotoneOn (blockNonconvObj ψ₀ lam y ⟨q, j, hqj, by omega⟩) (Set.Icc c (c + ζ)))
    (hlast : blockNonconvObj ψ₀ lam y ⟨q, k, hqk, hk⟩ c ≤
      blockNonconvObj ψ₀ lam y ⟨q, k, hqk, hk⟩ (v ⟨k, hk⟩)) :
    0 ≤ ∑ i ∈ (⟨q, k, hqk, hk⟩ : Block p).finset,
      (scalarProxObj ψ₀ (lam i) (y i) (v i) - scalarProxObj ψ₀ (lam i) (y i) c) := by
  let d := k - q
  have hqd_eq : q + d = k := Nat.add_sub_of_le hqk
  have hqd : q + d < p := hqd_eq.symm ▸ hk
  have hB : (⟨q, k, hqk, hk⟩ : Block p) = ⟨q, q + d, Nat.le_add_right q d, hqd⟩ :=
    Block.ext rfl hqd_eq.symm
  rw [hB, prefix_abel_telescope ψ₀ lam y v c q d hqd]
  have hlast' : 0 ≤ blockNonconvObj ψ₀ lam y ⟨q, q + d, Nat.le_add_right q d, hqd⟩
      (v ⟨q + d, hqd⟩) -
      blockNonconvObj ψ₀ lam y ⟨q, q + d, Nat.le_add_right q d, hqd⟩ c := by
    have hk_fin : (⟨q + d, hqd⟩ : Fin p) = ⟨k, hk⟩ := Fin.ext hqd_eq
    rw [← hB, hk_fin]; linarith
  refine add_nonneg (Finset.sum_nonneg fun t _ ↦ ?_) hlast'
  have hm := hmono (q + t.val) (Nat.le_add_right _ _) (by omega)
  have h1 : v ⟨q + t.val + 1, by omega⟩ ≤ v ⟨q + t.val, by omega⟩ :=
    hv_anti (show (⟨q + t.val, _⟩ : Fin p) ≤ ⟨q + t.val + 1, _⟩ by
      change q + t.val ≤ q + t.val + 1; omega)
  have hmem1 : v ⟨q + t.val + 1, by omega⟩ ∈ Set.Icc c (c + ζ) :=
    ⟨hv_lo.trans (hv_anti (show (⟨q + t.val + 1, _⟩ : Fin p) ≤ ⟨k, hk⟩ by
      change q + t.val + 1 ≤ k; omega)),
     (hv_anti (show (⟨q, _⟩ : Fin p) ≤ ⟨q + t.val + 1, _⟩ by
      change q ≤ q + t.val + 1; omega)).trans hv_hi⟩
  have hmem2 : v ⟨q + t.val, by omega⟩ ∈ Set.Icc c (c + ζ) :=
    ⟨hmem1.1.trans h1,
     (hv_anti (show (⟨q, _⟩ : Fin p) ≤ ⟨q + t.val, _⟩ by
      change q ≤ q + t.val; omega)).trans hv_hi⟩
  exact sub_nonneg.mpr (hm hmem1 hmem2 h1)

private lemma suffix_sum_nonneg_of_anti {ψ₀ : ℝ → ℝ} {lam y v : Fin p → ℝ}
    (hv_anti : Antitone v) {m r : ℕ} (hmr : m ≤ r) (hr : r < p) {c ζ : ℝ}
    (hv_lo : c - ζ ≤ v ⟨r, hr⟩) (hv_hi : v ⟨m, lt_of_le_of_lt hmr hr⟩ ≤ c)
    (hanti : ∀ (j : ℕ) (_hmj : m ≤ j) (hjr : j < r),
      AntitoneOn (blockNonconvObj ψ₀ lam y ⟨j + 1, r, hjr, hr⟩) (Set.Icc (c - ζ) c))
    (hfirst : blockNonconvObj ψ₀ lam y ⟨m, r, hmr, hr⟩ c ≤
      blockNonconvObj ψ₀ lam y ⟨m, r, hmr, hr⟩ (v ⟨m, lt_of_le_of_lt hmr hr⟩)) :
    0 ≤ ∑ i ∈ (⟨m, r, hmr, hr⟩ : Block p).finset,
      (scalarProxObj ψ₀ (lam i) (y i) (v i) - scalarProxObj ψ₀ (lam i) (y i) c) := by
  let d := r - m
  have hmd_eq : m + d = r := Nat.add_sub_of_le hmr
  have hmd : m + d < p := hmd_eq.symm ▸ hr
  have hB : (⟨m, r, hmr, hr⟩ : Block p) = ⟨m, m + d, Nat.le_add_right m d, hmd⟩ :=
    Block.ext rfl hmd_eq.symm
  rw [hB, suffix_abel_telescope ψ₀ lam y v c d m hmd]
  have hfirst' : 0 ≤ blockNonconvObj ψ₀ lam y ⟨m, m + d, Nat.le_add_right m d, hmd⟩
      (v ⟨m, by omega⟩) -
      blockNonconvObj ψ₀ lam y ⟨m, m + d, Nat.le_add_right m d, hmd⟩ c := by
    rw [← hB]; linarith
  refine add_nonneg hfirst' (Finset.sum_nonneg fun t _ ↦ ?_)
  have ha := hanti (m + t.val) (Nat.le_add_right _ _) (by omega)
  have hB' : (⟨m + t.val + 1, m + d, by omega, hmd⟩ : Block p) =
      ⟨m + t.val + 1, r, by omega, hr⟩ := Block.ext rfl hmd_eq
  rw [hB']
  have h1 : v ⟨m + t.val + 1, by omega⟩ ≤ v ⟨m + t.val, by omega⟩ :=
    hv_anti (show (⟨m + t.val, _⟩ : Fin p) ≤ ⟨m + t.val + 1, _⟩ by
      change m + t.val ≤ m + t.val + 1; omega)
  have hmem1 : v ⟨m + t.val + 1, by omega⟩ ∈ Set.Icc (c - ζ) c :=
    ⟨hv_lo.trans (hv_anti (show (⟨m + t.val + 1, _⟩ : Fin p) ≤ ⟨r, hr⟩ by
      change m + t.val + 1 ≤ r; omega)),
     h1.trans ((hv_anti (show (⟨m, _⟩ : Fin p) ≤ ⟨m + t.val, _⟩ by
      change m ≤ m + t.val; omega)).trans hv_hi)⟩
  have hmem2 : v ⟨m + t.val, by omega⟩ ∈ Set.Icc (c - ζ) c :=
    ⟨hmem1.1.trans h1,
     (hv_anti (show (⟨m, _⟩ : Fin p) ≤ ⟨m + t.val, _⟩ by
      change m ≤ m + t.val; omega)).trans hv_hi⟩
  exact sub_nonneg.mpr (ha hmem1 hmem2 h1)

private lemma finset_eventually_all {α β : Type*} {l : Filter β}
    {s : Finset α} {P : ∀ a ∈ s, β → Prop}
    (h : ∀ a (ha : a ∈ s), ∀ᶠ x in l, P a ha x) :
    ∀ᶠ x in l, ∀ a (ha : a ∈ s), P a ha x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ a ha ↦ absurd ha (Finset.notMem_empty a)
  | insert a₀ s ha₀ ih =>
    have h₀ := h a₀ (Finset.mem_insert_self a₀ s)
    have hs := ih fun a ha ↦ h a (Finset.mem_insert_of_mem ha)
    filter_upwards [h₀, hs] with x hx₀ hxs a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hx₀
    · exact hxs a ha'

private lemma exists_pos_forall_of_finset {α : Type*} {s : Finset α}
    {P : ∀ a ∈ s, ℝ → Prop}
    (h : ∀ a (ha : a ∈ s), ∃ ζ > 0, ∀ δ, 0 < δ → δ ≤ ζ → P a ha δ) :
    ∃ ζ > 0, ∀ δ, 0 < δ → δ ≤ ζ → ∀ a (ha : a ∈ s), P a ha δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ _ _ a ha ↦ absurd ha (Finset.notMem_empty a)⟩
  | insert a₀ s _ ih =>
    obtain ⟨ζ₀, hζ₀, hP₀⟩ := h a₀ (Finset.mem_insert_self a₀ s)
    obtain ⟨ζ_s, hζ_s, hP_s⟩ := ih fun a ha ↦ h a (Finset.mem_insert_of_mem ha)
    refine ⟨min ζ₀ ζ_s, lt_min hζ₀ hζ_s, fun δ hδ hle a ha ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hP₀ δ hδ (hle.trans (min_le_left _ _))
    · exact hP_s δ hδ (hle.trans (min_le_right _ _)) a ha'

/-- Section IV-B, `\label{theorem:ell_q_local}`: for `y ∈ nonnegAntitoneCone p` and nonincreasing
nonnegative weights `lam`, `u ∈ localMinSet ψ₀ lam y` if and only if `u ∈ nonnegAntitoneCone p` and
every maximal constant block `B` of `u` satisfies `IsLocalMinMaximalBlock`. -/
theorem mem_localMinSet_iff {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : Fin p → ℝ} (hlam_anti : Antitone lam) (hlam_nn : ∀ i, 0 ≤ lam i)
    {y : EuclideanSpace ℝ (Fin p)} (hy : y ∈ nonnegAntitoneCone p)
    {u : EuclideanSpace ℝ (Fin p)} :
    u ∈ localMinSet ψ₀ lam y ↔
      u ∈ nonnegAntitoneCone p ∧
        ∀ B : Block p, IsMaximalBlock (fun i ↦ u i) B →
          IsLocalMinMaximalBlock ψ₀ lam (fun i ↦ y i) (fun i ↦ u i) B := by
  classical
  rw [mem_localMinSet_def]
  rw [mem_nonnegAntitoneCone_iff] at hy
  constructor
  · rintro ⟨hu, hloc⟩
    have huK := mem_nonnegAntitoneCone_iff.mp hu
    obtain ⟨r_loc, hr_pos, hr_min⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hloc)
    refine ⟨hu, fun B hB ↦ ?_⟩
    rw [isLocalMinMaximalBlock_def]
    set uVal := u B.loFin
    refine ⟨fun hu0 j hq hj ↦ ?_, fun hu_pos ↦ ?_⟩
    · let P : Block p := ⟨B.lo, j, hq, lt_of_le_of_lt hj B.hi_lt⟩
      have huP : ∀ i ∈ P.finset, u i = 0 := fun i hi ↦ by
        rw [Block.mem_finset_iff] at hi
        exact (hB.1 i ((Block.mem_finset_iff B i).mpr ⟨hi.1, hi.2.trans hj⟩)).trans hu0
      let b_prev : ℝ :=
        if h : 0 < B.lo then
          u ⟨B.lo - 1, lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt B.lo_le_hi B.hi_lt)⟩
        else 1
      have hb_pos : 0 < b_prev := by
        dsimp [b_prev]; split_ifs with h
        · have hgt := isMaximalBlock_antitone_prev_gt huK.1 hB h
          change u B.loFin < _ at hgt; linarith
        · exact one_pos
      let δ := min b_prev (r_loc / ((P.finset.card : ℝ) + 1))
      have hδ_pos : 0 < δ := lt_min hb_pos (div_pos hr_pos (by positivity))
      change ∀ᶠ t in 𝓝[≥] (0 : ℝ),
        blockNonconvObj ψ₀ lam (fun i ↦ y i) P 0 ≤ blockNonconvObj ψ₀ lam (fun i ↦ y i) P t
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds hδ_pos] with t ht_lt ht_nn
      have hmem_cone : perturbBlock u P t ∈ nonnegAntitoneCone p := by
        refine perturbBlock_mem_cone hu P ht_nn (fun h ↦ ?_) (fun h ↦ ?_)
        · have hle : t ≤ b_prev := ht_lt.le.trans (min_le_left _ _)
          have hb_eq : b_prev =
              u ⟨P.lo - 1, lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt P.lo_le_hi P.hi_lt)⟩ :=
            by dsimp [b_prev, P] at h ⊢; simp [h]
          rwa [hb_eq] at hle
        · have hle_u : u ⟨P.hi + 1, h⟩ ≤ u B.loFin :=
            huK.1 (show B.loFin ≤ ⟨P.hi + 1, h⟩ by change B.lo ≤ j + 1; omega)
          have hnn : 0 ≤ t := ht_nn
          change u ⟨P.hi + 1, h⟩ ≤ t
          linarith
      have hdist : dist (perturbBlock u P t) u < r_loc :=
        dist_perturbBlock_lt huP hr_pos (by
          rw [sub_zero, abs_of_nonneg ht_nn]
          exact ht_lt.trans_le (min_le_right _ _))
      have hobj := hr_min hdist hmem_cone
      linarith [nonconvProxObj_perturbBlock_sub (ψ₀ := ψ₀) (lam := lam) (y := y) huP t]
    · have huB : ∀ i ∈ B.finset, u i = uVal := hB.1
      let g_prev : ℝ :=
        if h : 0 < B.lo then
          u ⟨B.lo - 1, lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt B.lo_le_hi B.hi_lt)⟩ - uVal
        else 1
      have hg_prev : 0 < g_prev := by
        dsimp [g_prev]; split_ifs with h
        · have hgt := isMaximalBlock_antitone_prev_gt huK.1 hB h
          change uVal < _ at hgt; linarith
        · exact one_pos
      let g_next : ℝ :=
        if h : B.hi + 1 < p then uVal - u ⟨B.hi + 1, h⟩ else uVal
      have hg_next : 0 < g_next := by
        dsimp [g_next]; split_ifs with h
        · have hlt := isMaximalBlock_antitone_next_lt huK.1 hB h
          change _ < uVal at hlt; linarith
        · exact hu_pos
      have hu_eq_χ : uVal = nonconvChi ψ₀ lam (fun i ↦ y i) B := by
        let δ := min (min (uVal / 2) (min g_prev g_next)) (r_loc / ((B.finset.card : ℝ) + 1))
        have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (lt_min hg_prev hg_next))
          (div_pos hr_pos (by positivity))
        have hloc_B : IsLocalMinOn (blockNonconvObj ψ₀ lam (fun i ↦ y i) B) (Set.Ici 0) uVal := by
          rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
          refine ⟨δ, hδ_pos, fun t ht_dist ht_nn ↦ ?_⟩
          rw [Real.dist_eq] at ht_dist
          have habs := abs_lt.mp ht_dist
          have hmem_cone : perturbBlock u B t ∈ nonnegAntitoneCone p := by
            refine perturbBlock_mem_cone hu B ht_nn (fun h ↦ ?_) (fun h ↦ ?_)
            · have hle : δ ≤ g_prev := (min_le_left _ _).trans
                ((min_le_right _ _).trans (min_le_left _ _))
              have hg_eq : g_prev = u ⟨B.lo - 1, lt_of_le_of_lt (Nat.sub_le _ _)
                  (lt_of_le_of_lt B.lo_le_hi B.hi_lt)⟩ - uVal := by
                dsimp [g_prev]; simp [h]
              linarith
            · have hle : δ ≤ g_next := (min_le_left _ _).trans
                ((min_le_right _ _).trans (min_le_right _ _))
              have hg_eq : g_next = uVal - u ⟨B.hi + 1, h⟩ := by
                dsimp [g_next]; simp [h]
              linarith
          have hdist : dist (perturbBlock u B t) u < r_loc :=
            dist_perturbBlock_lt huB hr_pos (ht_dist.trans_le (min_le_right _ _))
          have hobj := hr_min hdist hmem_cone
          linarith [nonconvProxObj_perturbBlock_sub (ψ₀ := ψ₀) (lam := lam) (y := y) huB t]
        rcases (isLocalMinOn_blockNonconvObj_iff_eq_zero_or_nonconvChi hψ hlam_nn B uVal).mp
            ⟨hu_pos.le, hloc_B⟩ with ⟨h0, _⟩ | hχ
        · exact absurd h0 hu_pos.ne'
        · exact hχ
      refine ⟨hu_eq_χ, fun j hq hj ↦ ?_⟩
      let B₁ := B.leftSplit j hq hj
      let B₂ := B.rightSplit j hq hj
      have huB₁ : ∀ i ∈ B₁.finset, u i = uVal := fun i hi ↦
        huB i ((Block.mem_finset_iff B i).mpr
          ⟨((Block.mem_finset_iff B₁ i).mp hi).1,
           ((Block.mem_finset_iff B₁ i).mp hi).2.trans hj.le⟩)
      have huB₂ : ∀ i ∈ B₂.finset, u i = uVal := fun i hi ↦
        huB i ((Block.mem_finset_iff B i).mpr
          ⟨hq.trans (Nat.le_of_succ_le ((Block.mem_finset_iff B₂ i).mp hi).1),
           ((Block.mem_finset_iff B₂ i).mp hi).2⟩)
      let δ₁ := min g_prev (r_loc / ((B₁.finset.card : ℝ) + 1)) / 2
      have hδ₁_pos : 0 < δ₁ := half_pos (lt_min hg_prev (div_pos hr_pos (by positivity)))
      have hmin₁ : ∀ t ∈ Set.Icc uVal (uVal + δ₁),
          blockNonconvObj ψ₀ lam (fun i ↦ y i) B₁ uVal ≤
            blockNonconvObj ψ₀ lam (fun i ↦ y i) B₁ t := by
        intro t ht
        have hmem_cone : perturbBlock u B₁ t ∈ nonnegAntitoneCone p := by
          refine perturbBlock_mem_cone hu B₁ (hu_pos.le.trans ht.1) (fun h ↦ ?_) (fun h ↦ ?_)
          · have h2 : 2 * δ₁ ≤ g_prev := by
              dsimp [δ₁]; linarith [min_le_left g_prev (r_loc / ((B₁.finset.card : ℝ) + 1))]
            have hB0 : 0 < B.lo := h
            have hg_eq : g_prev = u ⟨B.lo - 1, lt_of_le_of_lt (Nat.sub_le _ _)
                (lt_of_le_of_lt B.lo_le_hi B.hi_lt)⟩ - uVal := by
              dsimp [g_prev]; simp [hB0]
            have hu_eq : u ⟨B₁.lo - 1, lt_of_le_of_lt (Nat.sub_le _ _)
                (lt_of_le_of_lt B₁.lo_le_hi B₁.hi_lt)⟩ =
                u ⟨B.lo - 1, lt_of_le_of_lt (Nat.sub_le _ _)
                  (lt_of_le_of_lt B.lo_le_hi B.hi_lt)⟩ := congrArg u (Fin.ext (by simp [B₁]))
            rw [hu_eq]; linarith [ht.2, hδ₁_pos]
          · have hmemB : (⟨B₁.hi + 1, h⟩ : Fin p) ∈ B.finset := by
              rw [Block.mem_finset_iff]; dsimp [B₁]; omega
            rw [huB _ hmemB]; exact ht.1
        have hdist : dist (perturbBlock u B₁ t) u < r_loc :=
          dist_perturbBlock_lt huB₁ hr_pos (by
            rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
            have : 2 * δ₁ ≤ r_loc / ((B₁.finset.card : ℝ) + 1) := by
              dsimp [δ₁]; linarith [min_le_right g_prev (r_loc / ((B₁.finset.card : ℝ) + 1))]
            linarith [ht.2, hδ₁_pos])
        have hobj := hr_min hdist hmem_cone
        linarith [nonconvProxObj_perturbBlock_sub (ψ₀ := ψ₀) (lam := lam) (y := y) huB₁ t]
      let δ₂ := min (min (uVal / 2) g_next) (r_loc / ((B₂.finset.card : ℝ) + 1)) / 2
      have hδ₂_pos : 0 < δ₂ :=
        half_pos (lt_min (lt_min (by linarith) hg_next) (div_pos hr_pos (by positivity)))
      have hmin₂ : ∀ t ∈ Set.Icc (uVal - δ₂) uVal,
          blockNonconvObj ψ₀ lam (fun i ↦ y i) B₂ uVal ≤
            blockNonconvObj ψ₀ lam (fun i ↦ y i) B₂ t := by
        intro t ht
        have h2δ₂_u : 2 * δ₂ ≤ uVal / 2 := by
          dsimp [δ₂]
          have h1 := min_le_left (min (uVal / 2) g_next) (r_loc / ((B₂.finset.card : ℝ) + 1))
          have h2 := min_le_left (uVal / 2) g_next
          linarith
        have hmem_cone : perturbBlock u B₂ t ∈ nonnegAntitoneCone p := by
          refine perturbBlock_mem_cone hu B₂ (by linarith [ht.1]) (fun _ ↦ ?_) (fun h ↦ ?_)
          · have hmemB : (⟨B₂.lo - 1,
                lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt B₂.lo_le_hi B₂.hi_lt)⟩ : Fin p) ∈
                B.finset := by
              rw [Block.mem_finset_iff]; dsimp [B₂]; omega
            rw [huB _ hmemB]; exact ht.2
          · have h2 : 2 * δ₂ ≤ g_next := by
              dsimp [δ₂]
              have h1 := min_le_left (min (uVal / 2) g_next) (r_loc / ((B₂.finset.card : ℝ) + 1))
              have h2' := min_le_right (uVal / 2) g_next
              linarith
            have hBh : B.hi + 1 < p := h
            have hg_eq : g_next = uVal - u ⟨B.hi + 1, hBh⟩ := by
              dsimp [g_next]; simp [hBh]
            have hu_eq : u ⟨B₂.hi + 1, h⟩ = u ⟨B.hi + 1, hBh⟩ :=
              congrArg u (Fin.ext (by simp [B₂]))
            rw [hu_eq]; linarith [ht.1, hδ₂_pos]
        have hdist : dist (perturbBlock u B₂ t) u < r_loc :=
          dist_perturbBlock_lt huB₂ hr_pos (by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
            have : 2 * δ₂ ≤ r_loc / ((B₂.finset.card : ℝ) + 1) := by
              dsimp [δ₂]; linarith [min_le_right (min (uVal / 2) g_next)
                (r_loc / ((B₂.finset.card : ℝ) + 1))]
            linarith [ht.1, hδ₂_pos])
        have hobj := hr_min hdist hmem_cone
        linarith [nonconvProxObj_perturbBlock_sub (ψ₀ := ψ₀) (lam := lam) (y := y) huB₂ t]
      obtain ⟨ζ₁, hζ₁_pos, hmono₁⟩ :=
        exists_strictMonoOn_of_right_min hψ hlam_nn hu_pos hδ₁_pos hmin₁
      obtain ⟨hle_B₂, ζ₂, hζ₂_pos, hanti₂⟩ :=
        exists_strictAntiOn_and_le_nonconvChi_of_left_min hψ hlam_nn hu_pos hδ₂_pos hmin₂
      refine ⟨?_, min ζ₁ ζ₂, lt_min hζ₁_pos hζ₂_pos,
        hmono₁.mono fun z hz ↦ ⟨hz.1, by linarith [hz.2, min_le_left ζ₁ ζ₂]⟩,
        hanti₂.mono fun z hz ↦ ⟨by linarith [hz.1, min_le_right ζ₁ ζ₂], hz.2⟩⟩
      by_cases hle_B₁ : nonconvChi ψ₀ lam (fun i ↦ y i) B₁ ≤ uVal
      · exact Or.inl ⟨hle_B₁, hle_B₂⟩
      · push Not at hle_B₁
        right; refine ⟨?_, hle_B₂⟩
        by_contra hlt_12; push Not at hlt_12
        have hlt_M := nonconvChi_lt_merge_of_pos_of_lt hψ hlam_anti hlam_nn rfl
          (hu_pos.trans hle_B₁) hlt_12
        rw [B.merge_leftSplit_rightSplit j hq hj, ← hu_eq_χ] at hlt_M
        linarith
  · rintro ⟨hu, hblocks⟩
    have huK := mem_nonnegAntitoneCone_iff.mp hu
    refine ⟨hu, ?_⟩
    change ∀ᶠ v in 𝓝[nonnegAntitoneCone p] u, nonconvProxObj ψ₀ lam y u ≤ nonconvProxObj ψ₀ lam y v
    let ℬ : Finset (Block p) := Finset.univ.image (maximalBlockOf (fun i ↦ u i))
    suffices hall : ∀ B ∈ ℬ, ∀ᶠ v in 𝓝[nonnegAntitoneCone p] u,
        0 ≤ ∑ i ∈ B.finset,
          (scalarProxObj ψ₀ (lam i) (y i) (v i) - scalarProxObj ψ₀ (lam i) (y i) (u i)) by
      filter_upwards [finset_eventually_all hall] with v hv
      have hdiff : nonconvProxObj ψ₀ lam y v - nonconvProxObj ψ₀ lam y u =
          ∑ B ∈ ℬ, ∑ i ∈ B.finset,
            (scalarProxObj ψ₀ (lam i) (y i) (v i) - scalarProxObj ψ₀ (lam i) (y i) (u i)) := by
        rw [nonconvProxObj_eq_sum_scalarProxObj, nonconvProxObj_eq_sum_scalarProxObj,
          ← Finset.sum_sub_distrib]
        exact maximalBlocks_sum_eq (fun i ↦ u i) _
      linarith [Finset.sum_nonneg hv]
    intro B hB_mem
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hB_mem
    set B := maximalBlockOf (fun i ↦ u i) i₀
    have hB : IsMaximalBlock (fun i ↦ u i) B := isMaximalBlock_maximalBlockOf _ i₀
    have hcond := (isLocalMinMaximalBlock_def _ _ _ _ _).mp (hblocks B hB)
    set uVal := u B.loFin
    have huVal_nn : 0 ≤ uVal := huK.2 B.loFin
    rcases huVal_nn.eq_or_lt with hu0 | hu_pos
    · have h0_eq : uVal = 0 := hu0.symm
      obtain ⟨ζ, hζ_pos, hζ_all'⟩ := exists_pos_forall_of_finset
        (s := Finset.Icc B.lo B.hi)
        (P := fun j hj δ ↦ StrictMonoOn (blockNonconvObj ψ₀ lam (fun i ↦ y i)
          ⟨B.lo, j, (Finset.mem_Icc.mp hj).1,
            lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 B.hi_lt⟩) (Set.Icc 0 δ))
        (fun j hj ↦ by
          obtain ⟨ζ_j, hζ_j, hmono_j⟩ :=
            (isLocalMinOn_blockNonconvObj_zero_iff_exists_strictMonoOn hψ hlam_nn hy.2 _).mp
              (hcond.1 h0_eq j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
          exact ⟨ζ_j, hζ_j, fun δ _ hδ ↦ hmono_j.mono (Icc_subset_Icc_right hδ)⟩)
      have hζ_all := hζ_all' ζ hζ_pos le_rfl
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨ζ, hζ_pos, fun v hv_dist hv_cone ↦ ?_⟩
      have hvK := mem_nonnegAntitoneCone_iff.mp hv_cone
      have hu0_B : ∀ i ∈ B.finset, u i = 0 := fun i hi ↦ (hB.1 i hi).trans h0_eq
      have hcongr : ∑ i ∈ B.finset,
          (scalarProxObj ψ₀ (lam i) (y i) (v i) - scalarProxObj ψ₀ (lam i) (y i) (u i)) =
          ∑ i ∈ (⟨B.lo, B.hi, B.lo_le_hi, B.hi_lt⟩ : Block p).finset,
            (scalarProxObj ψ₀ (lam i) (y i) (v i) - scalarProxObj ψ₀ (lam i) (y i) 0) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hu0_B i hi]
      rw [hcongr]
      have hv_lo_bd : v B.loFin ≤ 0 + ζ := by
        have hd := (PiLp.dist_apply_le v u B.loFin).trans hv_dist.le
        have hu_lo0 : u B.loFin = 0 := h0_eq
        rw [Real.dist_eq, hu_lo0, sub_zero, abs_of_nonneg (hvK.2 B.loFin)] at hd
        linarith
      have hlast_mono := (hζ_all B.hi (Finset.mem_Icc.mpr ⟨B.lo_le_hi, le_rfl⟩)).monotoneOn
        ⟨le_rfl, hζ_pos.le⟩
        ⟨hvK.2 B.hiFin,
         (hvK.1 (show B.loFin ≤ B.hiFin from B.lo_le_hi)).trans (by linarith)⟩
        (hvK.2 B.hiFin)
      exact prefix_sum_nonneg_of_mono hvK.1 B.lo_le_hi B.hi_lt (hvK.2 B.hiFin) hv_lo_bd
        (fun j hqj hjk ↦ by
          simpa only [zero_add] using (hζ_all j (Finset.mem_Icc.mpr ⟨hqj, hjk.le⟩)).monotoneOn)
        hlast_mono
    · obtain ⟨hu_χ, hsplits⟩ := hcond.2 hu_pos
      have hmin_B : IsLocalMinOn (blockNonconvObj ψ₀ lam (fun i ↦ y i) B) (Set.Ici 0) uVal :=
        hu_χ ▸ isLocalMinOn_blockNonconvObj_nonconvChi hψ hlam_nn (fun i ↦ y i) B
      obtain ⟨ζ₀, hζ₀_pos, hζ₀⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp hmin_B)
      obtain ⟨ζ₁, hζ₁_pos, hζ₁_all'⟩ := exists_pos_forall_of_finset
        (s := Finset.Ico B.lo B.hi)
        (P := fun j hj δ ↦
          StrictMonoOn (blockNonconvObj ψ₀ lam (fun i ↦ y i)
            (B.leftSplit j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2))
            (Set.Icc uVal (uVal + δ)) ∧
          StrictAntiOn (blockNonconvObj ψ₀ lam (fun i ↦ y i)
            (B.rightSplit j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2))
            (Set.Icc (uVal - δ) uVal))
        (fun j hj ↦ by
          obtain ⟨_, ζ_j, hζ_j, hm_j, ha_j⟩ :=
            hsplits j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
          exact ⟨ζ_j, hζ_j, fun δ _ hδ ↦
            ⟨hm_j.mono fun z hz ↦ ⟨hz.1, by linarith [hz.2]⟩,
             ha_j.mono fun z hz ↦ ⟨by linarith [hz.1], hz.2⟩⟩⟩)
      have hζ₁_all := hζ₁_all' ζ₁ hζ₁_pos le_rfl
      let ζ := min (ζ₀ / 2) ζ₁
      have hζ_pos : 0 < ζ := lt_min (by linarith) hζ₁_pos
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨ζ, hζ_pos, fun v hv_dist hv_cone ↦ ?_⟩
      have hvK := mem_nonnegAntitoneCone_iff.mp hv_cone
      have huB_val : ∀ i ∈ B.finset, u i = uVal := hB.1
      have hv_bd : ∀ i ∈ B.finset, |v i - uVal| ≤ ζ := fun i hi ↦ by
        have hd := (PiLp.dist_apply_le v u i).trans hv_dist.le
        rwa [Real.dist_eq, huB_val i hi] at hd
      have hB_min : ∀ i ∈ B.finset,
          blockNonconvObj ψ₀ lam (fun k ↦ y k) B uVal ≤
            blockNonconvObj ψ₀ lam (fun k ↦ y k) B (v i) := fun i hi ↦
        hζ₀ (by
          rw [Real.dist_eq]
          exact (hv_bd i hi).trans_lt ((min_le_left _ _).trans_lt (by linarith))) (hvK.2 i)
      have hcongr : ∑ i ∈ B.finset,
          (scalarProxObj ψ₀ (lam i) (y i) (v i) - scalarProxObj ψ₀ (lam i) (y i) (u i)) =
          ∑ i ∈ (⟨B.lo, B.hi, B.lo_le_hi, B.hi_lt⟩ : Block p).finset,
            (scalarProxObj ψ₀ (lam i) (y i) (v i) - scalarProxObj ψ₀ (lam i) (y i) uVal) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [huB_val i hi]
      rw [hcongr]
      have hv_hi_q : v B.loFin ≤ uVal + ζ₁ := by
        linarith [(abs_le.mp (hv_bd B.loFin B.loFin_mem_finset)).2, min_le_right (ζ₀ / 2) ζ₁]
      have hv_lo_r : uVal - ζ₁ ≤ v B.hiFin := by
        linarith [(abs_le.mp (hv_bd B.hiFin B.hiFin_mem_finset)).1, min_le_right (ζ₀ / 2) ζ₁]
      by_cases h_all_ge : uVal ≤ v B.hiFin
      · exact prefix_sum_nonneg_of_mono hvK.1 B.lo_le_hi B.hi_lt h_all_ge hv_hi_q
          (fun j hqj hjk ↦ (hζ₁_all j (Finset.mem_Ico.mpr ⟨hqj, hjk⟩)).1.monotoneOn)
          (hB_min B.hiFin B.hiFin_mem_finset)
      · push Not at h_all_ge
        by_cases h_all_le : v B.loFin ≤ uVal
        · exact suffix_sum_nonneg_of_anti hvK.1 B.lo_le_hi B.hi_lt hv_lo_r h_all_le
            (fun j hmj hjr ↦ (hζ₁_all j (Finset.mem_Ico.mpr ⟨hmj, hjr⟩)).2.antitoneOn)
            (hB_min B.loFin B.loFin_mem_finset)
        · push Not at h_all_le
          let S : Finset (Fin p) := B.finset.filter fun i ↦ uVal ≤ v i
          have hq_mem : B.loFin ∈ S :=
            Finset.mem_filter.mpr ⟨B.loFin_mem_finset, h_all_le.le⟩
          let kFin := S.max' ⟨B.loFin, hq_mem⟩
          have hk_mem : kFin ∈ S := Finset.max'_mem S ⟨B.loFin, hq_mem⟩
          obtain ⟨hk_B, hvk_ge⟩ := Finset.mem_filter.mp hk_mem
          obtain ⟨hqk, hkr_le⟩ := (Block.mem_finset_iff B kFin).mp hk_B
          have hkr : kFin.val < B.hi := lt_of_le_of_ne hkr_le fun heq ↦ by
            have hk_eq : kFin = B.hiFin := Fin.ext heq
            rw [hk_eq] at hvk_ge
            exact not_le_of_gt h_all_ge hvk_ge
          set k := kFin.val
          have hvk1_lt : v ⟨k + 1, lt_of_le_of_lt hkr B.hi_lt⟩ < uVal := by
            by_contra hge; push Not at hge
            have hk1_mem : (⟨k + 1, lt_of_le_of_lt hkr B.hi_lt⟩ : Fin p) ∈ S :=
              Finset.mem_filter.mpr ⟨(Block.mem_finset_iff B _).mpr ⟨by dsimp; omega, hkr⟩, hge⟩
            have hle_max : (⟨k + 1, lt_of_le_of_lt hkr B.hi_lt⟩ : Fin p) ≤ kFin :=
              Finset.le_max' S _ hk1_mem
            change k + 1 ≤ k at hle_max; omega
          let B₁ := B.leftSplit k hqk hkr
          let B₂ := B.rightSplit k hqk hkr
          have hB_eq : (⟨B.lo, B.hi, B.lo_le_hi, B.hi_lt⟩ : Block p) = B₁.merge B₂ rfl :=
            Block.ext rfl rfl
          rw [hB_eq, B₁.finset_merge B₂ rfl,
            Finset.sum_union (B₁.disjoint_finset_of_adj B₂ rfl)]
          obtain ⟨hm_k, ha_k⟩ := hζ₁_all k (Finset.mem_Ico.mpr ⟨hqk, hkr⟩)
          have hvk_hi : v kFin ≤ uVal + ζ₁ :=
            (hvK.1 (show B.loFin ≤ kFin from hqk)).trans hv_hi_q
          have hvk1_lo : uVal - ζ₁ ≤ v ⟨k + 1, lt_of_le_of_lt hkr B.hi_lt⟩ :=
            hv_lo_r.trans (hvK.1 (show (⟨k + 1, _⟩ : Fin p) ≤ B.hiFin from hkr))
          have h1 := prefix_sum_nonneg_of_mono hvK.1 hqk (lt_trans hkr B.hi_lt) hvk_ge
            hv_hi_q
            (fun j hqj hjk ↦ (hζ₁_all j (Finset.mem_Ico.mpr ⟨hqj, hjk.trans hkr⟩)).1.monotoneOn)
            (hm_k.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hvk_ge, hvk_hi⟩ hvk_ge)
          have h2 := suffix_sum_nonneg_of_anti hvK.1 hkr B.hi_lt hv_lo_r hvk1_lt.le
            (fun j hmj hjr ↦
              (hζ₁_all j (Finset.mem_Ico.mpr ⟨hqk.trans (by omega), hjr⟩)).2.antitoneOn)
            (ha_k.antitoneOn ⟨hvk1_lo, hvk1_lt.le⟩ ⟨by linarith, le_rfl⟩ hvk1_lt.le)
          exact add_nonneg h1 h2

/-- Under `HasPAVSplitInv (nonconvChi ψ₀ lam y) B`:
- if `0 < nonconvChi ψ₀ lam y B`, every split `(B₁, B₂)` of `B` satisfies the local strict
  increase/decrease condition around `nonconvChi ψ₀ lam y B`;
- if `nonconvChi ψ₀ lam y B = 0`, every prefix `P_j = [B.lo, j]` (`B.lo ≤ j ≤ B.hi`) has
  `nonconvChi ψ₀ lam y P_j = 0` and hence strictly increasing `blockNonconvObj` on `[0, ∞)`. -/
theorem pavSplitInv_implies_strictMono_strictAnti {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam y : Fin p → ℝ} (hlam_anti : Antitone lam)
    (hlam_nn : ∀ i, 0 ≤ lam i) {B : Block p} (hinv : HasPAVSplitInv (nonconvChi ψ₀ lam y) B) :
    (0 < nonconvChi ψ₀ lam y B →
      ∀ (j : ℕ) (hq : B.lo ≤ j) (hj : j < B.hi),
        ∃ ζ > 0,
          StrictMonoOn (blockNonconvObj ψ₀ lam y (B.leftSplit j hq hj))
            (Set.Icc (nonconvChi ψ₀ lam y B) (nonconvChi ψ₀ lam y B + ζ)) ∧
          StrictAntiOn (blockNonconvObj ψ₀ lam y (B.rightSplit j hq hj))
            (Set.Icc (nonconvChi ψ₀ lam y B - ζ) (nonconvChi ψ₀ lam y B))) ∧
    (nonconvChi ψ₀ lam y B = 0 →
      ∀ (j : ℕ) (hq : B.lo ≤ j) (hj : j ≤ B.hi),
        nonconvChi ψ₀ lam y ⟨B.lo, j, hq, lt_of_le_of_lt hj B.hi_lt⟩ = 0 ∧
          StrictMonoOn
            (blockNonconvObj ψ₀ lam y ⟨B.lo, j, hq, lt_of_le_of_lt hj B.hi_lt⟩) (Set.Ici 0)) := by
  refine ⟨fun hχ_pos j hq hj ↦ ?_, fun hχ0 j hq hj ↦ ?_⟩
  · obtain ⟨hleft_le, hle_right⟩ := hinv j hq hj
    obtain ⟨hmB_lt, _⟩ := inflectionPoint_lt_and_deriv_eq_zero_of_nonconvChi_pos hψ hlam_nn hχ_pos
    let B₁ := B.leftSplit j hq hj
    let B₂ := B.rightSplit j hq hj
    have hlam_bds := blockAvg_merge_bounds hlam_anti B₁ B₂ rfl
    rw [B.merge_leftSplit_rightSplit j hq hj] at hlam_bds
    have hlam₂_nn : 0 ≤ blockAvg lam B₂ := blockAvg_nonneg B₂ fun i _ ↦ hlam_nn i
    have hm₂_lt : inflectionPoint ψ₀ (blockAvg lam B₂) < nonconvChi ψ₀ lam y B :=
      (inflectionPoint_mono_Ici hψ hlam₂_nn (hlam₂_nn.trans hlam_bds.1) hlam_bds.1).trans_lt hmB_lt
    let ζ := (nonconvChi ψ₀ lam y B - inflectionPoint ψ₀ (blockAvg lam B₂)) / 2
    have hζ_pos : 0 < ζ := by dsimp [ζ]; linarith
    refine ⟨ζ, hζ_pos,
      (strictMonoOn_blockNonconvObj_Ici_nonconvChi hψ hlam_nn y B₁).mono
        fun z hz ↦ hleft_le.trans hz.1,
      (strictAntiOn_blockNonconvObj_Icc_inflectionPoint_nonconvChi hψ hlam_nn
        (hχ_pos.trans_le hle_right)).mono
        fun z hz ↦ ⟨by dsimp [ζ] at hz; linarith [hz.1], hz.2.trans hle_right⟩⟩
  · have hP0 : nonconvChi ψ₀ lam y ⟨B.lo, j, hq, lt_of_le_of_lt hj B.hi_lt⟩ = 0 := by
      rcases hj.eq_or_lt with rfl | hlt
      · exact hχ0
      · exact le_antisymm ((hinv j hq hlt).1.trans hχ0.le) (nonconvChi_nonneg hψ lam y _)
    exact ⟨hP0, (strictMonoOn_and_deriv_nonneg_of_nonconvChi_eq_zero hψ hlam_nn hP0).1⟩

/-- Section IV-B, `\label{thm:PAV_loc_cv}`: the PAV algorithm using the block-pooling rule
`nonconvChi` returns a local minimizer of Problem `(P_p)`. -/
theorem pavAlgo_nonconvChi_mem_localMinSet {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam : Fin p → ℝ} (hlam_anti : Antitone lam) (hlam_nn : ∀ i, 0 ≤ lam i)
    {y : EuclideanSpace ℝ (Fin p)} (hy : y ∈ nonnegAntitoneCone p) :
    WithLp.toLp 2 (pavAlgo (nonconvChi ψ₀ lam (fun i ↦ y i))) ∈ localMinSet ψ₀ lam y := by
  set χ := nonconvChi ψ₀ lam (fun i ↦ y i)
  have hpool : IsPoolBracketRule χ := isPoolBracketRule_nonconvChi hψ hlam_anti hlam_nn _
  have hnn : ∀ B : Block p, 0 ≤ χ B := nonconvChi_nonneg hψ lam _
  rw [mem_localMinSet_iff hψ hlam_anti hlam_nn hy]
  refine ⟨mem_nonnegAntitoneCone_iff.mpr ⟨pavAlgo_antitone χ, pavAlgo_nonneg χ⟩, fun B hB ↦ ?_⟩
  obtain ⟨hinv, hval⟩ := pavAlgo_maximal_block_split_bounds hpool hnn hB
  have hlo : pavAlgo χ B.loFin = χ B := hval B.loFin B.loFin_mem_finset
  have hprops := pavSplitInv_implies_strictMono_strictAnti hψ hlam_anti hlam_nn hinv
  rw [isLocalMinMaximalBlock_def]
  dsimp only
  rw [hlo]
  refine ⟨fun h0 j hq hj ↦ ?_, fun hpos ↦ ⟨rfl, fun j hq hj ↦ ?_⟩⟩
  · have hmono := (hprops.2 h0 j hq hj).2
    exact (show IsMinOn (blockNonconvObj ψ₀ lam (fun i ↦ y i) _) (Set.Ici 0) 0 from
      fun z hz ↦ hmono.monotoneOn self_mem_Ici hz hz).isLocalMinOn
  · exact ⟨Or.inl (hinv j hq hj), hprops.1 hpos j hq hj⟩

end LocalMinCharacterization

/-! ### 4. Source Discrepancy Counterexamples for `\label{theorem:ell_q_local}` -/

section ErrataCounterexamples

/-- Counterexample on a zero maximal block for `logSumKernel 1` (`p = 2`, `lam = ![2, 1]`,
`y = ![5/2, 0]`, `u = 0`): on `B = [0, 1]`, `u` has `0 = nonconvChi B` and satisfies inequality
`(11)` (`nonconvChi {0} ≥ nonconvChi {1} ≥ 0`), yet `u ∉ localMinSet` because `0` is not a local
minimizer of the prefix objective `F_{0:0}` on `[0, ∞)`. -/
theorem zero_block_not_localMinSet_logSum_counterexample :
    let ψ₀ := logSumKernel 1
    let lam : Fin 2 → ℝ := ![2, 1]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 2, 0]
    let u : EuclideanSpace ℝ (Fin 2) := 0
    let B : Block 2 := ⟨0, 1, by omega, by omega⟩
    IsNonconvexScalarPenalty ψ₀ ∧
      IsSortedWeights lam ∧
      y ∈ nonnegAntitoneCone 2 ∧
      u ∈ nonnegAntitoneCone 2 ∧
      IsMaximalBlock (fun i ↦ u i) B ∧
      u B.loFin = nonconvChi ψ₀ lam (fun i ↦ y i) B ∧
      (∀ (j : ℕ) (hq : B.lo ≤ j) (hj : j < B.hi),
        nonconvChi ψ₀ lam (fun i ↦ y i) (B.rightSplit j hq hj) ≤
          nonconvChi ψ₀ lam (fun i ↦ y i) (B.leftSplit j hq hj) ∧
        u B.loFin ≤ nonconvChi ψ₀ lam (fun i ↦ y i) (B.rightSplit j hq hj)) ∧
      u ∉ localMinSet ψ₀ lam y := by
  dsimp only
  set ψ₀ := logSumKernel 1
  set lam : Fin 2 → ℝ := ![2, 1]
  set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 2, 0]
  set u : EuclideanSpace ℝ (Fin 2) := 0
  set B : Block 2 := ⟨0, 1, by omega, by omega⟩
  have hψ : IsNonconvexScalarPenalty ψ₀ := isNonconvexScalarPenalty_logSumKernel one_pos
  have hlam : IsSortedWeights lam := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, ⟨0, 1, by norm_num [lam]⟩⟩
    · fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
    · fin_cases i <;> norm_num [lam]
  have hy : y ∈ nonnegAntitoneCone 2 := by
    rw [mem_nonnegAntitoneCone_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · revert hij; fin_cases i <;> fin_cases j <;> (dsimp [y]; norm_num)
    · fin_cases i <;> norm_num [y]
  have hu : u ∈ nonnegAntitoneCone 2 := zero_mem_nonnegAntitoneCone 2
  have hmax : IsMaximalBlock (fun i ↦ u i) B :=
    ⟨fun _ _ ↦ rfl, fun h ↦ by dsimp [B] at h; omega, fun h ↦ by dsimp [B] at h; omega⟩
  have hB_fin : B.finset = {0, 1} := by
    ext i; fin_cases i <;> simp [B, Block.mem_finset_iff]
  have hlam_B : blockAvg lam B = 3 / 2 := by
    rw [blockAvg_def, hB_fin]; norm_num [lam]
  have hy_B : blockAvg (fun i ↦ y i) B = 5 / 4 := by
    rw [blockAvg_def, hB_fin]; norm_num [y]
  have htau_B : 5 / 4 < localThreshold ψ₀ (3 / 2) := by
    rw [localThreshold_logSumKernel one_pos (by norm_num), ite_eq_left (by norm_num)]
    have hsq : (9 / 4 : ℝ) < 2 * Real.sqrt (3 / 2) := by
      have h1 : (9 / 4 : ℝ) ^ 2 < (2 * Real.sqrt (3 / 2)) ^ 2 := by
        calc (9 / 4 : ℝ) ^ 2 = 81 / 16 := by norm_num
          _ < 6 := by norm_num
          _ = 4 * Real.sqrt (3 / 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
          _ = (2 * Real.sqrt (3 / 2)) ^ 2 := by ring
      nlinarith [Real.sqrt_nonneg (3 / 2)]
    linarith
  have hχ_B : nonconvChi ψ₀ lam (fun i ↦ y i) B = 0 := by
    rw [nonconvChi_def, hlam_B, hy_B, ite_eq_left (by norm_num),
      ite_eq_right (not_lt.mpr htau_B.le)]
  have hsplit : ∀ (j : ℕ) (hq : B.lo ≤ j) (hj : j < B.hi),
      nonconvChi ψ₀ lam (fun i ↦ y i) (B.rightSplit j hq hj) ≤
        nonconvChi ψ₀ lam (fun i ↦ y i) (B.leftSplit j hq hj) ∧
      u B.loFin ≤ nonconvChi ψ₀ lam (fun i ↦ y i) (B.rightSplit j hq hj) := by
    intro j hq hj
    have hj0 : j = 0 := by dsimp [B] at hq hj; omega
    subst hj0
    have hR : B.rightSplit 0 hq hj = Block.singleton 1 := Block.ext rfl rfl
    have hlam_R : blockAvg lam (Block.singleton 1) = 1 := by
      rw [blockAvg_def, Block.finset_singleton]; norm_num [lam]
    have hy_R : blockAvg (fun i ↦ y i) (Block.singleton 1) = 0 := by
      rw [blockAvg_def, Block.finset_singleton]; norm_num [y]
    have hχ_R : nonconvChi ψ₀ lam (fun i ↦ y i) (B.rightSplit 0 hq hj) = 0 := by
      rw [hR, nonconvChi_def, hlam_R, hy_R, ite_eq_left one_pos,
        ite_eq_right (not_lt.mpr (localThreshold_pos hψ one_pos).le)]
    rw [hχ_R]
    exact ⟨nonconvChi_nonneg hψ lam _ _, le_rfl⟩
  have hnot_loc : u ∉ localMinSet ψ₀ lam y := by
    rw [mem_localMinSet_iff hψ hlam.antitone hlam.nonneg hy]
    rintro ⟨_, hblocks⟩
    have hcond := (isLocalMinMaximalBlock_def _ _ _ _ _).mp (hblocks B hmax)
    have hP0 := hcond.1 rfl 0 le_rfl (Nat.zero_le 1)
    have hP_eq : (⟨B.lo, 0, le_rfl, by omega⟩ : Block 2) = Block.singleton 0 :=
      Block.ext rfl rfl
    rw [hP_eq, isLocalMinOn_blockNonconvObj_iff_scalarProxObj] at hP0
    have hlam_0 : blockAvg lam (Block.singleton 0) = 2 := by
      rw [blockAvg_def, Block.finset_singleton]; norm_num [lam]
    have hy_0 : blockAvg (fun i ↦ y i) (Block.singleton 0) = 5 / 2 := by
      rw [blockAvg_def, Block.finset_singleton]; norm_num [y]
    rw [hlam_0, hy_0, isLocalMinOn_zero_iff hψ (by norm_num)] at hP0
    rcases hP0 with hle | hlt
    · rw [localThreshold_logSumKernel one_pos (by norm_num), ite_eq_left (by norm_num)] at hle
      have hsq : 2 * Real.sqrt 2 < (7 / 2 : ℝ) := by
        have h1 : (2 * Real.sqrt 2) ^ 2 < (7 / 2 : ℝ) ^ 2 := by
          calc (2 * Real.sqrt 2) ^ 2 = 4 * Real.sqrt 2 ^ 2 := by ring
            _ = 8 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
            _ < 49 / 4 := by norm_num
            _ = (7 / 2 : ℝ) ^ 2 := by norm_num
        nlinarith [Real.sqrt_nonneg 2]
      linarith
    · rw [derivZeroLim_logSumKernel one_pos, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hlt
      norm_num at hlt
  exact ⟨hψ, hlam, hy, hu, hmax, hχ_B.symm, hsplit, hnot_loc⟩

/-- Counterexample on a positive maximal block for `lqKernel (1 / 2)` (`p = 4`, `lam = ![9,1,1,1]`,
`y = ![11/2, 3/2, 3/2, 3/2]`, `u = ![1, 1, 1, 1]`): on `B = [0, 3]`, `u` equals `nonconvChi B = 1`
and satisfies `(10) ∨ (11)` for every split `j ∈ {0, 1, 2}`, yet `u ∉ localMinSet` because at
`j = 0` the prefix objective `F_{0:0}` has a strict local maximum at `1 < m(9)`. -/
theorem degenerate_tie_not_localMinSet_lq_counterexample :
    let ψ₀ := lqKernel (1 / 2)
    let lam : Fin 4 → ℝ := ![9, 1, 1, 1]
    let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![11 / 2, 3 / 2, 3 / 2, 3 / 2]
    let u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
    let B : Block 4 := ⟨0, 3, by omega, by omega⟩
    IsNonconvexScalarPenalty ψ₀ ∧
      IsSortedWeights lam ∧
      y ∈ nonnegAntitoneCone 4 ∧
      u ∈ nonnegAntitoneCone 4 ∧
      IsMaximalBlock (fun i ↦ u i) B ∧
      0 < u B.loFin ∧
      u B.loFin = nonconvChi ψ₀ lam (fun i ↦ y i) B ∧
      (∀ (j : ℕ) (hq : B.lo ≤ j) (hj : j < B.hi),
        (nonconvChi ψ₀ lam (fun i ↦ y i) (B.leftSplit j hq hj) ≤ u B.loFin ∧
          u B.loFin ≤ nonconvChi ψ₀ lam (fun i ↦ y i) (B.rightSplit j hq hj)) ∨
        (nonconvChi ψ₀ lam (fun i ↦ y i) (B.rightSplit j hq hj) ≤
            nonconvChi ψ₀ lam (fun i ↦ y i) (B.leftSplit j hq hj) ∧
          u B.loFin ≤ nonconvChi ψ₀ lam (fun i ↦ y i) (B.rightSplit j hq hj))) ∧
      u ∉ localMinSet ψ₀ lam y := by
  dsimp only
  set ψ₀ := lqKernel (1 / 2)
  set lam : Fin 4 → ℝ := ![9, 1, 1, 1]
  set y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![11 / 2, 3 / 2, 3 / 2, 3 / 2]
  set u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
  set B : Block 4 := ⟨0, 3, by omega, by omega⟩
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hψ : IsNonconvexScalarPenalty ψ₀ := isNonconvexScalarPenalty_lqKernel hq0 hq1
  have hlam : IsSortedWeights lam := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, ⟨0, 1, by norm_num [lam]⟩⟩
    · fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
    · fin_cases i <;> norm_num [lam]
  have hy : y ∈ nonnegAntitoneCone 4 := by
    rw [mem_nonnegAntitoneCone_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · revert hij; fin_cases i <;> fin_cases j <;> (dsimp [y]; norm_num)
    · fin_cases i <;> norm_num [y]
  have hu : u ∈ nonnegAntitoneCone 4 := by
    rw [mem_nonnegAntitoneCone_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [u] at hij ⊢
    · fin_cases i <;> norm_num [u]
  have hmax : IsMaximalBlock (fun i ↦ u i) B := by
    refine ⟨fun i _ ↦ ?_, fun h ↦ by dsimp [B] at h; omega, fun h ↦ by dsimp [B] at h; omega⟩
    fin_cases i <;> rfl
  have hderiv_1 : deriv ψ₀ 1 = 1 / 2 := by
    have hd : HasDerivAt ψ₀ ((1 / 2 : ℝ) * (1 : ℝ) ^ ((1 / 2 : ℝ) - 1)) 1 :=
      (show HasDerivAt (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) _ 1 by
        simpa only [one_mul] using Real.hasDerivAt_rpow_const (Or.inl one_ne_zero))
        |>.congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds one_pos] with x hx; exact ite_eq_left hx.le)
    rw [hd.deriv]; norm_num
  have hB_fin : B.finset = {0, 1, 2, 3} := by
    ext i; fin_cases i <;> simp [B, Block.mem_finset_iff]
  have hlam_B : blockAvg lam B = 3 := by
    rw [blockAvg_def, hB_fin]; norm_num [lam]
  have hy_B : blockAvg (fun i ↦ y i) B = 5 / 2 := by
    rw [blockAvg_def, hB_fin]; norm_num [y]
  have hm_B : inflectionPoint ψ₀ (blockAvg lam B) < 1 := by
    rw [hlam_B, inflectionPoint_lqKernel hq0 hq1 (by norm_num)]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hχ_B : 1 = nonconvChi ψ₀ lam (fun i ↦ y i) B := by
    refine eq_nonconvChi_of_blockNonconvDeriv_eq_zero hψ hlam.nonneg one_pos hm_B ?_
    rw [blockNonconvDeriv_eq_card_mul_scalarProxDeriv, scalarProxDeriv_eq, hlam_B, hy_B, hderiv_1]
    norm_num
  have hu_lo : u B.loFin = 1 := rfl
  have hsplits : ∀ (j : ℕ) (hq : B.lo ≤ j) (hj : j < B.hi),
      (nonconvChi ψ₀ lam (fun i ↦ y i) (B.leftSplit j hq hj) ≤ u B.loFin ∧
        u B.loFin ≤ nonconvChi ψ₀ lam (fun i ↦ y i) (B.rightSplit j hq hj)) ∨
      (nonconvChi ψ₀ lam (fun i ↦ y i) (B.rightSplit j hq hj) ≤
          nonconvChi ψ₀ lam (fun i ↦ y i) (B.leftSplit j hq hj) ∧
        u B.loFin ≤ nonconvChi ψ₀ lam (fun i ↦ y i) (B.rightSplit j hq hj)) := by
    intro j hq hj
    let B₂ := B.rightSplit j hq hj
    have hlam_R : blockAvg lam B₂ = 1 := by
      have hconst : ∀ i ∈ B₂.finset, lam i = 1 := by
        intro i hi; rw [Block.mem_finset_iff] at hi; dsimp [B₂, B] at hi hj
        fin_cases i <;> simp [lam] at hi ⊢
      rw [blockAvg_def, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
        div_self (Nat.cast_ne_zero.mpr B₂.card_pos.ne')]
    have hy_R : blockAvg (fun i ↦ y i) B₂ = 3 / 2 := by
      have hconst : ∀ i ∈ B₂.finset, y i = 3 / 2 := by
        intro i hi; rw [Block.mem_finset_iff] at hi; dsimp [B₂, B] at hi hj
        fin_cases i <;> simp [y] at hi ⊢
      rw [blockAvg_def, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr B₂.card_pos.ne')]
    have hm_R : inflectionPoint ψ₀ (blockAvg lam B₂) < 1 := by
      rw [hlam_R, inflectionPoint_lqKernel hq0 hq1 one_pos]
      exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    have hχ_R : 1 = nonconvChi ψ₀ lam (fun i ↦ y i) B₂ := by
      refine eq_nonconvChi_of_blockNonconvDeriv_eq_zero hψ hlam.nonneg one_pos hm_R ?_
      rw [blockNonconvDeriv_eq_card_mul_scalarProxDeriv, scalarProxDeriv_eq, hlam_R, hy_R, hderiv_1]
      norm_num
    rw [hu_lo, ← hχ_R]
    rcases le_total (nonconvChi ψ₀ lam (fun i ↦ y i) (B.leftSplit j hq hj)) 1 with hle | hge
    · exact Or.inl ⟨hle, le_rfl⟩
    · exact Or.inr ⟨hge, le_rfl⟩
  have hnot_loc : u ∉ localMinSet ψ₀ lam y := by
    rw [mem_localMinSet_iff hψ hlam.antitone hlam.nonneg hy]
    rintro ⟨_, hblocks⟩
    have hcond := (isLocalMinMaximalBlock_def _ _ _ _ _).mp (hblocks B hmax)
    obtain ⟨_, ζ, hζ_pos, hmono, _⟩ :=
      (hcond.2 (by rw [hu_lo]; exact one_pos)).2 0 le_rfl (by decide)
    rw [hu_lo] at hmono
    have hL : B.leftSplit 0 le_rfl (by decide) = Block.singleton 0 :=
      Block.ext rfl rfl
    rw [hL, strictMonoOn_blockNonconvObj_iff_scalarProxObj] at hmono
    have hlam_0 : blockAvg lam (Block.singleton 0) = 9 := by
      rw [blockAvg_def, Block.finset_singleton]; norm_num [lam]
    have hy_0 : blockAvg (fun i ↦ y i) (Block.singleton 0) = 11 / 2 := by
      rw [blockAvg_def, Block.finset_singleton]; norm_num [y]
    rw [hlam_0, hy_0] at hmono
    have hm_9 : 1 < inflectionPoint ψ₀ 9 := by
      rw [inflectionPoint_lqKernel hq0 hq1 (by norm_num)]
      exact Real.one_lt_rpow (by norm_num) (by norm_num)
    let t := min (inflectionPoint ψ₀ 9) (1 + ζ)
    have ht_gt : 1 < t := lt_min hm_9 (by linarith)
    have hs1 : scalarProxDeriv ψ₀ 9 (11 / 2) 1 = 0 := by
      rw [scalarProxDeriv_eq, hderiv_1]; norm_num
    have hanti : StrictAntiOn (scalarProxObj ψ₀ 9 (11 / 2)) (Set.Icc 1 t) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 1 t)
        ((continuousOn_scalarProxObj hψ 9 (11 / 2)).mono fun z hz ↦ (one_pos.trans_le hz.1).le) ?_
      rw [interior_Icc]; intro z hz
      have hz_pos : 0 < z := one_pos.trans hz.1
      rw [deriv_scalarProxObj_eq hψ 9 (11 / 2) hz_pos, ← hs1]
      exact scalarProxDeriv_strictAntiOn_Ioc hψ (by norm_num) (11 / 2)
        ⟨one_pos, hm_9.le⟩ ⟨hz_pos, hz.2.le.trans (min_le_left _ _)⟩ hz.1
    exact not_lt_of_ge
      (hanti ⟨le_rfl, ht_gt.le⟩ ⟨ht_gt.le, le_rfl⟩ ht_gt).le
      (hmono ⟨le_rfl, by linarith⟩ ⟨ht_gt.le, min_le_right _ _⟩ ht_gt)
  exact ⟨hψ, hlam, hy, hu, hmax, one_pos, hu_lo.trans hχ_B, hsplits, hnot_loc⟩

end ErrataCounterexamples

end Papers.arxiv_2506_15315
