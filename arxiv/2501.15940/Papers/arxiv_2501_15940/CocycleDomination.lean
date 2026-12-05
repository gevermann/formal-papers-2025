module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Sun, Zhenghe Zhang, "Equivalent
   Conditions for Domination of $\mathrm{M}(2,\mathbb{C})$-sequences", arXiv:2501.15940,
   https://arxiv.org/abs/2501.15940, DOI: https://doi.org/10.3934/dcds.2025128. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15940.SeparationAndMain

import Papers.arxiv_2501_15940.DominationToSingular
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact

/-!
# Dominated Splitting, (SVG), and (FI) for Dynamical $\mathrm{M}(2, \mathbb{C})$-Cocycles

This module formalizes Section 4.3 (`L968–1003`) of `main.tex`
(`arXiv:2501.15940`) for continuous dynamical $\mathrm{M}(2, \mathbb{C})$-cocycles $(T, A)$ over
any compact topological space $\Omega$:

1. **Canonical identification of dominated splitting bundles (`sLim_eq_of_dominatedSplitting`,
   `uLim_eq_of_dominatedSplitting`)**: for every bounded sequence $B$ admitting a dominated
   splitting $(E^u, E^s)$, proves that $E^s(j) = \lim_{n \to \infty} s(B_n(j))$ and
   $E^u(j) = \lim_{n \to \infty} u(B_n(j - n))$ for all $j \in \mathbb{Z}$.
2. **Equivalence of continuity and uniform projective separation (`cocycle_continuous_iff_sep`,
   `\label{p:equiv_conditions_DS_dyna}`)**: for $(T, A)$-invariant line sections $E^s, E^u$
   satisfying the uniform domination inequality (c), proves that continuity of $E^s$ and $E^u$ is
   equivalent to uniform projective separation $\exists \delta > 0, \forall \omega,
   \delta \le d(E^s(\omega), E^u(\omega))$.
3. **Orbit domination (`cocycleOrbit_hasDominatedSplitting_of_cocycle`)**: proves that every orbit
   sequence $B_\omega(j) = A(T^j \omega)$ of a dominated cocycle satisfies sequence dominated
   splitting (`\label{d:domination}`).
4. **Cocycle equivalence theorem (`cocycleHasDominatedSplitting_iff_svg_fi`,
   `\label{t:domination=svg_fi:cocycles}`)**: proves that a continuous cocycle $(T, A)$ over a
   compact space $\Omega$ has dominated splitting if and only if it satisfies both (SVG) and (FI).

## Main declarations

* `Papers.«arxiv-2501.15940».sLim_eq_of_dominatedSplitting`,
  `Papers.«arxiv-2501.15940».uLim_eq_of_dominatedSplitting`.
* `Papers.«arxiv-2501.15940».cocycle_continuous_iff_sep` (`\label{p:equiv_conditions_DS_dyna}`).
* `Papers.«arxiv-2501.15940».cocycleOrbit_hasDominatedSplitting_of_cocycle` (Section 4.3, L983).
* `Papers.«arxiv-2501.15940».cocycleHasSVGAndFI_of_dominatedSplitting`,
  `Papers.«arxiv-2501.15940».cocycleHasDominatedSplittingWith_cocycleULim_cocycleSLim_of_svg_fi`,
  `Papers.«arxiv-2501.15940».cocycleHasDominatedSplitting_of_svg_fi`,
  `Papers.«arxiv-2501.15940».cocycleHasDominatedSplitting_iff_svg_fi`
  (`\label{t:domination=svg_fi:cocycles}`).

## Source correspondence

Citing `main.tex` (`arXiv:2501.15940`, Section 4.3):
* Remark at L983: `cocycleOrbit_hasDominatedSplitting_of_cocycle`.
* Proposition `\label{p:equiv_conditions_DS_dyna}` (L984–989): `cocycle_continuous_iff_sep`.
* Theorem `\label{t:domination=svg_fi:cocycles}` (L992–1003):
  `cocycleHasSVGAndFI_of_dominatedSplitting`, `cocycleHasDominatedSplitting_of_svg_fi`,
  `cocycleHasDominatedSplitting_iff_svg_fi`.

-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2501_15940

open TauCeti.ComplexProjectiveSpace

/-! ### 1. Identification of dominated splitting bundles with singular limits -/

section BundleIdentification

/-- Any vector in `lineSubmodule (cp1Perp p)` is orthogonal to any vector in `lineSubmodule p`. -/
private theorem inner_eq_zero_of_mem_cp1Perp {p : CP1} {w z : EuclideanSpace ℂ (Fin 2)}
    (hw : w ∈ lineSubmodule (cp1Perp p)) (hz : z ∈ lineSubmodule p) :
    inner ℂ w z = 0 := by
  by_cases hw0 : w = 0
  · simp [hw0]
  · by_cases hz0 : z = 0
    · simp [hz0]
    · let wn : EuclideanSpace ℂ (Fin 2) := NormedSpace.normalize w
      let zn : EuclideanSpace ℂ (Fin 2) := NormedSpace.normalize z
      have hwn_norm : ‖wn‖ = 1 := NormedSpace.norm_normalize hw0
      have hzn_norm : ‖zn‖ = 1 := NormedSpace.norm_normalize hz0
      have hwn_mem : wn ∈ lineSubmodule (cp1Perp p) := by
        simp only [wn, NormedSpace.normalize]
        exact (lineSubmodule (cp1Perp p)).smul_mem _ hw
      have hzn_mem : zn ∈ lineSubmodule p := by
        simp only [zn, NormedSpace.normalize]
        exact (lineSubmodule p).smul_mem _ hz
      have hwm : mk 1 ⟨wn, mem_sphere_zero_iff_norm.2 hwn_norm⟩ = cp1Perp p :=
        (unit_mem_lineSubmodule_iff _ _).1 hwn_mem
      have hzm : mk 1 ⟨zn, mem_sphere_zero_iff_norm.2 hzn_norm⟩ = p :=
        (unit_mem_lineSubmodule_iff _ _).1 hzn_mem
      have horth : IsOrthogonal p (cp1Perp p) := isOrthogonal_cp1Perp p
      rw [← hwm, ← hzm, isOrthogonal_mk_iff] at horth
      have hinner_n : inner ℂ wn zn = 0 := by
        have h := congrArg conj horth
        simpa [inner_conj_symm] using h
      have hw_eq : w = (‖w‖ : ℂ) • wn := by
        have h1 : wn = ((‖w‖⁻¹ : ℝ) : ℂ) • w := by
          simp only [wn, NormedSpace.normalize]
          exact algebraMap_smul (R := ℝ) ℂ _ _
        rw [h1, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw0),
          Complex.ofReal_one, one_smul]
      have hz_eq : z = (‖z‖ : ℂ) • zn := by
        have h1 : zn = ((‖z‖⁻¹ : ℝ) : ℂ) • z := by
          simp only [zn, NormedSpace.normalize]
          exact algebraMap_smul (R := ℝ) ℂ _ _
        rw [h1, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz0),
          Complex.ofReal_one, one_smul]
      rw [hw_eq, hz_eq, inner_smul_left, inner_smul_right, hinner_n, mul_zero, mul_zero]

/-- Column expansion of `(colMat u v).toEuclideanLin y`. -/
private theorem colMat_toEuclideanLin_eq (u v y : EuclideanSpace ℂ (Fin 2)) :
    (colMat u v).toEuclideanLin y = y 0 • u + y 1 • v := by
  ext i
  simp [toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two, colMat_apply]
  ring

/-- For any bounded sequence $B$ admitting a dominated splitting $(E^u, E^s)$, the stable bundle
coincides with the singular-direction limit `sLim B`. -/
theorem sLim_eq_of_dominatedSplitting {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1}
    (hB : IsBoundedSeq B) (hds : HasDominatedSplittingWith B Eu Es) (j : ℤ) :
    sLim B j = Es j := by
  obtain ⟨c, μ, hc, hμ, hgap⟩ := domination_implies_wsvg hB hds
  obtain ⟨s, hs_norm, hs_mem⟩ := exists_unitVec_mem_lineSubmodule (Es j)
  obtain ⟨u, hu_norm, hu_mem⟩ := exists_unitVec_mem_lineSubmodule (Eu j)
  have hbound : ∀ n : ℕ, 1 ≤ n → cp1Dist (sSeq B n j) (Es j) ≤ 4 * c⁻¹ * (μ⁻¹) ^ n := by
    intro n hn
    obtain ⟨hvecs, hsig⟩ := hgap n j hn
    have hcm_pos : 0 < c * μ ^ n := mul_pos hc (pow_pos (by linarith) n)
    have hs1_pos : 0 < sigma1 (seqProd B n j) :=
      lt_of_le_of_lt (mul_nonneg hcm_pos.le (sigma2_nonneg _)) hsig
    have hne : seqProd B n j ≠ 0 := sigma1_pos_iff.1 hs1_pos
    have hu_le : ‖(seqProd B n j).toEuclideanLin u‖ ≤ sigma1 (seqProd B n j) := by
      simpa [hu_norm] using norm_toEuclideanLin_le_sigma1 (seqProd B n j) u
    have hs_lt : c * μ ^ n * ‖(seqProd B n j).toEuclideanLin s‖ < sigma1 (seqProd B n j) :=
      lt_of_lt_of_le (hvecs u s hu_norm hu_mem hs_norm hs_mem) hu_le
    have hs_le : ‖(seqProd B n j).toEuclideanLin s‖ ≤
        (c * μ ^ n)⁻¹ * sigma1 (seqProd B n j) := by
      rw [inv_mul_eq_div, le_div_iff₀' hcm_pos]
      exact hs_lt.le
    have hs2_le : sigma2 (seqProd B n j) ≤ (c * μ ^ n)⁻¹ * sigma1 (seqProd B n j) := by
      rw [inv_mul_eq_div, le_div_iff₀' hcm_pos]
      exact hsig.le
    have hloc := cp1Dist_sDir_le_of_norm_apply_le hne hs_norm hs_mem hs_le
    rw [cp1Dist_comm, sSeq_def]
    calc cp1Dist (Es j) (sDir (seqProd B n j))
        ≤ 2 * ((c * μ ^ n)⁻¹ * sigma1 (seqProd B n j) + sigma2 (seqProd B n j)) /
            sigma1 (seqProd B n j) := hloc
      _ ≤ 2 * ((c * μ ^ n)⁻¹ * sigma1 (seqProd B n j) +
            (c * μ ^ n)⁻¹ * sigma1 (seqProd B n j)) / sigma1 (seqProd B n j) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs2_le) (by norm_num)) hs1_pos.le
      _ = 4 * c⁻¹ * (μ⁻¹) ^ n := by
          rw [mul_inv, inv_pow]
          field_simp [hs1_pos.ne']
          ring
  have hlim_rhs : Tendsto (fun n : ℕ ↦ 4 * c⁻¹ * (μ⁻¹) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by linarith))
      (inv_lt_one_of_one_lt₀ hμ)).const_mul (4 * c⁻¹)
  have hdist_zero : Tendsto (fun n : ℕ ↦ cp1Dist (sSeq B n j) (Es j)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n ↦ cp1Dist_nonneg _ _)
      (eventually_atTop.2 ⟨1, hbound⟩) hlim_rhs
  have ht : Tendsto (fun n : ℕ ↦ sSeq B n j) atTop (𝓝 (Es j)) :=
    tendsto_cp1_iff_cp1Dist.2 hdist_zero
  rw [sLim_def, ht.limUnder_eq]

/-- For any bounded sequence $B$ admitting a dominated splitting $(E^u, E^s)$, the unstable bundle
coincides with the singular-direction limit `uLim B`. -/
theorem uLim_eq_of_dominatedSplitting {B : ℤ → Mat2ℂ} {Eu Es : ℤ → CP1}
    (hB : IsBoundedSeq B) (hds : HasDominatedSplittingWith B Eu Es) (j : ℤ) :
    uLim B j = Eu j := by
  rcases (hasDominatedSplittingWith_def B Eu Es).1 hds with ⟨hEu, _, ⟨δ, hδ, hsep⟩, _⟩
  obtain ⟨c, μ, hc, hμ, hgap⟩ := domination_implies_wsvg hB hds
  obtain ⟨w, hw_norm, hw_mem⟩ := exists_unitVec_mem_lineSubmodule (cp1Perp (Eu j))
  have hbound : ∀ n : ℕ, 1 ≤ n →
      cp1Dist (uSeq B n j) (Eu j) ≤ 2 * (4 / δ + 1) * c⁻¹ * (μ⁻¹) ^ n := by
    intro n hn
    set Q : Mat2ℂ := seqProd B n (j - n)
    obtain ⟨hvecs, hsig⟩ := hgap n (j - n) hn
    have hcm_pos : 0 < c * μ ^ n := mul_pos hc (pow_pos (by linarith) n)
    have hs1_pos : 0 < sigma1 Q :=
      lt_of_le_of_lt (mul_nonneg hcm_pos.le (sigma2_nonneg Q)) hsig
    have hQ_ne : Q ≠ 0 := sigma1_pos_iff.1 hs1_pos
    have hQH_ne : Qᴴ ≠ 0 := fun h ↦ hQ_ne (by simpa using congrArg Matrix.conjTranspose h)
    have hs2_le : sigma2 Q ≤ (c * μ ^ n)⁻¹ * sigma1 Q := by
      rw [inv_mul_eq_div, le_div_iff₀' hcm_pos]
      exact hsig.le
    let u₀ : EuclideanSpace ℂ (Fin 2) := diagUnitU Eu (j - n)
    let s₀ : EuclideanSpace ℂ (Fin 2) := diagUnitS Es (j - n)
    have hu₀_le : ‖Q.toEuclideanLin u₀‖ ≤ sigma1 Q := by
      simpa [u₀, norm_diagUnitU] using norm_toEuclideanLin_le_sigma1 Q u₀
    have hs₀_le : ‖Q.toEuclideanLin s₀‖ ≤ (c * μ ^ n)⁻¹ * sigma1 Q := by
      have hlt : c * μ ^ n * ‖Q.toEuclideanLin s₀‖ < sigma1 Q :=
        lt_of_lt_of_le (hvecs u₀ s₀ (norm_diagUnitU Eu (j - n)) (diagUnitU_mem Eu (j - n))
          (norm_diagUnitS Es (j - n)) (diagUnitS_mem Es (j - n))) hu₀_le
      rw [inv_mul_eq_div, le_div_iff₀' hcm_pos]
      exact hlt.le
    let D : Mat2ℂ := diagMat Eu Es (j - n)
    have hD_det : D.det ≠ 0 := det_diagMat_ne_zero (lt_of_lt_of_le hδ (hsep (j - n)))
    have hDinv_le : ‖D⁻¹‖ ≤ 4 / δ := norm_diagMat_inv_le hδ (hsep (j - n))
    let x : EuclideanSpace ℂ (Fin 2) := Qᴴ.toEuclideanLin w
    let y : EuclideanSpace ℂ (Fin 2) := D⁻¹.toEuclideanLin x
    have hDy : D.toEuclideanLin y = x := by
      have hlin : D.toEuclideanLin (D⁻¹.toEuclideanLin x) = (D * D⁻¹).toEuclideanLin x := by
        ext i; simp [toEuclideanLin, Matrix.mulVec_mulVec]
      rw [hlin, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hD_det)]
      ext i; simp [toEuclideanLin]
    have hx_dec : x = y 0 • u₀ + y 1 • s₀ := by
      rw [← hDy]
      dsimp only [D, u₀, s₀]
      rw [diagMat_def, colMat_toEuclideanLin_eq]
    have hQu₀_mem : Q.toEuclideanLin u₀ ∈ lineSubmodule (Eu j) := by
      have hinv_n := hEu.seqProd n (j - n)
      have hidx : j - (n : ℤ) + (n : ℤ) = j := sub_add_cancel j (n : ℤ)
      rw [hidx] at hinv_n
      exact (lineInvariant_def _ _ _).1 hinv_n (Submodule.mem_map_of_mem (diagUnitU_mem Eu (j - n)))
    have horth_u₀ : inner ℂ w (Q.toEuclideanLin u₀) = 0 :=
      inner_eq_zero_of_mem_cp1Perp hw_mem hQu₀_mem
    have hinner_eq : inner ℂ x x = y 1 * inner ℂ w (Q.toEuclideanLin s₀) := by
      have hadj : inner ℂ x x = inner ℂ w (Q.toEuclideanLin x) := by
        dsimp [x]
        rw [← Matrix.toEuclideanCLM_apply Qᴴ w, ← Matrix.adjoint_toEuclideanCLM Q,
          ContinuousLinearMap.adjoint_inner_left, Matrix.toEuclideanCLM_apply]
      rw [hadj, hx_dec, map_add, map_smul, map_smul, inner_add_right, inner_smul_right,
        inner_smul_right, horth_u₀, mul_zero, zero_add]
    have hy1_le : ‖y 1‖ ≤ (4 / δ) * ‖x‖ := by
      calc ‖y 1‖ ≤ ‖y‖ := PiLp.norm_apply_le y 1
        _ ≤ sigma1 D⁻¹ * ‖x‖ := norm_toEuclideanLin_le_sigma1 D⁻¹ x
        _ = ‖D⁻¹‖ * ‖x‖ := by rw [sigma1_def]
        _ ≤ (4 / δ) * ‖x‖ := mul_le_mul_of_nonneg_right hDinv_le (norm_nonneg x)
    have hsq_le : ‖x‖ ^ 2 ≤ ((4 / δ) * (c * μ ^ n)⁻¹ * sigma1 Q) * ‖x‖ := by
      have hnorm_lhs : ‖inner ℂ x x‖ = ‖x‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg x)]
      have hcs : ‖inner ℂ w (Q.toEuclideanLin s₀)‖ ≤ ‖Q.toEuclideanLin s₀‖ := by
        simpa [hw_norm] using norm_inner_le_norm w (Q.toEuclideanLin s₀)
      calc ‖x‖ ^ 2 = ‖inner ℂ x x‖ := hnorm_lhs.symm
        _ = ‖y 1‖ * ‖inner ℂ w (Q.toEuclideanLin s₀)‖ := by rw [hinner_eq, norm_mul]
        _ ≤ ((4 / δ) * ‖x‖) * ((c * μ ^ n)⁻¹ * sigma1 Q) :=
            mul_le_mul hy1_le (hcs.trans hs₀_le) (norm_nonneg _) (by positivity)
        _ = ((4 / δ) * (c * μ ^ n)⁻¹ * sigma1 Q) * ‖x‖ := by ring
    have hQHw_le : ‖Qᴴ.toEuclideanLin w‖ ≤ (4 / δ) * (c * μ ^ n)⁻¹ * sigma1 Q := by
      change ‖x‖ ≤ (4 / δ) * (c * μ ^ n)⁻¹ * sigma1 Q
      by_cases hx0 : ‖x‖ = 0
      · rw [hx0]; positivity
      · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
        nlinarith
    have hloc := cp1Dist_sDir_le_of_norm_apply_le hQH_ne hw_norm hw_mem hQHw_le
    rw [sigma1_conjTranspose, sigma2_conjTranspose] at hloc
    have hdist_eq : cp1Dist (uSeq B n j) (Eu j) = cp1Dist (cp1Perp (Eu j)) (sDir Qᴴ) := by
      rw [cp1Dist_comm, uSeq_def, ← cp1Dist_cp1Perp (Eu j) (uDir Q), cp1Perp_uDir]
    rw [hdist_eq]
    calc cp1Dist (cp1Perp (Eu j)) (sDir Qᴴ)
        ≤ 2 * ((4 / δ) * (c * μ ^ n)⁻¹ * sigma1 Q + sigma2 Q) / sigma1 Q := hloc
      _ ≤ 2 * ((4 / δ) * (c * μ ^ n)⁻¹ * sigma1 Q + (c * μ ^ n)⁻¹ * sigma1 Q) / sigma1 Q :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs2_le) (by norm_num)) hs1_pos.le
      _ = 2 * (4 / δ + 1) * c⁻¹ * (μ⁻¹) ^ n := by
          rw [mul_inv, inv_pow]
          field_simp [hs1_pos.ne']
  have hlim_rhs : Tendsto (fun n : ℕ ↦ 2 * (4 / δ + 1) * c⁻¹ * (μ⁻¹) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by linarith))
      (inv_lt_one_of_one_lt₀ hμ)).const_mul (2 * (4 / δ + 1) * c⁻¹)
  have hdist_zero : Tendsto (fun n : ℕ ↦ cp1Dist (uSeq B n j) (Eu j)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n ↦ cp1Dist_nonneg _ _)
      (eventually_atTop.2 ⟨1, hbound⟩) hlim_rhs
  have ht : Tendsto (fun n : ℕ ↦ uSeq B n j) atTop (𝓝 (Eu j)) :=
    tendsto_cp1_iff_cp1Dist.2 hdist_zero
  rw [uLim_def, ht.limUnder_eq]

end BundleIdentification

/-! ### 2. Compactness bounds and uniform orbit transfer -/

section CompactnessAndTransfer

/-- Every continuous map $A : \Omega \to \mathrm{M}(2, \mathbb{C})$ on a compact space $\Omega$
admits a strictly positive uniform operator-norm upper bound. -/
private theorem exists_norm_le_of_compact {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {A : Ω → Mat2ℂ} (hA : Continuous A) :
    ∃ M : ℝ, 0 < M ∧ ∀ ω : Ω, ‖A ω‖ ≤ M := by
  by_cases hne : Nonempty Ω
  · obtain ⟨ω₀, _, hmax⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty (continuous_norm.comp hA).continuousOn
    refine ⟨‖A ω₀‖ + 1, by linarith [norm_nonneg (A ω₀)], fun ω ↦ ?_⟩
    have hle : ‖A ω‖ ≤ ‖A ω₀‖ := hmax (Set.mem_univ ω)
    linarith
  · exact ⟨1, zero_lt_one, fun ω ↦ (hne ⟨ω⟩).elim⟩

/-- Condition (c) of dynamical dominated splitting implies $E^s(\omega) \neq E^u(\omega)$ for
every $\omega \in \Omega$. -/
private theorem ne_of_cocycle_dom {Ω : Type*} [TopologicalSpace Ω]
    {T : Ω ≃ₜ Ω} {A : Ω → Mat2ℂ} {Eu Es : Ω → CP1}
    {N : ℕ} {lam : ℝ} (hlam : 1 < lam)
    (hdom : ∀ (ω : Ω) (u s : EuclideanSpace ℂ (Fin 2)),
      ‖u‖ = 1 → u ∈ lineSubmodule (Eu ω) → ‖s‖ = 1 → s ∈ lineSubmodule (Es ω) →
        lam * ‖(cocycleProd T A N ω).toEuclideanLin s‖ <
          ‖(cocycleProd T A N ω).toEuclideanLin u‖)
    (ω : Ω) : Es ω ≠ Eu ω := by
  intro heq
  obtain ⟨v, hv_norm, hv_mem⟩ := exists_unitVec_mem_lineSubmodule (Eu ω)
  have hlt := hdom ω v v hv_norm hv_mem hv_norm (heq.symm ▸ hv_mem)
  nlinarith [norm_nonneg ((cocycleProd T A N ω).toEuclideanLin v)]

/-- Condition (c) of dynamical dominated splitting implies a uniform positive lower bound on
$\|A_N(\omega)\|$ over compact $\Omega$. -/
private theorem exists_pos_le_norm_cocycleProd_of_dom {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] {T : Ω ≃ₜ Ω} {A : Ω → Mat2ℂ} (hA : Continuous A)
    {Eu Es : Ω → CP1} {N : ℕ} {lam : ℝ} (hlam : 1 < lam)
    (hdom : ∀ (ω : Ω) (u s : EuclideanSpace ℂ (Fin 2)),
      ‖u‖ = 1 → u ∈ lineSubmodule (Eu ω) → ‖s‖ = 1 → s ∈ lineSubmodule (Es ω) →
        lam * ‖(cocycleProd T A N ω).toEuclideanLin s‖ <
          ‖(cocycleProd T A N ω).toEuclideanLin u‖) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ω : Ω, c₀ ≤ ‖cocycleProd T A N ω‖ := by
  by_cases hne : Nonempty Ω
  · have hcont : Continuous (fun ω : Ω ↦ ‖cocycleProd T A N ω‖) :=
      continuous_norm.comp (continuous_cocycleProd T hA N)
    obtain ⟨ω₀, _, hmin⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
    obtain ⟨u, hu_norm, hu_mem⟩ := exists_unitVec_mem_lineSubmodule (Eu ω₀)
    obtain ⟨s, hs_norm, hs_mem⟩ := exists_unitVec_mem_lineSubmodule (Es ω₀)
    have hlt := hdom ω₀ u s hu_norm hu_mem hs_norm hs_mem
    have hle : ‖(cocycleProd T A N ω₀).toEuclideanLin u‖ ≤ ‖cocycleProd T A N ω₀‖ := by
      simpa [hu_norm, sigma1_def] using norm_toEuclideanLin_le_sigma1 (cocycleProd T A N ω₀) u
    have hpos : 0 < ‖cocycleProd T A N ω₀‖ := by
      have hnn : 0 ≤ lam * ‖(cocycleProd T A N ω₀).toEuclideanLin s‖ :=
        mul_nonneg (by linarith) (norm_nonneg _)
      linarith
    exact ⟨‖cocycleProd T A N ω₀‖, hpos, fun ω ↦ hmin (Set.mem_univ ω)⟩
  · exact ⟨1, zero_lt_one, fun ω ↦ (hne ⟨ω⟩).elim⟩

/-- Forward implication of Proposition `\label{p:equiv_conditions_DS_dyna}`: continuous sections
satisfying (c) are uniformly separated on compact $\Omega$. -/
private theorem exists_pos_le_cp1Dist_of_continuous_dom {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] {T : Ω ≃ₜ Ω} {A : Ω → Mat2ℂ} {Eu Es : Ω → CP1}
    (hcont : Continuous Es ∧ Continuous Eu)
    (hdom : ∃ N : ℕ, 0 < N ∧ ∃ lam : ℝ, 1 < lam ∧
      ∀ (ω : Ω) (u s : EuclideanSpace ℂ (Fin 2)),
        ‖u‖ = 1 → u ∈ lineSubmodule (Eu ω) → ‖s‖ = 1 → s ∈ lineSubmodule (Es ω) →
          lam * ‖(cocycleProd T A N ω).toEuclideanLin s‖ <
            ‖(cocycleProd T A N ω).toEuclideanLin u‖) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ω : Ω, δ ≤ cp1Dist (Es ω) (Eu ω) := by
  by_cases hne : Nonempty Ω
  · rcases hdom with ⟨N, _, lam, hlam, hdom_N⟩
    let f : Ω → ℝ := fun ω ↦ cp1Dist (Es ω) (Eu ω)
    have hf_cont : Continuous f := continuous_cp1Dist.comp (hcont.1.prodMk hcont.2)
    obtain ⟨ω₀, _, hmin⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
    have hf_pos : 0 < f ω₀ :=
      cp1Dist_pos_iff.2 (ne_of_cocycle_dom hlam hdom_N ω₀)
    exact ⟨f ω₀, hf_pos, fun ω ↦ hmin (Set.mem_univ ω)⟩
  · exact ⟨1, zero_lt_one, fun ω ↦ (hne ⟨ω⟩).elim⟩

/-- Orbit-level `HasDominatedSplittingWith` from cocycle invariance, uniform separation, and
uniform domination (without assuming continuity of `Es, Eu`). -/
private theorem cocycleOrbit_hasDominatedSplittingWith_of_sep_inv_dom
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {T : Ω ≃ₜ Ω} {A : Ω → Mat2ℂ} (hA : Continuous A) {Eu Es : Ω → CP1}
    (hinv : ∀ ω : Ω, LineInvariant (A ω) (Es ω) (Es (T ω)) ∧
      LineInvariant (A ω) (Eu ω) (Eu (T ω)))
    (hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ ω : Ω, δ ≤ cp1Dist (Es ω) (Eu ω))
    (hdom : ∃ N : ℕ, 0 < N ∧ ∃ lam : ℝ, 1 < lam ∧
      ∀ (ω : Ω) (u s : EuclideanSpace ℂ (Fin 2)),
        ‖u‖ = 1 → u ∈ lineSubmodule (Eu ω) → ‖s‖ = 1 → s ∈ lineSubmodule (Es ω) →
          lam * ‖(cocycleProd T A N ω).toEuclideanLin s‖ <
            ‖(cocycleProd T A N ω).toEuclideanLin u‖)
    (ω : Ω) :
    HasDominatedSplittingWith (cocycleOrbit T A ω)
      (fun j ↦ Eu (homeoIter T j ω)) (fun j ↦ Es (homeoIter T j ω)) := by
  rcases hsep with ⟨δ, hδ, hsep_ω⟩
  rcases hdom with ⟨N, hN, lam, hlam, hdom_ω⟩
  obtain ⟨c₀, hc₀, hnormN⟩ := exists_pos_le_norm_cocycleProd_of_dom hA hlam hdom_ω
  rw [hasDominatedSplittingWith_def]
  refine ⟨?_, ?_, ⟨δ, hδ, fun j ↦ ?_⟩, N, hN, ⟨lam, hlam, fun j u s hu hmu hs hms ↦ ?_⟩,
    ⟨c₀, hc₀, fun j ↦ ?_⟩⟩
  · rw [isBInvariant_def]
    intro j
    rw [cocycleOrbit_def, homeoIter_add_one]
    exact (hinv (homeoIter T j ω)).2
  · rw [isBInvariant_def]
    intro j
    rw [cocycleOrbit_def, homeoIter_add_one]
    exact (hinv (homeoIter T j ω)).1
  · rw [cp1Dist_comm]
    exact hsep_ω (homeoIter T j ω)
  · rw [seqProd_cocycleOrbit]
    exact hdom_ω (homeoIter T j ω) u s hu hmu hs hms
  · rw [seqProd_cocycleOrbit]
    exact hnormN (homeoIter T j ω)

/-- Uniform cocycle (SVG) and (FI) from invariance, uniform separation, and uniform domination
(without assuming continuity of `Es, Eu`). -/
private theorem cocycleHasSVGAndFI_of_sep_inv_dom
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {T : Ω ≃ₜ Ω} {A : Ω → Mat2ℂ} (hA : Continuous A) {Eu Es : Ω → CP1}
    (hinv : ∀ ω : Ω, LineInvariant (A ω) (Es ω) (Es (T ω)) ∧
      LineInvariant (A ω) (Eu ω) (Eu (T ω)))
    (hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ ω : Ω, δ ≤ cp1Dist (Es ω) (Eu ω))
    (hdom : ∃ N : ℕ, 0 < N ∧ ∃ lam : ℝ, 1 < lam ∧
      ∀ (ω : Ω) (u s : EuclideanSpace ℂ (Fin 2)),
        ‖u‖ = 1 → u ∈ lineSubmodule (Eu ω) → ‖s‖ = 1 → s ∈ lineSubmodule (Es ω) →
          lam * ‖(cocycleProd T A N ω).toEuclideanLin s‖ <
            ‖(cocycleProd T A N ω).toEuclideanLin u‖) :
    CocycleHasSVGAndFI T A := by
  by_cases hne_Ω : Nonempty Ω
  · obtain ⟨M, hM, hA_norm⟩ := exists_norm_le_of_compact hA
    rcases hsep with ⟨δ, hδ, hsep_ω⟩
    rcases hdom with ⟨N, hN, lam, hlam, hdom_ω⟩
    obtain ⟨c₀, hc₀, hnormN⟩ := exists_pos_le_norm_cocycleProd_of_dom hA hlam hdom_ω
    obtain ⟨C, μ, ε, hC, hμ, hε, hεμ, hunif⟩ :=
      hasSVGAndFI_of_dominatedSplitting_uniform hM hδ hc₀ hlam hN
    have horbit : ∀ ω : Ω,
        HasSVGWith (cocycleOrbit T A ω) C μ ∧ HasFIWith (cocycleOrbit T A ω) C μ ε := by
      intro ω
      refine hunif (cocycleOrbit T A ω) (fun j ↦ Eu (homeoIter T j ω))
        (fun j ↦ Es (homeoIter T j ω))
        (fun j ↦ by rw [cocycleOrbit_def]; exact hA_norm (homeoIter T j ω)) ?_ ?_
        (fun j ↦ by rw [cp1Dist_comm]; exact hsep_ω (homeoIter T j ω))
        (fun j u s hu hmu hs hms ↦ by
          rw [seqProd_cocycleOrbit]; exact hdom_ω (homeoIter T j ω) u s hu hmu hs hms)
        (fun j ↦ by rw [seqProd_cocycleOrbit]; exact hnormN (homeoIter T j ω))
      · rw [isBInvariant_def]; intro j
        rw [cocycleOrbit_def, homeoIter_add_one]; exact (hinv (homeoIter T j ω)).2
      · rw [isBInvariant_def]; intro j
        rw [cocycleOrbit_def, homeoIter_add_one]; exact (hinv (homeoIter T j ω)).1
    have hne_prod : ∀ (n : ℕ) (ω : Ω), cocycleProd T A (n + 1) ω ≠ 0 := fun n ω ↦ by
      rw [cocycleProd_def]
      exact (horbit ω).1.pos_and_ne.2.2 n 0
    rw [cocycleHasSVGAndFI_def]
    refine ⟨2 * C, μ, ε, ?_, ?_⟩
    · rw [cocycleHasSVGWith_def]
      refine ⟨by linarith, hμ, hne_prod, fun n ↦ ⟨C * μ ^ (-(n : ℤ)), ?_, fun ω ↦ ?_⟩⟩
      · have hpow : 0 < μ ^ (-(n : ℤ)) := zpow_pos (by linarith) _
        nlinarith
      · have hbd := (horbit ω).1.bound_le n 0
        have hT : seqProd (cocycleOrbit T A ω) n 1 = cocycleProd T A n (T ω) := by
          rw [seqProd_cocycleOrbit, homeoIter_one]
        rw [← cocycleProd_def, ← cocycleProd_def, zero_add, hT] at hbd
        exact max_le hbd.1 hbd.2
    · rw [cocycleHasFIWith_def]
      refine ⟨by linarith, hμ, hε, hεμ, hne_prod,
        fun n hn ↦ ⟨C * μ ^ ((1 - ε) * (n : ℝ)), ?_, fun ω ↦ ?_⟩⟩
      · have hpow : 0 < μ ^ ((1 - ε) * (n : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
        nlinarith
      · have hbd := (horbit ω).2.bound_le hn 0
        have hT : seqProd (cocycleOrbit T A ω) n 1 = cocycleProd T A n (T ω) := by
          rw [seqProd_cocycleOrbit, homeoIter_one]
        rw [← cocycleProd_def, ← cocycleProd_def, zero_add, hT] at hbd
        exact max_le hbd.1 hbd.2
  · rw [cocycleHasSVGAndFI_def]
    refine ⟨1, 2, 1 / 2, ?_, ?_⟩
    · rw [cocycleHasSVGWith_def]
      refine ⟨zero_lt_one, by norm_num, fun _ ω ↦ (hne_Ω ⟨ω⟩).elim, fun n ↦
        ⟨0, by positivity, fun ω ↦ (hne_Ω ⟨ω⟩).elim⟩⟩
    · rw [cocycleHasFIWith_def]
      refine ⟨zero_lt_one, by norm_num, by norm_num, by norm_num,
        fun _ ω ↦ (hne_Ω ⟨ω⟩).elim, fun n _ ↦ ⟨0, by positivity, fun ω ↦ (hne_Ω ⟨ω⟩).elim⟩⟩

end CompactnessAndTransfer

/-! ### 3. Section 4.3 Proposition and Main Cocycle Equivalence Theorem -/

section MainCocycleResults

/-- Proposition `\label{p:equiv_conditions_DS_dyna}` (Section 4.3, L984–989): for a continuous
cocycle $(T, A)$ over a compact space $\Omega$ and line sections $E^s, E^u : \Omega \to
\mathbb{CP}^1$ satisfying invariance (b) and uniform domination (c) of
`\label{d:domination_dynamical}`, continuity of $E^s$ and $E^u$ (condition (a)) is equivalent to
uniform projective separation $\exists \delta > 0, \forall \omega \in \Omega,
\delta \le d(E^s(\omega), E^u(\omega))$. -/
theorem cocycle_continuous_iff_sep {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {T : Ω ≃ₜ Ω} {A : Ω → Mat2ℂ} (hA : Continuous A) {Eu Es : Ω → CP1}
    (hinv : ∀ ω : Ω, LineInvariant (A ω) (Es ω) (Es (T ω)) ∧
      LineInvariant (A ω) (Eu ω) (Eu (T ω)))
    (hdom : ∃ N : ℕ, 0 < N ∧ ∃ lam : ℝ, 1 < lam ∧
      ∀ (ω : Ω) (u s : EuclideanSpace ℂ (Fin 2)),
        ‖u‖ = 1 → u ∈ lineSubmodule (Eu ω) → ‖s‖ = 1 → s ∈ lineSubmodule (Es ω) →
          lam * ‖(cocycleProd T A N ω).toEuclideanLin s‖ <
            ‖(cocycleProd T A N ω).toEuclideanLin u‖) :
    (Continuous Es ∧ Continuous Eu) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ ω : Ω, δ ≤ cp1Dist (Es ω) (Eu ω) := by
  constructor
  · intro hcont
    exact exists_pos_le_cp1Dist_of_continuous_dom hcont hdom
  · intro hsep
    by_cases hne_Ω : Nonempty Ω
    · obtain ⟨M, hM, hA_norm⟩ := exists_norm_le_of_compact hA
      have hsvgfi := cocycleHasSVGAndFI_of_sep_inv_dom hA hinv hsep hdom
      rcases (cocycleHasSVGAndFI_def T A).1 hsvgfi with ⟨C, μ, _, hsvg, _⟩
      have hEs_eq : Es = cocycleSLim T A := by
        funext ω
        have hB : IsBoundedSeq (cocycleOrbit T A ω) := by
          rw [isBoundedSeq_def]
          refine ⟨M + 1, by linarith, fun j ↦ ?_⟩
          rw [cocycleOrbit_def]
          exact lt_of_le_of_lt (hA_norm (homeoIter T j ω)) (by linarith)
        have hds_ω := cocycleOrbit_hasDominatedSplittingWith_of_sep_inv_dom hA hinv hsep hdom ω
        have heq := sLim_eq_of_dominatedSplitting hB hds_ω 0
        simpa [cocycleSLim_def] using heq.symm
      have hEu_eq : Eu = cocycleULim T A := by
        funext ω
        have hB : IsBoundedSeq (cocycleOrbit T A ω) := by
          rw [isBoundedSeq_def]
          refine ⟨M + 1, by linarith, fun j ↦ ?_⟩
          rw [cocycleOrbit_def]
          exact lt_of_le_of_lt (hA_norm (homeoIter T j ω)) (by linarith)
        have hds_ω := cocycleOrbit_hasDominatedSplittingWith_of_sep_inv_dom hA hinv hsep hdom ω
        have heq := uLim_eq_of_dominatedSplitting hB hds_ω 0
        simpa [cocycleULim_def] using heq.symm
      rw [hEs_eq, hEu_eq]
      exact ⟨continuous_cocycleSLim hA hM hA_norm hsvg,
        continuous_cocycleULim hA hM hA_norm hsvg⟩
    · exact ⟨continuous_iff_continuousAt.2 fun ω ↦ (hne_Ω ⟨ω⟩).elim,
        continuous_iff_continuousAt.2 fun ω ↦ (hne_Ω ⟨ω⟩).elim⟩

/-- Section 4.3 remark (L983): if a continuous cocycle $(T, A)$ over a compact space $\Omega$
admits a dynamical dominated splitting, then every orbit sequence $B_\omega(j) = A(T^j \omega)$
admits a sequence dominated splitting (`\label{d:domination}`). -/
theorem cocycleOrbit_hasDominatedSplitting_of_cocycle
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {T : Ω ≃ₜ Ω} {A : Ω → Mat2ℂ} (hA : Continuous A)
    (hds : CocycleHasDominatedSplitting T A) (ω : Ω) :
    HasDominatedSplitting (cocycleOrbit T A ω) := by
  rcases (cocycleHasDominatedSplitting_def T A).1 hds with ⟨Eu, Es, hdsW⟩
  rcases (cocycleHasDominatedSplittingWith_def T A Eu Es).1 hdsW with ⟨hcont, hinv, hdom⟩
  have hsep := exists_pos_le_cp1Dist_of_continuous_dom hcont hdom
  rw [hasDominatedSplitting_def]
  exact ⟨fun j ↦ Eu (homeoIter T j ω), fun j ↦ Es (homeoIter T j ω),
    cocycleOrbit_hasDominatedSplittingWith_of_sep_inv_dom hA hinv hsep hdom ω⟩

/-- "Only if" direction of Theorem `\label{t:domination=svg_fi:cocycles}` (Section 4.3, L996):
every continuous cocycle $(T, A)$ over a compact space $\Omega$ admitting a dominated splitting
satisfies both (SVG) and (FI). -/
theorem cocycleHasSVGAndFI_of_dominatedSplitting
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {T : Ω ≃ₜ Ω} {A : Ω → Mat2ℂ} (hA : Continuous A)
    (hds : CocycleHasDominatedSplitting T A) :
    CocycleHasSVGAndFI T A := by
  rcases (cocycleHasDominatedSplitting_def T A).1 hds with ⟨Eu, Es, hdsW⟩
  rcases (cocycleHasDominatedSplittingWith_def T A Eu Es).1 hdsW with ⟨hcont, hinv, hdom⟩
  have hsep := exists_pos_le_cp1Dist_of_continuous_dom hcont hdom
  exact cocycleHasSVGAndFI_of_sep_inv_dom hA hinv hsep hdom

/-- Explicit-witness "if" direction of Theorem `\label{t:domination=svg_fi:cocycles}`: if a
continuous cocycle $(T, A)$ over a compact space $\Omega$ satisfies (SVG) and (FI), then
`(cocycleULim T A, cocycleSLim T A)` forms a dynamical dominated splitting for $(T, A)$. -/
theorem cocycleHasDominatedSplittingWith_cocycleULim_cocycleSLim_of_svg_fi
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {T : Ω ≃ₜ Ω} {A : Ω → Mat2ℂ} (hA : Continuous A)
    (hsvgfi : CocycleHasSVGAndFI T A) :
    CocycleHasDominatedSplittingWith T A (cocycleULim T A) (cocycleSLim T A) := by
  rcases (cocycleHasSVGAndFI_def T A).1 hsvgfi with ⟨C, μ, ε, hsvg, hfi⟩
  obtain ⟨hC, hμ, _, _⟩ := (cocycleHasSVGWith_def T A C μ).1 hsvg
  obtain ⟨M, hM, hA_norm⟩ := exists_norm_le_of_compact hA
  have hcont_s : Continuous (cocycleSLim T A) := continuous_cocycleSLim hA hM hA_norm hsvg
  have hcont_u : Continuous (cocycleULim T A) := continuous_cocycleULim hA hM hA_norm hsvg
  have hinv : ∀ ω : Ω,
      LineInvariant (A ω) (cocycleSLim T A ω) (cocycleSLim T A (T ω)) ∧
      LineInvariant (A ω) (cocycleULim T A ω) (cocycleULim T A (T ω)) := fun ω ↦
    ⟨cocycleSLim_invariant hM hA_norm hsvg ω, cocycleULim_invariant hM hA_norm hsvg ω⟩
  have hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ ω : Ω, δ ≤ cp1Dist (cocycleULim T A ω) (cocycleSLim T A ω) := by
    by_cases hne_Ω : Nonempty Ω
    · let f : Ω → ℝ := fun ω ↦ cp1Dist (cocycleULim T A ω) (cocycleSLim T A ω)
      have hf_cont : Continuous f := continuous_cp1Dist.comp (hcont_u.prodMk hcont_s)
      obtain ⟨ω₀, _, hmin⟩ :=
        isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
      have hB₀ : IsBoundedSeq (cocycleOrbit T A ω₀) := by
        rw [isBoundedSeq_def]
        refine ⟨M + 1, by linarith, fun j ↦ ?_⟩
        rw [cocycleOrbit_def]
        exact lt_of_le_of_lt (hA_norm (homeoIter T j ω₀)) (by linarith)
      have hsvgfi₀ : HasSVGAndFI (cocycleOrbit T A ω₀) := by
        rw [hasSVGAndFI_def]
        exact ⟨C, μ, ε, hsvg.orbit ω₀, hfi.orbit ω₀⟩
      have hf_pos : 0 < f ω₀ := by
        dsimp [f]
        rw [cp1Dist_pos_iff, cocycleULim_def, cocycleSLim_def]
        exact uLim_ne_sLim_of_svg_fi hB₀ hsvgfi₀ 0
      exact ⟨f ω₀, hf_pos, fun ω ↦ hmin (Set.mem_univ ω)⟩
    · exact ⟨1, zero_lt_one, fun ω ↦ (hne_Ω ⟨ω⟩).elim⟩
  rcases hsep with ⟨δ, hδ, hsep_ω⟩
  obtain ⟨N, lam, hN, hlam, hunif⟩ := exists_domination_of_sep_and_svg hM hC hμ hδ
  rw [cocycleHasDominatedSplittingWith_def]
  refine ⟨⟨hcont_s, hcont_u⟩, hinv, N, hN, lam, hlam, fun ω u s hu hmu hs hms ↦ ?_⟩
  have hB_norm : ∀ j : ℤ, ‖cocycleOrbit T A ω j‖ ≤ M := fun j ↦ by
    rw [cocycleOrbit_def]
    exact hA_norm (homeoIter T j ω)
  have hB_sep : ∀ j : ℤ, δ ≤ cp1Dist (uLim (cocycleOrbit T A ω) j)
      (sLim (cocycleOrbit T A ω) j) := fun j ↦ by
    rw [← cocycleULim_homeoIter, ← cocycleSLim_homeoIter]
    exact hsep_ω (homeoIter T j ω)
  rw [cocycleULim_def] at hmu
  rw [cocycleSLim_def] at hms
  have hdom := hunif (cocycleOrbit T A ω) hB_norm (hsvg.orbit ω) hB_sep 0 u s hu hmu hs hms
  simpa [cocycleProd_def] using hdom

/-- "If" direction of Theorem `\label{t:domination=svg_fi:cocycles}` (Section 4.3, L998–1003):
every continuous cocycle $(T, A)$ over a compact space $\Omega$ satisfying (SVG) and (FI) admits
a dominated splitting. -/
theorem cocycleHasDominatedSplitting_of_svg_fi
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {T : Ω ≃ₜ Ω} {A : Ω → Mat2ℂ} (hA : Continuous A)
    (hsvgfi : CocycleHasSVGAndFI T A) :
    CocycleHasDominatedSplitting T A := by
  rw [cocycleHasDominatedSplitting_def]
  exact ⟨cocycleULim T A, cocycleSLim T A,
    cocycleHasDominatedSplittingWith_cocycleULim_cocycleSLim_of_svg_fi hA hsvgfi⟩

/-- Theorem `\label{t:domination=svg_fi:cocycles}` (Section 4.3, L992–1003): a continuous
$\mathrm{M}(2, \mathbb{C})$-cocycle $(T, A)$ over a compact space $\Omega$ has dominated
splitting if and only if it satisfies both (SVG) and (FI). -/
theorem cocycleHasDominatedSplitting_iff_svg_fi
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {T : Ω ≃ₜ Ω} {A : Ω → Mat2ℂ} (hA : Continuous A) :
    CocycleHasDominatedSplitting T A ↔ CocycleHasSVGAndFI T A :=
  ⟨cocycleHasSVGAndFI_of_dominatedSplitting hA, cocycleHasDominatedSplitting_of_svg_fi hA⟩

end MainCocycleResults

end Papers.arxiv_2501_15940
