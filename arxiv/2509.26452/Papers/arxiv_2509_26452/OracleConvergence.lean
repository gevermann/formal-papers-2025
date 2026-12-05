module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evren M. Turan, Stefano Moret, André Bardow, "ORACLE: A rigorous metric and method to explore all
near-optimal designs for energy systems", arXiv:2509.26452 (2025-11-19),
https://arxiv.org/abs/2509.26452. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2509_26452.ClosestFeasibleDual
public import Papers.arxiv_2509_26452.OuterApproxMGA

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2509_26452.ConvergenceMetric

/-!
# ORACLE Step 4 Refinement, Volume Reduction, and Finite-Step Convergence

Formalization of Section 3.1, Section 3.2.4 (`Step 4`), and Appendix B.3 (`Algorithm 1`,
`\label{alg: sandwich-alg}`, lines 330–345 and 547–570) of ORACLE:
1. Step 4 refinement operator `oracleStep4` expanding the inner polytope $\mathcal{I}$ with
   $z_f^*$ and intersecting the outer polyhedron $\mathcal{O}$ with the separating cut, together
   with invariant preservation $\mathcal{I}_k \subseteq \mathcal{Z} \subseteq \mathcal{O}_k$ and
   existence of valid ORACLE transitions in `PiLp p` ($1 \le p \le \infty$) and for LPs at
   $p = \infty$.
2. Strict open-ball cutoff (`disjoint_ball_dist_outerSet`): whenever $z_{\mathcal{O}}^* \notin
   \mathcal{Z}$, the open ball $B(z_{\mathcal{O}}^*, \mathrm{dist}(z_{\mathcal{O}}^*, z_f^*))$
   is strictly excluded from $\mathcal{O}_{k+1}$.
3. Strict Lebesgue volume decrease (`volume_outerSet_add_const_le`): when $\mathcal{Z}$ has
   nonempty interior and $\mathcal{O}_0$ is bounded, each infeasible iteration with
   $\mathrm{dist}(z_{\mathcal{O}}^*, z_f^*) \ge r_{\mathrm{cut}} > 0$ removes a uniform positive
   $n_z$-dimensional Lebesgue volume from $\mathcal{O}_k$.
4. Finite-step termination (`exists_oracle_iterate_gap_le_tol` and
   `exists_lp_oracle_iterate_gap_le_tol`): starting from any valid initial sandwich
   $(\mathcal{I}_0, \mathcal{O}_0)$ with $\mathcal{O}_0$ compact, ORACLE reaches
   $d_{\mathcal{I}\mathcal{O}} \le \mathrm{tol}$ in finitely many iterations for any
   $\mathrm{tol} > 0$, together with a concrete 2D benchmark step witness.

## Main declarations

- **Step 4 refinement and invariant preservation**:
  `Papers.«arxiv-2509.26452».oracleStep4`,
  `Papers.«arxiv-2509.26452».oracleStep4_invariant`,
  `Papers.«arxiv-2509.26452».exists_isOracleStep_piLp`,
  `Papers.«arxiv-2509.26452».exists_isOracleStep_linfty_lp`.
- **Open-ball exclusion and strict Lebesgue volume reduction**:
  `Papers.«arxiv-2509.26452».IsOracleStep.gap_pos`,
  `Papers.«arxiv-2509.26452».IsOracleStep.disjoint_ball_dist_outerSet`,
  `Papers.«arxiv-2509.26452».IsOracleStep.volume_outerSet_add_const_le`.
- **Finite-step convergence and benchmark step witness**:
  `Papers.«arxiv-2509.26452».exists_oracle_iterate_gap_le_tol`,
  `Papers.«arxiv-2509.26452».exists_lp_oracle_iterate_gap_le_tol`,
  `Papers.«arxiv-2509.26452».benchmarkEnergyLP_oracle_step_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.26452`, 2025-11-19):
- Section 3.1 & Section 3.2.4 (`Step 4`, lines 330–338): `oracleStep4`,
  `oracleStep4_invariant`, `IsOracleStep.disjoint_ball_dist_outerSet`,
  `IsOracleStep.volume_outerSet_add_const_le`.
- Appendix B.3 (`\label{alg: sandwich-alg}`, lines 547–570): `exists_isOracleStep_piLp`,
  `exists_isOracleStep_linfty_lp`, `exists_oracle_iterate_gap_le_tol`,
  `exists_lp_oracle_iterate_gap_le_tol`.
-/

@[expose] public section

open scoped Matrix ENNReal

namespace Papers.arxiv_2509_26452

/-! ### 1. Step 4 Refinement Operator and Invariant Preservation -/

section Step4Refinement

/-- Step 4 state update: inserts the closest feasible point `zF` into `st.innerPts` and
intersects `st.outerSet` with a valid halfspace cut `cut`. -/
noncomputable def oracleStep4 {n_z : ℕ} (p : ℝ≥0∞) (st : OracleIterate (n_z := n_z) p)
    (zF : PiLp p (fun _ : Fin n_z ↦ ℝ)) (cut : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))) :
    OracleIterate (n_z := n_z) p where
  innerPts := insert zF st.innerPts
  outerSet := st.outerSet ∩ cut

lemma oracleStep4_def {n_z : ℕ} (p : ℝ≥0∞) (st : OracleIterate (n_z := n_z) p)
    (zF : PiLp p (fun _ : Fin n_z ↦ ℝ)) (cut : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))) :
    oracleStep4 p st zF cut = ⟨insert zF st.innerPts, st.outerSet ∩ cut⟩ :=
  rfl

@[simp, grind =]
lemma oracleStep4_innerPts {n_z : ℕ} (p : ℝ≥0∞) (st : OracleIterate (n_z := n_z) p)
    (zF : PiLp p (fun _ : Fin n_z ↦ ℝ)) (cut : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))) :
    (oracleStep4 p st zF cut).innerPts = insert zF st.innerPts :=
  rfl

@[simp, grind =]
lemma oracleStep4_outerSet {n_z : ℕ} (p : ℝ≥0∞) (st : OracleIterate (n_z := n_z) p)
    (zF : PiLp p (fun _ : Fin n_z ↦ ℝ)) (cut : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))) :
    (oracleStep4 p st zF cut).outerSet = st.outerSet ∩ cut :=
  rfl

/-- **Sandwich invariant preservation for Step 4**: if `Z` is convex,
`st.innerSet ⊆ Z ⊆ st.outerSet`, `zF ∈ Z`, and `Z ⊆ cut`, then `(oracleStep4 p st zF cut)`
preserves `st'.innerSet ⊆ Z ⊆ st'.outerSet ⊆ st.outerSet` and expands
`st.innerSet ⊆ st'.innerSet`. -/
theorem oracleStep4_invariant {n_z : ℕ} {p : ℝ≥0∞}
    {Z : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))} (hZ_conv : Convex ℝ Z)
    {st : OracleIterate (n_z := n_z) p} (hIZ : st.innerSet ⊆ Z) (hZO : Z ⊆ st.outerSet)
    {zF : PiLp p (fun _ : Fin n_z ↦ ℝ)} (hzF : zF ∈ Z)
    {cut : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))} (hcut : Z ⊆ cut) :
    st.innerSet ⊆ (oracleStep4 p st zF cut).innerSet ∧
      (oracleStep4 p st zF cut).innerSet ⊆ Z ∧
      Z ⊆ (oracleStep4 p st zF cut).outerSet ∧
      (oracleStep4 p st zF cut).outerSet ⊆ st.outerSet := by
  refine ⟨?_, ?_, ?_, Set.inter_subset_left⟩
  · exact convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert zF st.innerPts))
  · rw [OracleIterate.innerSet_def, oracleStep4_innerPts, Finset.coe_insert]
    refine convexHull_min (Set.insert_subset hzF ?_) hZ_conv
    rw [OracleIterate.innerSet_def] at hIZ
    exact (subset_convexHull ℝ (st.innerPts : Set (PiLp p (fun _ : Fin n_z ↦ ℝ)))).trans hIZ
  · rw [oracleStep4_outerSet]
    exact Set.subset_inter hZO hcut

/-- **Existence of a valid ORACLE refinement step in `PiLp p` (`1 ≤ p ≤ ∞`)**: for any nonempty
compact convex target `Z`, compact outer set `st.outerSet` with `st.innerSet.Nonempty`,
`st.innerSet ⊆ Z ⊆ st.outerSet`, and `tol < st.gap`, there exist `(st', zO, zF)` satisfying
`IsOracleStep (q := q) Z tol st st' zO zF` and preserving compactness, convexity, and the sandwich
invariant. -/
theorem exists_isOracleStep_piLp {n_z : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q]
    {Z : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))}
    (hZ_ne : Z.Nonempty) (hZ_comp : IsCompact Z) (hZ_conv : Convex ℝ Z)
    {tol : ℝ} {st : OracleIterate (n_z := n_z) p}
    (hI_ne : st.innerSet.Nonempty) (hIZ : st.innerSet ⊆ Z) (hZO : Z ⊆ st.outerSet)
    (hO_comp : IsCompact st.outerSet) (hgap : tol < st.gap) :
    ∃ (st' : OracleIterate (n_z := n_z) p) (zO zF : PiLp p (fun _ : Fin n_z ↦ ℝ)),
      IsOracleStep (q := q) Z tol st st' zO zF ∧
      st'.innerSet ⊆ Z ∧
      Z ⊆ st'.outerSet ∧
      st'.outerSet ⊆ st.outerSet ∧
      IsCompact st'.outerSet ∧
      (Convex ℝ st.outerSet → Convex ℝ st'.outerSet) := by
  have hO_ne : st.outerSet.Nonempty := hZ_ne.mono hZO
  obtain ⟨zO, hzO_mem, hzO_gap⟩ := exists_mem_infDist_eq_maxMinDist hO_comp hO_ne hI_ne
  obtain ⟨zF, hzF_mem, hzF_dist⟩ := hZ_comp.exists_infDist_eq_dist hZ_ne zO
  have hzF_closest : ∀ z ∈ Z, dist zO zF ≤ dist zO z := by
    intro z hz
    rw [← hzF_dist]
    exact Metric.infDist_le_dist_of_mem hz
  by_cases hzO_in : zO ∈ Z
  · let st' : OracleIterate (n_z := n_z) p := oracleStep4 p st zF Set.univ
    have hst'_outer : st'.outerSet = st.outerSet := Set.inter_univ _
    have hinv := oracleStep4_invariant hZ_conv hIZ hZO hzF_mem (Set.subset_univ Z)
    refine ⟨st', zO, zF, ?_, hinv.2.1, hinv.2.2.1, hinv.2.2.2,
      hst'_outer ▸ hO_comp, fun hc ↦ hst'_outer ▸ hc⟩
    rw [isOracleStep_iff]
    exact ⟨hgap, hzO_mem, hzO_gap, hzF_mem, hzF_closest, rfl, hinv.2.2.1, hinv.2.2.2,
      fun _ ↦ hst'_outer, fun hnot ↦ absurd hzO_in hnot⟩
  · obtain ⟨mu, hmu_norm, hmu_Z, hmu_attain⟩ :=
      exists_separating_cut_piLp (q := q) hZ_ne hZ_conv hzO_in hzF_mem hzF_closest
    let cut : Set (PiLp p (fun _ : Fin n_z ↦ ℝ)) := {z | ∑ j, mu j * (z j - zF j) ≤ 0}
    let st' : OracleIterate (n_z := n_z) p := oracleStep4 p st zF cut
    have hcut_sub : Z ⊆ cut := by
      intro z hz
      rw [Set.mem_ofPred_eq]
      have h1 : ∑ j, mu j * z j ≤ ∑ j, mu j * zF j := hmu_Z z hz
      have h2 : ∑ j, mu j * (z j - zF j) = ∑ j, mu j * z j - ∑ j, mu j * zF j := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    have hinv := oracleStep4_invariant hZ_conv hIZ hZO hzF_mem hcut_sub
    have hcut_closed : IsClosed cut := by
      have hcont : Continuous (fun z : PiLp p (fun _ : Fin n_z ↦ ℝ) ↦
          ∑ j : Fin n_z, mu j * (z j - zF j)) := by
        fun_prop
      exact isClosed_le hcont continuous_const
    have hcut_conv : Convex ℝ cut := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      rw [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
      have hlin : ∑ j : Fin n_z, mu j * ((a • z₁ + b • z₂) j - zF j) =
          a * (∑ j : Fin n_z, mu j * (z₁ j - zF j)) +
            b * (∑ j : Fin n_z, mu j * (z₂ j - zF j)) := by
        have hab1 : ∀ j, (a • z₁ + b • z₂) j - zF j =
            a * (z₁ j - zF j) + b * (z₂ j - zF j) := by
          intro j
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          calc
            a * z₁ j + b * z₂ j - zF j = a * z₁ j + b * z₂ j - (a + b) * zF j := by
              rw [hab, one_mul]
            _ = a * (z₁ j - zF j) + b * (z₂ j - zF j) := by ring
        simp only [hab1, mul_add, Finset.sum_add_distrib, mul_left_comm (mu.ofLp _),
          ← Finset.mul_sum]
      rw [hlin]
      nlinarith
    refine ⟨st', zO, zF, ?_, hinv.2.1, hinv.2.2.1, hinv.2.2.2,
      hO_comp.inter_right hcut_closed, fun hc ↦ hc.inter hcut_conv⟩
    rw [isOracleStep_iff]
    exact ⟨hgap, hzO_mem, hzO_gap, hzF_mem, hzF_closest, rfl, hinv.2.2.1, hinv.2.2.2,
      fun hin ↦ absurd hin hzO_in, fun _ ↦ ⟨mu, hmu_norm, hmu_Z, hmu_attain, le_rfl⟩⟩

/-- **Existence of an LP-dual ORACLE step (`p = ∞`, `q = 1`)**: in positive dimension
`[NeZero n_z]`, for `Z = WithLp.toLp ⊤ '' P.projectedNearOptimalSet S vStar ε` nonempty and
compact, every sandwich iterate `st` with `tol < st.gap` admits an `IsOracleStep` transition
whose separating cut is constructed directly by the Step 3 LP dual
(`exists_separating_cut_from_closestFeasibleLP`). -/
theorem exists_isOracleStep_linfty_lp {n_x n_i n_e n_z : ℕ} [NeZero n_z]
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    (vStar ε : ℝ)
    (hZ_ne : (P.projectedNearOptimalSet S vStar ε).Nonempty)
    (hZ_comp : IsCompact (P.projectedNearOptimalSet S vStar ε))
    {tol : ℝ} {st : OracleIterate (n_z := n_z) ⊤}
    (hI_ne : st.innerSet.Nonempty)
    (hIZ : st.innerSet ⊆ WithLp.toLp ⊤ '' P.projectedNearOptimalSet S vStar ε)
    (hZO : WithLp.toLp ⊤ '' P.projectedNearOptimalSet S vStar ε ⊆ st.outerSet)
    (hO_comp : IsCompact st.outerSet) (hgap : tol < st.gap) :
    ∃ (st' : OracleIterate (n_z := n_z) ⊤) (zO zF : PiLp ⊤ (fun _ : Fin n_z ↦ ℝ)),
      IsOracleStep (q := 1) (WithLp.toLp ⊤ '' P.projectedNearOptimalSet S vStar ε) tol
        st st' zO zF ∧
      st'.innerSet ⊆ WithLp.toLp ⊤ '' P.projectedNearOptimalSet S vStar ε ∧
      WithLp.toLp ⊤ '' P.projectedNearOptimalSet S vStar ε ⊆ st'.outerSet ∧
      st'.outerSet ⊆ st.outerSet ∧
      IsCompact st'.outerSet ∧
      (Convex ℝ st.outerSet → Convex ℝ st'.outerSet) := by
  let ZLp : Set (PiLp ⊤ (fun _ : Fin n_z ↦ ℝ)) :=
    WithLp.toLp ⊤ '' P.projectedNearOptimalSet S vStar ε
  have hZLp_ne : ZLp.Nonempty := hZ_ne.image _
  have hZLp_comp : IsCompact ZLp := hZ_comp.image (PiLp.continuous_toLp ⊤ _)
  have hZLp_conv : Convex ℝ ZLp :=
    (P.convex_projectedNearOptimalSet S vStar ε).linear_image
      (WithLp.linearEquiv ⊤ ℝ (Fin n_z → ℝ)).symm.toLinearMap
  have hO_ne : st.outerSet.Nonempty := hZLp_ne.mono hZO
  obtain ⟨zO, hzO_mem, hzO_gap⟩ := exists_mem_infDist_eq_maxMinDist hO_comp hO_ne hI_ne
  by_cases hzO_in : WithLp.ofLp zO ∈ P.projectedNearOptimalSet S vStar ε
  · have hzO_ZLp : zO ∈ ZLp := ⟨WithLp.ofLp zO, hzO_in, rfl⟩
    let st' : OracleIterate (n_z := n_z) ⊤ := oracleStep4 ⊤ st zO Set.univ
    have hst'_outer : st'.outerSet = st.outerSet := Set.inter_univ _
    have hinv := oracleStep4_invariant hZLp_conv hIZ hZO hzO_ZLp (Set.subset_univ ZLp)
    refine ⟨st', zO, zO, ?_, hinv.2.1, hinv.2.2.1, hinv.2.2.2,
      hst'_outer ▸ hO_comp, fun hc ↦ hst'_outer ▸ hc⟩
    rw [isOracleStep_iff]
    exact ⟨hgap, hzO_mem, hzO_gap, hzO_ZLp, fun z _ ↦ by simp, rfl, hinv.2.2.1, hinv.2.2.2,
      fun _ ↦ hst'_outer, fun hnot ↦ absurd hzO_ZLp hnot⟩
  · obtain ⟨zF0, mu, hzF0_mem, hzF0_closest, hmu_norm, hmu_Z, hmu_attain⟩ :=
      exists_separating_cut_from_closestFeasibleLP P S vStar ε (WithLp.ofLp zO)
        hZ_ne hZ_comp hzO_in
    let zF : PiLp ⊤ (fun _ : Fin n_z ↦ ℝ) := WithLp.toLp ⊤ zF0
    have hzF_ZLp : zF ∈ ZLp := ⟨zF0, hzF0_mem, rfl⟩
    have hzO_not_ZLp : zO ∉ ZLp := by
      rintro ⟨z, hz, rfl⟩
      exact hzO_in hz
    let cut : Set (PiLp ⊤ (fun _ : Fin n_z ↦ ℝ)) := {z | ∑ j, mu j * (z j - zF j) ≤ 0}
    let st' : OracleIterate (n_z := n_z) ⊤ := oracleStep4 ⊤ st zF cut
    have hcut_sub : ZLp ⊆ cut := by
      rintro _ ⟨z, hz, rfl⟩
      rw [Set.mem_ofPred_eq]
      have h1 : ∑ j, mu j * z j ≤ ∑ j, mu j * zF0 j := hmu_Z z hz
      have h2 : ∑ j, mu j * (z j - zF0 j) = ∑ j, mu j * z j - ∑ j, mu j * zF0 j := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    have hinv := oracleStep4_invariant hZLp_conv hIZ hZO hzF_ZLp hcut_sub
    have hcut_closed : IsClosed cut := by
      have hcont : Continuous (fun z : PiLp ⊤ (fun _ : Fin n_z ↦ ℝ) ↦
          ∑ j : Fin n_z, mu j * (z j - zF j)) := by
        fun_prop
      exact isClosed_le hcont continuous_const
    have hcut_conv : Convex ℝ cut := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      rw [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
      have hlin : ∑ j : Fin n_z, mu j * ((a • z₁ + b • z₂) j - zF j) =
          a * (∑ j : Fin n_z, mu j * (z₁ j - zF j)) +
            b * (∑ j : Fin n_z, mu j * (z₂ j - zF j)) := by
        have hab1 : ∀ j, (a • z₁ + b • z₂) j - zF j =
            a * (z₁ j - zF j) + b * (z₂ j - zF j) := by
          intro j
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          calc
            a * z₁ j + b * z₂ j - zF j = a * z₁ j + b * z₂ j - (a + b) * zF j := by
              rw [hab, one_mul]
            _ = a * (z₁ j - zF j) + b * (z₂ j - zF j) := by ring
        simp only [hab1, mul_add, Finset.sum_add_distrib, mul_left_comm (mu.ofLp _),
          ← Finset.mul_sum]
      rw [hlin]
      nlinarith
    refine ⟨st', zO, zF, ?_, hinv.2.1, hinv.2.2.1, hinv.2.2.2,
      hO_comp.inter_right hcut_closed, fun hc ↦ hc.inter hcut_conv⟩
    rw [isOracleStep_iff]
    refine ⟨hgap, hzO_mem, hzO_gap, hzF_ZLp, ?_, rfl, hinv.2.2.1, hinv.2.2.2,
      fun hin ↦ absurd hin hzO_not_ZLp, fun _ ↦ ⟨mu, hmu_norm, ?_, hmu_attain, le_rfl⟩⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hzF0_closest z hz
    · rintro _ ⟨z, hz, rfl⟩
      exact hmu_Z z hz

end Step4Refinement

/-! ### 2. Open-Ball Exclusion and Strict Lebesgue Volume Decrease -/

section BallExclusionAndVolume

namespace IsOracleStep

/-- Any ORACLE step with `0 ≤ tol` has strictly positive gap `0 < st.gap`. -/
theorem gap_pos {n_z : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    {Z : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))} {tol : ℝ}
    {st st' : OracleIterate (n_z := n_z) p} {zO zF : PiLp p (fun _ : Fin n_z ↦ ℝ)}
    (h : IsOracleStep (q := q) Z tol st st' zO zF) (htol : 0 ≤ tol) :
    0 < st.gap :=
  htol.trans_lt h.tol_lt

/-- **Open-ball cutoff (`Section 3.2.4`)**: whenever `zO ∉ Z` and `[ENNReal.HolderConjugate p q]`,
the separating cut excludes the entire open ball `Metric.ball zO (dist zO zF)` from
`st'.outerSet`. -/
theorem disjoint_ball_dist_outerSet {n_z : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q]
    {Z : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))} {tol : ℝ}
    {st st' : OracleIterate (n_z := n_z) p} {zO zF : PiLp p (fun _ : Fin n_z ↦ ℝ)}
    (h : IsOracleStep (q := q) Z tol st st' zO zF) (hzO : zO ∉ Z) :
    Disjoint (Metric.ball zO (dist zO zF)) st'.outerSet := by
  obtain ⟨mu, hmu_norm, _, hmu_attain, houter_sub⟩ := h.exists_dualCut_of_notMem hzO
  rw [Set.disjoint_left]
  intro z hz_ball hz_outer
  have hcut_le : ∑ j : Fin n_z, mu j * (z j - zF j) ≤ 0 := (houter_sub hz_outer).2
  have hdiff : ∑ j : Fin n_z, mu j * (z j - zF j) =
      ∑ j : Fin n_z, mu j * (zO j - zF j) + ∑ j : Fin n_z, mu j * (z j - zO j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hholder : |∑ j : Fin n_z, mu j * (z j - zO j)| ≤ ‖mu‖ * ‖z - zO‖ :=
    abs_sum_mul_le_piLp_norm_mul mu (z - zO)
  have hdist_lt : ‖z - zO‖ < dist zO zF := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hz_ball
  have hbound : ∑ j : Fin n_z, mu j * (z j - zO j) > -dist zO zF := by
    have hneg : -(‖mu‖ * ‖z - zO‖) ≤ ∑ j : Fin n_z, mu j * (z j - zO j) :=
      (abs_le.mp hholder).1
    have hmul : ‖mu‖ * ‖z - zO‖ ≤ 1 * ‖z - zO‖ :=
      mul_le_mul_of_nonneg_right hmu_norm (norm_nonneg _)
    linarith
  linarith

/-- **Strict $n_z$-dimensional Lebesgue volume reduction (`Section 3.2.4`, line 335)**: when
`zO ∉ Z` with `dist zO zF ≥ rCut > 0`, `st.outerSet` and `st'.outerSet` are convex,
`Z ⊆ st.outerSet`, `st.outerSet ⊆ Metric.closedBall zInt R`, and `Metric.ball zInt r0 ⊆ Z`
(`0 < r0`), each ORACLE cut removes at least the uniform positive volume
`ENNReal.ofReal (θ ^ n_z) * volume (WithLp.ofLp '' Metric.ball zInt r0)` where
`θ = min (1 / 2) (rCut / (2 * (R + r0)))`. -/
theorem volume_outerSet_add_const_le {n_z : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q]
    {Z : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))} {tol rCut : ℝ}
    {st st' : OracleIterate (n_z := n_z) p} {zO zF : PiLp p (fun _ : Fin n_z ↦ ℝ)}
    (h : IsOracleStep (q := q) Z tol st st' zO zF) (hzO : zO ∉ Z)
    (hrCut_pos : 0 < rCut) (hrCut_le : rCut ≤ dist zO zF)
    (hO_conv : Convex ℝ st.outerSet) (hO'_conv : Convex ℝ st'.outerSet)
    (hZO : Z ⊆ st.outerSet)
    {zInt : PiLp p (fun _ : Fin n_z ↦ ℝ)} {R r0 : ℝ} (hR : 0 ≤ R) (hr0 : 0 < r0)
    (hO_bdd : st.outerSet ⊆ Metric.closedBall zInt R)
    (hZ_int : Metric.ball zInt r0 ⊆ Z) :
    let θ : ℝ := min (1 / 2) (rCut / (2 * (R + r0)))
    let B0 : Set (Fin n_z → ℝ) := WithLp.ofLp '' Metric.ball zInt r0
    MeasureTheory.volume (WithLp.ofLp '' st'.outerSet) +
        ENNReal.ofReal (θ ^ n_z) * MeasureTheory.volume B0 ≤
      MeasureTheory.volume (WithLp.ofLp '' st.outerSet) := by
  intro θ B0
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hrCut_pos (by positivity))
  have hθ_lt_one : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let hLp : PiLp p (fun _ : Fin n_z ↦ ℝ) ≃ₗ[ℝ] (Fin n_z → ℝ) :=
    WithLp.linearEquiv p ℝ (Fin n_z → ℝ)
  let zO0 : Fin n_z → ℝ := WithLp.ofLp zO
  let K : Set (Fin n_z → ℝ) := AffineMap.homothety zO0 θ '' B0
  have hK_sub_O : K ⊆ WithLp.ofLp '' st.outerSet := by
    rintro _ ⟨_, ⟨y, hy_ball, rfl⟩, rfl⟩
    let w : PiLp p (fun _ : Fin n_z ↦ ℝ) := (1 - θ) • zO + θ • y
    have hw_mem : w ∈ st.outerSet :=
      hO_conv h.zO_mem (hZO (hZ_int hy_ball)) (by linarith) hθ_pos.le (by ring)
    refine ⟨w, hw_mem, ?_⟩
    ext j
    simp only [AffineMap.homothety_apply, zO0, w, vsub_eq_sub, vadd_eq_add,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hK_disj_O' : Disjoint K (WithLp.ofLp '' st'.outerSet) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨y, hy_ball, rfl⟩, rfl⟩ ⟨z', hz', hEq⟩
    let w : PiLp p (fun _ : Fin n_z ↦ ℝ) := (1 - θ) • zO + θ • y
    have hw_eq : w = z' := by
      ext j
      have hj := congrFun hEq j
      simp only [AffineMap.homothety_apply, zO0, w, vsub_eq_sub, vadd_eq_add,
        WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at hj ⊢
      linarith
    have hw_ball : w ∈ Metric.ball zO (dist zO zF) := by
      rw [Metric.mem_ball]
      have hdiff : w - zO = θ • (y - zO) := by
        ext j
        simp only [w, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hy_zO : dist y zO < r0 + R := by
        calc
          dist y zO ≤ dist y zInt + dist zInt zO := dist_triangle y zInt zO
          _ < r0 + R := by
                have h1 : dist y zInt < r0 := Metric.mem_ball.mp hy_ball
                have h2 : dist zO zInt ≤ R := Metric.mem_closedBall.mp (hO_bdd h.zO_mem)
                rw [dist_comm] at h2
                linarith
      have hθ_le : θ ≤ rCut / (2 * (R + r0)) := min_le_right _ _
      have hpos2 : 0 < 2 * (R + r0) := by linarith
      have hmul : θ * (R + r0) ≤ rCut / 2 := by
        have h1 : θ * (2 * (R + r0)) ≤ rCut := (le_div_iff₀ hpos2).mp hθ_le
        linarith
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hθ_pos.le, ← dist_eq_norm]
      nlinarith
    exact Set.disjoint_left.mp (h.disjoint_ball_dist_outerSet hzO) hw_ball (hw_eq ▸ hz')
  have hO'_sub : WithLp.ofLp '' st'.outerSet ⊆ WithLp.ofLp '' st.outerSet :=
    Set.image_mono h.outerSet_subset
  have hO'_meas :
      MeasureTheory.NullMeasurableSet (WithLp.ofLp '' st'.outerSet) MeasureTheory.volume :=
    Convex.nullMeasurableSet (μ := MeasureTheory.volume) (hO'_conv.linear_image hLp.toLinearMap)
  have hK_meas : MeasureTheory.NullMeasurableSet K MeasureTheory.volume := by
    have hB0_conv : Convex ℝ B0 :=
      (convex_ball zInt r0).linear_image hLp.toLinearMap
    exact Convex.nullMeasurableSet (μ := MeasureTheory.volume)
      (hB0_conv.affine_image (AffineMap.homothety zO0 θ))
  have hK_vol : MeasureTheory.volume K =
      ENNReal.ofReal (θ ^ n_z) * MeasureTheory.volume B0 := by
    dsimp [K]
    rw [MeasureTheory.Measure.addHaar_image_homothety, Module.finrank_fin_fun,
      abs_of_pos (pow_pos hθ_pos n_z)]
  calc
    MeasureTheory.volume (WithLp.ofLp '' st'.outerSet) +
        ENNReal.ofReal (θ ^ n_z) * MeasureTheory.volume B0
        = MeasureTheory.volume (WithLp.ofLp '' st'.outerSet) + MeasureTheory.volume K := by
          rw [hK_vol]
    _ = MeasureTheory.volume ((WithLp.ofLp '' st'.outerSet) ∪ K) :=
          (MeasureTheory.measure_union₀ hK_meas hK_disj_O'.symm.aedisjoint).symm
    _ ≤ MeasureTheory.volume (WithLp.ofLp '' st.outerSet) :=
          MeasureTheory.measure_mono (Set.union_subset hO'_sub hK_sub_O)

end IsOracleStep

end BallExclusionAndVolume

/-! ### 3. Finite-Step Convergence of ORACLE (Section 3.1 & Appendix B.3) -/

section FiniteStepConvergence

private lemma innerPts_subset_of_fin_chain {n_z : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    {Z : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))} {tol : ℝ} {M : ℕ}
    {st : Fin (M + 1) → OracleIterate (n_z := n_z) p}
    {zO zF : Fin M → PiLp p (fun _ : Fin n_z ↦ ℝ)}
    (hstep : ∀ k : Fin M,
      IsOracleStep (q := q) Z tol (st k.castSucc) (st k.succ) (zO k) (zF k)) :
    ∀ {k j : ℕ} (hk : k ≤ M) (hj : j ≤ M), k ≤ j →
      (st ⟨k, Nat.lt_succ_of_le hk⟩).innerPts ⊆ (st ⟨j, Nat.lt_succ_of_le hj⟩).innerPts := by
  intro k j hk hj hkj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  induction d with
  | zero =>
    have hidx : (⟨k + 0, Nat.lt_succ_of_le hj⟩ : Fin (M + 1)) = ⟨k, Nat.lt_succ_of_le hk⟩ := by
      ext
      simp
    rw [hidx]
  | succ d ih =>
    have hkd : k + d ≤ M := Nat.le_of_succ_le hj
    have hkd_lt : k + d < M := Nat.lt_of_succ_le hj
    intro x hx
    have hx' := ih hkd (Nat.le_add_right k d) hx
    have hstep_d := (hstep ⟨k + d, hkd_lt⟩).innerPts_eq
    have hcast : (⟨k + d, hkd_lt⟩ : Fin M).castSucc = ⟨k + d, Nat.lt_succ_of_le hkd⟩ := rfl
    have hsucc : (⟨k + d, hkd_lt⟩ : Fin M).succ = ⟨k + d + 1, Nat.lt_succ_of_le hj⟩ := rfl
    change x ∈ (st ⟨k + d + 1, Nat.lt_succ_of_le hj⟩).innerPts
    rw [← hsucc, hstep_d, hcast]
    exact Finset.mem_insert_of_mem hx'

private lemma outerSet_subset_of_fin_chain {n_z : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    {Z : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))} {tol : ℝ} {M : ℕ}
    {st : Fin (M + 1) → OracleIterate (n_z := n_z) p}
    {zO zF : Fin M → PiLp p (fun _ : Fin n_z ↦ ℝ)}
    (hstep : ∀ k : Fin M,
      IsOracleStep (q := q) Z tol (st k.castSucc) (st k.succ) (zO k) (zF k)) :
    ∀ {k j : ℕ} (hk : k ≤ M) (hj : j ≤ M), k ≤ j →
      (st ⟨j, Nat.lt_succ_of_le hj⟩).outerSet ⊆ (st ⟨k, Nat.lt_succ_of_le hk⟩).outerSet := by
  intro k j hk hj hkj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  induction d with
  | zero =>
    have hidx : (⟨k + 0, Nat.lt_succ_of_le hj⟩ : Fin (M + 1)) = ⟨k, Nat.lt_succ_of_le hk⟩ := by
      ext
      simp
    rw [hidx]
  | succ d ih =>
    have hkd : k + d ≤ M := Nat.le_of_succ_le hj
    have hkd_lt : k + d < M := Nat.lt_of_succ_le hj
    have hstep_d := (hstep ⟨k + d, hkd_lt⟩).outerSet_subset
    have hcast : (⟨k + d, hkd_lt⟩ : Fin M).castSucc = ⟨k + d, Nat.lt_succ_of_le hkd⟩ := rfl
    have hsucc : (⟨k + d, hkd_lt⟩ : Fin M).succ = ⟨k + d + 1, Nat.lt_succ_of_le hj⟩ := rfl
    change (st ⟨k + d + 1, Nat.lt_succ_of_le hj⟩).outerSet ⊆ (st ⟨k, Nat.lt_succ_of_le hk⟩).outerSet
    rw [← hsucc]
    exact hstep_d.trans (hcast ▸ ih hkd (Nat.le_add_right k d))

private lemma pairwise_half_tol_lt_dist_fin {n_z : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q]
    {Z : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))} {tol : ℝ} (htol : 0 < tol) {M : ℕ}
    {st : Fin (M + 1) → OracleIterate (n_z := n_z) p}
    {zO zF : Fin M → PiLp p (fun _ : Fin n_z ↦ ℝ)}
    (hstep : ∀ k : Fin M,
      IsOracleStep (q := q) Z tol (st k.castSucc) (st k.succ) (zO k) (zF k))
    {k j : Fin M} (hkj : k < j) :
    tol / 2 < dist (zO j) (zO k) := by
  have hzF_mem : zF k ∈ (st j.castSucc).innerSet := by
    have hmem_k1 : zF k ∈ (st k.succ).innerPts := by
      rw [(hstep k).innerPts_eq]
      exact Finset.mem_insert_self _ _
    have hmem_j : zF k ∈ (st j.castSucc).innerPts :=
      innerPts_subset_of_fin_chain hstep (Nat.succ_le_of_lt k.2) (Nat.le_of_lt j.2)
        (Nat.succ_le_of_lt hkj) hmem_k1
    exact subset_convexHull ℝ _ hmem_j
  have hgap_le : tol < dist (zO j) (zF k) := by
    calc
      tol < (st j.castSucc).gap := (hstep j).tol_lt
      _ = Metric.infDist (zO j) (st j.castSucc).innerSet := ((hstep j).infDist_eq).symm
      _ ≤ dist (zO j) (zF k) := Metric.infDist_le_dist_of_mem hzF_mem
  have htri : dist (zO j) (zF k) ≤ dist (zO j) (zO k) + dist (zO k) (zF k) :=
    dist_triangle (zO j) (zO k) (zF k)
  by_cases hzOk : zO k ∈ Z
  · have hd0 : dist (zO k) (zF k) ≤ 0 := by
      calc
        dist (zO k) (zF k) ≤ dist (zO k) (zO k) := (hstep k).dist_le hzOk
        _ = 0 := dist_self _
    linarith
  · have hzOj_outer : zO j ∈ (st k.succ).outerSet :=
      outerSet_subset_of_fin_chain hstep (Nat.succ_le_of_lt k.2) (Nat.le_of_lt j.2)
        (Nat.succ_le_of_lt hkj) (hstep j).zO_mem
    have hnot_ball : zO j ∉ Metric.ball (zO k) (dist (zO k) (zF k)) :=
      Set.disjoint_right.mp ((hstep k).disjoint_ball_dist_outerSet hzOk) hzOj_outer
    rw [Metric.mem_ball, not_lt] at hnot_ball
    linarith

/-- **Finite-step convergence of ORACLE (`Section 3.1` & `Appendix B.3`, Algorithm 1)**:
for any nonempty compact convex target `Z ⊆ PiLp p (Fin n_z → ℝ)` (`1 ≤ p ≤ ∞`), any initial
sandwich `st0` with `st0.innerSet.Nonempty`, `st0.innerSet ⊆ Z ⊆ st0.outerSet`, and `st0.outerSet`
compact, and any tolerance `0 < tol`, there exists a finite iteration `N : ℕ` and an ORACLE
execution trace `st : Fin (N + 1) → OracleIterate p` starting at `st 0 = st0`, preserving the
sandwich invariant `(st k).innerSet ⊆ Z ⊆ (st k).outerSet` at every step, and terminating with
`(st ⟨N, ...⟩).gap ≤ tol`. -/
theorem exists_oracle_iterate_gap_le_tol {n_z : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q]
    {Z : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))}
    (hZ_ne : Z.Nonempty) (hZ_comp : IsCompact Z) (hZ_conv : Convex ℝ Z)
    {st0 : OracleIterate (n_z := n_z) p}
    (hI0_ne : st0.innerSet.Nonempty) (hI0Z : st0.innerSet ⊆ Z) (hZO0 : Z ⊆ st0.outerSet)
    (hO0_comp : IsCompact st0.outerSet)
    {tol : ℝ} (htol : 0 < tol) :
    ∃ (N : ℕ) (st : Fin (N + 1) → OracleIterate (n_z := n_z) p)
      (zO zF : Fin N → PiLp p (fun _ : Fin n_z ↦ ℝ)),
      st 0 = st0 ∧
      (∀ k : Fin N,
        IsOracleStep (q := q) Z tol (st k.castSucc) (st k.succ) (zO k) (zF k)) ∧
      (∀ k : Fin (N + 1), (st k).innerSet ⊆ Z ∧ Z ⊆ (st k).outerSet) ∧
      (st ⟨N, Nat.lt_succ_self N⟩).gap ≤ tol := by
  classical
  let r : ℝ := tol / 4
  have hr : 0 < r := by
    dsimp [r]
    linarith
  let S0 : Set (Fin n_z → ℝ) :=
    WithLp.ofLp '' Metric.ball (0 : PiLp p (fun _ : Fin n_z ↦ ℝ)) r
  have hS0_convex : Convex ℝ S0 :=
    (convex_ball (0 : PiLp p (fun _ : Fin n_z ↦ ℝ)) r).linear_image
      (WithLp.linearEquiv p ℝ (Fin n_z → ℝ)).toLinearMap
  have hS0_meas : MeasureTheory.NullMeasurableSet S0 MeasureTheory.volume :=
    Convex.nullMeasurableSet (μ := MeasureTheory.volume) hS0_convex
  have hS0_pos : 0 < MeasureTheory.volume S0 := by
    let δ : ℝ := r / ((n_z : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    let box : Set (Fin n_z → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (-δ) δ
    have hbox_sub : box ⊆ S0 := by
      intro x hx
      refine ⟨WithLp.toLp p x, ?_, rfl⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hsing : ∀ j : Fin n_z,
          ‖(PiLp.single p j (x j) : PiLp p (fun _ : Fin n_z ↦ ℝ))‖ = ‖x j‖ :=
        fun j ↦ PiLp.norm_single p (β := fun _ : Fin n_z ↦ ℝ) j (x j)
      have h1 : ‖WithLp.toLp p x‖ ≤ ∑ j : Fin n_z, ‖(x j : ℝ)‖ := by
        calc
          ‖WithLp.toLp p x‖ = ‖∑ j : Fin n_z, PiLp.single p j (x j)‖ := by
            congr 1
            ext j
            simp
          _ ≤ ∑ j : Fin n_z, ‖(PiLp.single p j (x j) : PiLp p (fun _ : Fin n_z ↦ ℝ))‖ :=
                norm_sum_le Finset.univ
                  (fun j ↦ (PiLp.single p j (x j) : PiLp p (fun _ : Fin n_z ↦ ℝ)))
          _ = ∑ j : Fin n_z, ‖x j‖ :=
                Finset.sum_congr rfl fun j _ ↦ hsing j
      have h2 : ∑ j : Fin n_z, ‖x j‖ ≤ (n_z : ℝ) * δ := by
        calc
          ∑ j : Fin n_z, ‖x j‖ ≤ ∑ _j : Fin n_z, δ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hj := hx j (Set.mem_univ j)
            rw [Set.mem_Ioo] at hj
            rw [Real.norm_eq_abs, abs_le]
            constructor <;> linarith
          _ = (n_z : ℝ) * δ := by simp
      have h3 : (n_z : ℝ) * δ < r := by
        dsimp [δ]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    have hbox_pos : 0 < MeasureTheory.volume box := by
      dsimp [box]
      rw [MeasureTheory.volume_pi_pi, Real.volume_Ioo, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by linarith)) n_z
    exact hbox_pos.trans_le (MeasureTheory.measure_mono hbox_sub)
  have hofLp_bdd : ∀ s : Set (PiLp p (fun _ : Fin n_z ↦ ℝ)),
      Bornology.IsBounded s → Bornology.IsBounded (WithLp.ofLp '' s) := by
    intro s hs
    obtain ⟨R, hR⟩ := hs.subset_closedBall (0 : PiLp p (fun _ : Fin n_z ↦ ℝ))
    refine (Metric.isBounded_closedBall (x := (0 : Fin n_z → ℝ)) (r := max R 0)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
    intro j
    have hxR : ‖x‖ ≤ R := by simpa [dist_zero_right] using Metric.mem_closedBall.mp (hR hx)
    exact (PiLp.norm_apply_le x j).trans (hxR.trans (le_max_left R 0))
  let Benv : Set (Fin n_z → ℝ) := WithLp.ofLp '' Metric.thickening r st0.outerSet
  have hBenv_lt_top : MeasureTheory.volume Benv < ⊤ :=
    (hofLp_bdd _ (hO0_comp.isBounded.thickening (δ := r))).measure_lt_top
  have hS0_ne_top : MeasureTheory.volume S0 ≠ ⊤ :=
    (hofLp_bdd _ Metric.isBounded_ball).measure_lt_top.ne
  let M : ℕ := Nat.floor ((MeasureTheory.volume Benv).toReal / (MeasureTheory.volume S0).toReal) + 1
  by_contra hno_term
  -- By induction on `m ≤ M`, construct an m-step trace whose states all have `tol < gap`
  have hex_prefix : ∀ m : ℕ, m ≤ M →
      ∃ (st : Fin (m + 1) → OracleIterate (n_z := n_z) p)
        (zO zF : Fin m → PiLp p (fun _ : Fin n_z ↦ ℝ)),
        st 0 = st0 ∧
        (∀ k : Fin m,
          IsOracleStep (q := q) Z tol (st k.castSucc) (st k.succ) (zO k) (zF k)) ∧
        (∀ k : Fin (m + 1),
          (st k).innerSet.Nonempty ∧ (st k).innerSet ⊆ Z ∧ Z ⊆ (st k).outerSet ∧
          IsCompact (st k).outerSet ∧ tol < (st k).gap) := by
    intro m hmM
    induction m with
    | zero =>
      have hgap0 : tol < st0.gap := by
        by_contra hle
        exact hno_term ⟨0, fun _ ↦ st0, Fin.elim0, Fin.elim0, rfl, fun k ↦ Fin.elim0 k,
          fun _ ↦ ⟨hI0Z, hZO0⟩, not_lt.mp hle⟩
      exact ⟨fun _ ↦ st0, Fin.elim0, Fin.elim0, rfl, fun k ↦ Fin.elim0 k,
        fun _ ↦ ⟨hI0_ne, hI0Z, hZO0, hO0_comp, hgap0⟩⟩
    | succ m ih =>
      obtain ⟨st, zO, zF, h0, hsteps, hinv⟩ := ih (Nat.le_of_lt hmM)
      let last : Fin (m + 1) := Fin.last m
      obtain ⟨hIne, hIZ, hZO, hOc, hgap_last⟩ := hinv last
      obtain ⟨st_next, zO_next, zF_next, hstep_next, hI'Z, hZO', _, hO'c, _⟩ :=
        exists_isOracleStep_piLp (q := q) hZ_ne hZ_comp hZ_conv hIne hIZ hZO hOc hgap_last
      let st' : Fin (m + 2) → OracleIterate (n_z := n_z) p := Fin.snoc st st_next
      let zO' : Fin (m + 1) → PiLp p (fun _ : Fin n_z ↦ ℝ) := Fin.snoc zO zO_next
      let zF' : Fin (m + 1) → PiLp p (fun _ : Fin n_z ↦ ℝ) := Fin.snoc zF zF_next
      have h0' : st' 0 = st0 := by
        have hcast : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
        rw [hcast]
        dsimp only [st']
        rw [Fin.snoc_castSucc]
        exact h0
      have hsteps' : ∀ k : Fin (m + 1),
          IsOracleStep (q := q) Z tol (st' k.castSucc) (st' k.succ) (zO' k) (zF' k) := by
        intro k
        refine Fin.lastCases ?_ ?_ k
        · dsimp [st', zO', zF']
          rw [Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last, Fin.snoc_last]
          exact hstep_next
        · intro j
          have hsucc : j.castSucc.succ = j.succ.castSucc := rfl
          dsimp [st', zO', zF']
          rw [Fin.snoc_castSucc, hsucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hsteps j
      have hI'ne : st_next.innerSet.Nonempty := by
        rw [OracleIterate.nonempty_innerSet_iff, hstep_next.innerPts_eq]
        exact Finset.insert_nonempty _ _
      have hgap_next : tol < st_next.gap := by
        by_contra hle
        have hlast_eq : (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
        refine hno_term ⟨m + 1, st', zO', zF', h0', hsteps', fun k ↦ ?_, ?_⟩
        · refine Fin.lastCases ?_ ?_ k
          · dsimp [st']
            rw [Fin.snoc_last]
            exact ⟨hI'Z, hZO'⟩
          · intro j
            dsimp [st']
            rw [Fin.snoc_castSucc]
            exact ⟨(hinv j).2.1, (hinv j).2.2.1⟩
        · rw [hlast_eq]
          dsimp [st']
          rw [Fin.snoc_last]
          exact not_lt.mp hle
      refine ⟨st', zO', zF', h0', hsteps', fun k ↦ ?_⟩
      refine Fin.lastCases ?_ ?_ k
      · dsimp [st']
        rw [Fin.snoc_last]
        exact ⟨hI'ne, hI'Z, hZO', hO'c, hgap_next⟩
      · intro j
        dsimp [st']
        rw [Fin.snoc_castSucc]
        exact hinv j
  obtain ⟨st, zO, zF, h0, hsteps, _⟩ := hex_prefix M le_rfl
  let U : Fin M → Set (Fin n_z → ℝ) := fun k ↦ WithLp.ofLp '' Metric.ball (zO k) r
  have hU_vol : ∀ k : Fin M, MeasureTheory.volume (U k) = MeasureTheory.volume S0 := by
    intro k
    have hpre : U k = (fun x : Fin n_z → ℝ ↦ -WithLp.ofLp (zO k) + x) ⁻¹' S0 := by
      ext x
      simp only [U, S0, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y - zO k, ?_, by ext j; simp [sub_eq_neg_add]⟩
        rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
        exact Metric.mem_ball.mp hy
      · rintro ⟨y, hy, hEq⟩
        refine ⟨zO k + y, ?_, ?_⟩
        · rw [Metric.mem_ball, dist_self_add_left]
          rw [Metric.mem_ball, dist_zero_right] at hy
          exact hy
        · ext j
          have hj := congrFun hEq j
          simp only [WithLp.ofLp_add, Pi.add_apply, Pi.neg_apply] at hj ⊢
          linarith
    rw [hpre]
    exact MeasureTheory.measure_preimage_add MeasureTheory.volume (-WithLp.ofLp (zO k)) S0
  have hU_sub : ∀ k : Fin M, U k ⊆ Benv := by
    intro k
    refine Set.image_mono fun y hy ↦ ?_
    have hzOk_O0 : zO k ∈ st0.outerSet := by
      rw [← h0]
      exact outerSet_subset_of_fin_chain hsteps (Nat.zero_le M) (Nat.le_of_lt k.2)
        (Nat.zero_le k.1) (hsteps k).zO_mem
    exact Metric.mem_thickening_iff.mpr ⟨zO k, hzOk_O0, Metric.mem_ball.mp hy⟩
  have hU_disj : Pairwise (Function.onFun Disjoint U) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨y, hy₁, rfl⟩ ⟨y', hy₂, hEq⟩
    have hy_eq : y = y' := WithLp.ofLp_injective (p := p) hEq.symm
    subst hy_eq
    have hd1 : dist y (zO k₁) < r := Metric.mem_ball.mp hy₁
    have hd2 : dist y (zO k₂) < r := Metric.mem_ball.mp hy₂
    have htri : dist (zO k₂) (zO k₁) ≤ dist y (zO k₂) + dist y (zO k₁) := by
      calc
        dist (zO k₂) (zO k₁) ≤ dist (zO k₂) y + dist y (zO k₁) := dist_triangle _ _ _
        _ = dist y (zO k₂) + dist y (zO k₁) := by rw [dist_comm]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsep := pairwise_half_tol_lt_dist_fin htol hsteps hlt
      dsimp [r] at hd1 hd2
      linarith
    · have hsep := pairwise_half_tol_lt_dist_fin htol hsteps hgt
      rw [dist_comm] at hsep
      dsimp [r] at hd1 hd2
      linarith
  have hU_meas : ∀ k ∈ (Finset.univ : Finset (Fin M)),
      MeasureTheory.NullMeasurableSet (U k) MeasureTheory.volume := by
    intro k _
    have hconv : Convex ℝ (U k) :=
      (convex_ball (zO k) r).linear_image
        (WithLp.linearEquiv p ℝ (Fin n_z → ℝ)).toLinearMap
    exact Convex.nullMeasurableSet (μ := MeasureTheory.volume) hconv
  have hsum_le : (M : ℝ≥0∞) * MeasureTheory.volume S0 ≤ MeasureTheory.volume Benv := by
    calc
      (M : ℝ≥0∞) * MeasureTheory.volume S0
          = ∑ _k : Fin M, MeasureTheory.volume S0 := by simp
      _ = ∑ k : Fin M, MeasureTheory.volume (U k) := by simp_rw [hU_vol]
      _ = MeasureTheory.volume (⋃ k ∈ (Finset.univ : Finset (Fin M)), U k) :=
            (MeasureTheory.measure_biUnion_finset₀ (fun k₁ _ k₂ _ hne ↦ (hU_disj hne).aedisjoint)
              hU_meas).symm
      _ ≤ MeasureTheory.volume Benv :=
            MeasureTheory.measure_mono (Set.iUnion₂_subset fun k _ ↦ hU_sub k)
  have hreal_le :
      (M : ℝ) * (MeasureTheory.volume S0).toReal ≤ (MeasureTheory.volume Benv).toReal := by
    have htoReal := ENNReal.toReal_mono hBenv_lt_top.ne hsum_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htoReal
  have hS0_toReal_pos : 0 < (MeasureTheory.volume S0).toReal :=
    ENNReal.toReal_pos hS0_pos.ne' hS0_ne_top
  have hdiv_le :
      (MeasureTheory.volume Benv).toReal / (MeasureTheory.volume S0).toReal < (M : ℝ) := by
    dsimp [M]
    push_cast
    linarith [Nat.lt_floor_add_one
      ((MeasureTheory.volume Benv).toReal / (MeasureTheory.volume S0).toReal)]
  have hmul_lt : (MeasureTheory.volume Benv).toReal < (M : ℝ) * (MeasureTheory.volume S0).toReal :=
    (div_lt_iff₀ hS0_toReal_pos).mp hdiv_le
  linarith

/-- **End-to-end LP convergence theorem for ORACLE (`p = ∞`, `q = 1`)**: for any LP `P` and
projection `S` whose projected near-optimal space `Z = P.projectedNearOptimalSet S vStar ε` is
nonempty and compact, any initial sandwich `st0` in `PiLp ∞` with `st0.innerSet.Nonempty`,
`st0.innerSet ⊆ WithLp.toLp ⊤ '' Z ⊆ st0.outerSet`, and `st0.outerSet` compact, and any tolerance
`0 < tol`, ORACLE terminates in finitely many steps with `(st ⟨N, ...⟩).gap ≤ tol`. -/
theorem exists_lp_oracle_iterate_gap_le_tol {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    (vStar ε : ℝ)
    (hZ_ne : (P.projectedNearOptimalSet S vStar ε).Nonempty)
    (hZ_comp : IsCompact (P.projectedNearOptimalSet S vStar ε))
    {st0 : OracleIterate (n_z := n_z) ⊤}
    (hI0_ne : st0.innerSet.Nonempty)
    (hI0Z : st0.innerSet ⊆ WithLp.toLp ⊤ '' P.projectedNearOptimalSet S vStar ε)
    (hZO0 : WithLp.toLp ⊤ '' P.projectedNearOptimalSet S vStar ε ⊆ st0.outerSet)
    (hO0_comp : IsCompact st0.outerSet)
    {tol : ℝ} (htol : 0 < tol) :
    ∃ (N : ℕ) (st : Fin (N + 1) → OracleIterate (n_z := n_z) ⊤)
      (zO zF : Fin N → PiLp ⊤ (fun _ : Fin n_z ↦ ℝ)),
      st 0 = st0 ∧
      (∀ k : Fin N,
        IsOracleStep (q := 1) (WithLp.toLp ⊤ '' P.projectedNearOptimalSet S vStar ε) tol
          (st k.castSucc) (st k.succ) (zO k) (zF k)) ∧
      (∀ k : Fin (N + 1),
        (st k).innerSet ⊆ WithLp.toLp ⊤ '' P.projectedNearOptimalSet S vStar ε ∧
        WithLp.toLp ⊤ '' P.projectedNearOptimalSet S vStar ε ⊆ (st k).outerSet) ∧
      (st ⟨N, Nat.lt_succ_self N⟩).gap ≤ tol := by
  let ZLp : Set (PiLp ⊤ (fun _ : Fin n_z ↦ ℝ)) :=
    WithLp.toLp ⊤ '' P.projectedNearOptimalSet S vStar ε
  have hZLp_ne : ZLp.Nonempty := hZ_ne.image _
  have hZLp_comp : IsCompact ZLp := hZ_comp.image (PiLp.continuous_toLp ⊤ _)
  have hZLp_conv : Convex ℝ ZLp :=
    (P.convex_projectedNearOptimalSet S vStar ε).linear_image
      (WithLp.linearEquiv ⊤ ℝ (Fin n_z → ℝ)).symm.toLinearMap
  exact exists_oracle_iterate_gap_le_tol (p := ⊤) (q := 1) hZLp_ne hZLp_comp hZLp_conv
    hI0_ne hI0Z hZO0 hO0_comp htol

/-- **Concrete 2D benchmark ORACLE step witness**: on the 2D sandwich from
`benchmarkEnergyLP_projected_sandwich` (where `Z` is nonempty, compact, convex, and has nonempty
interior), for `tol = 1 / 4`, ORACLE executes a valid `IsOracleStep` transition and converges to
gap `≤ 1 / 4` in finitely many iterations. -/
theorem benchmarkEnergyLP_oracle_step_witness :
    let Z : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) :=
      WithLp.toLp ⊤ '' benchmarkEnergyLP.projectedNearOptimalSet benchmarkProj 6 (1 / 2)
    let st0 : OracleIterate (n_z := 2) ⊤ :=
      { innerPts := {WithLp.toLp ⊤ ![2, 0], WithLp.toLp ⊤ ![4, 0], WithLp.toLp ⊤ ![0, 2]}
        outerSet := WithLp.toLp ⊤ '' benchmarkOuter.outerApprox }
    st0.innerSet ⊆ Z ∧
      Z ⊆ st0.outerSet ∧
      ∃ (N : ℕ) (st : Fin (N + 1) → OracleIterate (n_z := 2) ⊤)
        (zO zF : Fin N → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)),
        st 0 = st0 ∧
        (∀ k : Fin N, IsOracleStep (q := 1) Z (1 / 4) (st k.castSucc) (st k.succ) (zO k) (zF k)) ∧
        (st ⟨N, Nat.lt_succ_self N⟩).gap ≤ 1 / 4 := by
  intro Z st0
  dsimp only [Z, st0]
  obtain ⟨hZ_ne, hZ_comp, _, _, hI_sub, hO_sub, _, _, _⟩ := benchmarkEnergyLP_projected_sandwich
  have hI0_ne : ({WithLp.toLp ⊤ ![2, 0], WithLp.toLp ⊤ ![4, 0],
      WithLp.toLp ⊤ ![0, 2]} : Finset (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))).Nonempty :=
    Finset.insert_nonempty _ _
  have hI0_set_ne : (OracleIterate.mk
      {WithLp.toLp ⊤ ![2, 0], WithLp.toLp ⊤ ![4, 0], WithLp.toLp ⊤ ![0, 2]}
      (WithLp.toLp ⊤ '' benchmarkOuter.outerApprox)).innerSet.Nonempty := by
    rw [OracleIterate.nonempty_innerSet_iff]
    exact hI0_ne
  have hI0Z : (OracleIterate.mk
      {WithLp.toLp ⊤ ![2, 0], WithLp.toLp ⊤ ![4, 0], WithLp.toLp ⊤ ![0, 2]}
      (WithLp.toLp ⊤ '' benchmarkOuter.outerApprox)).innerSet ⊆
      WithLp.toLp ⊤ '' benchmarkEnergyLP.projectedNearOptimalSet benchmarkProj 6 (1 / 2) := by
    rw [OracleIterate.innerSet_def]
    refine convexHull_min ?_ ((benchmarkEnergyLP.convex_projectedNearOptimalSet benchmarkProj 6
      (1 / 2)).linear_image (WithLp.linearEquiv ⊤ ℝ (Fin 2 → ℝ)).symm.toLinearMap)
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨![2, 0], hI_sub (pts_mem_innerApprox benchmarkInnerPts 0), rfl⟩
    · exact ⟨![4, 0], hI_sub (pts_mem_innerApprox benchmarkInnerPts 1), rfl⟩
    · exact ⟨![0, 2], hI_sub (pts_mem_innerApprox benchmarkInnerPts 2), rfl⟩
  have hZO0 : WithLp.toLp ⊤ '' benchmarkEnergyLP.projectedNearOptimalSet benchmarkProj 6 (1 / 2) ⊆
      WithLp.toLp ⊤ '' benchmarkOuter.outerApprox := Set.image_mono hO_sub
  have hO0_comp : IsCompact (WithLp.toLp ⊤ '' benchmarkOuter.outerApprox) := by
    have hbox_comp : IsCompact benchmarkOuter.outerApprox := by
      rw [benchmarkOuter_def, HalfspaceFamily.outerApprox_appendCut]
      refine (isCompact_outerApprox_boxHalfspaceFamily ![0, 0] ![4, 4]).inter_right ?_
      refine isClosed_le ?_ continuous_const
      simp only [dotProduct, Fin.sum_univ_two]
      fun_prop
    exact hbox_comp.image (PiLp.continuous_toLp ⊤ _)
  obtain ⟨N, st, zO, zF, h0, hsteps, _, hterm⟩ :=
    exists_lp_oracle_iterate_gap_le_tol (tol := 1 / 4) benchmarkEnergyLP benchmarkProj 6 (1 / 2)
      hZ_ne hZ_comp hI0_set_ne hI0Z hZO0 hO0_comp (by norm_num)
  exact ⟨hI0Z, hZO0, N, st, zO, zF, h0, hsteps, hterm⟩

end FiniteStepConvergence

end Papers.arxiv_2509_26452
