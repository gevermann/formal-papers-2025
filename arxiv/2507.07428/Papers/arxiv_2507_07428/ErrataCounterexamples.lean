module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Heinz H. Bauschke, Minh N.
   Dao, Matthew K. Tam, "Relocated Fixed-Point Iterations with Applications to Variable Stepsize
   Resolvent Splitting", arXiv:2507.07428v3, https://arxiv.org/abs/2507.07428v3. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07428.Preliminaries
public import Papers.arxiv_2507_07428.Resolvents
public import Papers.arxiv_2507_07428.ParametricDemiclosed
public import Papers.arxiv_2507_07428.RelocatedIteration
public import Papers.arxiv_2507_07428.DouglasRachford
public import Papers.arxiv_2507_07428.GraphDROperator
public import Papers.arxiv_2507_07428.MalitskyTamOp
public import Papers.arxiv_2507_07428.MalitskyTam

import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Formalization Notes Counterexamples and Adjusted Formulations

Compiling Lean 4 counterexamples on genuine carriers satisfying all standing assumptions of
Atenas, Bauschke, Dao, and Tam (`arXiv:2507.07428v3`, `R1-arxiv.tex`), together with references
to the adjusted formulations:

1. `Fact 3.7` and `Definition 3.8` (Section 3.3): assuming only sequential closedness of `D`
   rather than weak sequential closedness fails on the unit sphere of `ℓ²(ℕ)` for `T = id`
   (also verifying `IsParametricallyDemiclosed D {0} (fun x _ ↦ x)` under `Definition 3.8`);
   adjusted under `IsWeaklySeqClosed D` in `isDemiclosed_sub_of_lipschitzOnWith`
   (`erratum_fact37_demiclosed_sphere`).
2. `Proposition 4.8` (Section 4.2): writing `z_n = J_{γ_{n-1} A} w_{n-1}` for all `n ∈ ℕ` is
   ill-indexed at `n = 0` and disagrees with `Algorithm 1`'s `z_0 = J_{γ_0 A} x_0` (`1/2 ≠ 1/4`
   for `A = id`, `B = N_{{0}}`, `γ ≡ 1`, `x_0 = 1`); adjusted via `z n = resolvent A (γ n) (x n)`
   in `isRelocatedDRSeq_iff` (`erratum_prop47_dr_reformulation_zero`).
3. Section 5.1 graph Laplacian: defining `L_{ii} = d_i` (total degree in `G`) rather than `d'_i`
   (spanning-subgraph degree in `G'`) fails `L *ᵥ 1 = 0` and precludes `L = Z * Zᵀ` on the
   3-vertex Malitsky--Tam graph; adjusted by `graphDR_L'` and
   `isLaplacianFactor_mtIncidenceMatrix` (`erratum2_graphDR_laplacian_and_degree`).
4. `Fact 5.1(i)` (Section 5.1): `d_1 = 1` (`G.deg 0 = 1`) fails on the 3-vertex Malitsky--Tam
   graph (`G.deg 0 = 2`); adjusted by `GraphDRSetting.graphDR_degree_facts`
   (`erratum2_graphDR_laplacian_and_degree`).
5. Section 5.2 Malitsky--Tam graph and change of variables: claims `d_i = 2`, `d_N^+ = 2`, and
   factor-2 rescaling for all `N ≥ 2`, whereas at `N = 2` one has `d_0 = d_1 = d_1^+ = 1` and
   `graphDR_op = mtOp` holds unscaled while factor-2 rescalings disagree; adjusted by separating
   `N = 2` from `N ≥ 3` in `MalitskyTamOp.lean` (`erratum_mtTwo_degree_and_scaling`).
6. `Algorithm 2` initialization (Section 5.2): defining `z_0^1 = J_{γ_1 A_1}(x_0^1)` violates
   `Proposition 5.6` (`z 0 = mtZ A (γ 0) (x 0)`); adjusted to `γ 0` in `IsMalitskyTamSeq`
   (`erratum3a_printedInit_violates_reformulation`).

## Historical sensitivity checks (already resolved in `arXiv:2507.07428v3`)

- `Corollary 3.6` (`erratum1_printedExtDrOp_discontinuous`): `R1-arxiv.tex` already uses the
  correct `2 P_{\overline{dom A}} x - x` reflection at `γ = 0`; this theorem verifies that the
  earlier-draft variant using `P_{\overline{dom B}}` inside the reflection (`printedExtDrOp`)
  fails continuity at `(1, 0)` on `X = ℝ`, `A = N_{{0}}`, `B = N_{[0,∞)}`.
- `Algorithm 2` coordinate loop (`erratum3b_truncatedLoop_diverges`): `R1-arxiv.tex` already
  loops over `i = 2, ..., N - 1`; this theorem verifies that the earlier-draft loop bound
  `N - 2` (`IsTruncatedLoopMalitskyTamSeq`) leaves `x_{n+1}^{N-1}` unconstrained for `N ≥ 3`
  and permits divergent sequences (`‖x_n‖ = n → ∞`).
-/

@[expose] public section

namespace Papers.arxiv_2507_07428

open Bornology Filter MonotoneOperator Set Topology
open scoped InnerProductSpace Matrix

private lemma resolvent_ofFun_id_real {c : ℝ} (hc : 0 < c) (u : ℝ) :
    resolvent (ofFun (id : ℝ → ℝ)) c u = (1 + c)⁻¹ * u := by
  symm; refine ((isMaximalMonotone_ofFun_of_continuous (fun _ _ ↦ by
    rw [RCLike.inner_apply, conj_trivial]; exact mul_self_nonneg _) continuous_id).eq_resolvent_iff
    hc).mpr ⟨(1 + c)⁻¹ * u, ?_, ?_⟩
  · rw [mem_ofFun_iff]; rfl
  · rw [smul_eq_mul]; have h1 : 1 + c ≠ 0 := by linarith
    field_simp [h1]

private lemma resolvent_normalCone_zero_real {c : ℝ} (hc : 0 < c) (u : ℝ) :
    resolvent (VariationalAnalysis.convexNormalCone ({0} : Set ℝ)) c u = 0 := by
  have hnc : IsMaximalMonotone (VariationalAnalysis.convexNormalCone ({0} : Set ℝ)) :=
    isMaximalMonotone_convexNormalCone (Set.singleton_nonempty 0) isClosed_singleton
      (convex_singleton 0)
  symm; rw [hnc.eq_resolvent_iff_mem hc]
  refine ⟨rfl, fun z hz ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hz, sub_self, inner_zero_right]

section Erratum1Bicontinuity

/-- Alternative `γ = 0` boundary extension (from an earlier preprint draft, resolved in
`arXiv:2507.07428v3`) using `P_{\overline{dom B}}` instead of `P_{\overline{dom A}}` inside the
reflection argument. -/
noncomputable def printedExtDrOp {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (A B : X → Set X) (p : X × ℝ) : X :=
  if 0 < p.2 then drOp A B p.2 p.1
  else p.1 - Metric.nearestPointProj (closure (effectiveDomain A)) p.1 +
    Metric.nearestPointProj (closure (effectiveDomain B))
      ((2 : ℝ) • Metric.nearestPointProj (closure (effectiveDomain B)) p.1 - p.1)

private lemma effectiveDomain_convexNormalCone (S : Set ℝ) :
    effectiveDomain (VariationalAnalysis.convexNormalCone S) = S := by
  ext x; simp only [mem_effectiveDomain_iff]
  exact ⟨fun ⟨_, hx⟩ ↦ (VariationalAnalysis.mem_convexNormalCone_iff.mp hx).1,
    fun hx ↦ ⟨0, VariationalAnalysis.mem_convexNormalCone_iff.mpr
      ⟨hx, fun z _ ↦ by rw [inner_zero_left]⟩⟩⟩

/-- Discontinuity counterexample on `X = ℝ` with `A = N_{{0}}` and `B = N_{[0, ∞)}`:
`printedExtDrOp A B (1, γ) = 1` for all `γ > 0`, whereas `printedExtDrOp A B (1, 0) = 2`, while the
repaired operator `extDrOp A B` satisfies `extDrOp A B (1, 0) = 1` and joint continuity on
`ℝ × [0, ∞)`. -/
theorem erratum1_printedExtDrOp_discontinuous :
    let A : ℝ → Set ℝ := VariationalAnalysis.convexNormalCone ({0} : Set ℝ)
    let B : ℝ → Set ℝ := VariationalAnalysis.convexNormalCone (Set.Ici (0 : ℝ))
    IsMaximalMonotone A ∧ IsMaximalMonotone B ∧ (zeroSet (opAdd A B)).Nonempty ∧
      (∀ γ : ℝ, 0 < γ → printedExtDrOp A B (1, γ) = 1) ∧
      printedExtDrOp A B (1, 0) = 2 ∧
      ¬ ContinuousOn (printedExtDrOp A B) {p : ℝ × ℝ | 0 ≤ p.2} ∧
      extDrOp A B (1, 0) = 1 ∧
      ContinuousOn (extDrOp A B) {p : ℝ × ℝ | 0 ≤ p.2} := by
  intro A B
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone (Set.singleton_nonempty 0) isClosed_singleton
      (convex_singleton 0)
  have hB : IsMaximalMonotone B :=
    isMaximalMonotone_convexNormalCone ⟨0, Set.mem_Ici.mpr le_rfl⟩ isClosed_Ici (convex_Ici 0)
  have hzer : (zeroSet (opAdd A B)).Nonempty :=
    ⟨0, mem_zeroSet_iff.mpr (mem_opAdd_iff.mpr ⟨0, ⟨rfl, fun _ _ ↦ by simp⟩,
      0, ⟨le_rfl, fun _ _ ↦ by simp⟩, add_zero 0⟩)⟩
  have hJA : ∀ γ : ℝ, 0 < γ → resolvent A γ (1 : ℝ) = 0 :=
    fun γ hγ ↦ resolvent_normalCone_zero_real hγ 1
  have hJB_neg : ∀ γ : ℝ, 0 < γ → resolvent B γ (-1 : ℝ) = 0 := fun γ hγ ↦ by
    symm; rw [hB.eq_resolvent_iff_mem hγ]
    refine ⟨le_rfl, fun z hz ↦ ?_⟩
    simp only [sub_zero]
    rw [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_neg_one, mul_neg]
    exact neg_nonpos.mpr (mul_nonneg (Set.mem_Ici.mp hz) (inv_nonneg.mpr hγ.le))
  have hJB_one : resolvent B 1 (1 : ℝ) = 1 := by
    symm; rw [hB.eq_resolvent_iff_mem zero_lt_one]
    exact ⟨by norm_num, fun _ _ ↦ by simp⟩
  have hPA : Metric.nearestPointProj (closure (effectiveDomain A)) (1 : ℝ) = 0 := by
    rw [effectiveDomain_convexNormalCone, isClosed_singleton.closure_eq,
      ← resolvent_convexNormalCone_eq_nearestPointProj (Set.singleton_nonempty 0)
        isClosed_singleton (convex_singleton 0) zero_lt_one (1 : ℝ)]
    exact hJA 1 zero_lt_one
  have hPB : Metric.nearestPointProj (closure (effectiveDomain B)) (1 : ℝ) = 1 := by
    rw [effectiveDomain_convexNormalCone, isClosed_Ici.closure_eq,
      ← resolvent_convexNormalCone_eq_nearestPointProj ⟨0, Set.mem_Ici.mpr le_rfl⟩
        isClosed_Ici (convex_Ici 0) zero_lt_one (1 : ℝ)]
    exact hJB_one
  have hPB_neg : Metric.nearestPointProj (closure (effectiveDomain B)) (-1 : ℝ) = 0 := by
    rw [effectiveDomain_convexNormalCone, isClosed_Ici.closure_eq,
      ← resolvent_convexNormalCone_eq_nearestPointProj ⟨0, Set.mem_Ici.mpr le_rfl⟩
        isClosed_Ici (convex_Ici 0) zero_lt_one (-1 : ℝ)]
    exact hJB_neg 1 zero_lt_one
  have hpos : ∀ γ : ℝ, 0 < γ → printedExtDrOp A B (1, γ) = 1 := fun γ hγ ↦ by
    simp only [printedExtDrOp, hγ, ↓reduceIte, drOp_def, hJA γ hγ, reflectedResolvent_def]
    rw [show (2 : ℝ) • (0 : ℝ) - 1 = -1 by norm_num, hJB_neg γ hγ]
    norm_num
  have hzero : printedExtDrOp A B (1, 0) = 2 := by
    simp only [printedExtDrOp, lt_irrefl, ↓reduceIte, hPA, hPB]
    rw [show (2 : ℝ) • (1 : ℝ) - 1 = 1 by norm_num, hPB]
    norm_num
  have hnot : ¬ ContinuousOn (printedExtDrOp A B) {p : ℝ × ℝ | 0 ≤ p.2} := by
    intro hcont
    let seq : ℕ → ℝ × ℝ := fun n ↦ (1, ((n + 1 : ℕ) : ℝ)⁻¹)
    have hseq_mem : ∀ n, seq n ∈ {p : ℝ × ℝ | 0 ≤ p.2} := fun n ↦ by
      change 0 ≤ (((n + 1 : ℕ) : ℝ)⁻¹); positivity
    have h0_mem : ((1 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | 0 ≤ p.2} := show (0 : ℝ) ≤ 0 from le_rfl
    have hseq_tend : Tendsto seq atTop (𝓝 ((1 : ℝ), (0 : ℝ))) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      exact (tendsto_const_nhds (x := (1 : ℝ))).prodMk_nhds hinv
    have hlim2 : Tendsto (fun n ↦ printedExtDrOp A B (seq n)) atTop (𝓝 2) := by
      rw [← hzero]
      exact (hcont (1, 0) h0_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_tend
          (Eventually.of_forall hseq_mem))
    have hlim1 : Tendsto (fun n ↦ printedExtDrOp A B (seq n)) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun n ↦ (hpos (((n + 1 : ℕ) : ℝ)⁻¹) (by positivity)).symm
    have hcontra : (2 : ℝ) = 1 := tendsto_nhds_unique hlim2 hlim1
    norm_num at hcontra
  have hrep : extDrOp A B (1, 0) = 1 := by
    rw [extDrOp_of_nonpos A B (1 : ℝ) (le_rfl : (0 : ℝ) ≤ 0), hPA,
      show (2 : ℝ) • (0 : ℝ) - 1 = -1 by norm_num, hPB_neg]
    norm_num
  exact ⟨hA, hB, hzer, hpos, hzero, hnot, hrep, continuousOn_extDrOp hA hB⟩

end Erratum1Bicontinuity

section ErratumFact37Demiclosed

/-- Counterexample showing that strong sequential closedness of `D` without weak sequential
closedness does not imply demiclosedness of `Id - T` for a `1`-Lipschitz map `T : D → H`: on
`H = ℓ²(ℕ)` with unit sphere `D = {x | ‖x‖ = 1}` and `T = id`, `e n ⇀ 0 ∉ D` while
`(Id - id)(e n) = 0 → 0`. On the same set, `(x, γ) ↦ x` is still parametrically demiclosed on
`D × {0}`. -/
theorem erratum_fact37_demiclosed_sphere :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let D : Set H := Metric.sphere (0 : H) 1
    let T : H → H := id
    D.Nonempty ∧ IsSeqClosed D ∧ LipschitzOnWith 1 T D ∧ ¬ IsWeaklySeqClosed D ∧
      (¬ ∀ (x : ℕ → H) (x₀ u₀ : H), (∀ n, x n ∈ D) →
        Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x₀)) →
        Tendsto (fun n ↦ x n - T (x n)) atTop (𝓝 u₀) → x₀ ∈ D ∧ x₀ - T x₀ = u₀) ∧
      ¬ IsDemiclosed D (fun x ↦ x - T x) ∧
      IsParametricallyDemiclosed D {(0 : ℝ)} (fun x _ ↦ x) := by
  intro H D T
  let e : ℕ → H := fun n ↦ lp.single 2 n (1 : ℝ)
  have he_norm : ∀ n : ℕ, ‖e n‖ = 1 := fun n ↦ by
    simpa only [e, norm_one] using
      lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ENNReal) < 2) n (1 : ℝ)
  have he_mem : ∀ n : ℕ, e n ∈ D := fun n ↦ by
    simp only [D, Metric.mem_sphere, dist_zero_right, he_norm n]
  have hD_seq : IsSeqClosed D := fun x x₀ hx hlim ↦ by
    have hd : Tendsto (fun n ↦ dist (x n) 0) atTop (𝓝 (dist x₀ 0)) :=
      hlim.dist tendsto_const_nhds
    have hconst : Tendsto (fun n ↦ dist (x n) 0) atTop (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds.congr fun n ↦ (Metric.mem_sphere.mp (hx n)).symm
    exact Metric.mem_sphere.mpr (tendsto_nhds_unique hd hconst)
  have he_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (e n)) atTop (𝓝 (toWeakSpace ℝ H 0)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
    let y : H := (InnerProductSpace.toDual ℝ H).symm f
    have hf_eval : ∀ k : ℕ, f (e k) = y k := fun k ↦ by
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H) (y := f) (x := e k)]
      change ⟪y, lp.single 2 k (1 : ℝ)⟫_ℝ = y k
      rw [lp.inner_single_right (G := fun _ : ℕ ↦ ℝ)]; simp
    have hy_sum : Summable fun k : ℕ ↦ ‖y k‖ ^ 2 := by
      simpa [Real.rpow_two] using
        (lp.memℓp y).summable (by simp : (0 : ℝ) < (2 : ENNReal).toReal)
    have hy_norm : Tendsto (fun k : ℕ ↦ ‖y k‖) atTop (𝓝 0) := by
      have hsqrt := hy_sum.tendsto_atTop_zero.sqrt; rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
    rw [map_zero]
    exact (tendsto_zero_iff_norm_tendsto_zero.mpr hy_norm).congr fun k ↦ (hf_eval k).symm
  have h0_not : (0 : H) ∉ D := fun h0 ↦ by simp [D] at h0
  have hnot_wsc : ¬ IsWeaklySeqClosed D := fun hw ↦ h0_not (hw e 0 he_mem he_weak)
  have hnot_stmt : ¬ ∀ (x : ℕ → H) (x₀ u₀ : H), (∀ n, x n ∈ D) →
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x₀)) →
      Tendsto (fun n ↦ x n - T (x n)) atTop (𝓝 u₀) → x₀ ∈ D ∧ x₀ - T x₀ = u₀ := fun h ↦
    h0_not (h e 0 0 he_mem he_weak (by simp [T])).1
  have hnot_demi : ¬ IsDemiclosed D (fun x ↦ x - T x) := fun hd ↦ hnot_wsc hd.2.1
  have hparam : IsParametricallyDemiclosed D {(0 : ℝ)} (fun x _ ↦ x) := by
    refine ⟨⟨e 0, he_mem 0⟩, hD_seq, Set.singleton_nonempty 0,
      fun x γ x₀ u₀ γbar hx hγ hxw hγ_lim hu ↦ ?_⟩
    have hxu : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H u₀)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦
        (f.continuous.tendsto u₀).comp hu
    have heq : x₀ = u₀ := (toWeakSpace ℝ H).injective (tendsto_nhds_unique hxw hxu)
    have hγ0 : γbar = 0 := tendsto_nhds_unique hγ_lim
      (tendsto_const_nhds.congr fun n ↦ (Set.mem_singleton_iff.mp (hγ n)).symm)
    exact ⟨heq ▸ hD_seq hx hu, by rw [hγ0]; exact Set.mem_singleton 0, heq⟩
  exact ⟨⟨e 0, he_mem 0⟩, hD_seq, LipschitzWith.id.lipschitzOnWith, hnot_wsc, hnot_stmt,
    hnot_demi, hparam⟩

end ErratumFact37Demiclosed

section ErratumProp47DRReformulation

/-- Counterexample for the `n = 0` index in `z_n = J_{γ_{n-1} A} w_{n-1}`: on `ℝ` with `A = id`,
`B = N_{{0}}`, `γ ≡ 1`, and `x₀ = 1`, the relocated Douglas--Rachford sequence satisfies
`z 0 = 1 / 2` and `w 0 = 1 / 2`, whereas `resolvent A (γ (0 - 1)) (w (0 - 1)) = 1 / 4 ≠ 1 / 2`,
while `z n = resolvent A (γ n) (x n)` holds for all `n : ℕ`. -/
theorem erratum_prop47_dr_reformulation_zero :
    let A : ℝ → Set ℝ := ofFun id
    let B : ℝ → Set ℝ := VariationalAnalysis.convexNormalCone ({0} : Set ℝ)
    let γ : ℕ → ℝ := fun _ ↦ 1
    let x := relocatedDR_x A B γ 1
    let w := relocatedDR_w A B γ 1
    let y := relocatedDR_y A B γ 1
    let z := relocatedDR_z A B γ 1
    IsMaximalMonotone A ∧ IsMaximalMonotone B ∧ (zeroSet (opAdd A B)).Nonempty ∧
      IsRelocatedDRSeq A B γ x w y z ∧
      z 0 = 1 / 2 ∧ w 0 = 1 / 2 ∧ resolvent A (γ (0 - 1)) (w (0 - 1)) = 1 / 4 ∧
      z 0 ≠ resolvent A (γ (0 - 1)) (w (0 - 1)) ∧
      (∀ n : ℕ, z n = resolvent A (γ n) (x n)) := by
  intro A B γ x w y z
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_ofFun_of_continuous (fun _ _ ↦ by
      rw [RCLike.inner_apply, conj_trivial]; exact mul_self_nonneg _) continuous_id
  have hB : IsMaximalMonotone B :=
    isMaximalMonotone_convexNormalCone (Set.singleton_nonempty 0) isClosed_singleton
      (convex_singleton 0)
  have hzer : (zeroSet (opAdd A B)).Nonempty :=
    ⟨0, mem_zeroSet_iff.mpr (mem_opAdd_iff.mpr ⟨0, rfl, 0, ⟨rfl, fun _ _ ↦ by simp⟩,
      add_zero 0⟩)⟩
  have hseq : IsRelocatedDRSeq A B γ x w y z := isRelocatedDRSeq_relocatedDR A B γ 1
  have hz0 : z 0 = 1 / 2 := by
    dsimp only [z]; rw [relocatedDR_z_zero]; simp only [γ]
    rw [resolvent_ofFun_id_real zero_lt_one]; norm_num
  have hw0 : w 0 = 1 / 2 := by
    dsimp only [w, x, y, z]
    rw [relocatedDR_w_eq, relocatedDR_x_zero, relocatedDR_y_eq, relocatedDR_x_zero,
      relocatedDR_z_zero]
    simp only [γ]
    rw [resolvent_ofFun_id_real zero_lt_one,
      show (2 : ℝ) • ((1 + 1 : ℝ)⁻¹ * 1) - 1 = 0 by norm_num,
      resolvent_normalCone_zero_real zero_lt_one]
    norm_num
  have hpr : resolvent A (γ (0 - 1)) (w (0 - 1)) = 1 / 4 := by
    simp only [Nat.zero_sub, γ, hw0]
    rw [resolvent_ofFun_id_real zero_lt_one]
    norm_num
  have hne : z 0 ≠ resolvent A (γ (0 - 1)) (w (0 - 1)) := by rw [hz0, hpr]; norm_num
  have hz_all : ∀ n : ℕ, z n = resolvent A (γ n) (x n) := fun n ↦
    ((isRelocatedDRSeq_iff hA (fun _ ↦ zero_lt_one)).mp hseq n).2.2.2
  exact ⟨hA, hB, hzer, hseq, hz0, hw0, hpr, hne, hz_all⟩

end ErratumProp47DRReformulation

section Erratum2GraphSetting

/-- Naive Laplacian matrix placing the full graph degree `G.deg i` on the diagonal instead of the
spanning-subgraph degree `G.subDeg i`. -/
def printedGraphDR_L' {N : ℕ} (G : GraphDRSetting N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (G.deg i : ℝ) else if (i, j) ∈ G.E' ∨ (j, i) ∈ G.E' then -1 else 0

/-- Counterexample on the 3-vertex Malitsky--Tam graph `G := mtGraphDRSetting (by omega : 2 ≤ 3)`:
`G.deg 0 = 2 ≠ 1` and `(printedGraphDR_L' G *ᵥ 1) 0 = 1` (precluding `Z * Zᵀ = printedGraphDR_L' G`
with `Zᵀ *ᵥ 1 = 0`), while `mtIncidenceMatrix 3` factors `graphDR_L' G` and `G.graphDR_degree_facts`
holds. -/
theorem erratum2_graphDR_laplacian_and_degree :
    let G := mtGraphDRSetting (by omega : 2 ≤ 3)
    G.deg 0 ≠ 1 ∧
      (printedGraphDR_L' G *ᵥ fun _ ↦ (1 : ℝ)) 0 = 1 ∧
      (¬ ∃ Z : Matrix (Fin 3) (Fin 2) ℝ,
        Z * Zᵀ = printedGraphDR_L' G ∧ Zᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0) ∧
      (mtIncidenceMatrix 3 * (mtIncidenceMatrix 3)ᵀ = graphDR_L' G ∧
        (mtIncidenceMatrix 3)ᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0) ∧
      (G.inDeg 0 = 0 ∧ G.outDeg 2 = 0 ∧ (∀ i : Fin 3, 1 ≤ G.deg i) ∧
        ∑ i : Fin 3, G.inDeg i = G.E.card ∧
        ∑ i : Fin 3, G.outDeg i = G.E.card ∧
        ∑ i : Fin 3, G.deg i = 2 * G.E.card) := by
  intro G
  have hdeg0 : G.deg 0 = 2 := mtGraphDRSetting_three_le_deg (by omega : 3 ≤ 3) 0
  have h00 : printedGraphDR_L' G 0 0 = 2 := by
    simp [printedGraphDR_L', hdeg0]
  have h01 : printedGraphDR_L' G 0 1 = -1 := by
    have hmem : ((0 : Fin 3), (1 : Fin 3)) ∈ G.E' := by decide
    simp [printedGraphDR_L', hmem]
  have h02 : printedGraphDR_L' G 0 2 = 0 := by
    have h1 : ((0 : Fin 3), (2 : Fin 3)) ∉ G.E' := by decide
    have h2 : ((2 : Fin 3), (0 : Fin 3)) ∉ G.E' := by decide
    simp [printedGraphDR_L', h1, h2]
  have hmul1 : (printedGraphDR_L' G *ᵥ fun _ ↦ (1 : ℝ)) 0 = 1 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h00, h01, h02]; norm_num
  have hno_Z : ¬ ∃ Z : Matrix (Fin 3) (Fin 2) ℝ,
      Z * Zᵀ = printedGraphDR_L' G ∧ Zᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    rintro ⟨Z, hZZ, hker⟩
    have h0 : (printedGraphDR_L' G *ᵥ fun _ ↦ (1 : ℝ)) 0 = 0 := by
      rw [← hZZ, ← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero, Pi.zero_apply]
    linarith
  have hZ := isLaplacianFactor_mtIncidenceMatrix (by omega : 2 ≤ 3)
  have hrep_fac : mtIncidenceMatrix 3 * (mtIncidenceMatrix 3)ᵀ = graphDR_L' G ∧
      (mtIncidenceMatrix 3)ᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
    ⟨hZ.mul_transpose.trans (graphDR_L'_def G).symm, hZ.transpose_mulVec_const_one⟩
  refine ⟨by rw [hdeg0]; decide, hmul1, hno_Z, hrep_fac, G.graphDR_degree_facts⟩

end Erratum2GraphSetting

section ErratumMtTwo

/-- Counterexample for `N = 2` in the Malitsky--Tam graph correspondence: `G.deg 0 = G.deg 1 = 1`
and `G.inDeg 1 = 1` (not `2`), and for `A 0 = id`, `A 1 = N_{{0}}`, `θ = 1 / 2`, `γ = 1`,
`x = (1)`, `graphDR_op G Z A (1 / 2) 1 x = mtOp A (1 / 2) 1 x` (value `3 / 4`) holds unscaled,
whereas the factor-2 rescaled formulas give `2 / 3`, `5 / 12`, and `5 / 6` instead of `3 / 4`. -/
theorem erratum_mtTwo_degree_and_scaling :
    let G := mtGraphDRSetting (by omega : 2 ≤ 2)
    let Z := mtIncidenceMatrix 2
    let A : Fin 2 → ℝ → Set ℝ := fun i ↦
      if i = 0 then ofFun id else VariationalAnalysis.convexNormalCone ({0} : Set ℝ)
    let x : PiLp 2 fun _ : Fin 1 ↦ ℝ := WithLp.toLp 2 (fun _ ↦ 1)
    (∀ i : Fin 2, IsMaximalMonotone (A i)) ∧
      (zeroSet (opSum Finset.univ A)).Nonempty ∧
      G.deg 0 = 1 ∧ G.deg 1 = 1 ∧ G.inDeg 1 = 1 ∧
      graphDR_op G Z A (1 / 2 : ℝ) 1 x = mtOp A (1 / 2 : ℝ) 1 x ∧
      (2⁻¹ : ℝ) • graphDR_op G Z A (2 * (1 / 2 : ℝ)) (2 * 1) ((2 : ℝ) • x) ≠
        mtOp A (1 / 2 : ℝ) 1 x ∧
      graphDR_op G Z A ((1 / 2 : ℝ) / 2) (1 / 2 : ℝ) ((2⁻¹ : ℝ) • x) ≠
        mtOp A (1 / 2 : ℝ) 1 x ∧
      (2 : ℝ) • graphDR_op G Z A ((1 / 2 : ℝ) / 2) (1 / 2 : ℝ) ((2⁻¹ : ℝ) • x) ≠
        mtOp A (1 / 2 : ℝ) 1 x := by
  intro G Z A x
  have hA0 : IsMaximalMonotone (A 0) :=
    isMaximalMonotone_ofFun_of_continuous (fun _ _ ↦ by
      rw [RCLike.inner_apply, conj_trivial]; exact mul_self_nonneg _) continuous_id
  have hA1 : IsMaximalMonotone (A 1) :=
    isMaximalMonotone_convexNormalCone (Set.singleton_nonempty 0) isClosed_singleton
      (convex_singleton 0)
  have hA : ∀ i : Fin 2, IsMaximalMonotone (A i) := fun i ↦ by fin_cases i <;> assumption
  have hzer : (zeroSet (opSum Finset.univ A)).Nonempty := by
    refine ⟨0, mem_zeroSet_iff.mpr (mem_opSum_iff.mpr ⟨fun _ ↦ 0, fun i _ ↦ ?_, by simp⟩)⟩
    fin_cases i
    · rfl
    · exact ⟨rfl, fun _ _ ↦ by simp⟩
  have hdeg0 : G.deg 0 = 1 := mtGraphDRSetting_two_deg (by omega : 2 ≤ 2) 0
  have hdeg1 : G.deg 1 = 1 := mtGraphDRSetting_two_deg (by omega : 2 ≤ 2) 1
  have hin1 : G.inDeg 1 = 1 := by
    rw [GraphDRSetting.inDeg_def, mtGraphDRSetting_E]; decide
  have hmt_val : ∀ {θ c : ℝ}, 0 < c → ∀ u : PiLp 2 (fun _ : Fin 1 ↦ ℝ),
      mtOp A θ c u 0 = u 0 - θ * ((1 + c)⁻¹ * u 0) := fun {θ c} hc u ↦ by
    have hz0 : mtZ A c u 0 = (1 + c)⁻¹ * u 0 := by
      rw [show (0 : Fin 2) = ⟨0, by omega⟩ from rfl, mtZ_apply_zero (by omega : 2 ≤ 2)]
      change resolvent (A 0) c (u 0) = (1 + c)⁻¹ * u 0
      simpa [A] using resolvent_ofFun_id_real hc (u 0)
    have hz1 : mtZ A c u 1 = 0 := by
      rw [show (1 : Fin 2) = ⟨2 - 1, by omega⟩ from rfl, mtZ_apply_last (by omega : 2 ≤ 2)]
      change resolvent (A 1) c _ = 0
      simpa [A] using resolvent_normalCone_zero_real hc _
    rw [mtOp_apply, show (⟨(0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 from rfl,
      show (⟨(0 : Fin 1).1, by omega⟩ : Fin 2) = 0 from rfl, hz1, hz0, smul_eq_mul]
    ring
  have hx0 : x 0 = 1 := rfl
  have hbase : mtOp A (1 / 2 : ℝ) 1 x 0 = 3 / 4 := by
    rw [hmt_val zero_lt_one x, hx0]; norm_num
  have hne1 : (2⁻¹ : ℝ) • graphDR_op G Z A (2 * (1 / 2 : ℝ)) (2 * 1) ((2 : ℝ) • x) ≠
      mtOp A (1 / 2 : ℝ) 1 x := fun heq ↦ by
    have h0 := congrArg (fun v : PiLp 2 (fun _ : Fin 1 ↦ ℝ) ↦ v 0) heq
    rw [PiLp.smul_apply, graphDR_op_mtGraphDRSetting_eq_of_two (by omega : 2 ≤ 2),
      hmt_val (by norm_num : (0 : ℝ) < 2 * 1) ((2 : ℝ) • x), hbase, PiLp.smul_apply, hx0,
      smul_eq_mul, smul_eq_mul] at h0
    norm_num at h0
  have hne2 : graphDR_op G Z A ((1 / 2 : ℝ) / 2) (1 / 2 : ℝ) ((2⁻¹ : ℝ) • x) ≠
      mtOp A (1 / 2 : ℝ) 1 x := fun heq ↦ by
    have h0 := congrArg (fun v : PiLp 2 (fun _ : Fin 1 ↦ ℝ) ↦ v 0) heq
    rw [graphDR_op_mtGraphDRSetting_eq_of_two (by omega : 2 ≤ 2),
      hmt_val (by norm_num : (0 : ℝ) < 1 / 2) ((2⁻¹ : ℝ) • x), hbase, PiLp.smul_apply, hx0,
      smul_eq_mul] at h0
    norm_num at h0
  have hne3 : (2 : ℝ) • graphDR_op G Z A ((1 / 2 : ℝ) / 2) (1 / 2 : ℝ) ((2⁻¹ : ℝ) • x) ≠
      mtOp A (1 / 2 : ℝ) 1 x := fun heq ↦ by
    have h0 := congrArg (fun v : PiLp 2 (fun _ : Fin 1 ↦ ℝ) ↦ v 0) heq
    rw [PiLp.smul_apply, graphDR_op_mtGraphDRSetting_eq_of_two (by omega : 2 ≤ 2),
      hmt_val (by norm_num : (0 : ℝ) < 1 / 2) ((2⁻¹ : ℝ) • x), hbase, PiLp.smul_apply, hx0,
      smul_eq_mul, smul_eq_mul] at h0
    norm_num at h0
  exact ⟨hA, hzer, hdeg0, hdeg1, hin1,
    graphDR_op_mtGraphDRSetting_eq_of_two (by omega : 2 ≤ 2) A (1 / 2 : ℝ) 1 x, hne1, hne2, hne3⟩

end ErratumMtTwo

section Erratum3Algorithm2

/-- Iteration predicate with initial stepsize `γ 1` instead of `γ 0` at `z 0 0`. -/
def IsPrintedInitMalitskyTamSeq {X : Type*} [AddCommGroup X] [Module ℝ X] {N : ℕ} (hN : 2 ≤ N)
    (A : Fin N → X → Set X) (θ : ℝ) (γ : ℕ → ℝ)
    (x w : ℕ → PiLp 2 fun _ : Fin (N - 1) ↦ X) (z : ℕ → Fin N → X) : Prop :=
  z 0 ⟨0, by omega⟩ = resolvent (A ⟨0, by omega⟩) (γ 1) (x 0 ⟨0, by omega⟩) ∧
    ∀ n : ℕ,
      (∀ i : Fin N, 0 < i.1 → ∀ hilt : i.1 + 1 < N,
        z n i = resolvent (A i) (γ n)
          (z n ⟨i.1 - 1, by omega⟩ + x n ⟨i.1, by omega⟩ - x n ⟨i.1 - 1, by omega⟩)) ∧
      (z n ⟨N - 1, by omega⟩ = resolvent (A ⟨N - 1, by omega⟩) (γ n)
        (z n ⟨0, by omega⟩ + z n ⟨N - 2, by omega⟩ - x n ⟨N - 2, by omega⟩)) ∧
      (w n = WithLp.toLp 2 fun j : Fin (N - 1) ↦
        x n j + θ • (z n ⟨j.1 + 1, by have := j.isLt; omega⟩ -
          z n ⟨j.1, by have := j.isLt; omega⟩)) ∧
      (z (n + 1) ⟨0, by omega⟩ =
        resolvent (A ⟨0, by omega⟩) (γ n) (w n ⟨0, by omega⟩)) ∧
      (x (n + 1) ⟨0, by omega⟩ = (γ (n + 1) / γ n) • w n ⟨0, by omega⟩ +
        (1 - γ (n + 1) / γ n) • z (n + 1) ⟨0, by omega⟩) ∧
      (∀ i : Fin (N - 1), 1 ≤ i.1 → x (n + 1) i =
        (γ (n + 1) / γ n) • (w n i - w n ⟨0, by omega⟩) + x (n + 1) ⟨0, by omega⟩)

/-- Historical sensitivity-check predicate (from an earlier preprint draft, resolved in
`arXiv:2507.07428v3`) with the truncated coordinate loop `1 ≤ i.1` and `i.1 + 1 < N - 1`,
leaving `x (n + 1) ⟨N - 2, _⟩` unconstrained for `N ≥ 3`. -/
def IsTruncatedLoopMalitskyTamSeq {X : Type*} [AddCommGroup X] [Module ℝ X] {N : ℕ} (hN : 2 ≤ N)
    (A : Fin N → X → Set X) (θ : ℝ) (γ : ℕ → ℝ)
    (x w : ℕ → PiLp 2 fun _ : Fin (N - 1) ↦ X) (z : ℕ → Fin N → X) : Prop :=
  z 0 ⟨0, by omega⟩ = resolvent (A ⟨0, by omega⟩) (γ 0) (x 0 ⟨0, by omega⟩) ∧
    ∀ n : ℕ,
      (∀ i : Fin N, 0 < i.1 → ∀ hilt : i.1 + 1 < N,
        z n i = resolvent (A i) (γ n)
          (z n ⟨i.1 - 1, by omega⟩ + x n ⟨i.1, by omega⟩ - x n ⟨i.1 - 1, by omega⟩)) ∧
      (z n ⟨N - 1, by omega⟩ = resolvent (A ⟨N - 1, by omega⟩) (γ n)
        (z n ⟨0, by omega⟩ + z n ⟨N - 2, by omega⟩ - x n ⟨N - 2, by omega⟩)) ∧
      (w n = WithLp.toLp 2 fun j : Fin (N - 1) ↦
        x n j + θ • (z n ⟨j.1 + 1, by have := j.isLt; omega⟩ -
          z n ⟨j.1, by have := j.isLt; omega⟩)) ∧
      (z (n + 1) ⟨0, by omega⟩ =
        resolvent (A ⟨0, by omega⟩) (γ n) (w n ⟨0, by omega⟩)) ∧
      (x (n + 1) ⟨0, by omega⟩ = (γ (n + 1) / γ n) • w n ⟨0, by omega⟩ +
        (1 - γ (n + 1) / γ n) • z (n + 1) ⟨0, by omega⟩) ∧
      (∀ i : Fin (N - 1), 1 ≤ i.1 → i.1 + 1 < N - 1 → x (n + 1) i =
        (γ (n + 1) / γ n) • (w n i - w n ⟨0, by omega⟩) + x (n + 1) ⟨0, by omega⟩)

private noncomputable def printedInitPair3 (A : Fin 3 → ℝ → Set ℝ) (θ : ℝ) (γ : ℕ → ℝ)
    (x₀ : PiLp 2 fun _ : Fin 2 ↦ ℝ) : ℕ → (PiLp 2 fun _ : Fin 2 ↦ ℝ) × ℝ
  | 0 => (x₀, resolvent (A 0) (γ 1) (x₀ 0))
  | n + 1 =>
      let p := printedInitPair3 A θ γ x₀ n
      let xn := p.1
      let z0 := p.2
      let z1 := resolvent (A 1) (γ n) (z0 + xn 1 - xn 0)
      let z2 := resolvent (A 2) (γ n) (z0 + z1 - xn 1)
      let wn : PiLp 2 fun _ : Fin 2 ↦ ℝ := WithLp.toLp 2 fun j : Fin 2 ↦
        if j.1 = 0 then xn 0 + θ • (z1 - z0) else xn 1 + θ • (z2 - z1)
      let zNext0 := resolvent (A 0) (γ n) (wn 0)
      let xNext0 := (γ (n + 1) / γ n) • wn 0 + (1 - γ (n + 1) / γ n) • zNext0
      let xNext1 := (γ (n + 1) / γ n) • (wn 1 - wn 0) + xNext0
      (WithLp.toLp 2 fun j : Fin 2 ↦ if j.1 = 0 then xNext0 else xNext1, zNext0)

/-- Counterexample with `N = 3`, `A i = id`, `θ = 1 / 2`, `γ n = if n = 0 then 1 else 2`, and
`x₀ = (1, 0)`: there exists `(x, w, z)` with `x 0 = x₀` satisfying `IsPrintedInitMalitskyTamSeq`,
yet every solution satisfies `z 0 ≠ mtZ A (γ 0) (x 0)` (`1 / 3 ≠ 1 / 2`). -/
theorem erratum3a_printedInit_violates_reformulation :
    let A : Fin 3 → ℝ → Set ℝ := fun _ ↦ ofFun id
    let γ : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 2
    let x₀ : PiLp 2 fun _ : Fin 2 ↦ ℝ := WithLp.toLp 2 fun j : Fin 2 ↦ if j.1 = 0 then 1 else 0
    (∀ i : Fin 3, IsMaximalMonotone (A i)) ∧
      (zeroSet (opSum Finset.univ A)).Nonempty ∧
      (∃ x w : ℕ → PiLp 2 fun _ : Fin 2 ↦ ℝ, ∃ z : ℕ → Fin 3 → ℝ,
        x 0 = x₀ ∧ IsPrintedInitMalitskyTamSeq (by omega : 2 ≤ 3) A (1 / 2 : ℝ) γ x w z ∧
        z 0 ≠ mtZ A (γ 0) (x 0)) ∧
      (∀ x w : ℕ → PiLp 2 fun _ : Fin 2 ↦ ℝ, ∀ z : ℕ → Fin 3 → ℝ,
        x 0 = x₀ → IsPrintedInitMalitskyTamSeq (by omega : 2 ≤ 3) A (1 / 2 : ℝ) γ x w z →
        z 0 ≠ mtZ A (γ 0) (x 0)) := by
  intro A γ x₀
  have hA : ∀ i : Fin 3, IsMaximalMonotone (A i) := fun _ ↦
    isMaximalMonotone_ofFun_of_continuous (fun _ _ ↦ by
      rw [RCLike.inner_apply, conj_trivial]; exact mul_self_nonneg _) continuous_id
  have hzer : (zeroSet (opSum Finset.univ A)).Nonempty :=
    ⟨0, mem_zeroSet_iff.mpr (mem_opSum_iff.mpr ⟨fun _ ↦ 0, fun _ _ ↦ rfl, by simp⟩)⟩
  let x : ℕ → PiLp 2 fun _ : Fin 2 ↦ ℝ := fun n ↦ (printedInitPair3 A (1 / 2) γ x₀ n).1
  let z : ℕ → Fin 3 → ℝ := fun n i ↦
    if i.1 = 0 then (printedInitPair3 A (1 / 2) γ x₀ n).2
    else if i.1 = 1 then
      resolvent (A 1) (γ n) ((printedInitPair3 A (1 / 2) γ x₀ n).2 + x n 1 - x n 0)
    else
      resolvent (A 2) (γ n)
        ((printedInitPair3 A (1 / 2) γ x₀ n).2 +
          resolvent (A 1) (γ n) ((printedInitPair3 A (1 / 2) γ x₀ n).2 + x n 1 - x n 0) - x n 1)
  let w : ℕ → PiLp 2 fun _ : Fin 2 ↦ ℝ := fun n ↦ WithLp.toLp 2 fun j : Fin 2 ↦
    x n j + (1 / 2 : ℝ) • (z n ⟨j.1 + 1, by have := j.isLt; omega⟩ -
      z n ⟨j.1, by have := j.isLt; omega⟩)
  have hseq : IsPrintedInitMalitskyTamSeq (by omega : 2 ≤ 3) A (1 / 2 : ℝ) γ x w z := by
    refine ⟨rfl, fun n ↦ ⟨fun i hi hlt ↦ ?_, ?_, rfl, rfl, rfl, fun i hi ↦ ?_⟩⟩
    · fin_cases i
      · exact absurd hi (by decide)
      · rfl
      · exact absurd hlt (by decide)
    · simp [z]
    · fin_cases i
      · exact absurd hi (by decide)
      · change x (n + 1) 1 = (γ (n + 1) / γ n) • (w n 1 - w n 0) + x (n + 1) 0
        dsimp only [x, printedInitPair3]
        simp only [Fin.val_one, Fin.val_zero, Nat.one_ne_zero, ↓reduceIte]
        have hw0 : w n 0 = x n 0 + (1 / 2 : ℝ) • (z n 1 - z n 0) := by simp [w]
        have hw1 : w n 1 = x n 1 + (1 / 2 : ℝ) • (z n 2 - z n 1) := by simp [w]
        rw [hw0, hw1]; rfl
  have hneq : ∀ {x' w' : ℕ → PiLp 2 fun _ : Fin 2 ↦ ℝ} {z' : ℕ → Fin 3 → ℝ},
      x' 0 = x₀ → IsPrintedInitMalitskyTamSeq (by omega : 2 ≤ 3) A (1 / 2 : ℝ) γ x' w' z' →
      z' 0 ≠ mtZ A (γ 0) (x' 0) := by
    intro x' w' z' hx0 hseq' hcon
    have h0 := congrFun hcon ⟨0, by omega⟩
    rw [hseq'.1, mtZ_apply_zero (by omega : 2 ≤ 3), hx0] at h0
    have hx00 : x₀ ⟨0, by omega⟩ = 1 := by simp [x₀]
    rw [hx00] at h0
    have hγ0 : γ 0 = 1 := rfl
    have hγ1 : γ 1 = 2 := rfl
    rw [hγ0, hγ1, resolvent_ofFun_id_real zero_lt_two, resolvent_ofFun_id_real zero_lt_one] at h0
    norm_num at h0
  exact ⟨hA, hzer, ⟨x, w, z, rfl, hseq, hneq rfl hseq⟩, fun x' w' z' hx0 hs ↦ hneq hx0 hs⟩

/-- Counterexample with `N = 3`, `A i = N_{{0}}`, `θ = 1 / 2`, `γ ≡ 1`, `z ≡ 0`, and
`x n = (0, n)`: every condition of `IsTruncatedLoopMalitskyTamSeq` holds, yet `(x n)` is
unbounded and fails weak convergence. -/
theorem erratum3b_truncatedLoop_diverges :
    let A : Fin 3 → ℝ → Set ℝ := fun _ ↦ VariationalAnalysis.convexNormalCone ({0} : Set ℝ)
    let γ : ℕ → ℝ := fun _ ↦ 1
    let x : ℕ → PiLp 2 fun _ : Fin 2 ↦ ℝ := fun n ↦
      WithLp.toLp 2 fun j : Fin 2 ↦ if j.1 = 1 then (n : ℝ) else 0
    let w : ℕ → PiLp 2 fun _ : Fin 2 ↦ ℝ := x
    let z : ℕ → Fin 3 → ℝ := fun _ _ ↦ 0
    (∀ i : Fin 3, IsMaximalMonotone (A i)) ∧
      (zeroSet (opSum Finset.univ A)).Nonempty ∧
      IsTruncatedLoopMalitskyTamSeq (by omega : 2 ≤ 3) A (1 / 2 : ℝ) γ x w z ∧
      (¬ ∃ x_star : PiLp 2 fun _ : Fin 2 ↦ ℝ,
        Tendsto (fun n ↦ toWeakSpace ℝ _ (x n)) atTop (𝓝 (toWeakSpace ℝ _ x_star))) := by
  intro A γ x w z
  have hA : ∀ i : Fin 3, IsMaximalMonotone (A i) := fun _ ↦
    isMaximalMonotone_convexNormalCone (Set.singleton_nonempty 0) isClosed_singleton
      (convex_singleton 0)
  have hzer : (zeroSet (opSum Finset.univ A)).Nonempty :=
    ⟨0, mem_zeroSet_iff.mpr (mem_opSum_iff.mpr ⟨fun _ ↦ 0,
      fun _ _ ↦ ⟨rfl, fun _ _ ↦ by simp⟩, by simp⟩)⟩
  have hJ0 : ∀ u : ℝ, resolvent (VariationalAnalysis.convexNormalCone ({0} : Set ℝ)) 1 u = 0 :=
    resolvent_normalCone_zero_real zero_lt_one
  have hseq : IsTruncatedLoopMalitskyTamSeq (by omega : 2 ≤ 3) A (1 / 2 : ℝ) γ x w z := by
    refine ⟨(hJ0 _).symm, fun n ↦ ⟨fun i _ _ ↦ (hJ0 _).symm, (hJ0 _).symm, ?_, (hJ0 _).symm,
      ?_, fun i hi hlt ↦ by omega⟩⟩
    · ext j; simp [w, z]
    · simp [x, w, z, γ]
  have hnot : ¬ ∃ x_star : PiLp 2 fun _ : Fin 2 ↦ ℝ,
      Tendsto (fun n ↦ toWeakSpace ℝ _ (x n)) atTop (𝓝 (toWeakSpace ℝ _ x_star)) := by
    rintro ⟨x_star, hlim⟩
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hlim.isBounded_range_of_toWeakSpace
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have hnorm : (n : ℝ) ≤ ‖x n‖ := by
      have h1 := PiLp.norm_apply_le (x n) 1
      have hx1 : x n 1 = (n : ℝ) := by simp [x]
      rw [hx1, Real.norm_of_nonneg (Nat.cast_nonneg n)] at h1
      exact h1
    linarith [hM (x n) (Set.mem_range_self n)]
  exact ⟨hA, hzer, hseq, hnot⟩

end Erratum3Algorithm2

end Papers.arxiv_2507_07428
