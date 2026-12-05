module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran Rani, Rattan Lal, "Some Analytical
   Properties of Multivariate Fractal Functions in Lebesgue Spaces", arXiv:2504.06117 (v1),
   https://arxiv.org/abs/2504.06117v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.InvariantMeasure
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Papers.arxiv_2504_06117.GridIFS

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.ProjIcc

/-!
# Invariant Fractal Measures, Subrectangle Change of Variables, and Lebesgue Spaces

This module formalizes the Hutchinson–Barnsley invariant measure $\mu_p$, interior hyperplane and
subrectangle-overlap nullity, exact subrectangle change of variables, piecewise subrectangle gluing,
the pullback isometry and $L^\infty$ multiplication on $L^q(G.\mathrm{Domain}, \mu_p)$, and
infinite-dimensionality vs. Dirac collapse for Section 3.1 of Kiran Rani and Rattan Lal, *"Some
Analytical Properties of Multivariate Fractal Functions in Lebesgue Spaces"*, `arXiv:2504.06117v1`
(under standard Lean axioms):
1. **Invariant Measure and Hyperplane Nullity**: `GridIFS.invMeasure`, probability and
   self-similarity properties, full support for positive weights, and nullity of interior grid
   hyperplanes $\{x : x_k = y_{k, r}\}$ ($1 \le r < N_k$) and overlaps
   $R_{\mathbf{i}} \cap R_{\mathbf{j}}$ ($\mathbf{i} \ne \mathbf{j}$).
2. **Subrectangle Restriction and Change of Variables**: restriction identity
   $\mu_p|_{R_{\mathbf{j}}} = p_{\mathbf{j}} (\Theta_{\mathbf{j}})_* \mu_p$, subrectangle measure
   $\mu_p(R_{\mathbf{j}}) = p_{\mathbf{j}}$, and Lebesgue/Bochner change of variables.
3. **Piecewise Gluing, Pullback Isometry, and $L^\infty$ Multiplication**: piecewise gluing
   `GridIFS.subrectPiecewiseLp`, pullback isometry `GridIFS.subrectPullback`, and bilinear
   multiplication `GridIFS.mulLInfLp`.
4. **Atomlessness and Infinite-Dimensionality**: `NullSingletonClass` and infinite-dimensionality
   of $L^q(G.\mathrm{Domain}, \mu_p)$ for $p_{\mathbf{j}} < 1$, vs. Dirac collapse for
   $p_{\mathbf{j}_0} = 1$.

## Main declarations

- `GridIFS.invMeasure`, `GridIFS.invMeasure_def`, `GridIFS.isProbabilityMeasure_invMeasure`,
  `GridIFS.invMeasure_eq_sum_map`, `GridIFS.eq_invMeasure_of_eq_sum_map`,
  `GridIFS.support_invMeasure_eq`, `GridIFS.invMeasure_hyperplane_eq_zero`,
  `GridIFS.invMeasure_branchMap_preimage_hyperplane_eq_zero`,
  `GridIFS.invMeasure_subrect_inter_eq_zero`,
  `GridIFS.invMeasure_branchMap_preimage_subrect_inter_eq_zero`.
- `GridIFS.restrict_invMeasure_subrect`, `GridIFS.invMeasure_subrect`,
  `GridIFS.lintegral_invMeasure_eq_sum_subrect`, `GridIFS.lintegral_subrect_comp_branchInv`,
  `GridIFS.integral_invMeasure_eq_sum_subrect`, `GridIFS.setIntegral_subrect_comp_branchInv`.
- `GridIFS.subrectSelect`, `GridIFS.subrectPiecewiseFn`, `GridIFS.memLp_subrectPiecewiseFn`,
  `GridIFS.eLpNorm_subrectPiecewiseFn_rpow`, `GridIFS.eLpNorm_piecewisePullbackFn`,
  `GridIFS.subrectPiecewiseLp`, `GridIFS.subrectPiecewiseLp_ae_eq`, `GridIFS.subrectPullback`,
  `GridIFS.norm_subrectPullback`, `GridIFS.subrectPullback_ae_eq`, `GridIFS.mulLInfLp`,
  `GridIFS.mulLInfLp_ae_eq`, `GridIFS.norm_mulLInfLp_le`, `GridIFS.opNorm_mulLInfLp_le`.
- `GridIFS.nullSingletonClass_invMeasure`, `GridIFS.not_finiteDimensional_Lp`,
  `GridIFS.not_finiteDimensional_Lp_of_pos`, `GridIFS.invMeasure_dirac`,
  `GridIFS.finiteDimensional_Lp_dirac`.

## Source correspondence

- `SAPMFFLS.tex`, Section 3.1 (lines 226–238) and the subrectangle
  measure-splitting / change-of-variables steps in the proof of `\label{FIFinLp}` (lines 254–265).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_06117

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace GridIFS

/-! ### 1. Invariant Measure and Interior Hyperplane Nullity -/

section InvariantMeasureAndNullity

/-- The Hutchinson–Barnsley invariant Borel probability measure $\mu_p$ on `G.Domain` associated
with weights `p : G.SubrectIndex → ℝ`. -/
noncomputable def invMeasure (G : GridIFS) (p : G.SubrectIndex → ℝ) : Measure G.Domain :=
  Dynamics.ifsInvariantMeasure G.isHyperbolicIFSWith_branchMap p

/-- Definitional equality for `GridIFS.invMeasure`. -/
lemma invMeasure_def (G : GridIFS) (p : G.SubrectIndex → ℝ) :
    G.invMeasure p = Dynamics.ifsInvariantMeasure G.isHyperbolicIFSWith_branchMap p := rfl

/-- For nonnegative weights `p` summing to `1`, `G.invMeasure p` is a Borel probability measure
on `G.Domain`. -/
theorem isProbabilityMeasure_invMeasure (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) :
    IsProbabilityMeasure (G.invMeasure p) :=
  Dynamics.isProbabilityMeasure_ifsInvariantMeasure G.isHyperbolicIFSWith_branchMap hp0 hp1

/-- Self-similarity equation
$\mu_p = \sum_{\mathbf{j}} p_{\mathbf{j}} (\Theta_{\mathbf{j}})_* \mu_p$ on `G.Domain`. -/
theorem invMeasure_eq_sum_map (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) :
    G.invMeasure p =
      ∑ j : G.SubrectIndex, ENNReal.ofReal (p j) • (G.invMeasure p).map (G.branchMap j) :=
  Dynamics.ifsInvariantMeasure_eq_sum_map G.isHyperbolicIFSWith_branchMap hp0 hp1

/-- Uniqueness of the invariant Borel probability measure $\mu_p$ on `G.Domain`. -/
theorem eq_invMeasure_of_eq_sum_map (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    {ν : Measure G.Domain} [IsProbabilityMeasure ν]
    (hν : ν = ∑ j : G.SubrectIndex, ENNReal.ofReal (p j) • ν.map (G.branchMap j)) :
    ν = G.invMeasure p :=
  Dynamics.eq_ifsInvariantMeasure_of_eq_sum_map G.isHyperbolicIFSWith_branchMap hp0 hp1 hν

/-- When all weights are strictly positive ($p_{\mathbf{j}} > 0$) and sum to `1`, the topological
support of `G.invMeasure p` is all of `G.Domain`. -/
theorem support_invMeasure_eq (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 < p j) (hp1 : ∑ j, p j = 1) :
    (G.invMeasure p).support = Set.univ := by
  rw [invMeasure_def, Dynamics.support_ifsInvariantMeasure_eq G.isHyperbolicIFSWith_branchMap
    hp0 hp1, G.isHyperbolicIFSWith_branchMap.attractor_eq, G.attractor_branchMap_eq_univ]

private lemma exists_pos_weight (G : GridIFS) {p : G.SubrectIndex → ℝ} (hp1 : ∑ j, p j = 1) :
    ∃ j₀ : G.SubrectIndex, 0 < p j₀ := by
  by_contra! hle
  have hsum : ∑ j : G.SubrectIndex, p j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hle j
  linarith

private def coordProj (G : GridIFS) (k : Fin G.n) (x : G.Domain) : ℝ := x.1 k

private lemma measurable_coordProj (G : GridIFS) (k : Fin G.n) : Measurable (G.coordProj k) :=
  ((PiLp.continuous_apply 2 _ k).comp continuous_subtype_val).measurable

private noncomputable def vExt (G : GridIFS) (k : Fin G.n) (i : Fin (G.N k)) (z : ℝ) : ℝ :=
  G.v k i (Set.projIcc (G.leftEnd k) (G.rightEnd k) (G.leftEnd_lt_rightEnd k).le z)

private lemma measurable_vExt (G : GridIFS) (k : Fin G.n) (i : Fin (G.N k)) :
    Measurable (G.vExt k i) :=
  ((continuousOn_iff_continuous_domRestrict.mp (G.continuousOn_v k i)).comp
    continuous_projIcc).measurable

private lemma vExt_eq_of_mem (G : GridIFS) (k : Fin G.n) (i : Fin (G.N k)) {z : ℝ}
    (hz : z ∈ G.coordInterval k) : G.vExt k i z = G.v k i z := by
  rw [vExt, Set.projIcc_of_mem (G.leftEnd_lt_rightEnd k).le hz]

private def coordWeight (G : GridIFS) (p : G.SubrectIndex → ℝ) (k : Fin G.n)
    (i : Fin (G.N k)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : G.SubrectIndex ↦ j k = i), p j

private lemma sum_coordWeight_eq_one (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp1 : ∑ j, p j = 1) (k : Fin G.n) :
    ∑ i : Fin (G.N k), G.coordWeight p k i = 1 := by
  unfold coordWeight; rw [← hp1, Finset.sum_fiberwise_eq_sum_filter]
  simp only [Finset.mem_univ, Finset.filter_true]

private lemma finset_sum_measure_apply {α β : Type*} [MeasurableSpace β]
    (s : Finset α) (m : α → Measure β) (A : Set β) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma map_coordProj_invMeasure_eq_sum (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (k : Fin G.n) :
    (G.invMeasure p).map (G.coordProj k) =
      ∑ i : Fin (G.N k),
        ENNReal.ofReal (G.coordWeight p k i) •
          ((G.invMeasure p).map (G.coordProj k)).map (G.vExt k i) := by
  ext A hA; have hk := G.measurable_coordProj k
  rw [Measure.map_apply hk hA, finset_sum_measure_apply]
  conv_lhs => rw [G.invMeasure_eq_sum_map hp0 hp1, finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul]
  have hterm₁ : ∀ j : G.SubrectIndex,
      ((G.invMeasure p).map (G.branchMap j)) (G.coordProj k ⁻¹' A) =
        G.invMeasure p (G.coordProj k ⁻¹' (G.vExt k (j k) ⁻¹' A)) := fun j ↦ by
    rw [Measure.map_apply (G.lipschitzWith_branchMap j).continuous.measurable (hk hA)]
    congr 1; ext x
    simp only [Set.mem_preimage, coordProj, G.branchMap_apply, G.vExt_eq_of_mem k (j k) (x.2 k)]
  simp_rw [hterm₁]
  have hfib : ∑ j : G.SubrectIndex,
      ENNReal.ofReal (p j) * G.invMeasure p (G.coordProj k ⁻¹' (G.vExt k (j k) ⁻¹' A)) =
      ∑ i : Fin (G.N k), ∑ j ∈ Finset.univ.filter (fun j : G.SubrectIndex ↦ j k = i),
        ENNReal.ofReal (p j) * G.invMeasure p (G.coordProj k ⁻¹' (G.vExt k (j k) ⁻¹' A)) := by
    simpa [Finset.mem_univ] using (Finset.sum_fiberwise_eq_sum_filter
      (Finset.univ : Finset G.SubrectIndex) (Finset.univ : Finset (Fin (G.N k))) (· k)
      (fun j ↦ ENNReal.ofReal (p j) *
        G.invMeasure p (G.coordProj k ⁻¹' (G.vExt k (j k) ⁻¹' A)))).symm
  rw [hfib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply (G.measurable_vExt k i) hA,
    Measure.map_apply hk ((G.measurable_vExt k i) hA),
    coordWeight, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hp0 j), Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]

private lemma map_coordProj_invMeasure_preimage_eq (G : GridIFS)
    (p : G.SubrectIndex → ℝ) (k : Fin G.n) (i : Fin (G.N k)) (z : ℝ) :
    (G.invMeasure p).map (G.coordProj k) (G.vExt k i ⁻¹' {z}) =
      (G.invMeasure p).map (G.coordProj k) (G.coordInterval k ∩ G.v k i ⁻¹' {z}) := by
  have hmeas : MeasurableSet (G.coordInterval k) := isClosed_Icc.measurableSet
  have hcompl : (G.invMeasure p).map (G.coordProj k) (G.coordInterval k)ᶜ = 0 := by
    rw [Measure.map_apply (G.measurable_coordProj k) hmeas.compl]
    have hempty : G.coordProj k ⁻¹' (G.coordInterval k)ᶜ = ∅ := by ext x; simp [coordProj, x.2 k]
    rw [hempty, measure_empty]
  have hdiff : (G.invMeasure p).map (G.coordProj k) ((G.vExt k i ⁻¹' {z}) \ G.coordInterval k) =
      0 := measure_mono_null (fun _ hx ↦ hx.2) hcompl
  have hadd :=
    measure_inter_add_sdiff (G.vExt k i ⁻¹' {z}) hmeas (μ := (G.invMeasure p).map (G.coordProj k))
  rw [hdiff, add_zero] at hadd; rw [← hadd]; congr 1; ext w
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun ⟨hvw, hw⟩ ↦ ⟨hw, (G.vExt_eq_of_mem k i hw).symm ▸ hvw⟩,
    fun ⟨hw, hvw⟩ ↦ ⟨(G.vExt_eq_of_mem k i hw).trans hvw, hw⟩⟩

private lemma map_coordProj_invMeasure_subInterval_eq_zero_of_notMem (G : GridIFS)
    (p : G.SubrectIndex → ℝ) (k : Fin G.n) (i : Fin (G.N k)) {z : ℝ}
    (hz : z ∉ G.subInterval k i) :
    (G.invMeasure p).map (G.coordProj k) (G.vExt k i ⁻¹' {z}) = 0 := by
  rw [G.map_coordProj_invMeasure_preimage_eq p k i z]
  have hempty : G.coordInterval k ∩ G.v k i ⁻¹' {z} = ∅ := by
    ext w; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]; exact fun hw hvw ↦ hz (hvw ▸ G.hv_mapsTo k i hw)
  rw [hempty, measure_empty]

private lemma map_coordProj_invMeasure_preimage_eq_singleton (G : GridIFS)
    (p : G.SubrectIndex → ℝ) (k : Fin G.n) (i : Fin (G.N k)) {u z : ℝ}
    (hu : u ∈ G.coordInterval k) (hvu : G.v k i u = z) :
    (G.invMeasure p).map (G.coordProj k) (G.vExt k i ⁻¹' {z}) =
      (G.invMeasure p).map (G.coordProj k) {u} := by
  rw [G.map_coordProj_invMeasure_preimage_eq p k i z]
  congr 1; ext w; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun ⟨hw, hvw⟩ ↦ G.hv_inj k i hw hu (hvw.trans hvu.symm), fun hwu ↦ ⟨hwu ▸ hu, hwu ▸ hvu⟩⟩

private lemma mem_subInterval_zero_iff (G : GridIFS) (k : Fin G.n) (i : Fin (G.N k)) :
    G.leftEnd k ∈ G.subInterval k i ↔ i.1 = 0 := by
  rw [mem_subInterval_iff]
  change G.y k ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≤ G.y k 0 ∧
    G.y k 0 ≤ G.y k ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ↔ i.1 = 0
  refine ⟨fun ⟨hle, _⟩ ↦ Nat.le_zero.mp (Fin.mk_le_mk.mp ((G.hy k).le_iff_le.mp hle)), fun hi0 ↦ ?_⟩
  rw [show (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (G.N k + 1)) = 0 from Fin.ext hi0]
  exact ⟨le_rfl, (G.hy k).monotone (Fin.zero_le _)⟩

private lemma mem_subInterval_last_iff (G : GridIFS) (k : Fin G.n) (i : Fin (G.N k)) :
    G.rightEnd k ∈ G.subInterval k i ↔ i.1 + 1 = G.N k := by
  rw [mem_subInterval_iff]
  change G.y k ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≤ G.y k ⟨G.N k, Nat.lt_succ_self _⟩ ∧
    G.y k ⟨G.N k, Nat.lt_succ_self _⟩ ≤ G.y k ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ↔ i.1 + 1 = G.N k
  refine ⟨fun ⟨_, hle⟩ ↦ le_antisymm i.2 (Fin.mk_le_mk.mp ((G.hy k).le_iff_le.mp hle)),
    fun hiN ↦ ?_⟩
  rw [show (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (G.N k + 1)) =
    ⟨G.N k, Nat.lt_succ_self _⟩ from Fin.ext hiN]
  exact ⟨(G.hy k).monotone (Fin.mk_le_mk.mpr i.2.le), le_rfl⟩

private lemma map_coordProj_invMeasure_leftEnd_eq (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (k : Fin G.n) :
    (G.invMeasure p).map (G.coordProj k) {G.leftEnd k} =
      ENNReal.ofReal (G.coordWeight p k ⟨0, G.hN k⟩) *
        (G.invMeasure p).map (G.coordProj k) {G.leftEnd k} := by
  let i₀ : Fin (G.N k) := ⟨0, G.hN k⟩
  conv_lhs => rw [G.map_coordProj_invMeasure_eq_sum hp0 hp1 k, finset_sum_measure_apply]
  simp_rw [smul_apply, smul_eq_mul,
    Measure.map_apply (G.measurable_vExt k _) (measurableSet_singleton _)]
  rw [Finset.sum_eq_single i₀]
  · have hv0 : G.v k i₀ (G.leftEnd k) = G.leftEnd k := (G.hv_odd k i₀ ⟨0, rfl⟩).1
    rw [G.map_coordProj_invMeasure_preimage_eq_singleton p k i₀ (G.leftEnd_mem_coordInterval k) hv0]
  · intro i _ hii₀
    have hnot : G.leftEnd k ∉ G.subInterval k i :=
      fun h ↦ hii₀ (Fin.ext ((G.mem_subInterval_zero_iff k i).mp h))
    rw [G.map_coordProj_invMeasure_subInterval_eq_zero_of_notMem p k i hnot, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ i₀))

private lemma map_coordProj_invMeasure_rightEnd_eq (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (k : Fin G.n) :
    let iLast : Fin (G.N k) := ⟨G.N k - 1, Nat.sub_lt (G.hN k) one_pos⟩
    (G.invMeasure p).map (G.coordProj k) {G.rightEnd k} =
      ENNReal.ofReal (G.coordWeight p k iLast) *
        if Even (G.N k - 1) then (G.invMeasure p).map (G.coordProj k) {G.rightEnd k}
        else (G.invMeasure p).map (G.coordProj k) {G.leftEnd k} := by
  intro iLast; have hNk := G.hN k
  conv_lhs => rw [G.map_coordProj_invMeasure_eq_sum hp0 hp1 k, finset_sum_measure_apply]
  simp_rw [smul_apply, smul_eq_mul,
    Measure.map_apply (G.measurable_vExt k _) (measurableSet_singleton _)]
  rw [Finset.sum_eq_single iLast]
  · have hidx : (⟨iLast.1 + 1, Nat.succ_lt_succ iLast.2⟩ : Fin (G.N k + 1)) =
        ⟨G.N k, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp [iLast]; omega)
    split_ifs with hev
    · have hv := (G.hv_odd k iLast hev).2; rw [hidx] at hv
      exact congrArg (ENNReal.ofReal (G.coordWeight p k iLast) * ·)
        (G.map_coordProj_invMeasure_preimage_eq_singleton p k iLast
          (G.rightEnd_mem_coordInterval k) hv)
    · have hv := (G.hv_even k iLast (Nat.not_even_iff_odd.mp hev)).1; rw [hidx] at hv
      exact congrArg (ENNReal.ofReal (G.coordWeight p k iLast) * ·)
        (G.map_coordProj_invMeasure_preimage_eq_singleton p k iLast
          (G.leftEnd_mem_coordInterval k) hv)
  · intro i _ hii
    have hnot : G.rightEnd k ∉ G.subInterval k i := fun h ↦
      hii (Fin.ext (by have := (G.mem_subInterval_last_iff k i).mp h; dsimp [iLast]; omega))
    rw [G.map_coordProj_invMeasure_subInterval_eq_zero_of_notMem p k i hnot, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ iLast))

private lemma eq_zero_of_sum_eq_one_of_mul_eq {ι : Type*} [Fintype ι]
    {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) {i₀ : ι} {m : ℝ≥0∞}
    (hm0 : m ≠ 0) (hm_top : m ≠ ⊤) (hm_eq : m = ENNReal.ofReal (q i₀) * m) :
    ∀ i, i ≠ i₀ → q i = 0 := by
  classical
  have hq_i0 : q i₀ = 1 :=
    ENNReal.ofReal_eq_one.mp ((ENNReal.mul_eq_right hm0 hm_top).mp hm_eq.symm)
  intro i hii
  have hle : q i₀ + q i ≤ ∑ j : ι, q j := by
    rw [← Finset.add_sum_erase Finset.univ q (Finset.mem_univ i₀)]
    exact add_le_add le_rfl (Finset.single_le_sum (fun j _ ↦ hq0 j)
      (Finset.mem_erase.mpr ⟨hii, Finset.mem_univ i⟩))
  linarith [hq0 i]

private lemma map_coordProj_invMeasure_pair_eq (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (k : Fin G.n) {i₀ i₁ : Fin (G.N k)}
    (hi01 : i₀ ≠ i₁) {u yr : ℝ}
    (hnotMem : ∀ i : Fin (G.N k), i ≠ i₀ → i ≠ i₁ → yr ∉ G.subInterval k i)
    (hu : u ∈ G.coordInterval k) (hv0 : G.v k i₀ u = yr) (hv1 : G.v k i₁ u = yr) :
    (G.invMeasure p).map (G.coordProj k) {yr} =
      (ENNReal.ofReal (G.coordWeight p k i₀) + ENNReal.ofReal (G.coordWeight p k i₁)) *
        (G.invMeasure p).map (G.coordProj k) {u} := by
  conv_lhs => rw [G.map_coordProj_invMeasure_eq_sum hp0 hp1 k, finset_sum_measure_apply]
  simp_rw [smul_apply, smul_eq_mul,
    Measure.map_apply (G.measurable_vExt k _) (measurableSet_singleton yr)]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), Finset.sum_eq_single i₁]
  · rw [G.map_coordProj_invMeasure_preimage_eq_singleton p k i₀ hu hv0,
      G.map_coordProj_invMeasure_preimage_eq_singleton p k i₁ hu hv1, add_mul]
  · intro i hi hii1; rw [G.map_coordProj_invMeasure_subInterval_eq_zero_of_notMem p k i
      (hnotMem i (Finset.mem_erase.mp hi).1 hii1), mul_zero]
  · intro h; exact False.elim (h (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i₁⟩))

private lemma map_coordProj_invMeasure_interior_node_eq_zero (G : GridIFS)
    {p : G.SubrectIndex → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (k : Fin G.n) (r : ℕ) (hr1 : 1 ≤ r) (hrN : r < G.N k) :
    (G.invMeasure p).map (G.coordProj k) {G.y k ⟨r, Nat.lt_succ_of_lt hrN⟩} = 0 := by
  have hprob := G.isProbabilityMeasure_invMeasure hp0 hp1
  let ν : Measure ℝ := (G.invMeasure p).map (G.coordProj k)
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (G.measurable_coordProj k).aemeasurable).mpr hprob
  let yr : ℝ := G.y k ⟨r, Nat.lt_succ_of_lt hrN⟩
  by_contra hyr0
  let i₀ : Fin (G.N k) := ⟨r - 1, by omega⟩; let i₁ : Fin (G.N k) := ⟨r, hrN⟩
  have hfin_ne : ∀ a b : Fin (G.N k), a.1 ≠ b.1 → a ≠ b := fun _ _ hab h ↦ hab (congrArg Fin.val h)
  have hnotMem : ∀ i : Fin (G.N k), i ≠ i₀ → i ≠ i₁ → yr ∉ G.subInterval k i := by
    intro i hi0 hi1 hyi; rw [mem_subInterval_iff] at hyi
    have h1 := Fin.mk_le_mk.mp ((G.hy k).le_iff_le.mp hyi.1)
    rcases eq_or_lt_of_le (Fin.mk_le_mk.mp ((G.hy k).le_iff_le.mp hyi.2)) with _ | _
    · exact hi0 (Fin.ext (by dsimp [i₀]; omega))
    · exact hi1 (Fin.ext (by dsimp [i₁]; omega))
  have hidx0 : (⟨i₀.1 + 1, Nat.succ_lt_succ i₀.2⟩ : Fin (G.N k + 1)) =
      ⟨r, Nat.lt_succ_of_lt hrN⟩ := Fin.ext (by dsimp [i₀]; omega)
  have hidx1 : (⟨i₁.1, Nat.lt_succ_of_lt i₁.2⟩ : Fin (G.N k + 1)) =
      ⟨r, Nat.lt_succ_of_lt hrN⟩ := Fin.ext rfl
  have hq0 : ∀ i : Fin (G.N k), 0 ≤ G.coordWeight p k i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hp0 j
  have hq1 := G.sum_coordWeight_eq_one hp1 k
  rcases Nat.even_or_odd r with hev_r | hodd_r
  · have hodd_i0 : Odd i₀.1 := by obtain ⟨m, rfl⟩ := hev_r; exact ⟨m - 1, by dsimp [i₀]; omega⟩
    have hv0 : G.v k i₀ (G.leftEnd k) = yr := by
      have h := (G.hv_even k i₀ hodd_i0).1; rw [hidx0] at h; exact h
    have hv1 : G.v k i₁ (G.leftEnd k) = yr := by
      have h := (G.hv_odd k i₁ hev_r).1; rw [hidx1] at h; exact h
    have hν_sum := G.map_coordProj_invMeasure_pair_eq hp0 hp1 k
      (hfin_ne i₀ i₁ (by dsimp [i₀, i₁]; omega)) hnotMem (G.leftEnd_mem_coordInterval k) hv0 hv1
    have hL0 : ν {G.leftEnd k} ≠ 0 := fun h ↦ hyr0 (by simpa [ν, h] using hν_sum)
    have hq_zero := eq_zero_of_sum_eq_one_of_mul_eq hq0 hq1 hL0 (measure_ne_top ν _)
      (G.map_coordProj_invMeasure_leftEnd_eq hp0 hp1 k)
    have hr2 : 2 ≤ r := by obtain ⟨m, rfl⟩ := hev_r; omega
    rw [hq_zero i₀ (hfin_ne i₀ ⟨0, G.hN k⟩ (by dsimp [i₀]; omega)),
      hq_zero i₁ (hfin_ne i₁ ⟨0, G.hN k⟩ (by dsimp [i₁]; omega))] at hν_sum
    simp only [ENNReal.ofReal_zero, add_zero, zero_mul] at hν_sum; exact hyr0 hν_sum
  · have hev_i0 : Even i₀.1 := by obtain ⟨m, rfl⟩ := hodd_r; exact ⟨m, by dsimp [i₀]; omega⟩
    have hv0 : G.v k i₀ (G.rightEnd k) = yr := by
      have h := (G.hv_odd k i₀ hev_i0).2; rw [hidx0] at h; exact h
    have hv1 : G.v k i₁ (G.rightEnd k) = yr := by
      have h := (G.hv_even k i₁ hodd_r).2; rw [hidx1] at h; exact h
    have hν_sum := G.map_coordProj_invMeasure_pair_eq hp0 hp1 k
      (hfin_ne i₀ i₁ (by dsimp [i₀, i₁]; omega)) hnotMem (G.rightEnd_mem_coordInterval k) hv0 hv1
    have hR0 : ν {G.rightEnd k} ≠ 0 := fun h ↦ hyr0 (by simpa [ν, h] using hν_sum)
    let iLast : Fin (G.N k) := ⟨G.N k - 1, Nat.sub_lt (G.hN k) one_pos⟩
    have hR_eq := G.map_coordProj_invMeasure_rightEnd_eq hp0 hp1 k; dsimp only at hR_eq
    rcases Nat.even_or_odd (G.N k - 1) with hev_last | hodd_last
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hev_last h] at hR_eq
      have hq_zero := eq_zero_of_sum_eq_one_of_mul_eq hq0 hq1 hR0 (measure_ne_top ν _) hR_eq
      have hr_lt_last : r < G.N k - 1 := by
        by_contra! hge; have hreq : r = G.N k - 1 := by omega
        rw [← hreq] at hev_last; exact (Nat.not_even_iff_odd.mpr hodd_r) hev_last
      rw [hq_zero i₀ (hfin_ne i₀ iLast (by dsimp [i₀, iLast]; omega)),
        hq_zero i₁ (hfin_ne i₁ iLast (by dsimp [i₁, iLast]; omega))] at hν_sum
      simp only [ENNReal.ofReal_zero, add_zero, zero_mul] at hν_sum; exact hyr0 hν_sum
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hodd_last)] at hR_eq
      have hL0 : ν {G.leftEnd k} ≠ 0 := fun h ↦ hR0 (by simpa [ν, h] using hR_eq)
      have hq_zero := eq_zero_of_sum_eq_one_of_mul_eq hq0 hq1 hL0 (measure_ne_top ν _)
        (G.map_coordProj_invMeasure_leftEnd_eq hp0 hp1 k)
      have h2N := G.two_le_N k
      rw [hq_zero iLast (hfin_ne iLast ⟨0, G.hN k⟩ (by dsimp [iLast]; omega)),
        ENNReal.ofReal_zero, zero_mul] at hR_eq; exact hR0 hR_eq

/-- Every interior grid hyperplane $\{x \in G.\mathrm{Domain} : x_k = y_{k, r}\}$ ($1 \le r < N_k$)
has `G.invMeasure p`-measure zero for any probability vector `p`. -/
theorem invMeasure_hyperplane_eq_zero (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (k : Fin G.n) (r : ℕ) (hr1 : 1 ≤ r) (hrN : r < G.N k) :
    G.invMeasure p {x : G.Domain | x.1 k = G.y k ⟨r, Nat.lt_succ_of_lt hrN⟩} = 0 := by
  have h := G.map_coordProj_invMeasure_interior_node_eq_zero hp0 hp1 k r hr1 hrN
  rwa [Measure.map_apply (G.measurable_coordProj k) (measurableSet_singleton _)] at h

/-- For every branch index `i` with `p i ≠ 0`, the preimage of any interior grid hyperplane under
$\Theta_{\mathbf{i}}$ has `G.invMeasure p`-measure zero. -/
theorem invMeasure_branchMap_preimage_hyperplane_eq_zero (G : GridIFS)
    {p : G.SubrectIndex → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    {i : G.SubrectIndex} (hpi : p i ≠ 0) (k : Fin G.n) (r : ℕ)
    (hr1 : 1 ≤ r) (hrN : r < G.N k) :
    G.invMeasure p (G.branchMap i ⁻¹'
      {x : G.Domain | x.1 k = G.y k ⟨r, Nat.lt_succ_of_lt hrN⟩}) = 0 := by
  let H : Set G.Domain := {x : G.Domain | x.1 k = G.y k ⟨r, Nat.lt_succ_of_lt hrN⟩}
  have hH_meas : MeasurableSet H :=
    (isClosed_singleton.preimage ((PiLp.continuous_apply 2 _ k).comp
      continuous_subtype_val)).measurableSet
  have hsum : ∑ j : G.SubrectIndex,
      ENNReal.ofReal (p j) * G.invMeasure p (G.branchMap j ⁻¹' H) = 0 := by
    have h0 := G.invMeasure_hyperplane_eq_zero hp0 hp1 k r hr1 hrN
    conv_lhs at h0 => rw [G.invMeasure_eq_sum_map hp0 hp1, finset_sum_measure_apply]
    simpa [H, smul_apply, smul_eq_mul,
      Measure.map_apply (G.lipschitzWith_branchMap _).continuous.measurable hH_meas] using h0
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i))).resolve_left
    (ENNReal.ofReal_ne_zero_iff.mpr (lt_of_le_of_ne (hp0 i) hpi.symm))

private lemma exists_hyperplane_of_subrect_inter (G : GridIFS) {i j : G.SubrectIndex}
    (hij : i ≠ j) :
    ∃ (k : Fin G.n) (r : ℕ), 1 ≤ r ∧ ∃ (hrN : r < G.N k),
      G.subrect i ∩ G.subrect j ⊆
        {x : G.Domain | x.1 k = G.y k ⟨r, Nat.lt_succ_of_lt hrN⟩} := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hij
  rcases lt_or_gt_of_ne (fun h ↦ hk (Fin.ext h) : (i k).1 ≠ (j k).1) with hab | hba
  · refine ⟨k, (i k).1 + 1, Nat.succ_pos _, Nat.lt_of_le_of_lt hab (j k).2, fun x ⟨hxi, hxj⟩ ↦ ?_⟩
    exact le_antisymm ((G.mem_subInterval_iff k (i k)).mp (hxi k)).2
      (((G.hy k).monotone (Fin.mk_le_mk.mpr hab)).trans
        ((G.mem_subInterval_iff k (j k)).mp (hxj k)).1)
  · refine ⟨k, (j k).1 + 1, Nat.succ_pos _, Nat.lt_of_le_of_lt hba (i k).2, fun x ⟨hxi, hxj⟩ ↦ ?_⟩
    exact le_antisymm ((G.mem_subInterval_iff k (j k)).mp (hxj k)).2
      (((G.hy k).monotone (Fin.mk_le_mk.mpr hba)).trans
        ((G.mem_subInterval_iff k (i k)).mp (hxi k)).1)

/-- Distinct subrectangles $R_{\mathbf{i}}$ and $R_{\mathbf{j}}$ ($\mathbf{i} \ne \mathbf{j}$)
have `G.invMeasure p`-null intersection for every probability vector `p`. -/
theorem invMeasure_subrect_inter_eq_zero (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) {i j : G.SubrectIndex} (hij : i ≠ j) :
    G.invMeasure p (G.subrect i ∩ G.subrect j) = 0 := by
  obtain ⟨k, r, hr1, hrN, hsub⟩ := G.exists_hyperplane_of_subrect_inter hij
  exact measure_mono_null hsub (G.invMeasure_hyperplane_eq_zero hp0 hp1 k r hr1 hrN)

/-- For distinct subrectangles $\mathbf{i} \ne \mathbf{j}$ with $p_{\mathbf{i}} \ne 0$, the
$\Theta_{\mathbf{i}}$-preimage of $R_{\mathbf{i}} \cap R_{\mathbf{j}}$ has `G.invMeasure p`-measure
zero. -/
theorem invMeasure_branchMap_preimage_subrect_inter_eq_zero (G : GridIFS)
    {p : G.SubrectIndex → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    {i j : G.SubrectIndex} (hij : i ≠ j) (hpi : p i ≠ 0) :
    G.invMeasure p (G.branchMap i ⁻¹' (G.subrect i ∩ G.subrect j)) = 0 := by
  obtain ⟨k, r, hr1, hrN, hsub⟩ := G.exists_hyperplane_of_subrect_inter hij
  exact measure_mono_null (Set.preimage_mono hsub)
    (G.invMeasure_branchMap_preimage_hyperplane_eq_zero hp0 hp1 hpi k r hr1 hrN)

end InvariantMeasureAndNullity

/-! ### 2. Exact Subrectangle Restriction and Change of Variables -/

section SubrectangleChangeOfVariables

/-- Exact restriction formula
$\mu_p|_{R_{\mathbf{j}}} = p_{\mathbf{j}} (\Theta_{\mathbf{j}})_* \mu_p$ for every subrectangle
index $\mathbf{j}$ and every probability vector `p`. -/
theorem restrict_invMeasure_subrect (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (j : G.SubrectIndex) :
    (G.invMeasure p).restrict (G.subrect j) =
      ENNReal.ofReal (p j) • (G.invMeasure p).map (G.branchMap j) := by
  ext E hE; have hj_meas : MeasurableSet (G.subrect j) := (G.isClosed_subrect j).measurableSet
  rw [Measure.restrict_apply hE, smul_apply, smul_eq_mul,
    Measure.map_apply (G.lipschitzWith_branchMap j).continuous.measurable hE]
  conv_lhs => rw [G.invMeasure_eq_sum_map hp0 hp1, finset_sum_measure_apply]
  simp_rw [smul_apply, smul_eq_mul,
    Measure.map_apply (G.lipschitzWith_branchMap _).continuous.measurable (hE.inter hj_meas)]
  rw [Finset.sum_eq_single j]
  · congr 2; ext x; simp [G.branchMap_mem_subrect j x]
  · intro i _ hij
    by_cases hpi : p i = 0
    · simp [hpi]
    · have hsub : G.branchMap i ⁻¹' (E ∩ G.subrect j) ⊆
          G.branchMap i ⁻¹' (G.subrect i ∩ G.subrect j) := fun _ ⟨_, hxj⟩ ↦
        ⟨G.branchMap_mem_subrect i _, hxj⟩
      rw [measure_mono_null hsub
        (G.invMeasure_branchMap_preimage_subrect_inter_eq_zero hp0 hp1 hij hpi), mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ j))

/-- Measure of each subrectangle $R_{\mathbf{j}}$ under `G.invMeasure p`:
$\mu_p(R_{\mathbf{j}}) = p_{\mathbf{j}}$. -/
theorem invMeasure_subrect (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (j : G.SubrectIndex) :
    G.invMeasure p (G.subrect j) = ENNReal.ofReal (p j) := by
  have hprob := G.isProbabilityMeasure_invMeasure hp0 hp1
  rw [← Measure.restrict_apply_univ (G.subrect j),
    G.restrict_invMeasure_subrect hp0 hp1 j, smul_apply, smul_eq_mul,
    Measure.map_apply (G.lipschitzWith_branchMap j).continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ, mul_one]

/-- Decomposition of `G.invMeasure p` as the finite sum of its restrictions to $R_{\mathbf{j}}$. -/
theorem invMeasure_eq_sum_restrict (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) :
    G.invMeasure p = ∑ j : G.SubrectIndex, (G.invMeasure p).restrict (G.subrect j) := by
  ext E hE; rw [finset_sum_measure_apply]
  have hEq : E = ⋃ j : G.SubrectIndex, (E ∩ G.subrect j) := by
    rw [← Set.inter_iUnion, G.iUnion_subrect_eq_univ, Set.inter_univ]
  have hdisj : Pairwise fun i j : G.SubrectIndex ↦
      AEDisjoint (G.invMeasure p) (E ∩ G.subrect i) (E ∩ G.subrect j) := fun i j hij ↦ by
    have hsub : (E ∩ G.subrect i) ∩ (E ∩ G.subrect j) ⊆ G.subrect i ∩ G.subrect j :=
      fun _ ⟨⟨_, hxi⟩, ⟨_, hxj⟩⟩ ↦ ⟨hxi, hxj⟩
    exact measure_mono_null hsub (G.invMeasure_subrect_inter_eq_zero hp0 hp1 hij)
  have hmeas : ∀ j : G.SubrectIndex, NullMeasurableSet (E ∩ G.subrect j) (G.invMeasure p) :=
    fun j ↦ (hE.inter (G.isClosed_subrect j).measurableSet).nullMeasurableSet
  conv_lhs => rw [hEq]
  rw [measure_iUnion₀ hdisj hmeas, tsum_fintype]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Measure.restrict_apply hE]

/-- Subrectangle splitting of Lebesgue integrals against `G.invMeasure p`:
$\int f\,d\mu_p = \sum_{\mathbf{j}} \int_{R_{\mathbf{j}}} f\,d\mu_p$. -/
theorem lintegral_invMeasure_eq_sum_subrect (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (f : G.Domain → ℝ≥0∞) :
    ∫⁻ y, f y ∂(G.invMeasure p) =
      ∑ j : G.SubrectIndex, ∫⁻ y in G.subrect j, f y ∂(G.invMeasure p) := by
  conv_lhs => rw [G.invMeasure_eq_sum_restrict hp0 hp1]
  rw [lintegral_finsetSum_measure]

private lemma measurableSet_domRestrict_preimage (G : GridIFS) {s t : Set G.Domain}
    (hs : MeasurableSet s) (ht : MeasurableSet t) {f : G.Domain → G.Domain}
    (hf : ContinuousOn f s) :
    MeasurableSet (s ∩ f ⁻¹' t) := by
  have h2 : Subtype.val '' ((s.domRestrict f) ⁻¹' t) = s ∩ f ⁻¹' t := by
    ext y; exact ⟨fun ⟨⟨y, hy⟩, hyt, hyeq⟩ ↦ hyeq ▸ ⟨hy, hyt⟩, fun ⟨hy, hyt⟩ ↦ ⟨⟨y, hy⟩, hyt, rfl⟩⟩
  rw [← h2]; exact (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr
    ((continuousOn_iff_continuous_domRestrict.mp hf).measurable ht)

/-- If a predicate holds `G.invMeasure p`-a.e. on `G.Domain`, then pulling back by
`G.branchInv j` preserves `a.e.` validity on `(G.invMeasure p).restrict (G.subrect j)`. -/
theorem ae_restrict_comp_branchInv (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (j : G.SubrectIndex)
    {P : G.Domain → Prop} (hP : ∀ᵐ x ∂(G.invMeasure p), P x) :
    ∀ᵐ y ∂((G.invMeasure p).restrict (G.subrect j)), P (G.branchInv j y) := by
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hj_meas : MeasurableSet (G.subrect j) := (G.isClosed_subrect j).measurableSet
  have hpre_meas : MeasurableSet (G.subrect j ∩ G.branchInv j ⁻¹' N) :=
    G.measurableSet_domRestrict_preimage hj_meas hN_meas (G.continuousOn_branchInv j)
  have hpre_null : G.invMeasure p (G.subrect j ∩ G.branchInv j ⁻¹' N) = 0 := by
    have h1 : G.invMeasure p (G.subrect j ∩ G.branchInv j ⁻¹' N) =
        ((G.invMeasure p).restrict (G.subrect j)) (G.subrect j ∩ G.branchInv j ⁻¹' N) := by
      rw [Measure.restrict_apply' hj_meas, Set.inter_right_comm, Set.inter_self]
    rw [h1, G.restrict_invMeasure_subrect hp0 hp1 j, smul_apply, smul_eq_mul,
      Measure.map_apply (G.lipschitzWith_branchMap j).continuous.measurable hpre_meas]
    have hpre_eq : G.branchMap j ⁻¹' (G.subrect j ∩ G.branchInv j ⁻¹' N) = N := by
      ext x; simp [G.branchInv_branchMap j x, G.branchMap_mem_subrect j x]
    rw [hpre_eq, hN_null, mul_zero]
  rw [ae_restrict_iff' hj_meas]
  filter_upwards [compl_mem_ae_iff.mpr hpre_null] with y hy hyj
  by_contra hnP; exact hy ⟨hyj, hN_sub hnP⟩

private lemma ae_restrict_comp_branchInv_eq {E : Type*} (G : GridIFS)
    {p : G.SubrectIndex → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (j : G.SubrectIndex) {φ φ₀ ψ : G.Domain → E} (hφ₀ : φ =ᵐ[G.invMeasure p] φ₀)
    (hψ : ∀ y ∈ G.subrect j, ψ y = φ₀ (G.branchInv j y)) :
    (fun y ↦ φ (G.branchInv j y)) =ᵐ[(G.invMeasure p).restrict (G.subrect j)] ψ := by
  filter_upwards [G.ae_restrict_comp_branchInv hp0 hp1 j hφ₀,
    (ae_restrict_iff' (G.isClosed_subrect j).measurableSet).mpr (Eventually.of_forall hψ)] with
    y hy1 hy2
  exact hy1.trans hy2.symm

private lemma stronglyMeasurable_extend_domRestrict {E : Type*} [NormedAddCommGroup E]
    (G : GridIFS) (j : G.SubrectIndex) {g₀ : G.Domain → E} (hg₀ : StronglyMeasurable g₀) :
    ∃ ψ : G.Domain → E, StronglyMeasurable ψ ∧ ∀ y ∈ G.subrect j, ψ y = g₀ (G.branchInv j y) := by
  refine ⟨Function.extend Subtype.val (fun y : G.subrect j ↦ g₀ (G.branchInv j y.1)) 0,
    (MeasurableEmbedding.subtype_coe (G.isClosed_subrect j).measurableSet).stronglyMeasurable_extend
      (hg₀.comp_measurable (continuousOn_iff_continuous_domRestrict.mp
        (G.continuousOn_branchInv j)).measurable) stronglyMeasurable_const,
    fun y hy ↦ Subtype.val_injective.extend_apply
      (fun u : G.subrect j ↦ g₀ (G.branchInv j u.1)) 0 ⟨y, hy⟩⟩

/-- Subrectangle Lebesgue change-of-variables identity:
$\int_{R_{\mathbf{j}}} \varphi(\Theta_{\mathbf{j}}^{-1}(y))\,d\mu_p(y) =
p_{\mathbf{j}} \int \varphi\,d\mu_p$. -/
theorem lintegral_subrect_comp_branchInv (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (j : G.SubrectIndex)
    {φ : G.Domain → ℝ≥0∞} (hφ : AEMeasurable φ (G.invMeasure p)) :
    ∫⁻ y in G.subrect j, φ (G.branchInv j y) ∂(G.invMeasure p) =
      ENNReal.ofReal (p j) * ∫⁻ x, φ x ∂(G.invMeasure p) := by
  by_cases hpj : p j = 0
  · simp [G.restrict_invMeasure_subrect hp0 hp1 j, hpj]
  · obtain ⟨φ₀, hφ₀_meas, hφ₀_eq⟩ := hφ
    let ψ : G.Domain → ℝ≥0∞ :=
      Function.extend Subtype.val (fun y : G.subrect j ↦ φ₀ (G.branchInv j y.1)) 0
    have hψ_meas : Measurable ψ :=
      (MeasurableEmbedding.subtype_coe (G.isClosed_subrect j).measurableSet).measurable_extend
        (hφ₀_meas.comp (continuousOn_iff_continuous_domRestrict.mp
          (G.continuousOn_branchInv j)).measurable) measurable_const
    have hψ_eq : ∀ y ∈ G.subrect j, ψ y = φ₀ (G.branchInv j y) := fun y hy ↦
      Subtype.val_injective.extend_apply (fun u : G.subrect j ↦ φ₀ (G.branchInv j u.1)) 0 ⟨y, hy⟩
    rw [lintegral_congr_ae (G.ae_restrict_comp_branchInv_eq hp0 hp1 j hφ₀_eq hψ_eq),
      G.restrict_invMeasure_subrect hp0 hp1 j, lintegral_smul_measure,
      lintegral_map hψ_meas (G.lipschitzWith_branchMap j).continuous.measurable,
      lintegral_congr_ae hφ₀_eq]
    congr 1; refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [hψ_eq (G.branchMap j x) (G.branchMap_mem_subrect j x), G.branchInv_branchMap]

/-- Subrectangle splitting of Bochner integrals against `G.invMeasure p`:
$\int f\,d\mu_p = \sum_{\mathbf{j}} \int_{R_{\mathbf{j}}} f\,d\mu_p$. -/
theorem integral_invMeasure_eq_sum_subrect (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : G.Domain → E} (hf : Integrable f (G.invMeasure p)) :
    ∫ y, f y ∂(G.invMeasure p) =
      ∑ j : G.SubrectIndex, ∫ y in G.subrect j, f y ∂(G.invMeasure p) := by
  conv_lhs => rw [G.invMeasure_eq_sum_restrict hp0 hp1]
  exact integral_finsetSum_measure fun j _ ↦ hf.restrict

/-- Subrectangle Bochner change-of-variables identity:
$\int_{R_{\mathbf{j}}} \varphi(\Theta_{\mathbf{j}}^{-1}(y))\,d\mu_p(y) =
p_{\mathbf{j}} \cdot \int \varphi\,d\mu_p$. -/
theorem setIntegral_subrect_comp_branchInv (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (j : G.SubrectIndex)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : G.Domain → E} (hφ : AEStronglyMeasurable φ (G.invMeasure p)) :
    ∫ y in G.subrect j, φ (G.branchInv j y) ∂(G.invMeasure p) =
      p j • ∫ x, φ x ∂(G.invMeasure p) := by
  by_cases hpj : p j = 0
  · simp [G.restrict_invMeasure_subrect hp0 hp1 j, hpj]
  · obtain ⟨φ₀, hφ₀_meas, hφ₀_eq⟩ := hφ
    obtain ⟨ψ, hψ_meas, hψ_eq⟩ := G.stronglyMeasurable_extend_domRestrict j hφ₀_meas
    rw [integral_congr_ae (G.ae_restrict_comp_branchInv_eq hp0 hp1 j hφ₀_eq hψ_eq),
      G.restrict_invMeasure_subrect hp0 hp1 j, integral_smul_measure, ENNReal.toReal_ofReal (hp0 j),
      integral_map (G.lipschitzWith_branchMap j).continuous.aemeasurable
        hψ_meas.aestronglyMeasurable, integral_congr_ae hφ₀_eq]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [hψ_eq (G.branchMap j x) (G.branchMap_mem_subrect j x), G.branchInv_branchMap]

end SubrectangleChangeOfVariables

/-! ### 3. Piecewise Subrectangle Gluing, Pullback Isometry, and $L^\infty$ Multiplication -/

section PiecewiseLpAndMultiplication

/-- Deterministic selector choosing a subrectangle index $\mathbf{j}$ with $y \in R_{\mathbf{j}}$
for each $y \in G.\mathrm{Domain}$. -/
noncomputable def subrectSelect (G : GridIFS) (y : G.Domain) : G.SubrectIndex :=
  (Set.mem_iUnion.mp (G.iUnion_subrect_eq_univ.symm ▸ Set.mem_univ y)).choose

lemma mem_subrect_subrectSelect (G : GridIFS) (y : G.Domain) :
    y ∈ G.subrect (G.subrectSelect y) :=
  (Set.mem_iUnion.mp (G.iUnion_subrect_eq_univ.symm ▸ Set.mem_univ y)).choose_spec

/-- Pointwise piecewise subrectangle gluing
$y \mapsto g_{\mathbf{j}(y)}(\Theta_{\mathbf{j}(y)}^{-1}(y))$ on `G.Domain`. -/
noncomputable def subrectPiecewiseFn (G : GridIFS)
    (g : G.SubrectIndex → G.Domain → ℝ) (y : G.Domain) : ℝ :=
  g (G.subrectSelect y) (G.branchInv (G.subrectSelect y) y)

private lemma ae_subrectSelect_eq_of_mem_subrect (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (j : G.SubrectIndex) :
    ∀ᵐ y ∂(G.invMeasure p), y ∈ G.subrect j → G.subrectSelect y = j := by
  have hnull : G.invMeasure p (⋃ i : G.SubrectIndex, ⋃ (_ : i ≠ j),
      G.subrect i ∩ G.subrect j) = 0 := measure_iUnion_null fun i ↦
    measure_iUnion_null fun hij ↦ G.invMeasure_subrect_inter_eq_zero hp0 hp1 hij
  filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy hyj
  by_contra hne
  exact hy (Set.mem_iUnion₂.mpr ⟨G.subrectSelect y, hne, ⟨G.mem_subrect_subrectSelect y, hyj⟩⟩)

/-- For every subrectangle index $\mathbf{j}$, `G.subrectPiecewiseFn g` agrees $\mu_p$-almost
everywhere on $R_{\mathbf{j}}$ with $y \mapsto g_{\mathbf{j}}(\Theta_{\mathbf{j}}^{-1}(y))$. -/
theorem subrectPiecewiseFn_ae_eq (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (g : G.SubrectIndex → G.Domain → ℝ) (j : G.SubrectIndex) :
    ∀ᵐ y ∂(G.invMeasure p), y ∈ G.subrect j →
      G.subrectPiecewiseFn g y = g j (G.branchInv j y) := by
  filter_upwards [G.ae_subrectSelect_eq_of_mem_subrect hp0 hp1 j] with y hy hyj
  rw [subrectPiecewiseFn, hy hyj]

private lemma subrectPiecewiseFn_ae_eq_restrict (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (g : G.SubrectIndex → G.Domain → ℝ) (j : G.SubrectIndex) :
    G.subrectPiecewiseFn g =ᵐ[(G.invMeasure p).restrict (G.subrect j)]
      fun y ↦ g j (G.branchInv j y) :=
  (ae_restrict_iff' (G.isClosed_subrect j).measurableSet).mpr
    (G.subrectPiecewiseFn_ae_eq hp0 hp1 g j)

lemma ae_of_restrict_subrect (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) {P : G.Domain → Prop}
    (h : ∀ j : G.SubrectIndex, ∀ᵐ y ∂((G.invMeasure p).restrict (G.subrect j)), P y) :
    ∀ᵐ y ∂(G.invMeasure p), P y := by
  rw [G.invMeasure_eq_sum_restrict hp0 hp1, ae_finsetSum_measure_iff]; exact fun j _ ↦ h j

private lemma aestronglyMeasurable_subrectPiecewiseFn (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    {g : G.SubrectIndex → G.Domain → ℝ}
    (hg : ∀ j, AEStronglyMeasurable (g j) (G.invMeasure p)) :
    AEStronglyMeasurable (G.subrectPiecewiseFn g) (G.invMeasure p) := by
  have hp_restr : ∀ j : G.SubrectIndex,
      AEStronglyMeasurable (G.subrectPiecewiseFn g) ((G.invMeasure p).restrict (G.subrect j)) :=
    fun j ↦ by
      obtain ⟨g₀, hg₀_meas, hg₀_eq⟩ := hg j
      obtain ⟨ψ, hψ_meas, hψ_eq⟩ := G.stronglyMeasurable_extend_domRestrict j hg₀_meas
      exact ⟨ψ, hψ_meas, (G.subrectPiecewiseFn_ae_eq_restrict hp0 hp1 g j).trans
        (G.ae_restrict_comp_branchInv_eq hp0 hp1 j hg₀_eq hψ_eq)⟩
  choose F hF_meas hF_eq using hp_restr
  let B : Set G.Domain :=
    ⋃ (i : G.SubrectIndex) (j : G.SubrectIndex) (_ : i ≠ j), G.subrect i ∩ G.subrect j
  have hB_meas : MeasurableSet B := MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
    MeasurableSet.iUnion fun _ ↦
      (G.isClosed_subrect i).measurableSet.inter (G.isClosed_subrect j).measurableSet
  have hB_null : G.invMeasure p B = 0 := measure_iUnion_null fun i ↦
    measure_iUnion_null fun j ↦ measure_iUnion_null fun hij ↦
      G.invMeasure_subrect_inter_eq_zero hp0 hp1 hij
  let Gfn : G.Domain → ℝ := fun y ↦ ∑ j : G.SubrectIndex, ((G.subrect j) \ B).indicator (F j) y
  refine ⟨Gfn, Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
    (hF_meas j).indicator ((G.isClosed_subrect j).measurableSet.diff hB_meas), ?_⟩
  have hN_null : ∀ j : G.SubrectIndex,
      G.invMeasure p {y : G.Domain | y ∈ G.subrect j ∧ G.subrectPiecewiseFn g y ≠ F j y} = 0 :=
    fun j ↦ by
      have hsub : {y : G.Domain | y ∈ G.subrect j ∧ G.subrectPiecewiseFn g y ≠ F j y} ⊆
          {y : G.Domain | G.subrectPiecewiseFn g y ≠ F j y} ∩ G.subrect j :=
        fun _ ⟨hy1, hy2⟩ ↦ ⟨hy2, hy1⟩
      refine measure_mono_null hsub ?_
      rw [← Measure.restrict_apply' (G.isClosed_subrect j).measurableSet]; exact ae_iff.mp (hF_eq j)
  have hunion_null : G.invMeasure p (B ∪ ⋃ j : G.SubrectIndex,
      {y : G.Domain | y ∈ G.subrect j ∧ G.subrectPiecewiseFn g y ≠ F j y}) = 0 :=
    measure_union_null hB_null (measure_iUnion_null hN_null)
  filter_upwards [compl_mem_ae_iff.mpr hunion_null] with y hy
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or,
    not_exists, not_and] at hy
  rcases hy with ⟨hyB, hyF⟩
  obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp (G.iUnion_subrect_eq_univ.symm ▸ Set.mem_univ y)
  have hsum_eq : Gfn y = F j y := by
    dsimp [Gfn]; rw [Finset.sum_eq_single j]
    · exact Set.indicator_of_mem (show y ∈ G.subrect j \ B from ⟨hyj, hyB⟩) (F j)
    · intro i _ hij
      exact Set.indicator_of_notMem (show y ∉ G.subrect i \ B from fun ⟨hyi, _⟩ ↦
        hyB (Set.mem_iUnion₂.mpr ⟨i, j, Set.mem_iUnion.mpr ⟨hij, hyi, hyj⟩⟩)) (F i)
    · intro h; exact False.elim (h (Finset.mem_univ j))
  rw [hsum_eq]; exact Classical.not_not.mp (hyF j hyj)

private lemma aestronglyMeasurable_of_piecewisePullback (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) {f : G.Domain → ℝ}
    (hF : AEStronglyMeasurable (G.subrectPiecewiseFn fun _ ↦ f) (G.invMeasure p)) :
    AEStronglyMeasurable f (G.invMeasure p) := by
  obtain ⟨j₀, hpj₀⟩ := G.exists_pos_weight hp1
  have hrestr : AEStronglyMeasurable (fun y ↦ f (G.branchInv j₀ y))
      ((G.invMeasure p).restrict (G.subrect j₀)) :=
    hF.restrict.congr (G.subrectPiecewiseFn_ae_eq_restrict hp0 hp1 (fun _ ↦ f) j₀)
  rw [G.restrict_invMeasure_subrect hp0 hp1 j₀] at hrestr
  obtain ⟨h₀, hh₀_meas, hh₀_eq⟩ := hrestr
  have hmap : (fun y ↦ f (G.branchInv j₀ y)) =ᵐ[(G.invMeasure p).map (G.branchMap j₀)] h₀ := by
    rw [EventuallyEq, ae_iff, smul_apply, smul_eq_mul,
      mul_eq_zero_iff_left (ENNReal.ofReal_ne_zero_iff.mpr hpj₀)] at hh₀_eq
    exact ae_iff.mpr hh₀_eq
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hmap
  refine ⟨fun x ↦ h₀ (G.branchMap j₀ x),
    hh₀_meas.comp_measurable (G.lipschitzWith_branchMap j₀).continuous.measurable, ?_⟩
  have hpre_null : G.invMeasure p (G.branchMap j₀ ⁻¹' N) = 0 := by
    rw [← Measure.map_apply (G.lipschitzWith_branchMap j₀).continuous.measurable hN_meas]
    exact hN_null
  filter_upwards [compl_mem_ae_iff.mpr hpre_null] with x hx
  by_contra hne; exact hx (hN_sub (by simpa [G.branchInv_branchMap] using hne))

/-- Power-$q$ norm identity for piecewise subrectangle gluing when $0 < q < \infty$:
$\|G.\mathrm{subrectPiecewiseFn}\,g\|_{L^q(\mu_p)}^q =
\sum_{\mathbf{j}} p_{\mathbf{j}} \|g_{\mathbf{j}}\|_{L^q(\mu_p)}^q$. -/
theorem eLpNorm_subrectPiecewiseFn_rpow (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) {q : ℝ≥0∞} (hq0 : 0 < q.toReal)
    {g : G.SubrectIndex → G.Domain → ℝ}
    (hg : ∀ j, AEStronglyMeasurable (g j) (G.invMeasure p)) :
    eLpNorm (G.subrectPiecewiseFn g) q (G.invMeasure p) ^ q.toReal =
      ∑ j : G.SubrectIndex,
        ENNReal.ofReal (p j) * eLpNorm (g j) q (G.invMeasure p) ^ q.toReal := by
  obtain ⟨hq_pos, hq_top⟩ := ENNReal.toReal_pos_iff.mp hq0
  have hrpow : ∀ (h : G.Domain → ℝ), AEStronglyMeasurable h (G.invMeasure p) →
      eLpNorm h q (G.invMeasure p) ^ q.toReal = ∫⁻ y, ‖h y‖ₑ ^ q.toReal ∂(G.invMeasure p) :=
    fun h hh ↦ by rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_pos.ne' hq_top.ne hh,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  rw [hrpow _ (G.aestronglyMeasurable_subrectPiecewiseFn hp0 hp1 hg),
    G.lintegral_invMeasure_eq_sum_subrect hp0 hp1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcongr : (fun y ↦ ‖G.subrectPiecewiseFn g y‖ₑ ^ q.toReal) =ᵐ[(G.invMeasure p).restrict
      (G.subrect j)] fun y ↦ ‖g j (G.branchInv j y)‖ₑ ^ q.toReal :=
    (G.subrectPiecewiseFn_ae_eq_restrict hp0 hp1 g j).mono fun y hy ↦ by dsimp only; rw [hy]
  rw [lintegral_congr_ae hcongr, G.lintegral_subrect_comp_branchInv hp0 hp1 j
    ((hg j).eNorm.pow_const q.toReal), hrpow _ (hg j)]

private lemma eLpNormEssSup_subrectPiecewiseFn_le (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (g : G.SubrectIndex → G.Domain → ℝ) :
    eLpNormEssSup (G.subrectPiecewiseFn g) (G.invMeasure p) ≤
      Finset.univ.sup fun j : G.SubrectIndex ↦ eLpNormEssSup (g j) (G.invMeasure p) := by
  let M : ℝ≥0∞ := Finset.univ.sup fun j : G.SubrectIndex ↦ eLpNormEssSup (g j) (G.invMeasure p)
  refine eLpNormEssSup_le_of_ae_eNorm_bound (G.ae_of_restrict_subrect hp0 hp1 fun j ↦ ?_)
  have hae : ∀ᵐ x ∂(G.invMeasure p), ‖g j x‖ₑ ≤ M := ae_le_eLpNormEssSup.mono fun x hx ↦
    hx.trans (Finset.le_sup (f := fun i ↦ eLpNormEssSup (g i) (G.invMeasure p)) (Finset.mem_univ j))
  filter_upwards [G.subrectPiecewiseFn_ae_eq_restrict hp0 hp1 g j,
    G.ae_restrict_comp_branchInv hp0 hp1 j hae] with y hy1 hy2
  simpa [hy1] using hy2

/-- Piecewise subrectangle gluing preserves `MemLp` for every exponent $q \in [0, \infty]$. -/
theorem memLp_subrectPiecewiseFn (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) {q : ℝ≥0∞}
    {g : G.SubrectIndex → G.Domain → ℝ}
    (hg : ∀ j, MemLp (g j) q (G.invMeasure p)) :
    MemLp (G.subrectPiecewiseFn g) q (G.invMeasure p) := by
  change eLpNorm (G.subrectPiecewiseFn g) q (G.invMeasure p) < ⊤
  have hae : ∀ j, AEStronglyMeasurable (g j) (G.invMeasure p) := fun j ↦ (hg j).aestronglyMeasurable
  have hF_meas := G.aestronglyMeasurable_subrectPiecewiseFn hp0 hp1 hae
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [hF_meas]
  rcases eq_or_ne q ⊤ with rfl | hqtop
  · rw [eLpNorm_exponent_top hF_meas]
    refine (G.eLpNormEssSup_subrectPiecewiseFn_le hp0 hp1 g).trans_lt ?_
    rw [Finset.sup_lt_iff ENNReal.zero_lt_top]
    intro j _; simpa [eLpNorm_exponent_top (hae j)] using (hg j).eLpNorm_lt_top
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    rw [← ENNReal.rpow_lt_top_iff_of_pos hq_pos,
      G.eLpNorm_subrectPiecewiseFn_rpow hp0 hp1 hq_pos hae, ENNReal.sum_lt_top]
    intro j _
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hq_pos.le (hg j).eLpNorm_ne_top)

private lemma eLpNormEssSup_le_piecewisePullback (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) {f : G.Domain → ℝ}
    (hf : AEStronglyMeasurable f (G.invMeasure p)) :
    eLpNormEssSup f (G.invMeasure p) ≤
      eLpNormEssSup (G.subrectPiecewiseFn fun _ ↦ f) (G.invMeasure p) := by
  obtain ⟨j₀, hpj₀⟩ := G.exists_pos_weight hp1
  obtain ⟨f₀, hf₀_meas, hf₀_eq⟩ := hf
  let N := eLpNormEssSup (G.subrectPiecewiseFn fun _ ↦ f) (G.invMeasure p)
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  have hae_f₀ : ∀ᵐ y ∂((G.invMeasure p).restrict (G.subrect j₀)),
      ‖f₀ (G.branchInv j₀ y)‖ₑ ≤ N := by
    filter_upwards [ae_restrict_of_ae (ae_le_eLpNormEssSup :
        ∀ᵐ y ∂(G.invMeasure p), ‖G.subrectPiecewiseFn (fun _ ↦ f) y‖ₑ ≤ N),
      G.subrectPiecewiseFn_ae_eq_restrict hp0 hp1 (fun _ ↦ f) j₀,
      G.ae_restrict_comp_branchInv hp0 hp1 j₀ hf₀_eq] with y h1 h2 h3
    simpa [h2, h3] using h1
  rw [G.restrict_invMeasure_subrect hp0 hp1 j₀] at hae_f₀
  have hae_map : ∀ᵐ y ∂((G.invMeasure p).map (G.branchMap j₀)),
      ‖f₀ (G.branchInv j₀ y)‖ₑ ≤ N := by
    rw [ae_iff, smul_apply, smul_eq_mul,
      mul_eq_zero_iff_left (ENNReal.ofReal_ne_zero_iff.mpr hpj₀)] at hae_f₀; exact ae_iff.mpr hae_f₀
  have hsub_meas : Measurable ((G.subrect j₀).domRestrict (G.branchInv j₀)) :=
    (continuousOn_iff_continuous_domRestrict.mp (G.continuousOn_branchInv j₀)).measurable
  let M₀ : Set G.Domain := G.subrect j₀ ∩ Subtype.val ''
    (((G.subrect j₀).domRestrict fun y ↦ ‖f₀ (G.branchInv j₀ y)‖ₑ) ⁻¹' {c | ¬ c ≤ N})
  have hM₀_meas : MeasurableSet M₀ := (G.isClosed_subrect j₀).measurableSet.inter
    ((MeasurableEmbedding.subtype_coe (G.isClosed_subrect j₀).measurableSet).measurableSet_image.mpr
      ((hf₀_meas.eNorm.comp hsub_meas) (measurableSet_le measurable_id measurable_const).compl))
  have hpre_null : G.invMeasure p (G.branchMap j₀ ⁻¹' M₀) = 0 := by
    rw [← Measure.map_apply (G.lipschitzWith_branchMap j₀).continuous.measurable hM₀_meas]
    exact measure_mono_null (fun y ⟨_, ⟨u, hu, huy⟩⟩ ↦ by simpa [← huy] using hu)
      (ae_iff.mp hae_map)
  filter_upwards [hf₀_eq, compl_mem_ae_iff.mpr hpre_null] with x hfx hx
  by_contra hlt; apply hx; refine ⟨G.branchMap_mem_subrect j₀ x,
    ⟨⟨G.branchMap j₀ x, G.branchMap_mem_subrect j₀ x⟩, ?_, rfl⟩⟩
  change ¬ ‖f₀ (G.branchInv j₀ (G.branchMap j₀ x))‖ₑ ≤ N
  simpa [G.branchInv_branchMap, hfx] using hlt

/-- Exact $L^q$ seminorm invariance under piecewise subrectangle pullback for every
$q \in [0, \infty]$. -/
theorem eLpNorm_piecewisePullbackFn (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (q : ℝ≥0∞) (f : G.Domain → ℝ) :
    eLpNorm (G.subrectPiecewiseFn fun _ ↦ f) q (G.invMeasure p) =
      eLpNorm f q (G.invMeasure p) := by
  by_cases hf : AEStronglyMeasurable f (G.invMeasure p)
  · have hF := G.aestronglyMeasurable_subrectPiecewiseFn hp0 hp1 (fun _ ↦ hf)
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [hf, hF]
    rcases eq_or_ne q ⊤ with rfl | hqtop
    · rw [eLpNorm_exponent_top hF, eLpNorm_exponent_top hf]
      exact le_antisymm ((G.eLpNormEssSup_subrectPiecewiseFn_le hp0 hp1 (fun _ ↦ f)).trans
        (Finset.sup_le fun _ _ ↦ le_rfl)) (G.eLpNormEssSup_le_piecewisePullback hp0 hp1 hf)
    · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
      exact (ENNReal.rpow_left_injective hq_pos.ne') (by
        dsimp only
        rw [G.eLpNorm_subrectPiecewiseFn_rpow hp0 hp1 hq_pos (fun _ ↦ hf), ← Finset.sum_mul,
          ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hp0 j), hp1, ENNReal.ofReal_one, one_mul])
  · have hF : ¬ AEStronglyMeasurable (G.subrectPiecewiseFn fun _ ↦ f) (G.invMeasure p) :=
      fun h ↦ hf (G.aestronglyMeasurable_of_piecewisePullback hp0 hp1 h)
    rw [eLpNorm_of_not_aestronglyMeasurable hF, eLpNorm_of_not_aestronglyMeasurable hf]

/-- Bundled piecewise subrectangle gluing operator on $L^q(G.\mathrm{Domain}, \mu_p)$ for
$q \in [0, \infty]$. -/
noncomputable def subrectPiecewiseLp (G : GridIFS) (p : G.SubrectIndex → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (q : ℝ≥0∞)
    (gBranches : G.SubrectIndex → Lp ℝ q (G.invMeasure p)) :
    Lp ℝ q (G.invMeasure p) :=
  (G.memLp_subrectPiecewiseFn hp0 hp1 (fun j ↦ Lp.memLp (gBranches j))).toLp
    (G.subrectPiecewiseFn fun j ↦ gBranches j)

/-- Almost-everywhere branch evaluation of `G.subrectPiecewiseLp` on each subrectangle
$R_{\mathbf{j}}$. -/
theorem subrectPiecewiseLp_ae_eq (G : GridIFS) (p : G.SubrectIndex → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (q : ℝ≥0∞)
    (gBranches : G.SubrectIndex → Lp ℝ q (G.invMeasure p)) (j : G.SubrectIndex) :
    ∀ᵐ y ∂(G.invMeasure p), y ∈ G.subrect j →
      (G.subrectPiecewiseLp p hp0 hp1 q gBranches : G.Domain → ℝ) y =
        (gBranches j : G.Domain → ℝ) (G.branchInv j y) := by
  filter_upwards [MemLp.coeFn_toLp (G.memLp_subrectPiecewiseFn hp0 hp1
    (fun i ↦ Lp.memLp (gBranches i))), G.subrectPiecewiseFn_ae_eq hp0 hp1
    (fun i ↦ gBranches i) j] with y hy1 hy2 hyj
  exact hy1.symm ▸ hy2 hyj

/-- Power-$q$ norm identity for `G.subrectPiecewiseLp` when $1 \le q < \infty$. -/
theorem norm_subrectPiecewiseLp_rpow (G : GridIFS) (p : G.SubrectIndex → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    (gBranches : G.SubrectIndex → Lp ℝ q (G.invMeasure p)) :
    ‖G.subrectPiecewiseLp p hp0 hp1 q gBranches‖ ^ q.toReal =
      ∑ j : G.SubrectIndex, p j * ‖gBranches j‖ ^ q.toReal := by
  have hq_pos : 0 < q.toReal :=
    ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q))) hq_top
  have hcoe := MemLp.coeFn_toLp
    (G.memLp_subrectPiecewiseFn hp0 hp1 (fun i ↦ Lp.memLp (gBranches i)))
  have heq : eLpNorm (⇑(G.subrectPiecewiseLp p hp0 hp1 q gBranches)) q (G.invMeasure p) ^
      q.toReal =
      ∑ j : G.SubrectIndex, ENNReal.ofReal (p j) *
        eLpNorm (⇑(gBranches j)) q (G.invMeasure p) ^ q.toReal := by
    dsimp only [subrectPiecewiseLp]
    rw [eLpNorm_congr_ae hcoe, G.eLpNorm_subrectPiecewiseFn_rpow hp0 hp1 hq_pos
      (fun j ↦ Lp.aestronglyMeasurable (gBranches j))]
  have hreal := congrArg ENNReal.toReal heq
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_sum (fun j _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hq_pos.le (Lp.eLpNorm_ne_top (gBranches j))))] at hreal
  rw [Lp.norm_def, hreal]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp0 j), ← ENNReal.toReal_rpow, Lp.norm_def]

lemma norm_subrectPiecewiseLp_const (G : GridIFS) (p : G.SubrectIndex → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (q : ℝ≥0∞)
    (f : Lp ℝ q (G.invMeasure p)) :
    ‖G.subrectPiecewiseLp p hp0 hp1 q (fun _ ↦ f)‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  have hcoe := MemLp.coeFn_toLp
    (G.memLp_subrectPiecewiseFn hp0 hp1 (fun _ : G.SubrectIndex ↦ Lp.memLp f))
  exact congrArg ENNReal.toReal
    ((eLpNorm_congr_ae hcoe).trans (G.eLpNorm_piecewisePullbackFn hp0 hp1 q f))

/-- Bounded linear pullback operator
$f \mapsto \sum_{\mathbf{j}} \mathbf{1}_{R_{\mathbf{j}}} \cdot (f \circ \Theta_{\mathbf{j}}^{-1})$
on $L^q(G.\mathrm{Domain}, \mu_p)$ for $1 \le q \le \infty$. -/
noncomputable def subrectPullback (G : GridIFS) (p : G.SubrectIndex → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ G.subrectPiecewiseLp p hp0 hp1 q (fun _ ↦ f)
      map_add' := fun f g ↦ Lp.ext (G.ae_of_restrict_subrect hp0 hp1 fun j ↦ by
        filter_upwards
          [ae_restrict_of_ae (G.subrectPiecewiseLp_ae_eq p hp0 hp1 q (fun _ ↦ f + g) j),
           ae_restrict_of_ae (G.subrectPiecewiseLp_ae_eq p hp0 hp1 q (fun _ ↦ f) j),
           ae_restrict_of_ae (G.subrectPiecewiseLp_ae_eq p hp0 hp1 q (fun _ ↦ g) j),
           ae_restrict_of_ae (Lp.coeFn_add (G.subrectPiecewiseLp p hp0 hp1 q fun _ ↦ f)
             (G.subrectPiecewiseLp p hp0 hp1 q fun _ ↦ g)),
           G.ae_restrict_comp_branchInv hp0 hp1 j (Lp.coeFn_add f g),
           self_mem_ae_restrict (G.isClosed_subrect j).measurableSet] with
          y hfg hf hg hsum hcomp hy
        rw [hfg hy, hsum, Pi.add_apply, hf hy, hg hy]; exact hcomp)
      map_smul' := fun c f ↦ Lp.ext (G.ae_of_restrict_subrect hp0 hp1 fun j ↦ by
        filter_upwards
          [ae_restrict_of_ae (G.subrectPiecewiseLp_ae_eq p hp0 hp1 q (fun _ ↦ c • f) j),
           ae_restrict_of_ae (G.subrectPiecewiseLp_ae_eq p hp0 hp1 q (fun _ ↦ f) j),
           ae_restrict_of_ae (Lp.coeFn_smul c (G.subrectPiecewiseLp p hp0 hp1 q fun _ ↦ f)),
           G.ae_restrict_comp_branchInv hp0 hp1 j (Lp.coeFn_smul c f),
           self_mem_ae_restrict (G.isClosed_subrect j).measurableSet] with
          y hcf hf hcs hcomp hy
        rw [hcf hy, RingHom.id_apply, hcs, Pi.smul_apply, hf hy]; exact hcomp) }
    1 (fun f ↦ by rw [one_mul]; exact (G.norm_subrectPiecewiseLp_const p hp0 hp1 q f).le)

/-- `G.subrectPullback p hp0 hp1 q` is an exact linear isometry on
$L^q(G.\mathrm{Domain}, \mu_p)$. -/
@[simp]
theorem norm_subrectPullback (G : GridIFS) (p : G.SubrectIndex → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (f : Lp ℝ q (G.invMeasure p)) :
    ‖G.subrectPullback p hp0 hp1 q f‖ = ‖f‖ :=
  G.norm_subrectPiecewiseLp_const p hp0 hp1 q f

/-- Almost-everywhere branch evaluation of `G.subrectPullback` on each subrectangle
$R_{\mathbf{j}}$. -/
theorem subrectPullback_ae_eq (G : GridIFS) (p : G.SubrectIndex → ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (f : Lp ℝ q (G.invMeasure p)) (j : G.SubrectIndex) :
    ∀ᵐ y ∂(G.invMeasure p), y ∈ G.subrect j →
      (G.subrectPullback p hp0 hp1 q f : G.Domain → ℝ) y =
        (f : G.Domain → ℝ) (G.branchInv j y) :=
  G.subrectPiecewiseLp_ae_eq p hp0 hp1 q (fun _ ↦ f) j

/-- Continuous bilinear multiplication operator
$L^\infty(G.\mathrm{Domain}, \mu_p) \times L^q(G.\mathrm{Domain}, \mu_p) \to
L^q(G.\mathrm{Domain}, \mu_p)$ for $1 \le q \le \infty$. -/
noncomputable def mulLInfLp (G : GridIFS) (p : G.SubrectIndex → ℝ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp ℝ ⊤ (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p) →L[ℝ] Lp ℝ q (G.invMeasure p) :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (G.invMeasure p) ⊤ q q

/-- Almost-everywhere pointwise multiplication identity for `G.mulLInfLp`. -/
theorem mulLInfLp_ae_eq (G : GridIFS) (p : G.SubrectIndex → ℝ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (α : Lp ℝ ⊤ (G.invMeasure p))
    (f : Lp ℝ q (G.invMeasure p)) :
    (G.mulLInfLp p q α f : G.Domain → ℝ) =ᵐ[G.invMeasure p]
      fun y ↦ (α : G.Domain → ℝ) y * (f : G.Domain → ℝ) y := by
  simpa [mulLInfLp] using (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder α f

/-- Norm bound $\| \alpha f \|_{L^q(\mu_p)} \le \|\alpha\|_{L^\infty(\mu_p)} \|f\|_{L^q(\mu_p)}$. -/
theorem norm_mulLInfLp_le (G : GridIFS) (p : G.SubrectIndex → ℝ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (α : Lp ℝ ⊤ (G.invMeasure p))
    (f : Lp ℝ q (G.invMeasure p)) :
    ‖G.mulLInfLp p q α f‖ ≤ ‖α‖ * ‖f‖ :=
  ((ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le (r := q) α f).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) (norm_nonneg α)) (norm_nonneg f)).trans_eq
      (by rw [one_mul]))

/-- Operator norm bound $\| M_\alpha \|_{L^q \to L^q} \le \|\alpha\|_{L^\infty(\mu_p)}$. -/
theorem opNorm_mulLInfLp_le (G : GridIFS) (p : G.SubrectIndex → ℝ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (α : Lp ℝ ⊤ (G.invMeasure p)) :
    ‖G.mulLInfLp p q α‖ ≤ ‖α‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg α) (G.norm_mulLInfLp_le p q α)

end PiecewiseLpAndMultiplication

/-! ### 4. Atomlessness and Infinite-Dimensionality of `Lp ℝ q (G.invMeasure p)` -/

section AtomlessAndInfiniteDimensional

private lemma strictMonoOn_of_continuousOn_injOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hinj : Set.InjOn f (Set.Icc a b))
    (hfab : f a < f b) :
    StrictMonoOn f (Set.Icc a b) := by
  intro x hx y hy hxy; by_contra! hyx
  rcases eq_or_lt_of_le hyx with heq | hlt
  · exact hxy.ne (hinj hy hx heq).symm
  · rcases lt_trichotomy (f a) (f y) with hay | hay | hya
    · obtain ⟨z, hz, hzy⟩ :=
        intermediate_value_Icc hx.1 (hcont.mono (Set.Icc_subset_Icc_right hx.2)) ⟨hay.le, hlt.le⟩
      have hzy_eq : z = y := hinj ⟨hz.1, hz.2.trans hx.2⟩ hy hzy; linarith [hz.2]
    · have hya_eq : y = a := hinj hy ⟨le_rfl, hab.le⟩ hay.symm; linarith [hx.1]
    · obtain ⟨z, hz, hza⟩ :=
        intermediate_value_Icc hy.2 (hcont.mono (Set.Icc_subset_Icc_left hy.1)) ⟨hya.le, hfab.le⟩
      have hza_eq : z = a := hinj ⟨hy.1.trans hz.1, hz.2⟩ ⟨le_rfl, hab.le⟩ hza
      linarith [hx.1, hz.1]

private lemma strictAntiOn_of_continuousOn_injOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hinj : Set.InjOn f (Set.Icc a b))
    (hfba : f b < f a) :
    StrictAntiOn f (Set.Icc a b) :=
  fun _ hx _ hy hxy ↦ neg_lt_neg_iff.mp (strictMonoOn_of_continuousOn_injOn hab hcont.neg
    (fun _ hu _ hv h ↦ hinj hu hv (neg_inj.mp h)) (neg_lt_neg hfba) hx hy hxy)

private lemma v_strictMonoOn (G : GridIFS) (k : Fin G.n) (a : Fin (G.N k)) (hev : Even a.1) :
    StrictMonoOn (G.v k a) (G.coordInterval k) :=
  strictMonoOn_of_continuousOn_injOn (G.leftEnd_lt_rightEnd k) (G.continuousOn_v k a)
    (G.hv_inj k a) (by
      have h := G.hv_odd k a hev; change G.v k a (G.leftEnd k) = G.y k ⟨a.1, Nat.lt_succ_of_lt a.2⟩
        ∧ G.v k a (G.rightEnd k) = G.y k ⟨a.1 + 1, Nat.succ_lt_succ a.2⟩ at h
      rw [h.1, h.2]; exact G.hy k (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))

private lemma v_strictAntiOn (G : GridIFS) (k : Fin G.n) (a : Fin (G.N k)) (hodd : Odd a.1) :
    StrictAntiOn (G.v k a) (G.coordInterval k) :=
  strictAntiOn_of_continuousOn_injOn (G.leftEnd_lt_rightEnd k) (G.continuousOn_v k a)
    (G.hv_inj k a) (by
      have h := G.hv_even k a hodd; change G.v k a (G.leftEnd k) = G.y k ⟨a.1 + 1,
        Nat.succ_lt_succ a.2⟩ ∧ G.v k a (G.rightEnd k) = G.y k ⟨a.1, Nat.lt_succ_of_lt a.2⟩ at h
      rw [h.1, h.2]; exact G.hy k (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))

private def cellEndpoints (G : GridIFS) (k : Fin G.n) : List (Fin (G.N k)) → ℝ × ℝ
  | [] => (G.leftEnd k, G.rightEnd k)
  | a :: w =>
    let p := cellEndpoints G k w
    if Even a.1 then (G.v k a p.1, G.v k a p.2) else (G.v k a p.2, G.v k a p.1)

private lemma cellEndpoints_spec (G : GridIFS) (k : Fin G.n) (w : List (Fin (G.N k))) :
    G.leftEnd k ≤ (G.cellEndpoints k w).1 ∧
      (G.cellEndpoints k w).1 < (G.cellEndpoints k w).2 ∧
      (G.cellEndpoints k w).2 ≤ G.rightEnd k ∧
      Dynamics.ifsCell (G.v k) (G.coordInterval k) w =
        Set.Icc (G.cellEndpoints k w).1 (G.cellEndpoints k w).2 := by
  induction w with
  | nil => exact ⟨le_rfl, G.leftEnd_lt_rightEnd k, le_rfl, Dynamics.ifsCell_nil _ _⟩
  | cons a w ih =>
    rcases ih with ⟨hL, hlt, hR, himg⟩; rw [Dynamics.ifsCell_cons, himg]
    have hp1 : (G.cellEndpoints k w).1 ∈ G.coordInterval k := ⟨hL, hlt.le.trans hR⟩
    have hp2 : (G.cellEndpoints k w).2 ∈ G.coordInterval k := ⟨hL.trans hlt.le, hR⟩
    have hv1 := G.subInterval_subset_coordInterval k a (G.hv_mapsTo k a hp1)
    have hv2 := G.subInterval_subset_coordInterval k a (G.hv_mapsTo k a hp2)
    have hsub : Set.Icc (G.cellEndpoints k w).1 (G.cellEndpoints k w).2 ⊆ G.coordInterval k :=
      fun _ ⟨hu1, hu2⟩ ↦ ⟨hL.trans hu1, hu2.trans hR⟩
    rcases Nat.even_or_odd a.1 with hev | hodd
    · have hmono := G.v_strictMonoOn k a hev
      rw [show G.cellEndpoints k (a :: w) = (G.v k a (G.cellEndpoints k w).1,
        G.v k a (G.cellEndpoints k w).2) by simp [cellEndpoints, hev]]
      refine ⟨hv1.1, hmono hp1 hp2 hlt, hv2.2, Set.Subset.antisymm ?_
        (fun z hz ↦ intermediate_value_Icc hlt.le ((G.continuousOn_v k a).mono hsub) hz)⟩
      rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩; exact ⟨hmono.monotoneOn hp1 ⟨hL.trans hu1, hu2.trans hR⟩ hu1,
        hmono.monotoneOn ⟨hL.trans hu1, hu2.trans hR⟩ hp2 hu2⟩
    · have hanti := G.v_strictAntiOn k a hodd
      rw [show G.cellEndpoints k (a :: w) = (G.v k a (G.cellEndpoints k w).2,
        G.v k a (G.cellEndpoints k w).1) by
          simp [cellEndpoints, Nat.not_even_iff_odd.mpr hodd]]
      refine ⟨hv2.1, hanti hp1 hp2 hlt, hv1.2, Set.Subset.antisymm ?_
        (fun z hz ↦ intermediate_value_Icc' hlt.le ((G.continuousOn_v k a).mono hsub) hz)⟩
      rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩; exact ⟨hanti.antitoneOn ⟨hL.trans hu1, hu2.trans hR⟩ hp2 hu2,
        hanti.antitoneOn hp1 ⟨hL.trans hu1, hu2.trans hR⟩ hu1⟩

private lemma cellEndpoints_cons_mem_subInterval (G : GridIFS) (k : Fin G.n)
    (a : Fin (G.N k)) (w : List (Fin (G.N k))) :
    (G.cellEndpoints k (a :: w)).1 ∈ G.subInterval k a ∧
      (G.cellEndpoints k (a :: w)).2 ∈ G.subInterval k a := by
  obtain ⟨hL, hlt, hR, _⟩ := G.cellEndpoints_spec k w
  have h1 := G.hv_mapsTo k a (⟨hL, hlt.le.trans hR⟩ : (G.cellEndpoints k w).1 ∈ G.coordInterval k)
  have h2 := G.hv_mapsTo k a (⟨hL.trans hlt.le, hR⟩ : (G.cellEndpoints k w).2 ∈ G.coordInterval k)
  dsimp only [cellEndpoints]; split_ifs <;> first | exact ⟨h1, h2⟩ | exact ⟨h2, h1⟩

private lemma cellEndpoints_disjoint_interiors (G : GridIFS) (k : Fin G.n) :
    ∀ {m : ℕ} {w₁ w₂ : List (Fin (G.N k))},
      w₁.length = m → w₂.length = m → w₁ ≠ w₂ →
      (G.cellEndpoints k w₁).2 ≤ (G.cellEndpoints k w₂).1 ∨
        (G.cellEndpoints k w₂).2 ≤ (G.cellEndpoints k w₁).1
  | 0, [], [], _, _, hne => absurd rfl hne
  | m + 1, a₁ :: v₁, a₂ :: v₂, hw1, hw2, hne => by
    obtain ⟨hL1, hlt1, hR1, _⟩ := G.cellEndpoints_spec k v₁
    obtain ⟨hL2, hlt2, hR2, _⟩ := G.cellEndpoints_spec k v₂
    have hp11 : (G.cellEndpoints k v₁).1 ∈ G.coordInterval k := ⟨hL1, hlt1.le.trans hR1⟩
    have hp12 : (G.cellEndpoints k v₁).2 ∈ G.coordInterval k := ⟨hL1.trans hlt1.le, hR1⟩
    have hp21 : (G.cellEndpoints k v₂).1 ∈ G.coordInterval k := ⟨hL2, hlt2.le.trans hR2⟩
    have hp22 : (G.cellEndpoints k v₂).2 ∈ G.coordInterval k := ⟨hL2.trans hlt2.le, hR2⟩
    rcases eq_or_ne a₁ a₂ with rfl | ha
    · have ih := G.cellEndpoints_disjoint_interiors k (Nat.succ.inj hw1) (Nat.succ.inj hw2)
        (fun h ↦ hne (congrArg (a₁ :: ·) h))
      rcases Nat.even_or_odd a₁.1 with hev | hodd
      · simp only [cellEndpoints, hev, ↓reduceIte]
        exact ih.elim (fun h ↦ Or.inl ((G.v_strictMonoOn k a₁ hev).monotoneOn hp12 hp21 h))
          (fun h ↦ Or.inr ((G.v_strictMonoOn k a₁ hev).monotoneOn hp22 hp11 h))
      · simp only [cellEndpoints, Nat.not_even_iff_odd.mpr hodd, ↓reduceIte]
        exact ih.elim (fun h ↦ Or.inr ((G.v_strictAntiOn k a₁ hodd).antitoneOn hp12 hp21 h))
          (fun h ↦ Or.inl ((G.v_strictAntiOn k a₁ hodd).antitoneOn hp22 hp11 h))
    · rcases lt_or_gt_of_ne (fun h ↦ ha (Fin.ext h)) with hab | hba
      · exact Or.inl (((G.mem_subInterval_iff k a₁).mp
          (G.cellEndpoints_cons_mem_subInterval k a₁ v₁).2).2.trans (((G.hy k).monotone
          (Fin.mk_le_mk.mpr hab)).trans ((G.mem_subInterval_iff k a₂).mp
          (G.cellEndpoints_cons_mem_subInterval k a₂ v₂).1).1))
      · exact Or.inr (((G.mem_subInterval_iff k a₂).mp
          (G.cellEndpoints_cons_mem_subInterval k a₂ v₂).2).2.trans (((G.hy k).monotone
          (Fin.mk_le_mk.mpr hba)).trans ((G.mem_subInterval_iff k a₁).mp
          (G.cellEndpoints_cons_mem_subInterval k a₁ v₁).1).1))

private lemma icc_overlap_endpoints {a₁ b₁ a₂ b₂ z : ℝ} (h1 : a₁ ≤ z) (h2 : z ≤ b₁)
    (h3 : a₂ ≤ z) (h4 : z ≤ b₂) (hdisj : b₁ ≤ a₂ ∨ b₂ ≤ a₁) :
    (b₁ = z ∧ a₂ = z) ∨ (b₂ = z ∧ a₁ = z) := by
  rcases hdisj with h | h <;> [exact Or.inl ⟨by linarith, by linarith⟩;
    exact Or.inr ⟨by linarith, by linarith⟩]

private lemma card_filter_mem_Icc_le_two {α : Type*} (s : Finset α) (L R : α → ℝ)
    (hlt : ∀ i ∈ s, L i < R i)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i ≤ L j ∨ R j ≤ L i) (z : ℝ) :
    (s.filter (fun i ↦ z ∈ Set.Icc (L i) (R i))).card ≤ 2 := by
  by_contra! hgt
  obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
  rw [Finset.mem_filter] at hi₁ hi₂ hi₃
  have hlt1 := hlt i₁ hi₁.1; have hlt2 := hlt i₂ hi₂.1; have hlt3 := hlt i₃ hi₃.1
  rcases icc_overlap_endpoints hi₁.2.1 hi₁.2.2 hi₂.2.1 hi₂.2.2
      (hdisj i₁ hi₁.1 i₂ hi₂.1 h12) with ⟨_, _⟩ | ⟨_, _⟩
  · rcases icc_overlap_endpoints hi₁.2.1 hi₁.2.2 hi₃.2.1 hi₃.2.2
        (hdisj i₁ hi₁.1 i₃ hi₃.1 h13) with ⟨_, _⟩ | ⟨_, _⟩
    · rcases hdisj i₂ hi₂.1 i₃ hi₃.1 h23 with h | h <;> linarith
    · linarith
  · rcases icc_overlap_endpoints hi₂.2.1 hi₂.2.2 hi₃.2.1 hi₃.2.2
        (hdisj i₂ hi₂.1 i₃ hi₃.1 h23) with ⟨_, _⟩ | ⟨_, _⟩
    · rcases hdisj i₁ hi₁.1 i₃ hi₃.1 h13 with h | h <;> linarith
    · linarith

private lemma wordMap_branchMap_coord (G : GridIFS) (u : Dynamics.Word G.SubrectIndex)
    (y : G.Domain) (k : Fin G.n) :
    (Dynamics.wordMap G.branchMap u y).1 k =
      Dynamics.wordMap (G.v k) (u.map fun j ↦ j k) (y.1 k) := by
  induction u with
  | nil => rfl
  | cons j u ih =>
    simp only [Dynamics.wordMap_cons, Function.comp_apply, List.map_cons, G.branchMap_apply, ih]

private lemma card_words_mem_range_le (G : GridIFS) (x : G.Domain) (m : ℕ)
    [DecidablePred fun u ↦ x ∈ Set.range (Dynamics.wordMap G.branchMap u)] :
    ((Dynamics.wordsOfLengthFinset G.SubrectIndex m).filter
      (fun u ↦ x ∈ Set.range (Dynamics.wordMap G.branchMap u))).card ≤ 2 ^ G.n := by
  let W : ∀ k : Fin G.n, Finset (List (Fin (G.N k))) := fun k ↦
    (Dynamics.wordsOfLengthFinset (Fin (G.N k)) m).filter
      (fun w ↦ x.1 k ∈ Set.Icc (G.cellEndpoints k w).1 (G.cellEndpoints k w).2)
  have hW_card : ∀ k : Fin G.n, (W k).card ≤ 2 := fun k ↦ card_filter_mem_Icc_le_two
    (Dynamics.wordsOfLengthFinset (Fin (G.N k)) m) (fun w ↦ (G.cellEndpoints k w).1)
    (fun w ↦ (G.cellEndpoints k w).2) (fun w _ ↦ (G.cellEndpoints_spec k w).2.1)
    (fun w₁ hw1 w₂ hw2 hne ↦ G.cellEndpoints_disjoint_interiors k
      (Dynamics.mem_wordsOfLengthFinset_iff.mp hw1)
      (Dynamics.mem_wordsOfLengthFinset_iff.mp hw2) hne) (x.1 k)
  let S := (Dynamics.wordsOfLengthFinset G.SubrectIndex m).filter
    (fun u ↦ x ∈ Set.range (Dynamics.wordMap G.branchMap u))
  let φ : Dynamics.Word G.SubrectIndex → (∀ k : Fin G.n, List (Fin (G.N k))) :=
    fun u k ↦ u.map fun j ↦ j k
  have hφ_inj : Set.InjOn φ S := fun u₁ hu1 u₂ hu2 h ↦ by
    have hl1 := Dynamics.mem_wordsOfLengthFinset_iff.mp (Finset.mem_filter.mp hu1).1
    have hl2 := Dynamics.mem_wordsOfLengthFinset_iff.mp (Finset.mem_filter.mp hu2).1
    refine List.ext_getElem (hl1.trans hl2.symm) fun t ht1 ht2 ↦ funext fun k ↦ ?_
    have hk : (φ u₁ k)[t]? = (φ u₂ k)[t]? := congrArg (fun f ↦ (f k)[t]?) h
    rw [List.getElem?_eq_getElem (by simp [φ, ht1]),
      List.getElem?_eq_getElem (by simp [φ, ht2]), Option.some.injEq] at hk
    simpa [φ] using hk
  have hφ_maps : ∀ u ∈ S, φ u ∈ Fintype.piFinset W := fun u hu ↦ by
    rw [Fintype.mem_piFinset]; intro k
    obtain ⟨hu_len, y, hy⟩ := Finset.mem_filter.mp hu
    rw [Finset.mem_filter, Dynamics.mem_wordsOfLengthFinset_iff, List.length_map,
      Dynamics.mem_wordsOfLengthFinset_iff.mp hu_len,
      ← (G.cellEndpoints_spec k (u.map fun j ↦ j k)).2.2.2]
    exact ⟨rfl, y.1 k, y.2 k, (G.wordMap_branchMap_coord u y k).symm.trans (congrArg (·.1 k) hy)⟩
  exact (Finset.card_le_card_of_injOn φ hφ_maps hφ_inj).trans
    ((Fintype.card_piFinset W).symm ▸ (Finset.prod_le_prod fun k _ ↦ hW_card k).trans (by simp))

/-- When every branch weight satisfies $p_{\mathbf{j}} < 1$, `G.invMeasure p` is atomless
(`NullSingletonClass`). -/
theorem nullSingletonClass_invMeasure (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (hplt : ∀ j, p j < 1) :
    NullSingletonClass (G.invMeasure p) := by
  classical
  refine ⟨fun x ↦ ?_⟩
  have hprob := G.isProbabilityMeasure_invMeasure hp0 hp1
  let pMax : ℝ := Finset.univ.sup' Finset.univ_nonempty p
  have hpMax_nonneg : 0 ≤ pMax :=
    (hp0 (Classical.arbitrary G.SubrectIndex)).trans (Finset.le_sup' p (Finset.mem_univ _))
  have hpMax_lt : pMax < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ hplt j
  have hbound : ∀ m : ℕ, G.invMeasure p {x} ≤ ENNReal.ofReal ((2 : ℝ) ^ G.n * pMax ^ m) := by
    intro m
    let S := (Dynamics.wordsOfLengthFinset G.SubrectIndex m).filter
      (fun u ↦ x ∈ Set.range (Dynamics.wordMap G.branchMap u))
    conv_lhs => rw [invMeasure_def, Dynamics.ifsInvariantMeasure_eq_sum_wordsOfLength
      G.isHyperbolicIFSWith_branchMap hp0 hp1 m, finset_sum_measure_apply]
    simp_rw [smul_apply, smul_eq_mul, Measure.map_apply (Dynamics.continuous_wordMap
      (fun j ↦ (G.lipschitzWith_branchMap j).continuous) _).measurable (measurableSet_singleton x)]
    have hsum_le : ∑ u ∈ Dynamics.wordsOfLengthFinset G.SubrectIndex m,
        ENNReal.ofReal (Dynamics.wordProd p u) *
          G.invMeasure p (Dynamics.wordMap G.branchMap u ⁻¹' {x}) ≤
        ∑ _ ∈ S, ENNReal.ofReal (pMax ^ m) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Dynamics.wordsOfLengthFinset G.SubrectIndex m)
        (fun u ↦ x ∈ Set.range (Dynamics.wordMap G.branchMap u))]
      have hzero : ∑ u ∈ (Dynamics.wordsOfLengthFinset G.SubrectIndex m).filter
          (fun u ↦ ¬ x ∈ Set.range (Dynamics.wordMap G.branchMap u)),
          ENNReal.ofReal (Dynamics.wordProd p u) *
            G.invMeasure p (Dynamics.wordMap G.branchMap u ⁻¹' {x}) = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          have hempty : Dynamics.wordMap G.branchMap u ⁻¹' {x} = ∅ := Set.eq_empty_of_forall_notMem
            fun y hy ↦ (Finset.mem_filter.mp hu).2 ⟨y, hy⟩
          rw [hempty, measure_empty, mul_zero]
      rw [hzero, add_zero]; refine Finset.sum_le_sum fun u hu ↦ ?_
      have hlen := Dynamics.mem_wordsOfLengthFinset_iff.mp (Finset.mem_filter.mp hu).1
      have hprod : Dynamics.wordProd p u ≤ pMax ^ m := by
        rw [← hlen]; clear hu hlen; induction u with
        | nil => rw [Dynamics.wordProd_nil, List.length_nil, pow_zero]
        | cons j u ih =>
          rw [Dynamics.wordProd_cons, List.length_cons, pow_succ']
          exact mul_le_mul (Finset.le_sup' p (Finset.mem_univ j)) ih
            (Dynamics.wordProd_nonneg hp0 u) hpMax_nonneg
      exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hprod) prob_le_one).trans_eq (mul_one _)
    refine hsum_le.trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.card : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ G.n) := by
      simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal
        (show (S.card : ℝ) ≤ (2 : ℝ) ^ G.n by exact_mod_cast G.card_words_mem_range_le x m)
    exact (mul_le_mul_of_nonneg_right hcard bot_le).trans_eq
      (ENNReal.ofReal_mul (by positivity)).symm
  have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ G.n * pMax ^ m)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]; exact ENNReal.tendsto_ofReal (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hpMax_nonneg hpMax_lt).const_mul
        ((2 : ℝ) ^ G.n))
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound) bot_le

/-- Exact image measure formula
$\mu_p(\Theta_{\mathbf{j}}(E)) = p_{\mathbf{j}} \mu_p(E)$ for every measurable set
$E \subseteq G.\mathrm{Domain}$. -/
theorem invMeasure_image_branchMap (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (j : G.SubrectIndex)
    {E : Set G.Domain} (hE : MeasurableSet E) :
    G.invMeasure p (G.branchMap j '' E) = ENNReal.ofReal (p j) * G.invMeasure p E := by
  have himg_eq : G.branchMap j '' E = G.subrect j ∩ G.branchInv j ⁻¹' E :=
    Set.ext fun y ↦ ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨G.branchMap_mem_subrect j x, by
        simpa [G.branchInv_branchMap] using hx⟩,
      fun ⟨hy, hinv⟩ ↦ ⟨G.branchInv j y, hinv, G.branchMap_branchInv j hy⟩⟩
  have himg_meas : MeasurableSet (G.branchMap j '' E) := himg_eq ▸
    G.measurableSet_domRestrict_preimage (G.isClosed_subrect j).measurableSet hE
      (G.continuousOn_branchInv j)
  rw [← Measure.restrict_eq_self (G.invMeasure p) (himg_eq ▸ Set.inter_subset_left),
    G.restrict_invMeasure_subrect hp0 hp1 j, smul_apply, smul_eq_mul,
    Measure.map_apply (G.lipschitzWith_branchMap j).continuous.measurable himg_meas,
    Set.preimage_image_eq E (G.injective_branchMap j)]

/-- Exact cylinder measure formula
$\mu_p(\mathrm{range}(\Theta_w)) = p_w$ for every finite word $w$ in `G.SubrectIndex`. -/
theorem invMeasure_cylinder (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (w : Dynamics.Word G.SubrectIndex) :
    G.invMeasure p (Set.range (Dynamics.wordMap G.branchMap w)) =
      ENNReal.ofReal (Dynamics.wordProd p w) := by
  have hprob := G.isProbabilityMeasure_invMeasure hp0 hp1; induction w with
  | nil => simp [Dynamics.wordMap_nil, Dynamics.wordProd_nil]
  | cons j w ih =>
    have hrange_meas : MeasurableSet (Set.range (Dynamics.wordMap G.branchMap w)) :=
      (isCompact_range (Dynamics.continuous_wordMap
        (fun i ↦ (G.lipschitzWith_branchMap i).continuous) w)).isClosed.measurableSet
    rw [Dynamics.wordMap_cons, Set.range_comp, G.invMeasure_image_branchMap hp0 hp1 j hrange_meas,
      ih, Dynamics.wordProd_cons, ENNReal.ofReal_mul (hp0 j)]

/-- Whenever every branch weight satisfies $p_{\mathbf{j}} < 1$ (with $p_{\mathbf{j}} \ge 0$ and
$\sum_{\mathbf{j}} p_{\mathbf{j}} = 1$), the space $L^q(G.\mathrm{Domain}, \mu_p)$ is
infinite-dimensional for every $q \in [0, \infty]$. -/
theorem not_finiteDimensional_Lp (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (hplt : ∀ j, p j < 1) (q : ℝ≥0∞) :
    ¬ FiniteDimensional ℝ (Lp ℝ q (G.invMeasure p)) := by
  have hprob := G.isProbabilityMeasure_invMeasure hp0 hp1
  obtain ⟨j₀, hpj₀⟩ := G.exists_pos_weight hp1
  obtain ⟨j₁, hj₁_ne, hpj₁⟩ : ∃ j₁ : G.SubrectIndex, j₁ ≠ j₀ ∧ 0 < p j₁ := by
    have hsum_erase : ∑ j ∈ Finset.univ.erase j₀, p j = 1 - p j₀ := by
      rw [← Finset.add_sum_erase Finset.univ p (Finset.mem_univ j₀)] at hp1; linarith
    by_contra! hle
    linarith [hplt j₀, hsum_erase, Finset.sum_nonpos (s := Finset.univ.erase j₀)
      (fun j hj ↦ hle j (Finset.mem_erase.mp hj).1)]
  let E : ℕ → Set G.Domain :=
    fun m ↦ Set.range (Dynamics.wordMap G.branchMap (List.replicate m j₀ ++ [j₁]))
  have hE_meas : ∀ m : ℕ, MeasurableSet (E m) := fun m ↦ (isCompact_range
    (Dynamics.continuous_wordMap (fun i ↦ (G.lipschitzWith_branchMap i).continuous)
      _)).isClosed.measurableSet
  have hE_pos : ∀ m : ℕ, 0 < G.invMeasure p (E m) := fun m ↦ by
    rw [G.invMeasure_cylinder hp0 hp1, ENNReal.ofReal_pos, Dynamics.wordProd_append,
      Dynamics.wordProd_cons, Dynamics.wordProd_nil, mul_one]
    refine mul_pos ?_ hpj₁; induction m with
    | zero => rw [List.replicate_zero, Dynamics.wordProd_nil]; exact one_pos
    | succ k ih => rw [List.replicate_succ, Dynamics.wordProd_cons]; exact mul_pos hpj₀ ih
  have hE_inter_null : ∀ m₁ m₂ : ℕ, m₁ ≠ m₂ → G.invMeasure p (E m₁ ∩ E m₂) = 0 := by
    have hlt_null : ∀ a b : ℕ, a < b → G.invMeasure p (E a ∩ E b) = 0 := fun a b hab ↦ by
      obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
      have hword : List.replicate (a + 1 + d) j₀ ++ [j₁] = List.replicate a j₀ ++
          (j₀ :: (List.replicate d j₀ ++ [j₁])) := by
        rw [List.replicate_add, List.replicate_add, List.replicate_one]; simp [List.append_assoc]
      have hsub : E a ∩ E (a + 1 + d) ⊆
          Dynamics.wordMap G.branchMap (List.replicate a j₀) '' (G.subrect j₁ ∩ G.subrect j₀) := by
        rintro x ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
        rw [Dynamics.wordMap_append, Function.comp_apply] at hy₁
        rw [hword, Dynamics.wordMap_append, Function.comp_apply] at hy₂
        have heq := Dynamics.injective_wordMap G.injective_branchMap (List.replicate a j₀)
          (hy₁.trans hy₂.symm)
        refine ⟨Dynamics.wordMap G.branchMap [j₁] y₁, ⟨?_, ?_⟩, hy₁⟩
        · simpa [Dynamics.wordMap_singleton] using G.branchMap_mem_subrect j₁ y₁
        · rw [heq, Dynamics.wordMap_cons, Function.comp_apply]; exact G.branchMap_mem_subrect j₀ _
      refine measure_mono_null hsub ?_
      have himg_null : ∀ w : Dynamics.Word G.SubrectIndex,
          G.invMeasure p (Dynamics.wordMap G.branchMap w '' (G.subrect j₁ ∩ G.subrect j₀)) = 0 :=
        fun w ↦ by
          induction w with
          | nil => simpa [Dynamics.wordMap_nil] using
              G.invMeasure_subrect_inter_eq_zero hp0 hp1 hj₁_ne
          | cons i w ih =>
            rw [Dynamics.wordMap_cons, Set.image_comp, G.invMeasure_image_branchMap hp0 hp1 i
              (((Dynamics.continuous_wordMap (fun k ↦ (G.lipschitzWith_branchMap k).continuous)
                w).measurable.measurableEmbedding
                (Dynamics.injective_wordMap G.injective_branchMap w)).measurableSet_image.mpr
                ((G.isClosed_subrect j₁).measurableSet.inter
                  (G.isClosed_subrect j₀).measurableSet)), ih, mul_zero]
      exact himg_null (List.replicate a j₀)
    intro m₁ m₂ hm; rcases lt_or_gt_of_ne hm with h | h
    · exact hlt_null m₁ m₂ h
    · rw [Set.inter_comm]; exact hlt_null m₂ m₁ h
  let F : ℕ → Set G.Domain := fun m ↦ E m \ ⋃ (n : ℕ) (_ : n ≠ m), E n
  have hF_meas : ∀ m : ℕ, MeasurableSet (F m) := fun m ↦ (hE_meas m).diff
    (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hE_meas n)
  have hF_disj : Pairwise fun m₁ m₂ : ℕ ↦ Disjoint (F m₁) (F m₂) := fun m₁ m₂ hm ↦
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 (Set.mem_iUnion₂.mpr ⟨m₂, hm.symm, hx₂.1⟩)
  have hF_pos : ∀ m : ℕ, 0 < G.invMeasure p (F m) := fun m ↦ by
    have hdiff_null : G.invMeasure p (E m \ F m) = 0 := measure_mono_null
      (fun x ⟨hxm, hnx⟩ ↦ by
        simp only [F, Set.mem_sdiff, Set.mem_iUnion, not_and, not_not] at hnx
        obtain ⟨n, hnm, hxn⟩ := hnx hxm; exact Set.mem_iUnion₂.mpr ⟨n, hnm, hxm, hxn⟩)
      (measure_iUnion_null fun n ↦ measure_iUnion_null fun hnm ↦ hE_inter_null m n (Ne.symm hnm))
    have hadd := measure_add_sdiff (hF_meas m).nullMeasurableSet (E m) (μ := G.invMeasure p)
    rw [Set.union_eq_self_of_subset_left Set.sdiff_subset, hdiff_null, add_zero] at hadd
    exact hadd ▸ hE_pos m
  let φ : ℕ → Lp ℝ q (G.invMeasure p) :=
    fun m ↦ indicatorConstLp q (hF_meas m) (measure_ne_top _ _) (1 : ℝ)
  have hli : LinearIndependent ℝ φ := by
    refine linearIndependent_iff'.mpr fun s c hsum m₀ hm₀ ↦ ?_
    have hae_zero :
        (fun x ↦ ∑ m ∈ s, c m * (F m).indicator (fun _ ↦ (1 : ℝ)) x) =ᵐ[G.invMeasure p] 0 := by
      have h1 : (⇑(∑ m ∈ s, c m • φ m) : G.Domain → ℝ) =ᵐ[G.invMeasure p]
          ∑ m ∈ s, (⇑(c m • φ m) : G.Domain → ℝ) := by
        clear hsum hm₀; induction s using Finset.cons_induction with
        | empty => simpa using Lp.coeFn_zero ℝ q (G.invMeasure p)
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]; exact (Lp.coeFn_add _ _).trans (.add .rfl ih)
      have h2 : ∀ m ∈ s, (⇑(c m • φ m) : G.Domain → ℝ) =ᵐ[G.invMeasure p]
          fun x ↦ c m * (F m).indicator (fun _ ↦ (1 : ℝ)) x := fun m _ ↦ by
        filter_upwards [Lp.coeFn_smul (c m) (φ m), (indicatorConstLp_coeFn :
          (⇑(φ m) : G.Domain → ℝ) =ᵐ[G.invMeasure p] (F m).indicator (fun _ ↦ (1 : ℝ)))] with
          x hx1 hx2; rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
      filter_upwards [h1, (eventually_all_finset s).mpr h2,
        (hsum ▸ Lp.coeFn_zero ℝ q (G.invMeasure p) :
          (⇑(∑ m ∈ s, c m • φ m) : G.Domain → ℝ) =ᵐ[G.invMeasure p] 0)] with x hx1 hx2 hx0
      rw [← hx0, hx1, Finset.sum_apply]; exact Finset.sum_congr rfl fun m hm ↦ (hx2 m hm).symm
    have hnot_sub : ¬ (F m₀ ⊆ {x | (∑ m ∈ s, c m * (F m).indicator (fun _ ↦ (1 : ℝ)) x) ≠ 0}) :=
      fun hsub ↦ (hF_pos m₀).ne' (measure_mono_null hsub (ae_iff.mp hae_zero))
    obtain ⟨x, hxm₀, hx0⟩ := Set.not_subset.mp hnot_sub
    simp only [Set.mem_ofPred_eq, not_not] at hx0; rw [Finset.sum_eq_single m₀] at hx0
    · simpa [Set.indicator_of_mem hxm₀] using hx0
    · intro m _ hmm₀; simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hF_disj hmm₀.symm) hxm₀)]
    · intro h; exact False.elim (h hm₀)
  intro hfd; let N := Module.finrank ℝ (Lp ℝ q (G.invMeasure p)) + 1
  exact absurd ((hli.comp (Fin.val : Fin N → ℕ) Fin.val_injective).fintype_card_le_finrank)
    (by simp [N])

/-- Whenever every branch weight is strictly positive ($0 < p_{\mathbf{j}}$ and
$\sum_{\mathbf{j}} p_{\mathbf{j}} = 1$), $L^q(G.\mathrm{Domain}, \mu_p)$ is
infinite-dimensional for every $q \in [0, \infty]$. -/
theorem not_finiteDimensional_Lp_of_pos (G : GridIFS) {p : G.SubrectIndex → ℝ}
    (hp0 : ∀ j, 0 < p j) (hp1 : ∑ j, p j = 1) (q : ℝ≥0∞) :
    ¬ FiniteDimensional ℝ (Lp ℝ q (G.invMeasure p)) := by
  have hplt : ∀ j : G.SubrectIndex, p j < 1 := fun j ↦ by
    let k₀ : Fin G.n := ⟨0, lt_of_lt_of_le (by omega) G.hn⟩
    have hlt1 : 1 < G.N k₀ := Nat.lt_of_lt_of_le Nat.one_lt_two (G.two_le_N k₀)
    let iAlt : Fin (G.N k₀) := if (j k₀).1 = 0 then ⟨1, hlt1⟩ else ⟨0, G.hN k₀⟩
    have hiAlt_ne : iAlt ≠ j k₀ := by
      dsimp [iAlt]; split_ifs with h0
      · exact fun h ↦ one_ne_zero ((congrArg Fin.val h).trans h0)
      · exact fun h ↦ h0 (congrArg Fin.val h).symm
    let j' : G.SubrectIndex := fun k ↦ if hk : k = k₀ then hk ▸ iAlt else j k
    have hj'_ne : j' ≠ j := fun h ↦ hiAlt_ne (by simpa [j'] using congrFun h k₀)
    have hle : p j + p j' ≤ ∑ i : G.SubrectIndex, p i :=
      (Finset.add_sum_erase Finset.univ p (Finset.mem_univ j)).symm ▸ add_le_add le_rfl
        (Finset.single_le_sum (fun i _ ↦ (hp0 i).le)
          (Finset.mem_erase.mpr ⟨hj'_ne, Finset.mem_univ j'⟩))
    linarith [hp0 j']
  exact G.not_finiteDimensional_Lp (fun j ↦ (hp0 j).le) hp1 hplt q

/-- Unique fixed point of the branch contraction $\Theta_{\mathbf{j}_0}$ on `G.Domain`. -/
noncomputable def branchFixedPoint (G : GridIFS) (j₀ : G.SubrectIndex) : G.Domain :=
  ContractingWith.fixedPoint (G.branchMap j₀) (G.isHyperbolicIFSWith_branchMap.contractingWith j₀)

theorem branchMap_branchFixedPoint (G : GridIFS) (j₀ : G.SubrectIndex) :
    G.branchMap j₀ (G.branchFixedPoint j₀) = G.branchFixedPoint j₀ :=
  ContractingWith.fixedPoint_isFixedPt (G.isHyperbolicIFSWith_branchMap.contractingWith j₀)

/-- Boundary contrast: for a degenerate vertex probability vector concentrated at $\mathbf{j}_0$
($p_{\mathbf{j}_0} = 1$, $p_{\mathbf{j}} = 0$ for $\mathbf{j} \ne \mathbf{j}_0$), `G.invMeasure p`
is the Dirac measure at `G.branchFixedPoint j₀`. -/
theorem invMeasure_dirac (G : GridIFS) (j₀ : G.SubrectIndex) :
    G.invMeasure (fun j ↦ if j = j₀ then 1 else 0) = Measure.dirac (G.branchFixedPoint j₀) := by
  symm; refine G.eq_invMeasure_of_eq_sum_map (fun j ↦ by split_ifs <;> norm_num) (by simp) ?_
  rw [Finset.sum_eq_single j₀]
  · simp [Measure.map_dirac' (G.lipschitzWith_branchMap j₀).continuous.measurable,
      G.branchMap_branchFixedPoint j₀]
  · intro j _ hij; simp [hij]
  · intro h; exact False.elim (h (Finset.mem_univ j₀))

/-- Boundary contrast: for a degenerate vertex probability vector concentrated at $\mathbf{j}_0$,
$L^q(G.\mathrm{Domain}, \mu_p)$ is finite-dimensional ($1$-dimensional) for every
$q \in [0, \infty]$. -/
theorem finiteDimensional_Lp_dirac (G : GridIFS) (j₀ : G.SubrectIndex) (q : ℝ≥0∞) :
    FiniteDimensional ℝ (Lp ℝ q (G.invMeasure (fun j ↦ if j = j₀ then 1 else 0))) := by
  rw [G.invMeasure_dirac j₀]; let x₀ := G.branchFixedPoint j₀
  let e₀ : Lp ℝ q (Measure.dirac x₀) := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hspan_top : Submodule.span ℝ ({e₀} : Set (Lp ℝ q (Measure.dirac x₀))) = ⊤ :=
    eq_top_iff.mpr fun f _ ↦ Submodule.mem_span_singleton.mpr ⟨(f : G.Domain → ℝ) x₀, Lp.ext (by
      have h1 : (((f : G.Domain → ℝ) x₀ • e₀ : Lp ℝ q (Measure.dirac x₀)) : G.Domain → ℝ) =ᵐ[
          Measure.dirac x₀] fun _ ↦ (f : G.Domain → ℝ) x₀ := by
        filter_upwards [Lp.coeFn_smul ((f : G.Domain → ℝ) x₀) e₀,
          MemLp.coeFn_toLp (memLp_const (p := q) (μ := Measure.dirac x₀) (1 : ℝ))] with y hy1 hy2
        rw [hy1, Pi.smul_apply, hy2, smul_eq_mul, mul_one]
      exact h1.trans (ae_eq_dirac (f : G.Domain → ℝ)).symm)⟩
  have hfin := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton e₀)
  rw [hspan_top] at hfin; exact (Submodule.topEquiv :
    (⊤ : Submodule ℝ (Lp ℝ q (Measure.dirac x₀))) ≃ₗ[ℝ] Lp ℝ q (Measure.dirac x₀)).finiteDimensional

end AtomlessAndInfiniteDimensional

end GridIFS

end Papers.arxiv_2504_06117
