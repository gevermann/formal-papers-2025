module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Maria Dall'Ara, Samuele Mongodi, John
   N. Treuer, "The Levi $q$-core and Property ($P_q$)", arXiv:2505.17693 (v1),
   https://arxiv.org/abs/2505.17693. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariablesDbar.LeviExhaustion
public import PaperLib.Geometry.Euclidean.SmoothBoundary
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Papers.arxiv_2505_17693.CRDistributionLift
public import Papers.arxiv_2505_17693.ComplexGrassmannianCore
public import TauCeti.Analysis.Complex.LeviForm

import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellCalculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.SetTheory.Ordinal.FixedPointApproximants
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# The Levi Null Distribution, Dall'Ara--Mongodi Levi Core, and Levi $q$-Core

This module formalizes the complex tangent bundle $H(\partial\Omega)$, the Levi null
distribution $\mathcal{N}$, its defining-function independence, closedness in the ambient tangent
bundle on $C^\infty$-smooth pseudoconvex domains, Dall'Ara--Mongodi's Levi core
$\mathfrak{C}(\mathcal{N})$, the Levi $q$-core $\mathfrak{C}_q(\mathcal{N})$, Remark 2.6
comparing $\mathfrak{C}_1(\mathcal{N})$ with $\mathfrak{C}(\mathcal{N})$, and explicit vanishing
on Euclidean balls, from Gian Maria Dall'Ara, Samuele Mongodi, and John N. Treuer, *The Levi
$q$-core and Property ($P_q$)* (`arXiv:2505.17693`).

All definitions and theorems in this module use only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2505_17693.exists_localDefiningFun_everywhere_of_hasSmoothBoundaryAt`,
  `Papers.arxiv_2505_17693.isEmbeddedSubmanifold_frontier_of_hasSmoothBoundary`,
  `Papers.arxiv_2505_17693.submanifoldTangentSubspace_frontier_eq_ker`: local defining functions
  cutting out both `Ω` and `frontier Ω` and the embedded real hypersurface structure of
  `frontier Ω`.
- `Papers.arxiv_2505_17693.complexTangentHypertangent`,
  `Papers.arxiv_2505_17693.complexTangentHypertangent_eq_complexSubmanifoldTangentSubspace`,
  `Papers.arxiv_2505_17693.isClosed_totalSpace_complexTangentHypertangent`: the complex tangent
  distribution `T^{1,0}(\partial\Omega)`.
- `Papers.arxiv_2505_17693.leviNullDist`,
  `Papers.arxiv_2505_17693.re_leviForm_div_norm_gradient_eq_of_isLocalDefiningFun`,
  `Papers.arxiv_2505_17693.mem_leviNullDist_iff_re_leviForm_eq_zero`,
  `Papers.arxiv_2505_17693.mem_leviNullDist_iff_forall_leviForm_eq_zero`,
  `Papers.arxiv_2505_17693.isClosed_totalSpace_leviNullDist`: the Levi null distribution, its
  defining-function invariance, pseudoconvex Cauchy--Schwarz radical equivalence, and closedness.
- `Papers.arxiv_2505_17693.complexDistributionCore`, `Papers.arxiv_2505_17693.leviCore`,
  `Papers.arxiv_2505_17693.leviQCore`,
  `Papers.arxiv_2505_17693.support_complexGrassmannianQCore_one_eq_support`,
  `Papers.arxiv_2505_17693.support_leviQCore_one_eq_leviCoreSupport`,
  `Papers.arxiv_2505_17693.isClosed_leviQCore`,
  `Papers.arxiv_2505_17693.leviQCore_ball_eq_empty`: Dall'Ara--Mongodi's core, Remark 2.6, the
  Levi $q$-core, and vanishing on Euclidean balls.

## Source correspondence

- `q_core.tex`, Section 2: Remark 2.6
  (`L197–200`) and Definition of the Levi $q$-core (`L228–232`).

## Formalization Notes

None.
-/

public section

open Bundle Complex Filter Function InnerProductSpace Module Set TauCeti Topology
open scoped ContDiff Gradient Manifold Topology

noncomputable section

namespace Papers.arxiv_2505_17693

/-! ### 1. Local Defining Functions and Embedded Hypersurface Structure of `frontier Ω` -/

section BoundarySubmanifold

private lemma exists_isDefiningFunctionAt_sub_of_isLocalDefiningFun {n : ℕ}
    {Ω U₀ : Set (EuclideanSpace ℂ (Fin n))} {ρ : EuclideanSpace ℂ (Fin n) → ℝ}
    {p : EuclideanSpace ℂ (Fin n)} (hopen : IsOpen Ω)
    (hρ : EuclideanGeometry.IsLocalDefiningFun ∞ Ω U₀ ρ p) :
    ∃ U : Set (EuclideanSpace ℂ (Fin n)),
      IsOpen U ∧ p ∈ U ∧ U ⊆ U₀ ∧ ContDiffOn ℝ ∞ ρ U ∧
      Ω ∩ U = {z ∈ U | ρ z < 0} ∧ frontier Ω ∩ U = {z ∈ U | ρ z = 0} ∧
      (∀ z ∈ U, fderiv ℝ ρ z ≠ 0) ∧
      ∀ z ∈ frontier Ω ∩ U,
        Complex.IsDefiningFunctionAt Ω z U ρ ∧
        EuclideanGeometry.IsLocalDefiningFun ∞ Ω U ρ z := by
  obtain ⟨hU₀_open, hpU₀, hρ_smooth, hgrad_p, hΩ_iff⟩ := hρ
  have h2_le_inf : (2 : WithTop ℕ∞) ≤ ∞ := by simp
  have h1_le_inf : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have hρ_c2 : ContDiffOn ℝ 2 ρ U₀ := hρ_smooth.of_le h2_le_inf
  have hfd_cont : ContinuousOn (fderiv ℝ ρ) U₀ :=
    (hρ_c2.fderiv_of_isOpen hU₀_open (m := 1) (by norm_num)).continuousOn
  have hfd_p : fderiv ℝ ρ p ≠ 0 := TauCeti.gradient_eq_zero_iff.not.mp hgrad_p
  let U : Set (EuclideanSpace ℂ (Fin n)) := U₀ ∩ {z | fderiv ℝ ρ z ≠ 0}
  have hU_open : IsOpen U := hfd_cont.isOpen_inter_preimage hU₀_open isOpen_ne
  have hpU : p ∈ U := ⟨hpU₀, hfd_p⟩
  have hsub : U ⊆ U₀ := inter_subset_left
  have hρ_cont_U₀ : ContinuousOn ρ U₀ := (hρ_smooth.of_le h1_le_inf).continuousOn
  have hΩU : Ω ∩ U = {z ∈ U | ρ z < 0} := by
    ext z; simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hzΩ, hzU⟩ ↦ ⟨hzU, (hΩ_iff z (hsub hzU)).mp hzΩ⟩,
      fun ⟨hzU, hrz⟩ ↦ ⟨(hΩ_iff z (hsub hzU)).mpr hrz, hzU⟩⟩
  have hfrU : frontier Ω ∩ U = {z ∈ U | ρ z = 0} := by
    ext z; simp only [mem_inter_iff, mem_ofPred_eq]; constructor
    · rintro ⟨hzF, hzU⟩
      refine ⟨hzU, le_antisymm ?_ ?_⟩
      · by_contra hpos; push Not at hpos
        have hopen_pos : IsOpen (U₀ ∩ {w | 0 < ρ w}) :=
          hρ_cont_U₀.isOpen_inter_preimage hU₀_open isOpen_Ioi
        obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp hzF.1 _ hopen_pos ⟨hsub hzU, hpos⟩
        exact not_lt_of_gt hw1.2 ((hΩ_iff w hw1.1).mp hw2)
      · by_contra hneg; push Not at hneg
        exact hzF.2 (hopen.interior_eq.symm ▸ (hΩ_iff z (hsub hzU)).mpr hneg)
    · rintro ⟨hzU, hrz⟩
      have hz_not : z ∉ Ω := fun hzΩ ↦ lt_irrefl (0 : ℝ) (hrz ▸ (hΩ_iff z (hsub hzU)).mp hzΩ)
      refine ⟨⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, hopen.interior_eq.symm ▸ hz_not⟩, hzU⟩
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : EuclideanSpace ℂ (Fin n), fderiv ℝ ρ z v₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hzU.2 (ContinuousLinearMap.ext hall)
      let v : EuclideanSpace ℂ (Fin n) := if fderiv ℝ ρ z v₀ < 0 then v₀ else -v₀
      have hv_neg : fderiv ℝ ρ z v < 0 := by
        dsimp only [v]; split_ifs with hlt
        · exact hlt
        · rw [map_neg]; exact neg_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp hlt) hv₀.symm)
      have hdiff : DifferentiableAt ℝ ρ z :=
        ((hρ_smooth.of_le h1_le_inf).contDiffAt (hU₀_open.mem_nhds (hsub hzU))).differentiableAt
          one_ne_zero
      have hline : HasDerivAt (fun t : ℝ ↦ ρ (z + t • v)) (fderiv ℝ ρ z v) 0 := by
        have hpath : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
        have hrf : HasFDerivAt ρ (fderiv ℝ ρ z) (z + (0 : ℝ) • v) := by
          simpa using hdiff.hasFDerivAt
        exact hrf.comp_hasDerivAt 0 hpath
      have hratio : Tendsto (fun t : ℝ ↦ (ρ (z + t • v) - ρ z) / t) (𝓝[>] (0 : ℝ))
          (𝓝 (fderiv ℝ ρ z v)) := by
        have h := (hasDerivAt_iff_tendsto_slope.mp hline).mono_left
          (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from fun _ ht ↦ ne_of_gt ht))
        exact h.congr fun t ↦ by simp [slope_def_field]
      have hlt_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (ρ (z + t • v) - ρ z) / t < 0 :=
        hratio.eventually (Iio_mem_nhds hv_neg)
      have hU_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), z + t • v ∈ U₀ := by
        have hc : ContinuousAt (fun t : ℝ ↦ z + t • v) 0 := by fun_prop
        exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (by simpa using hU₀_open.mem_nhds (hsub hzU))
      have hdist_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), dist z (z + t • v) < ε := by
        have hc : ContinuousAt (fun t : ℝ ↦ dist z (z + t • v)) 0 := by fun_prop
        have hmem : Iio ε ∈ 𝓝 (dist z (z + (0 : ℝ) • v)) := by
          simpa [dist_self] using Iio_mem_nhds hε
        exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually hmem
      have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      obtain ⟨t, ht_pos, ht_neg, ht_U, ht_dist⟩ :=
        (hpos_ev.and (hlt_ev.and (hU_ev.and hdist_ev))).exists
      rw [hrz, sub_zero] at ht_neg
      have hrt : ρ (z + t • v) < 0 :=
        (div_neg_iff.mp ht_neg).elim (fun h ↦ absurd h.2 (not_lt.mpr ht_pos.le)) (·.1)
      exact ⟨z + t • v, (hΩ_iff _ ht_U).mpr hrt, ht_dist⟩
  refine ⟨U, hU_open, hpU, hsub, hρ_smooth.mono hsub, hΩU, hfrU, fun _ hz ↦ hz.2, ?_⟩
  intro z ⟨hzF, hzU⟩
  refine ⟨⟨hU_open, hzF, hzU, (hρ_smooth.mono hsub).of_le h2_le_inf, hΩU, hfrU, hzU.2⟩,
    ⟨hU_open, hzU, hρ_smooth.mono hsub, TauCeti.gradient_eq_zero_iff.not.mpr hzU.2,
      fun w hw ↦ hΩ_iff w (hsub hw)⟩⟩

/-- Every $C^\infty$ boundary point `p ∈ frontier Ω` of an open domain `Ω` admits an open
neighborhood `U` and a $C^\infty$ defining function `ρ` cutting out both `Ω ∩ U = {ρ < 0}` and
`frontier Ω ∩ U = {ρ = 0}` with nonvanishing derivative on all of `U`. -/
theorem exists_localDefiningFun_everywhere_of_hasSmoothBoundaryAt {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} {p : EuclideanSpace ℂ (Fin n)} (hopen : IsOpen Ω)
    (hsm : EuclideanGeometry.HasSmoothBoundaryAt ∞ Ω p) :
    ∃ (U : Set (EuclideanSpace ℂ (Fin n))) (ρ : EuclideanSpace ℂ (Fin n) → ℝ),
      IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ ρ U ∧
      Ω ∩ U = {z ∈ U | ρ z < 0} ∧ frontier Ω ∩ U = {z ∈ U | ρ z = 0} ∧
      (∀ z ∈ U, fderiv ℝ ρ z ≠ 0) ∧
      ∀ z ∈ frontier Ω ∩ U,
        Complex.IsDefiningFunctionAt Ω z U ρ ∧
        EuclideanGeometry.IsLocalDefiningFun ∞ Ω U ρ z := by
  obtain ⟨-, U₀, ρ, hρ⟩ := hsm
  obtain ⟨U, hU_open, hpU, -, hρ_smooth, hΩU, hfrU, hfd, hall⟩ :=
    exists_isDefiningFunctionAt_sub_of_isLocalDefiningFun hopen hρ
  exact ⟨U, ρ, hU_open, hpU, hρ_smooth, hΩU, hfrU, hfd, hall⟩

private lemma frontier_eq_empty_of_subsingleton {V : Type*} [TopologicalSpace V] [Subsingleton V]
    {Ω : Set V} (hopen : IsOpen Ω) : frontier Ω = ∅ := by
  rcases eq_empty_or_nonempty Ω with rfl | hne
  · exact frontier_empty
  · obtain ⟨x, hx⟩ := hne
    have hΩ : Ω = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ (Subsingleton.elim y x) ▸ hx
    rw [hΩ, frontier_univ]

private lemma finrank_real_euclideanSpace_complex (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  rw [finrank_real_eq_two_mul_finrank_complex, finrank_euclideanSpace_fin]

/-- The boundary `frontier Ω` of a $C^\infty$-smooth domain `Ω ⊆ EuclideanSpace ℂ (Fin n)` is a
`(2 * n - 1)`-dimensional $C^\infty$ embedded real submanifold. -/
theorem isEmbeddedSubmanifold_frontier_of_hasSmoothBoundary {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞ (2 * n - 1) (frontier Ω) := by
  let V := EuclideanSpace ℂ (Fin n)
  have hfin : Module.finrank ℝ V = 2 * n := finrank_real_euclideanSpace_complex n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hfr : frontier Ω = ∅ := frontier_eq_empty_of_subsingleton hsm.1
    rw [hfr, show 2 * 0 - 1 = 0 by rfl]
    exact Manifold.isEmbeddedSubmanifold_empty 𝓘(ℝ, V) ∞ (Nat.zero_le _)
  · have hdim_le : 2 * n - 1 ≤ Module.finrank ℝ V := by rw [hfin]; omega
    have hk : Module.finrank ℝ V - (2 * n - 1) = 1 := by rw [hfin]; omega
    refine Manifold.isEmbeddedSubmanifold_of_local_submersion (d := 2 * n - 1)
      (by simp : (1 : ℕ∞ω) ≤ ∞) hdim_le fun y hy ↦ ?_
    obtain ⟨U, ρ, hU_open, hyU, hρ_smooth, -, hfrU, hfd, -⟩ :=
      exists_localDefiningFun_everywhere_of_hasSmoothBoundaryAt hsm.1 (hsm.2 y hy)
    let k := Module.finrank ℝ V - (2 * n - 1)
    let g : V → (Fin k → ℝ) := fun z _ ↦ ρ z
    have hg_smooth : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, Fin k → ℝ) ∞ g U :=
      contMDiffOn_pi_module_iff.mpr fun _ ↦ (contMDiffOn_iff_contDiffOn.mpr hρ_smooth)
    have hZU : frontier Ω ∩ U = {z ∈ U | g z = 0} := by
      ext z; simp only [g, mem_inter_iff, mem_ofPred_eq, funext_iff, Pi.zero_apply]
      constructor
      · intro hz
        have hz' : z ∈ {w ∈ U | ρ w = 0} := hfrU ▸ hz
        exact ⟨hz'.1, fun _ ↦ hz'.2⟩
      · rintro ⟨hzU, hgz⟩
        have hz' : z ∈ {w ∈ U | ρ w = 0} := ⟨hzU, hgz ⟨0, by omega⟩⟩
        rwa [← hfrU] at hz'
    have hsurj : Surjective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin k → ℝ) g y) := by
      intro w
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, fderiv ℝ ρ y v₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hfd y hyU (ContinuousLinearMap.ext hall)
      let c : ℝ := w ⟨0, by omega⟩
      let v : V := (c / fderiv ℝ ρ y v₀) • v₀
      refine ⟨v, funext fun i ↦ ?_⟩
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      have hdiff : DifferentiableAt ℝ ρ y :=
        ((hρ_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt
          (hU_open.mem_nhds hyU)).differentiableAt one_ne_zero
      have hfg : HasFDerivAt g (ContinuousLinearMap.pi fun _ ↦ fderiv ℝ ρ y) y :=
        hasFDerivAt_pi.mpr fun _ ↦ hdiff.hasFDerivAt
      have hmf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin k → ℝ) g y =
          ContinuousLinearMap.pi fun _ ↦ fderiv ℝ ρ y := hfg.hasMFDerivAt.mfderiv
      have hval : ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin k → ℝ) g y) v : Fin k → ℝ) =
          ContinuousLinearMap.pi (fun _ ↦ fderiv ℝ ρ y) v :=
        congrArg (fun L : V →L[ℝ] Fin k → ℝ ↦ L v) hmf
      rw [hval, ContinuousLinearMap.pi_apply, hi, map_smul, smul_eq_mul,
        div_mul_cancel₀ _ hv₀]
    exact ⟨U, g, hU_open, hyU, hg_smooth, hZU, hsurj⟩

/-- At any boundary point `p ∈ frontier Ω`, the real submanifold tangent space `T_p(\partial\Omega)`
equals `ker (fderiv ℝ ρ p)` for any $C^\infty$ local defining function `ρ` at `p`. -/
theorem submanifoldTangentSubspace_frontier_eq_ker {n : ℕ}
    {Ω U : Set (EuclideanSpace ℂ (Fin n))} {ρ : EuclideanSpace ℂ (Fin n) → ℝ}
    {p : EuclideanSpace ℂ (Fin n)} (hopen : IsOpen Ω) (hp : p ∈ frontier Ω)
    (hρ : EuclideanGeometry.IsLocalDefiningFun ∞ Ω U ρ p) :
    Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (frontier Ω) p =
      LinearMap.ker (fderiv ℝ ρ p).toLinearMap := by
  let V := EuclideanSpace ℂ (Fin n)
  obtain ⟨U', hU'_open, hpU', -, hρ_smooth, -, hfrU', hfd, -⟩ :=
    exists_isDefiningFunctionAt_sub_of_isLocalDefiningFun hopen hρ
  let g : V → (Fin 1 → ℝ) := fun z _ ↦ ρ z
  have hg_smooth : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, Fin 1 → ℝ) ∞ g U' :=
    contMDiffOn_pi_module_iff.mpr fun _ ↦ contMDiffOn_iff_contDiffOn.mpr hρ_smooth
  have hZU' : frontier Ω ∩ U' = {z ∈ U' | g z = 0} := by
    ext z; simp only [g, mem_inter_iff, mem_ofPred_eq, funext_iff, Pi.zero_apply]
    have hziff : z ∈ frontier Ω ∧ z ∈ U' ↔ z ∈ U' ∧ ρ z = 0 := by
      simpa only [mem_inter_iff, mem_ofPred_eq] using Set.ext_iff.mp hfrU' z
    exact ⟨fun hz ↦ let h := hziff.mp hz; ⟨h.1, fun _ ↦ h.2⟩,
      fun ⟨hzU', hgz⟩ ↦ hziff.mpr ⟨hzU', hgz 0⟩⟩
  have hdiff : DifferentiableAt ℝ ρ p :=
    ((hρ_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt
      (hU'_open.mem_nhds hpU')).differentiableAt one_ne_zero
  have hmf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin 1 → ℝ) g p =
      ContinuousLinearMap.pi fun _ ↦ fderiv ℝ ρ p :=
    (hasFDerivAt_pi.mpr fun _ ↦ hdiff.hasFDerivAt).hasMFDerivAt.mfderiv
  have hsurj : Surjective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin 1 → ℝ) g p) := by
    intro w
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, fderiv ℝ ρ p v₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hfd p hpU' (ContinuousLinearMap.ext hall)
    refine ⟨(w 0 / fderiv ℝ ρ p v₀) • v₀, funext fun i ↦ ?_⟩
    have hval : ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin 1 → ℝ) g p) ((w 0 / fderiv ℝ ρ p v₀) • v₀) :
        Fin 1 → ℝ) = ContinuousLinearMap.pi (fun _ ↦ fderiv ℝ ρ p)
        ((w 0 / fderiv ℝ ρ p v₀) • v₀) :=
      congrArg (fun L : V →L[ℝ] Fin 1 → ℝ ↦ L ((w 0 / fderiv ℝ ρ p v₀) • v₀)) hmf
    rw [hval, ContinuousLinearMap.pi_apply, Fin.eq_zero i, map_smul, smul_eq_mul,
      div_mul_cancel₀ _ hv₀]
  rw [Manifold.submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion
    (by simp : (1 : ℕ∞ω) ≤ ∞) hU'_open hpU' hp hg_smooth hZU' hsurj]
  ext v
  let v' : V := v
  have hval : ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin 1 → ℝ) g p) v' : Fin 1 → ℝ) =
      fun _ ↦ fderiv ℝ ρ p v' := by
    have h0 := congrArg (fun L : V →L[ℝ] Fin 1 → ℝ ↦ L v') hmf
    exact h0.trans (by ext i; exact ContinuousLinearMap.pi_apply _ _ _)
  change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, Fin 1 → ℝ) g p) v' = 0 ↔ fderiv ℝ ρ p v' = 0
  constructor
  · intro h
    have h' : (fun _ : Fin 1 ↦ fderiv ℝ ρ p v') = 0 := hval.symm.trans h
    exact congrFun h' 0
  · intro h
    have h' : (fun _ : Fin 1 ↦ fderiv ℝ ρ p v') = 0 := funext fun _ ↦ h
    exact hval.trans h'

end BoundarySubmanifold

/-! ### 2. Complex Tangent Subbundle `complexTangentHypertangent` -/

section ComplexTangentBundle

/-- The complex tangent subspace `T^{1,0}_x(\partial\Omega)` at `x : ↥(frontier Ω)`, defined as
the orthogonal complement of the canonical outer unit normal `boundaryOuterNormal Ω x.1` with
respect to the complex inner product on `EuclideanSpace ℂ (Fin n)`. -/
def complexTangentHypertangent {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (x : ↥(frontier Ω)) : Submodule ℂ (EuclideanSpace ℂ (Fin n)) where
  carrier := {v | ⟪EuclideanGeometry.boundaryOuterNormal Ω x.1, v⟫_ℂ = 0}
  zero_mem' := inner_zero_right _
  add_mem' ha hb := by rw [Set.mem_ofPred_eq, inner_add_right, ha, hb, add_zero]
  smul_mem' c {v} hv := by rw [Set.mem_ofPred_eq, inner_smul_right, hv, mul_zero]

/-- Defining formula for `complexTangentHypertangent`. -/
theorem complexTangentHypertangent_def {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (x : ↥(frontier Ω)) :
    (complexTangentHypertangent Ω x : Set (EuclideanSpace ℂ (Fin n))) =
      {v | ⟪EuclideanGeometry.boundaryOuterNormal Ω x.1, v⟫_ℂ = 0} := by
  unfold complexTangentHypertangent; rfl

/-- Membership characterization for `complexTangentHypertangent`. -/
@[simp, grind =]
theorem mem_complexTangentHypertangent_iff {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {x : ↥(frontier Ω)} {v : EuclideanSpace ℂ (Fin n)} :
    v ∈ complexTangentHypertangent Ω x ↔
      ⟪EuclideanGeometry.boundaryOuterNormal Ω x.1, v⟫_ℂ = 0 :=
  Iff.rfl

private lemma euclideanSpace_real_inner_eq_re_inner {n : ℕ}
    (x y : EuclideanSpace ℂ (Fin n)) : ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  simp [PiLp.inner_apply, Complex.re_sum, Complex.inner]

/-- Complexified differential pairing via gradient:
`StrongDual.extendRCLike (fderiv ℝ ρ p) v = ⟪∇ ρ p, v⟫_ℂ`. -/
theorem extendRCLike_fderiv_eq_inner_gradient {n : ℕ}
    (ρ : EuclideanSpace ℂ (Fin n) → ℝ) (p v : EuclideanSpace ℂ (Fin n)) :
    StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ p) v = ⟪∇ ρ p, v⟫_ℂ := by
  apply Complex.ext
  · rw [StrongDual.extendRCLike_apply]
    simp only [Complex.coe_algebraMap, RCLike.I_to_complex, Complex.sub_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, Complex.ofReal_im, sub_zero,
      ← inner_gradient_left]
    exact euclideanSpace_real_inner_eq_re_inner (∇ ρ p) v
  · rw [StrongDual.extendRCLike_apply]
    simp only [Complex.coe_algebraMap, RCLike.I_to_complex, Complex.sub_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, Complex.ofReal_re,
      zero_sub, ← inner_gradient_left]
    rw [euclideanSpace_real_inner_eq_re_inner (∇ ρ p) (Complex.I • v), inner_smul_right,
      Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul]
    ring

/-- Membership in `complexTangentHypertangent Ω x` is equivalent to annihilation by the complex
differential `∂ρ(x) = StrongDual.extendRCLike (fderiv ℝ ρ x)` of any local defining function `ρ`
at `x`. -/
theorem mem_complexTangentHypertangent_iff_extendRCLike {n : ℕ} {k : WithTop ℕ∞} (hk : 1 ≤ k)
    {Ω U : Set (EuclideanSpace ℂ (Fin n))} {ρ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hopen : IsOpen Ω) {x : ↥(frontier Ω)} (hρ : EuclideanGeometry.IsLocalDefiningFun k Ω U ρ x.1)
    {v : EuclideanSpace ℂ (Fin n)} :
    v ∈ complexTangentHypertangent Ω x ↔
      StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ x.1) v = 0 := by
  have hρ1 : EuclideanGeometry.IsLocalDefiningFun 1 Ω U ρ x.1 := hρ.of_le hk
  rw [mem_complexTangentHypertangent_iff,
    EuclideanGeometry.boundaryOuterNormal_eq_of_isLocalDefiningFun hopen x.2 hρ1,
    extendRCLike_fderiv_eq_inner_gradient]
  have hg_pos : (‖∇ ρ x.1‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hρ1.2.2.2.1)
  change ⟪((‖∇ ρ x.1‖⁻¹ : ℝ) : ℂ) • ∇ ρ x.1, v⟫_ℂ = 0 ↔ _
  rw [inner_smul_left, Complex.conj_ofReal, mul_eq_zero, Complex.ofReal_eq_zero,
    inv_eq_zero, norm_eq_zero]
  exact or_iff_right hρ1.2.2.2.1

/-- Membership in `complexTangentHypertangent Ω x` is equivalent to `v` and `I • v` lying in the
real tangent hyperplane `ker (fderiv ℝ ρ x)` of any local defining function `ρ` at `x`. -/
theorem mem_complexTangentHypertangent_iff_fderiv {n : ℕ} {k : WithTop ℕ∞} (hk : 1 ≤ k)
    {Ω U : Set (EuclideanSpace ℂ (Fin n))} {ρ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hopen : IsOpen Ω) {x : ↥(frontier Ω)} (hρ : EuclideanGeometry.IsLocalDefiningFun k Ω U ρ x.1)
    {v : EuclideanSpace ℂ (Fin n)} :
    v ∈ complexTangentHypertangent Ω x ↔
      fderiv ℝ ρ x.1 v = 0 ∧ fderiv ℝ ρ x.1 (Complex.I • v) = 0 := by
  rw [mem_complexTangentHypertangent_iff_extendRCLike hk hopen hρ, Complex.ext_iff]
  simp only [StrongDual.extendRCLike_apply, Complex.coe_algebraMap, RCLike.I_to_complex,
    Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
    one_mul, Complex.ofReal_im, sub_zero, Complex.zero_re, Complex.sub_im, Complex.mul_im,
    zero_add, zero_sub, neg_eq_zero, Complex.zero_im]

/-- On a $C^\infty$-smooth domain `Ω`, `complexTangentHypertangent Ω x` coincides with the maximal
complex subspace `complexSubmanifoldTangentSubspace (EuclideanSpace ℂ (Fin n)) Set.univ x` of
`T_x(\partial\Omega)`. -/
theorem complexTangentHypertangent_eq_complexSubmanifoldTangentSubspace {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω)
    (x : ↥(frontier Ω)) :
    complexTangentHypertangent Ω x =
      complexSubmanifoldTangentSubspace (EuclideanSpace ℂ (Fin n)) Set.univ x := by
  obtain ⟨-, U, ρ, hρ⟩ := hsm.2 x.1 x.2
  have hker := submanifoldTangentSubspace_frontier_eq_ker hsm.1 x.2 hρ
  ext v
  rw [mem_complexTangentHypertangent_iff_fderiv (by simp : (1 : WithTop ℕ∞) ≤ ∞) hsm.1 hρ]
  change _ ↔ v ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
        (Subtype.val '' (Set.univ : Set ↥(frontier Ω))) x.1 ∧
      Complex.I • v ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
        (Subtype.val '' (Set.univ : Set ↥(frontier Ω))) x.1
  rw [Subtype.coe_image_univ (frontier Ω), hker]; rfl

/-- On a $C^\infty$-smooth domain `Ω`, `complexTangentHypertangent Ω x` coincides with the
complexified smooth Zariski tangent subspace of `Set.univ : Set ↥(frontier Ω)` at `x`. -/
theorem complexTangentHypertangent_eq_complexifiedZariskiTangentSubspace {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω)
    (x : ↥(frontier Ω)) :
    complexTangentHypertangent Ω x =
      complexifiedZariskiTangentSubspace (EuclideanSpace ℂ (Fin n)) Set.univ x := by
  rw [complexTangentHypertangent_eq_complexSubmanifoldTangentSubspace hsm x]
  have himg : (Subtype.val '' (Set.univ : Set ↥(frontier Ω)) : Set (EuclideanSpace ℂ (Fin n))) =
      frontier Ω := Subtype.coe_image_univ (frontier Ω)
  have hemb := isEmbeddedSubmanifold_frontier_of_hasSmoothBoundary hsm
  rw [← himg] at hemb
  exact (complexifiedZariskiTangentSubspace_eq_complexSubmanifoldTangentSubspace hemb
    (mem_univ x)).symm

/-- For a $C^\infty$-smooth domain `Ω`, the total space of `complexTangentHypertangent Ω` is
closed in `TotalSpace (EuclideanSpace ℂ (Fin n)) (Bundle.Trivial ↥(frontier Ω) _)`. -/
theorem isClosed_totalSpace_complexTangentHypertangent {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω) :
    IsClosed {z : TotalSpace (EuclideanSpace ℂ (Fin n))
        (Bundle.Trivial (↥(frontier Ω)) (EuclideanSpace ℂ (Fin n))) |
      z.2 ∈ complexTangentHypertangent Ω z.proj} := by
  have heq : {z : TotalSpace (EuclideanSpace ℂ (Fin n))
        (Bundle.Trivial (↥(frontier Ω)) (EuclideanSpace ℂ (Fin n))) |
      z.2 ∈ complexTangentHypertangent Ω z.proj} =
      {z : TotalSpace (EuclideanSpace ℂ (Fin n))
        (Bundle.Trivial (↥(frontier Ω)) (EuclideanSpace ℂ (Fin n))) |
      z.2 ∈ complexifiedZariskiTangentSubspace (EuclideanSpace ℂ (Fin n)) Set.univ z.proj} := by
    ext z; simp only [mem_ofPred_eq,
      complexTangentHypertangent_eq_complexifiedZariskiTangentSubspace hsm z.proj]
  rw [heq]
  exact isClosed_totalSpace_complexifiedZariskiTangentSubspace
    (EuclideanSpace ℂ (Fin n)) (Set.univ : Set ↥(frontier Ω))

end ComplexTangentBundle

/-! ### 3. The Levi Null Distribution `leviNullDist` -/

section LeviNullDistribution

/-- The **Levi null distribution** `𝒩_x = {v ∈ H_x(\partial\Omega) | ∀ ρ, ∀ w ∈ H_x, L_ρ(v, w) = 0}`
on `frontier Ω`, defined intrinsically over all $C^\infty$ local defining functions at `x` without
making arbitrary choices. -/
def leviNullDist {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) (x : ↥(frontier Ω)) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n)) where
  carrier := {v ∈ complexTangentHypertangent Ω x |
    ∀ (U : Set (EuclideanSpace ℂ (Fin n))) (ρ : EuclideanSpace ℂ (Fin n) → ℝ),
      EuclideanGeometry.IsLocalDefiningFun ∞ Ω U ρ x.1 →
      ∀ w ∈ complexTangentHypertangent Ω x, TauCeti.leviForm ρ x.1 v w = 0}
  zero_mem' := ⟨(complexTangentHypertangent Ω x).zero_mem, fun _ _ _ _ _ ↦ by simp⟩
  add_mem' {u v} hu hv := ⟨(complexTangentHypertangent Ω x).add_mem hu.1 hv.1,
    fun U ρ hρ w hw ↦ by rw [map_add, LinearMap.add_apply, hu.2 U ρ hρ w hw, hv.2 U ρ hρ w hw,
      add_zero]⟩
  smul_mem' c {v} hv := ⟨(complexTangentHypertangent Ω x).smul_mem c hv.1,
    fun U ρ hρ w hw ↦ by
      rw [map_smulₛₗ, LinearMap.smul_apply, hv.2 U ρ hρ w hw, smul_zero]⟩

/-- Defining formula for `leviNullDist`. -/
theorem leviNullDist_def {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) (x : ↥(frontier Ω)) :
    (leviNullDist Ω x : Set (EuclideanSpace ℂ (Fin n))) =
      {v ∈ complexTangentHypertangent Ω x |
        ∀ (U : Set (EuclideanSpace ℂ (Fin n))) (ρ : EuclideanSpace ℂ (Fin n) → ℝ),
          EuclideanGeometry.IsLocalDefiningFun ∞ Ω U ρ x.1 →
          ∀ w ∈ complexTangentHypertangent Ω x, TauCeti.leviForm ρ x.1 v w = 0} := by
  unfold leviNullDist; rfl

/-- Membership characterization for `leviNullDist`. -/
@[simp, grind =]
theorem mem_leviNullDist_iff {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {x : ↥(frontier Ω)} {v : EuclideanSpace ℂ (Fin n)} :
    v ∈ leviNullDist Ω x ↔ v ∈ complexTangentHypertangent Ω x ∧
      ∀ (U : Set (EuclideanSpace ℂ (Fin n))) (ρ : EuclideanSpace ℂ (Fin n) → ℝ),
        EuclideanGeometry.IsLocalDefiningFun ∞ Ω U ρ x.1 →
        ∀ w ∈ complexTangentHypertangent Ω x, TauCeti.leviForm ρ x.1 v w = 0 :=
  Iff.rfl

/-- The Levi null distribution is contained in the complex tangent subbundle
`complexTangentHypertangent`. -/
theorem leviNullDist_le_complexTangentHypertangent {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (x : ↥(frontier Ω)) : leviNullDist Ω x ≤ complexTangentHypertangent Ω x :=
  fun _ hv ↦ hv.1

private lemma re_leviForm_div_norm_gradient_le {n : ℕ}
    {Ω U₁ U₂ : Set (EuclideanSpace ℂ (Fin n))} {ρ₁ ρ₂ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hopen : IsOpen Ω) {x : ↥(frontier Ω)}
    (hρ₁ : EuclideanGeometry.IsLocalDefiningFun 2 Ω U₁ ρ₁ x.1)
    (hρ₂ : EuclideanGeometry.IsLocalDefiningFun 2 Ω U₂ ρ₂ x.1)
    {v : EuclideanSpace ℂ (Fin n)} (hv : v ∈ complexTangentHypertangent Ω x) :
    (TauCeti.leviForm ρ₂ x.1 v v).re / ‖∇ ρ₂ x.1‖ ≤
      (TauCeti.leviForm ρ₁ x.1 v v).re / ‖∇ ρ₁ x.1‖ := by
  have hv_orth : ⟪EuclideanGeometry.boundaryOuterNormal Ω x.1, v⟫_ℝ = 0 := by
    rw [euclideanSpace_real_inner_eq_re_inner, mem_complexTangentHypertangent_iff.mp hv,
      Complex.zero_re]
  have hIv_orth : ⟪EuclideanGeometry.boundaryOuterNormal Ω x.1, Complex.I • v⟫_ℝ = 0 := by
    rw [euclideanSpace_real_inner_eq_re_inner, mem_complexTangentHypertangent_iff.mp
      ((complexTangentHypertangent Ω x).smul_mem Complex.I hv), Complex.zero_re]
  have h1 := EuclideanGeometry.hessianOperator_div_norm_gradient_le_of_subset hopen hopen Subset.rfl
    ⟨x.2, x.2⟩ hρ₁ hρ₂ hv_orth
  have h2 := EuclideanGeometry.hessianOperator_div_norm_gradient_le_of_subset hopen hopen Subset.rfl
    ⟨x.2, x.2⟩ hρ₁ hρ₂ hIv_orth
  have hformula : ∀ (ρ : EuclideanSpace ℂ (Fin n) → ℝ),
      (TauCeti.leviForm ρ x.1 v v).re / ‖∇ ρ x.1‖ =
        (⟪TauCeti.hessianOperator ρ x.1 v, v⟫_ℝ / ‖∇ ρ x.1‖ +
          ⟪TauCeti.hessianOperator ρ x.1 (Complex.I • v), Complex.I • v⟫_ℝ / ‖∇ ρ x.1‖) / 4 := by
    intro ρ
    rw [TauCeti.re_leviForm_apply, TauCeti.inner_hessianOperator_left,
      TauCeti.inner_hessianOperator_left]
    ring
  rw [hformula ρ₂, hformula ρ₁]
  linarith

/-- **Defining-function independence of the normalized Levi diagonal**: for any two $C^2$ local
defining functions `ρ₁, ρ₂` at `x ∈ frontier Ω` and any `v ∈ T^{1,0}_x(\partial\Omega)`,
`(Re L_{ρ₁}(v, v)) / ‖∇ ρ₁(x)‖ = (Re L_{ρ₂}(v, v)) / ‖∇ ρ₂(x)‖`. -/
theorem re_leviForm_div_norm_gradient_eq_of_isLocalDefiningFun {n : ℕ}
    {Ω U₁ U₂ : Set (EuclideanSpace ℂ (Fin n))} {ρ₁ ρ₂ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hopen : IsOpen Ω) {x : ↥(frontier Ω)}
    (hρ₁ : EuclideanGeometry.IsLocalDefiningFun 2 Ω U₁ ρ₁ x.1)
    (hρ₂ : EuclideanGeometry.IsLocalDefiningFun 2 Ω U₂ ρ₂ x.1)
    {v : EuclideanSpace ℂ (Fin n)} (hv : v ∈ complexTangentHypertangent Ω x) :
    (TauCeti.leviForm ρ₁ x.1 v v).re / ‖∇ ρ₁ x.1‖ =
      (TauCeti.leviForm ρ₂ x.1 v v).re / ‖∇ ρ₂ x.1‖ :=
  le_antisymm (re_leviForm_div_norm_gradient_le hopen hρ₂ hρ₁ hv)
    (re_leviForm_div_norm_gradient_le hopen hρ₁ hρ₂ hv)

/-- **Boundary Levi pseudoconvexity**: on a pseudoconvex domain `Ω`, the real part of the Levi
diagonal of any local defining function `ρ` is nonnegative on `complexTangentHypertangent Ω x`. -/
theorem re_leviForm_nonneg_of_mem_complexTangentHypertangent {n : ℕ}
    {Ω U : Set (EuclideanSpace ℂ (Fin n))} {ρ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hΩ : Complex.IsPseudoconvex Ω) {x : ↥(frontier Ω)}
    (hρ : EuclideanGeometry.IsLocalDefiningFun ∞ Ω U ρ x.1)
    {v : EuclideanSpace ℂ (Fin n)} (hv : v ∈ complexTangentHypertangent Ω x) :
    0 ≤ (TauCeti.leviForm ρ x.1 v v).re := by
  obtain ⟨U', -, hxU', -, -, -, -, hfd, hall⟩ :=
    exists_isDefiningFunctionAt_sub_of_isLocalDefiningFun hΩ.isOpen hρ
  have hdef := (hall x.1 ⟨x.2, hxU'⟩).1
  have hext := (mem_complexTangentHypertangent_iff_extendRCLike
    (by simp : (1 : WithTop ℕ∞) ≤ ∞) hΩ.isOpen hρ).mp hv
  exact Complex.re_leviForm_nonneg_of_isPseudoconvex hΩ hdef x.2 hxU' (hfd x.1 hxU') hext

private lemma leviForm_apply_eq_zero_of_re_leviForm_eq_zero {n : ℕ}
    {Ω U : Set (EuclideanSpace ℂ (Fin n))} {ρ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hΩ : Complex.IsPseudoconvex Ω) {x : ↥(frontier Ω)}
    (hρ : EuclideanGeometry.IsLocalDefiningFun ∞ Ω U ρ x.1)
    {v w : EuclideanSpace ℂ (Fin n)} (hv : v ∈ complexTangentHypertangent Ω x)
    (hw : w ∈ complexTangentHypertangent Ω x) (hv0 : (TauCeti.leviForm ρ x.1 v v).re = 0) :
    TauCeti.leviForm ρ x.1 v w = 0 := by
  have hr_c2 : ContDiffAt ℝ 2 ρ x.1 :=
    (hρ.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).2.2.1.contDiffAt (hρ.1.mem_nhds hρ.2.1)
  have hsymm := (TauCeti.isSymm_leviForm hr_c2).eq
  let L := TauCeti.leviForm ρ x.1
  let a : ℂ := L v w
  let B : ℝ := (L w w).re
  have hB_nn : 0 ≤ B := re_leviForm_nonneg_of_mem_complexTangentHypertangent hΩ hρ hw
  let t : ℝ := -(1 : ℝ) / (B + 1)
  let u : EuclideanSpace ℂ (Fin n) := v + ((t : ℂ) * star a) • w
  have hu : u ∈ complexTangentHypertangent Ω x :=
    (complexTangentHypertangent Ω x).add_mem hv
      ((complexTangentHypertangent Ω x).smul_mem ((t : ℂ) * star a) hw)
  have hu_nn : 0 ≤ (L u u).re :=
    re_leviForm_nonneg_of_mem_complexTangentHypertangent hΩ hρ hu
  have hLwv : L w v = star a := (hsymm v w).symm
  have hLuu : L u u = L v v + ((t : ℂ) * star a) * a +
      (star ((t : ℂ) * star a)) * star a +
      (star ((t : ℂ) * star a)) * ((t : ℂ) * star a) * L w w := by
    dsimp only [u, a]
    simp only [map_add, LinearMap.add_apply, map_smul, map_smulₛₗ, LinearMap.smul_apply,
      smul_eq_mul, hLwv, Complex.star_def]
    ring
  have hLuu_re : (L u u).re = 2 * t * ‖a‖ ^ 2 + t ^ 2 * ‖a‖ ^ 2 * B := by
    rw [hLuu]
    simp only [Complex.add_re]
    rw [hv0, zero_add]
    have hst : star ((t : ℂ) * star a) = (t : ℂ) * a := by
      rw [star_mul, star_star, Complex.star_def, Complex.conj_ofReal, mul_comm]
    have h1 : (((t : ℂ) * star a) * a).re = t * ‖a‖ ^ 2 := by
      have hmul : (t : ℂ) * star a * a = ((t * ‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_assoc, mul_comm (star a) a, Complex.star_def, Complex.mul_conj',
          ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      rw [hmul, Complex.ofReal_re]
    have h2 : ((star ((t : ℂ) * star a)) * star a).re = t * ‖a‖ ^ 2 := by
      have hmul : ((t : ℂ) * a) * star a = ((t * ‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
          ← Complex.ofReal_mul]
      rw [hst, hmul, Complex.ofReal_re]
    have h3 : ((star ((t : ℂ) * star a)) * ((t : ℂ) * star a) * L w w).re =
        t ^ 2 * ‖a‖ ^ 2 * B := by
      have hmul : ((t : ℂ) * a) * ((t : ℂ) * star a) = ((t ^ 2 * ‖a‖ ^ 2 : ℝ) : ℂ) := by
        calc ((t : ℂ) * a) * ((t : ℂ) * star a)
            = ((t : ℂ) * (t : ℂ)) * (a * star a) := by ring
          _ = ((t ^ 2 : ℝ) : ℂ) * ((‖a‖ ^ 2 : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, ← sq, Complex.star_def, Complex.mul_conj',
              ← Complex.ofReal_pow]
          _ = ((t ^ 2 * ‖a‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
      rw [hst, hmul, Complex.re_ofReal_mul]
    rw [h1, h2, h3]; ring
  rw [hLuu_re] at hu_nn
  have hnorm_nn : 0 ≤ ‖a‖ ^ 2 := sq_nonneg ‖a‖
  have hval : 2 * t * ‖a‖ ^ 2 + t ^ 2 * ‖a‖ ^ 2 * B =
      -(‖a‖ ^ 2 * (B + 2) / (B + 1) ^ 2) := by
    dsimp only [t]; field_simp [show B + 1 ≠ 0 by linarith]; ring
  rw [hval] at hu_nn
  have hden_pos : 0 < (B + 1) ^ 2 := by positivity
  have hquot_nonpos : ‖a‖ ^ 2 * (B + 2) / (B + 1) ^ 2 ≤ 0 := by linarith
  have hnum_nonpos : ‖a‖ ^ 2 * (B + 2) ≤ 0 :=
    (div_nonpos_iff.mp hquot_nonpos).elim (fun h ↦ by linarith) (·.1)
  have hns0 : ‖a‖ ^ 2 = 0 := by nlinarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hns0)

/-- **Pseudoconvexity radical characterization (diagonal)**: on a pseudoconvex domain `Ω`, a
complex tangent vector `v ∈ H_x(\partial\Omega)` belongs to `leviNullDist Ω x` if and only if the
real part of the Levi diagonal `(L_ρ(x; v, v)).re` vanishes for any single $C^\infty$ local
defining function `ρ` at `x`. -/
theorem mem_leviNullDist_iff_re_leviForm_eq_zero {n : ℕ}
    {Ω U : Set (EuclideanSpace ℂ (Fin n))} {ρ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hΩ : Complex.IsPseudoconvex Ω) {x : ↥(frontier Ω)}
    (hρ : EuclideanGeometry.IsLocalDefiningFun ∞ Ω U ρ x.1)
    {v : EuclideanSpace ℂ (Fin n)} :
    v ∈ leviNullDist Ω x ↔
      v ∈ complexTangentHypertangent Ω x ∧ (TauCeti.leviForm ρ x.1 v v).re = 0 := by
  refine ⟨fun hv ↦ ⟨hv.1, by rw [hv.2 U ρ hρ v hv.1, Complex.zero_re]⟩, fun ⟨hv, hv0⟩ ↦ ?_⟩
  refine ⟨hv, fun U₂ ρ₂ hρ₂ w hw ↦ ?_⟩
  have hdiv := re_leviForm_div_norm_gradient_eq_of_isLocalDefiningFun hΩ.isOpen
    (hρ.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
    (hρ₂.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)) hv
  rw [hv0, zero_div] at hdiv
  have hv₂0 : (TauCeti.leviForm ρ₂ x.1 v v).re = 0 :=
    (div_eq_zero_iff.mp hdiv.symm).resolve_right (norm_ne_zero_iff.mpr hρ₂.2.2.2.1)
  exact leviForm_apply_eq_zero_of_re_leviForm_eq_zero hΩ hρ₂ hv hw hv₂0

/-- **Pseudoconvexity radical characterization (sesquilinear)**: on a pseudoconvex domain `Ω`, a
complex tangent vector `v ∈ H_x(\partial\Omega)` belongs to `leviNullDist Ω x` if and only if
`L_ρ(x; v, w) = 0` for all `w ∈ H_x(\partial\Omega)` for any single $C^\infty$ local defining
function `ρ` at `x`. -/
theorem mem_leviNullDist_iff_forall_leviForm_eq_zero {n : ℕ}
    {Ω U : Set (EuclideanSpace ℂ (Fin n))} {ρ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hΩ : Complex.IsPseudoconvex Ω) {x : ↥(frontier Ω)}
    (hρ : EuclideanGeometry.IsLocalDefiningFun ∞ Ω U ρ x.1)
    {v : EuclideanSpace ℂ (Fin n)} :
    v ∈ leviNullDist Ω x ↔
      v ∈ complexTangentHypertangent Ω x ∧
        ∀ w ∈ complexTangentHypertangent Ω x, TauCeti.leviForm ρ x.1 v w = 0 := by
  refine ⟨fun hv ↦ ⟨hv.1, hv.2 U ρ hρ⟩, fun ⟨hv, hall⟩ ↦ ?_⟩
  exact (mem_leviNullDist_iff_re_leviForm_eq_zero hΩ hρ).mpr
    ⟨hv, by rw [hall v hv, Complex.zero_re]⟩

/-- For a $C^\infty$-smooth pseudoconvex domain `Ω`, the total space of `leviNullDist Ω` is closed
in `TotalSpace (EuclideanSpace ℂ (Fin n)) (Bundle.Trivial ↥(frontier Ω) _)`. -/
theorem isClosed_totalSpace_leviNullDist {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : Complex.IsPseudoconvex Ω)
    (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω) :
    IsClosed {z : TotalSpace (EuclideanSpace ℂ (Fin n))
        (Bundle.Trivial (↥(frontier Ω)) (EuclideanSpace ℂ (Fin n))) |
      z.2 ∈ leviNullDist Ω z.proj} := by
  let V := EuclideanSpace ℂ (Fin n)
  let Z := TotalSpace V (Bundle.Trivial (↥(frontier Ω)) V)
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z₀ hz₀
  rw [mem_compl_iff, mem_ofPred_eq] at hz₀
  by_cases hz₀_tan : z₀.2 ∈ complexTangentHypertangent Ω z₀.proj
  · obtain ⟨U, ρ, hU_open, hxU, hρ_smooth, -, -, -, hall⟩ :=
      exists_localDefiningFun_everywhere_of_hasSmoothBoundaryAt hΩ.isOpen
        (hsm.2 z₀.proj.1 z₀.proj.2)
    have hρ_x := (hall z₀.proj.1 ⟨z₀.proj.2, hxU⟩).2
    have hre_ne : (TauCeti.leviForm ρ z₀.proj.1 z₀.2 z₀.2).re ≠ 0 := fun h0 ↦
      hz₀ ((mem_leviNullDist_iff_re_leviForm_eq_zero hΩ hρ_x).mpr ⟨hz₀_tan, h0⟩)
    have hre_pos : 0 < (TauCeti.leviForm ρ z₀.proj.1 z₀.2 z₀.2).re :=
      lt_of_le_of_ne (re_leviForm_nonneg_of_mem_complexTangentHypertangent hΩ hρ_x hz₀_tan)
        hre_ne.symm
    have hproj_cont : Continuous (fun z : Z ↦ z.proj.1) :=
      continuous_subtype_val.comp (FiberBundle.continuous_proj V (Bundle.Trivial (↥(frontier Ω)) V))
    have hsnd_cont : Continuous (fun z : Z ↦ z.2) := by
      let eTriv := trivializationAt V (Bundle.Trivial (↥(frontier Ω)) V) z₀.proj
      exact continuous_snd.comp (continuous_iff_continuousAt.mpr fun z ↦
        eTriv.continuousOn.continuousAt (isOpen_univ.mem_nhds (mem_univ z)))
    let φ : Z → V × V := fun z ↦ (z.proj.1, z.2)
    have hφ_cont : Continuous φ := hproj_cont.prodMk hsnd_cont
    let W₀ : Set Z := {z : Z | z.proj.1 ∈ U}
    have hW₀_open : IsOpen W₀ := hU_open.preimage hproj_cont
    have hpair_cont := Complex.re_leviForm_continuous_pair hU_open
      (hρ_smooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
    have hF_cont : ContinuousOn (fun z : Z ↦ (TauCeti.leviForm ρ z.proj.1 z.2 z.2).re) W₀ :=
      hpair_cont.comp hφ_cont.continuousOn fun _ hz ↦ ⟨hz, mem_univ _⟩
    let W : Set Z := W₀ ∩ {z : Z | 0 < (TauCeti.leviForm ρ z.proj.1 z.2 z.2).re}
    have hW_open : IsOpen W := hF_cont.isOpen_inter_preimage hW₀_open isOpen_Ioi
    refine mem_nhds_iff.mpr ⟨W, fun z hz hzN ↦ ?_, hW_open, ⟨hxU, hre_pos⟩⟩
    have hρ_z := (hall z.proj.1 ⟨z.proj.2, hz.1⟩).2
    have h0 := ((mem_leviNullDist_iff_re_leviForm_eq_zero hΩ hρ_z).mp hzN).2
    exact lt_irrefl (0 : ℝ) (h0 ▸ hz.2)
  · have hclosed_tan := isClosed_totalSpace_complexTangentHypertangent hsm
    exact Filter.mem_of_superset (hclosed_tan.isOpen_compl.mem_nhds hz₀_tan)
      fun z hz hzN ↦ hz (leviNullDist_le_complexTangentHypertangent Ω z.proj hzN)

end LeviNullDistribution

/-! ### 4. Dall'Ara--Mongodi Core, Remark 2.6, Levi Core, Levi $q$-Core, and Euclidean Balls -/

section LeviQCoreAndRemark26

/-- Support `{y : M | 𝒟 y ≠ ⊥}` of a complex distribution `𝒟 : M → Submodule ℂ V`. -/
def complexDistributionSupport {V : Type*} [AddCommMonoid V] [Module ℂ V] {M : Set V}
    (𝒟 : M → Submodule ℂ V) : Set M :=
  {y : M | 𝒟 y ≠ ⊥}

/-- Defining formula for `complexDistributionSupport`. -/
theorem complexDistributionSupport_def {V : Type*} [AddCommMonoid V] [Module ℂ V] {M : Set V}
    (𝒟 : M → Submodule ℂ V) :
    complexDistributionSupport 𝒟 = {y : M | 𝒟 y ≠ ⊥} := by
  unfold complexDistributionSupport; rfl

/-- Membership characterization for `complexDistributionSupport`. -/
@[simp, grind =]
theorem mem_complexDistributionSupport_iff {V : Type*} [AddCommMonoid V] [Module ℂ V] {M : Set V}
    {𝒟 : M → Submodule ℂ V} {y : M} :
    y ∈ complexDistributionSupport 𝒟 ↔ 𝒟 y ≠ ⊥ :=
  Iff.rfl

/-- Complex derived distribution `𝒟' x = 𝒟 x ⊓ ℂ T_x(supp 𝒟)`. -/
def complexDistributionDerived (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} (𝒟 : M → Submodule ℂ V) (x : M) : Submodule ℂ V :=
  𝒟 x ⊓ complexifiedZariskiTangentSubspace V (complexDistributionSupport 𝒟) x

/-- Defining formula for `complexDistributionDerived`. -/
theorem complexDistributionDerived_def (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} (𝒟 : M → Submodule ℂ V) (x : M) :
    complexDistributionDerived V 𝒟 x =
      𝒟 x ⊓ complexifiedZariskiTangentSubspace V (complexDistributionSupport 𝒟) x := by
  unfold complexDistributionDerived; rfl

/-- Membership characterization for `complexDistributionDerived`. -/
@[simp, grind =]
theorem mem_complexDistributionDerived_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} {𝒟 : M → Submodule ℂ V} {x : M} {v : V} :
    v ∈ complexDistributionDerived V 𝒟 x ↔
      v ∈ 𝒟 x ∧ v ∈ complexifiedZariskiTangentSubspace V (complexDistributionSupport 𝒟) x :=
  Iff.rfl

/-- Order endomorphism corresponding to `complexDistributionDerived`. -/
def complexDistributionDerivedHom (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (M : Set V) : (M → Submodule ℂ V) →o (M → Submodule ℂ V) where
  toFun := complexDistributionDerived V
  monotone' _ _ h𝒟 x :=
    inf_le_inf (h𝒟 x)
      (complexifiedZariskiTangentSubspace_mono V
        (fun y hy ↦ by
          rw [mem_complexDistributionSupport_iff] at hy ⊢
          exact fun hbot ↦ hy (le_bot_iff.mp ((h𝒟 y).trans_eq hbot))) x)

/-- Transfinite derived sequence `𝒟^α` of a complex distribution `𝒟 : M → Submodule ℂ V`. -/
def complexDistributionDerivedIter (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} (𝒟 : M → Submodule ℂ V) (α : Ordinal) : M → Submodule ℂ V :=
  OrdinalApprox.gfpApprox (complexDistributionDerivedHom V M) 𝒟 α

/-- Defining formula for `complexDistributionDerivedIter`. -/
theorem complexDistributionDerivedIter_def (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} (𝒟 : M → Submodule ℂ V) (α : Ordinal) :
    complexDistributionDerivedIter V 𝒟 α =
      OrdinalApprox.gfpApprox (complexDistributionDerivedHom V M) 𝒟 α := by
  unfold complexDistributionDerivedIter; rfl

/-- At `α = 0`, `complexDistributionDerivedIter V 𝒟 0 = 𝒟`. -/
@[simp]
theorem complexDistributionDerivedIter_zero (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} (𝒟 : M → Submodule ℂ V) :
    complexDistributionDerivedIter V 𝒟 0 = 𝒟 := by
  rw [complexDistributionDerivedIter_def]
  exact OrdinalApprox.gfpApprox_zero (complexDistributionDerivedHom V M)

/-- At a successor ordinal, `complexDistributionDerivedIter V 𝒟 (β + 1)` applies
`complexDistributionDerived`. -/
theorem complexDistributionDerivedIter_succ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} (𝒟 : M → Submodule ℂ V) (β : Ordinal) :
    complexDistributionDerivedIter V 𝒟 (β + 1) =
      complexDistributionDerived V (complexDistributionDerivedIter V 𝒟 β) := by
  rw [complexDistributionDerivedIter_def, complexDistributionDerivedIter_def]
  exact OrdinalApprox.gfpApprox_add_one (complexDistributionDerivedHom V M)
    (fun _ _ hv ↦ (mem_complexDistributionDerived_iff.mp hv).1) β

/-- At a limit ordinal `α`, `complexDistributionDerivedIter V 𝒟 α` is the infimum over `β < α`. -/
theorem complexDistributionDerivedIter_of_isSuccLimit (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℂ V] {M : Set V} (𝒟 : M → Submodule ℂ V) {α : Ordinal}
    (hα : Order.IsSuccLimit α) :
    complexDistributionDerivedIter V 𝒟 α =
      ⨅ β : Set.Iio α, complexDistributionDerivedIter V 𝒟 β := by
  simp_rw [complexDistributionDerivedIter_def]
  exact OrdinalApprox.gfpApprox_of_isSuccLimit (complexDistributionDerivedHom V M) (x := 𝒟) hα

/-- The Dall'Ara--Mongodi **core** `ℭ(𝒟) = ⨅ α, 𝒟^α` of a complex distribution `𝒟`. -/
def complexDistributionCore (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} (𝒟 : M → Submodule ℂ V) : M → Submodule ℂ V :=
  ⨅ α : Ordinal, complexDistributionDerivedIter V 𝒟 α

/-- Defining formula for `complexDistributionCore`. -/
theorem complexDistributionCore_def (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} (𝒟 : M → Submodule ℂ V) :
    complexDistributionCore V 𝒟 = ⨅ α : Ordinal, complexDistributionDerivedIter V 𝒟 α := by
  unfold complexDistributionCore; rfl

/-- Membership characterization for `complexDistributionCore`. -/
@[simp, grind =]
theorem mem_complexDistributionCore_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} {𝒟 : M → Submodule ℂ V} {x : M} {v : V} :
    v ∈ complexDistributionCore V 𝒟 x ↔
      ∀ α : Ordinal, v ∈ complexDistributionDerivedIter V 𝒟 α x := by
  simp only [complexDistributionCore_def, iInf_apply, Submodule.mem_iInf]

/-- The core `complexDistributionCore V 𝒟` is contained in `𝒟`. -/
theorem complexDistributionCore_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {M : Set V} (𝒟 : M → Submodule ℂ V) (x : M) :
    complexDistributionCore V 𝒟 x ≤ 𝒟 x := by
  intro v hv
  have hv0 := (mem_complexDistributionCore_iff.mp hv) 0
  rwa [complexDistributionDerivedIter_zero] at hv0

/-- The support of a complex distribution coincides with the support of its induced
`1`-Grassmannian distribution. -/
theorem complexDistributionSupport_eq_support_inducedGrassmannian_one (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Set V} (𝒟 : M → Submodule ℂ V) :
    complexDistributionSupport 𝒟 =
      Grassmannian.SubspaceBundle.support
        (Grassmannian.inducedGrassmannian ℂ 1 V (E := Bundle.Trivial M V) 𝒟) := by
  ext x
  rw [complexDistributionSupport_def, mem_ofPred_eq,
    Grassmannian.mem_support_inducedGrassmannian_iff (E := Bundle.Trivial M V),
    Nat.one_le_iff_ne_zero, ne_eq, not_iff_not, Submodule.finrank_eq_zero]

/-- **Remark 2.6 (single step, complex case)**: `Gr_1(𝒟') = (Gr_1(𝒟))'`. -/
theorem inducedGrassmannian_one_complexDistributionDerived (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Set V} (𝒟 : M → Submodule ℂ V) :
    Grassmannian.inducedGrassmannian ℂ 1 V (E := Bundle.Trivial M V)
        (complexDistributionDerived V 𝒟) =
      complexGrassmannianDerived V
        (Grassmannian.inducedGrassmannian ℂ 1 V (E := Bundle.Trivial M V) 𝒟) := by
  ext p
  simp only [Grassmannian.mem_inducedGrassmannian_iff, complexDistributionDerived_def,
    le_inf_iff, complexGrassmannianDerived_def, mem_inter_iff,
    complexDistributionSupport_eq_support_inducedGrassmannian_one]

/-- **Remark 2.6 (transfinite induction, complex case)**: `Gr_1(𝒟^α) = (Gr_1(𝒟))^α` for every
ordinal `α`. -/
theorem inducedGrassmannian_one_complexDistributionDerivedIter (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Set V} (𝒟 : M → Submodule ℂ V) (α : Ordinal) :
    Grassmannian.inducedGrassmannian ℂ 1 V (E := Bundle.Trivial M V)
        (complexDistributionDerivedIter V 𝒟 α) =
      complexGrassmannianDerivedIter V
        (Grassmannian.inducedGrassmannian ℂ 1 V (E := Bundle.Trivial M V) 𝒟) α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlim
    · simp only [complexDistributionDerivedIter_zero, complexGrassmannianDerivedIter_zero]
    · rw [Order.succ_eq_add_one] at *
      rw [complexDistributionDerivedIter_succ, inducedGrassmannian_one_complexDistributionDerived,
        complexGrassmannianDerivedIter_def,
        OrdinalApprox.gfpApprox_add_one (complexGrassmannianDerivedHom V M 1) inter_subset_left β,
        ← complexGrassmannianDerivedIter_def, ih β (Order.lt_succ β)]
      rfl
    · rw [complexDistributionDerivedIter_of_isSuccLimit V 𝒟 hlim,
        complexGrassmannianDerivedIter_of_isSuccLimit V _ hlim]
      ext p
      simp only [Grassmannian.mem_inducedGrassmannian_iff, iInf_apply, le_iInf_iff, mem_iInter]
      refine ⟨fun h β hβ ↦ ?_, fun h ⟨β, hβ⟩ ↦ ?_⟩
      · have hp := ih β hβ
        rw [← hp, Grassmannian.mem_inducedGrassmannian_iff]
        exact h ⟨β, hβ⟩
      · have hp : p ∈ Grassmannian.inducedGrassmannian ℂ 1 V (E := Bundle.Trivial M V)
            (complexDistributionDerivedIter V 𝒟 β) := by
          rw [ih β hβ]; exact h β hβ
        exact hp

/-- **Remark 2.6 (Grassmannian $1$-core, complex case)**: `ℭ_1(𝒟) = Gr_1(ℭ(𝒟))`. -/
theorem complexGrassmannianQCore_one_eq_inducedGrassmannian (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Set V} (𝒟 : M → Submodule ℂ V) :
    complexGrassmannianQCore (q := 1) V 𝒟 =
      Grassmannian.inducedGrassmannian ℂ 1 V (E := Bundle.Trivial M V)
        (complexDistributionCore V 𝒟) := by
  ext p
  simp only [complexGrassmannianQCore_def, complexGrassmannianCore_def, mem_iInter,
    Grassmannian.mem_inducedGrassmannian_iff, complexDistributionCore_def, iInf_apply,
    le_iInf_iff]
  refine ⟨fun h α ↦ ?_, fun h α ↦ ?_⟩
  · have hp : p ∈ Grassmannian.inducedGrassmannian ℂ 1 V (E := Bundle.Trivial M V)
        (complexDistributionDerivedIter V 𝒟 α) := by
      rw [inducedGrassmannian_one_complexDistributionDerivedIter]; exact h α
    exact hp
  · rw [← inducedGrassmannian_one_complexDistributionDerivedIter]; exact h α

/-- **Remark 2.6 (equality of supports, complex case)**: the support of the complex Grassmannian
$1$-core coincides with the support of the distribution core `ℭ(𝒟)`. -/
theorem support_complexGrassmannianQCore_one_eq_support (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Set V} (𝒟 : M → Submodule ℂ V) :
    Grassmannian.SubspaceBundle.support (complexGrassmannianQCore (q := 1) V 𝒟) =
      complexDistributionSupport (complexDistributionCore V 𝒟) := by
  rw [complexGrassmannianQCore_one_eq_inducedGrassmannian,
    complexDistributionSupport_eq_support_inducedGrassmannian_one]

/-- The **Levi core** `ℭ(𝒩)` of a domain `Ω ⊆ EuclideanSpace ℂ (Fin n)` (`[DaMo21]`). -/
def leviCore {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    ↥(frontier Ω) → Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
  complexDistributionCore (EuclideanSpace ℂ (Fin n)) (leviNullDist Ω)

/-- Defining formula for `leviCore`. -/
theorem leviCore_def {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    leviCore Ω = complexDistributionCore (EuclideanSpace ℂ (Fin n)) (leviNullDist Ω) := by
  unfold leviCore; rfl

/-- Membership characterization for `leviCore`. -/
@[simp, grind =]
theorem mem_leviCore_iff {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {x : ↥(frontier Ω)} {v : EuclideanSpace ℂ (Fin n)} :
    v ∈ leviCore Ω x ↔
      ∀ α : Ordinal, v ∈ complexDistributionDerivedIter (EuclideanSpace ℂ (Fin n))
        (leviNullDist Ω) α x :=
  mem_complexDistributionCore_iff

/-- The Levi core `leviCore Ω x` is contained in `leviNullDist Ω x`. -/
theorem leviCore_le_leviNullDist {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (x : ↥(frontier Ω)) : leviCore Ω x ≤ leviNullDist Ω x :=
  complexDistributionCore_le (leviNullDist Ω) x

/-- The **Levi $q$-core** `ℭ_q(𝒩)` of a domain `Ω ⊆ EuclideanSpace ℂ (Fin n)`, defined as the
complex Grassmannian $q$-core of the Levi null distribution `leviNullDist Ω`. -/
def leviQCore {n : ℕ} (q : ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    Set (Grassmannian.SubspaceBundle ℂ q (EuclideanSpace ℂ (Fin n))
      (Bundle.Trivial (↥(frontier Ω)) (EuclideanSpace ℂ (Fin n)))) :=
  complexGrassmannianQCore (q := q) (EuclideanSpace ℂ (Fin n)) (leviNullDist Ω)

/-- Defining formula for `leviQCore`. -/
theorem leviQCore_def {n : ℕ} (q : ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    leviQCore q Ω =
      complexGrassmannianQCore (q := q) (EuclideanSpace ℂ (Fin n)) (leviNullDist Ω) := by
  unfold leviQCore; rfl

/-- Membership characterization for `leviQCore`. -/
@[simp, grind =]
theorem mem_leviQCore_iff {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {p : Grassmannian.SubspaceBundle ℂ q (EuclideanSpace ℂ (Fin n))
      (Bundle.Trivial (↥(frontier Ω)) (EuclideanSpace ℂ (Fin n)))} :
    p ∈ leviQCore q Ω ↔
      ∀ α : Ordinal,
        p ∈ complexGrassmannianDerivedIter (EuclideanSpace ℂ (Fin n))
          (Grassmannian.inducedGrassmannian ℂ q (EuclideanSpace ℂ (Fin n)) (leviNullDist Ω)) α :=
  mem_iInter

/-- **Remark 2.6 for the Levi $1$-core**: the support of `leviQCore 1 Ω` coincides with the support
of Dall'Ara--Mongodi's Levi core `leviCore Ω`. -/
theorem support_leviQCore_one_eq_leviCoreSupport {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    Grassmannian.SubspaceBundle.support (leviQCore 1 Ω) =
      complexDistributionSupport (leviCore Ω) :=
  support_complexGrassmannianQCore_one_eq_support (EuclideanSpace ℂ (Fin n)) (leviNullDist Ω)

/-- Closedness of the Levi $q$-core `leviQCore q Ω` for any $C^\infty$-smooth pseudoconvex
domain `Ω`. -/
theorem isClosed_leviQCore {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : Complex.IsPseudoconvex Ω) (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω) :
    IsClosed (leviQCore q Ω) :=
  isClosed_complexGrassmannianQCore (isClosed_totalSpace_leviNullDist hΩ hsm)

private lemma gradient_norm_sq_sub_const_eq {n : ℕ}
    (c x : EuclideanSpace ℂ (Fin n)) (C : ℝ) :
    ∇ (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖y - c‖ ^ 2 - C) x = (2 : ℝ) • (x - c) :=
  (hasGradientAt_iff_hasFDerivAt.mpr
    ((hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub c x)).sub_const
      C)).gradient

/-- The quadratic polynomial `z ↦ ‖z - c‖^2 - R^2` is a global $C^\infty$ local defining function
for `Metric.ball c R` (`R > 0`) at every boundary point `x ∈ frontier (Metric.ball c R)`. -/
theorem isLocalDefiningFun_ball_euclideanSpace {n : ℕ} (c : EuclideanSpace ℂ (Fin n))
    {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℂ (Fin n)} (hx : x ∈ frontier (Metric.ball c R)) :
    EuclideanGeometry.IsLocalDefiningFun ∞ (Metric.ball c R) Set.univ
      (fun z ↦ ‖z - c‖ ^ 2 - R ^ 2) x := by
  have hsph : ‖x - c‖ = R := by
    rwa [frontier_ball c hR.ne', Metric.mem_sphere, dist_eq_norm] at hx
  have hcd : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z - c‖ ^ 2 - R ^ 2) Set.univ :=
    (((Complex.contDiff_norm_sq_euclidean n).comp
      (contDiff_id.sub contDiff_const)).sub contDiff_const).contDiffOn
  refine ⟨isOpen_univ, mem_univ x, hcd, ?_, fun z _ ↦ ?_⟩
  · rw [gradient_norm_sq_sub_const_eq]; intro hzero
    have hnorm0 : ‖(2 : ℝ) • (x - c)‖ = 0 := by rw [hzero, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, hsph] at hnorm0; linarith
  · rw [Metric.mem_ball, dist_eq_norm, sub_lt_zero, sq_lt_sq₀ (norm_nonneg _) hR.le]

/-- Exact Levi diagonal of `z ↦ ‖z - c‖^2 - R^2`: `(L(x; v, v)).re = ‖v‖^2`. -/
theorem re_leviForm_norm_sq_sub_const {n : ℕ} (c x v : EuclideanSpace ℂ (Fin n)) (C : ℝ) :
    (TauCeti.leviForm (fun z ↦ ‖z - c‖ ^ 2 - C) x v v).re = ‖v‖ ^ 2 := by
  have hfd : fderiv ℝ (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z - c‖ ^ 2 - C) =
      fderiv ℝ ((fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2) ∘ fun z ↦ z - c) := by
    ext z; rw [fderiv_sub_const]; rfl
  have hgc : ContDiffAt ℂ 2 (fun z : EuclideanSpace ℂ (Fin n) ↦ z - c) x :=
    (contDiff_id.sub contDiff_const).contDiffAt
  rw [TauCeti.leviForm_def, hfd, ← TauCeti.leviForm_def,
    TauCeti.leviForm_comp_apply
      ((Complex.contDiff_norm_sq_euclidean n).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt
      hgc v v]
  have hfc : fderiv ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ z - c) x =
      ContinuousLinearMap.id ℂ _ :=
    ((hasFDerivAt_id x).sub_const c).fderiv
  rw [hfc, ContinuousLinearMap.id_apply, TauCeti.leviForm_norm_sq, innerₛₗ_apply_apply,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq]

/-- On every Euclidean open ball `Metric.ball c R` (`R > 0`), the Levi null distribution vanishes
identically at every boundary point. -/
theorem leviNullDist_ball_eq_bot {n : ℕ} (c : EuclideanSpace ℂ (Fin n)) {R : ℝ} (hR : 0 < R)
    (x : ↥(frontier (Metric.ball c R))) :
    leviNullDist (Metric.ball c R) x = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hL := (mem_leviNullDist_iff.mp hv).2 Set.univ (fun z ↦ ‖z - c‖ ^ 2 - R ^ 2)
    (isLocalDefiningFun_ball_euclideanSpace c hR x.2) v hv.1
  have hre : ‖v‖ ^ 2 = 0 := by
    rw [← re_leviForm_norm_sq_sub_const c x.1 v (R ^ 2), hL, Complex.zero_re]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hre)

/-- On every Euclidean open ball `Metric.ball c R` (`R > 0`), the Dall'Ara--Mongodi Levi core
vanishes identically at every boundary point. -/
theorem leviCore_ball_eq_bot {n : ℕ} (c : EuclideanSpace ℂ (Fin n)) {R : ℝ} (hR : 0 < R)
    (x : ↥(frontier (Metric.ball c R))) :
    leviCore (Metric.ball c R) x = ⊥ :=
  le_bot_iff.mp ((leviCore_le_leviNullDist (Metric.ball c R) x).trans_eq
    (leviNullDist_ball_eq_bot c hR x))

/-- On every Euclidean open ball `Metric.ball c R` (`R > 0`), the Levi $q$-core is empty for
every `q ≥ 1`. -/
theorem leviQCore_ball_eq_empty {n q : ℕ} (hq : 1 ≤ q) (c : EuclideanSpace ℂ (Fin n))
    {R : ℝ} (hR : 0 < R) :
    leviQCore q (Metric.ball c R) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  have hp0 := (mem_leviQCore_iff.mp hp) 0
  rw [complexGrassmannianDerivedIter_zero, Grassmannian.mem_inducedGrassmannian_iff,
    leviNullDist_ball_eq_bot c hR p.proj, le_bot_iff] at hp0
  have hfin : Module.finrank ℂ p.subspace = 0 := Submodule.finrank_eq_zero.mpr hp0
  have hp_fin := p.finrank_subspace
  omega

end LeviQCoreAndRemark26

end Papers.arxiv_2505_17693
