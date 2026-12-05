module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Białożyt, "Medial Axis in
   Pseudo-Euclidean Spaces", arXiv:2502.06746, https://arxiv.org/abs/2502.06746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06746.NormalSets
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Topology.Hyperspace.CompactLimits
public import PaperLib.Geometry.Euclidean.MedialAxis

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Algebra.Module.FiniteDimension
import PaperLib.Geometry.Euclidean.FedererReach
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Regularity, Nash Lemma, and Kuratowski Distance Continuity

Formalizes Section 5 (`L292-339`) of Adam Białożyt, *Medial Axis in Pseudo-Euclidean Spaces*
(`arXiv:2502.06746v1`, `main.tex`):

- **`L294-315` (Regular/singular loci & Theorem 5.1, Pseudo-Euclidean Nash Lemma)**: `regSet`,
  `sngSet`, `sngSet_two_eq_union`, `quad_lower_bound_of_mem_tangentConeAt`,
  `quad_pos_of_mem_tangentConeAt`, `disjoint_closure_medialAxis_regSet_two`
  ($\overline{M_X} \cap Reg_2 X = \emptyset$), and `closure_medialAxis_inter_X_subset_sngSet_two`.
- **`L323-325` (Question 5.2)**: `skeletonReachComparisonQuestion`.
- **`L327-338` (Lemma 5.3)**: Kuratowski distance continuity
  and closest-point upper semicontinuity: `isClosed_of_kuratowski`,
  `isPseudoLipschitz_of_subset_seqSetLiminf`, `uniform_local_bounded_closestPoints_seq`,
  `uniform_local_lipschitz_pseudoDistSq_seq`, `tendsto_pseudoDistSq_kuratowski`,
  `seqSetLimsup_closestPoints_subset`, and parameter-indexed `T : Set ℝ` corollaries
  (`isPseudoLipschitz_of_nhdsWithin_liminf`, `tendsto_pseudoDistSq_kuratowski_nhdsWithin`,
  `limsup_closestPoints_subset_nhdsWithin`).

## Formalization Notes

- `main.tex:329`: Lemma 5.3 tacitly assumes $X_0 \neq \emptyset$; for $X_0 = \emptyset$ and
  $X_n = \{n\} \subset \mathbb{R}_{(1,0)}$, $X_n \xrightarrow{K} \emptyset$ while
  $\rho(0, X_n) = n^2 \to +\infty$.
-/

public section

namespace Papers.arxiv_2502_06746

open Filter Set Topology
open scoped BigOperators ContDiff InnerProductSpace Manifold NNReal
open scoped RealInnerProductSpace Topology

/-! ### Regular and Singular Sets (`L295, 314, 375, 382`) -/

section RegularAndSingular

/-- The $C^r$ $d$-dimensional regular locus $Reg_r X$ of a subset $X \subset \mathbb{R}_{(l,p)}$:
points $x \in X$ admitting an open neighborhood $U$ such that $X \cap U$ is a $d$-dimensional
$C^r$ embedded submanifold. -/
def regSet {l p : ℕ} (r : ℕ∞ω) (d : ℕ) (X : Set (PseudoEuclid l p)) :
    Set (PseudoEuclid l p) :=
  {x ∈ X | ∃ U : Set (PseudoEuclid l p), IsOpen U ∧ x ∈ U ∧
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, PseudoEuclid l p) r d (X ∩ U)}

lemma regSet_def {l p : ℕ} (r : ℕ∞ω) (d : ℕ) (X : Set (PseudoEuclid l p)) :
    regSet r d X = {x ∈ X | ∃ U : Set (PseudoEuclid l p), IsOpen U ∧ x ∈ U ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, PseudoEuclid l p) r d (X ∩ U)} := by rfl

@[simp] lemma mem_regSet_iff {l p : ℕ} {r : ℕ∞ω} {d : ℕ}
    {X : Set (PseudoEuclid l p)} {x : PseudoEuclid l p} :
    x ∈ regSet r d X ↔ x ∈ X ∧ ∃ U : Set (PseudoEuclid l p), IsOpen U ∧ x ∈ U ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, PseudoEuclid l p) r d (X ∩ U) := by exact Iff.rfl

lemma regSet_subset {l p : ℕ} (r : ℕ∞ω) (d : ℕ) (X : Set (PseudoEuclid l p)) :
    regSet r d X ⊆ X := fun _ hx ↦ (mem_regSet_iff.mp hx).1

lemma regSet_mono_regularity {l p : ℕ} {r r' : ℕ∞ω} (hrr' : r' ≤ r) (d : ℕ)
    (X : Set (PseudoEuclid l p)) : regSet r d X ⊆ regSet r' d X := fun _ hx ↦
  let ⟨hxX, U, hU, hxU, hsub⟩ := mem_regSet_iff.mp hx
  mem_regSet_iff.mpr ⟨hxX, U, hU, hxU,
    Manifold.isEmbeddedSubmanifold_mono_regularity hrr' hsub⟩

/-- The $C^r$ $d$-dimensional singular locus $Sng_r X = X \setminus Reg_r X$. -/
def sngSet {l p : ℕ} (r : ℕ∞ω) (d : ℕ) (X : Set (PseudoEuclid l p)) :
    Set (PseudoEuclid l p) :=
  X \ regSet r d X

lemma sngSet_def {l p : ℕ} (r : ℕ∞ω) (d : ℕ) (X : Set (PseudoEuclid l p)) :
    sngSet r d X = X \ regSet r d X := by rfl

@[simp] lemma mem_sngSet_iff {l p : ℕ} {r : ℕ∞ω} {d : ℕ}
    {X : Set (PseudoEuclid l p)} {x : PseudoEuclid l p} :
    x ∈ sngSet r d X ↔ x ∈ X ∧ x ∉ regSet r d X := by exact Iff.rfl

lemma sngSet_subset {l p : ℕ} (r : ℕ∞ω) (d : ℕ) (X : Set (PseudoEuclid l p)) :
    sngSet r d X ⊆ X := fun _ hx ↦ (mem_sngSet_iff.mp hx).1

lemma sngSet_mono_regularity {l p : ℕ} {r r' : ℕ∞ω} (hrr' : r' ≤ r) (d : ℕ)
    (X : Set (PseudoEuclid l p)) : sngSet r' d X ⊆ sngSet r d X := fun _ hx ↦
  ⟨(mem_sngSet_iff.mp hx).1, fun h ↦
    (mem_sngSet_iff.mp hx).2 (regSet_mono_regularity hrr' d X h)⟩

/-- Natural decomposition $Sng_2 X = Sng_1 X \cup (Reg_1 X \cap Sng_2 X)$ (`main.tex:314`). -/
theorem sngSet_two_eq_union {l p : ℕ} (d : ℕ) (X : Set (PseudoEuclid l p)) :
    sngSet 2 d X = sngSet 1 d X ∪ (regSet 1 d X ∩ sngSet 2 d X) := by
  ext x; simp only [mem_union, mem_inter_iff, mem_sngSet_iff]
  refine ⟨fun ⟨hxX, hx2⟩ ↦ ?_, ?_⟩
  · by_cases hx1 : x ∈ regSet 1 d X
    · exact Or.inr ⟨hx1, hxX, hx2⟩
    · exact Or.inl ⟨hxX, hx1⟩
  rintro (⟨hxX, hx1⟩ | ⟨_, hxX, hx2⟩)
  · exact ⟨hxX, fun h2 ↦ hx1 (regSet_mono_regularity (by norm_num : (1 : ℕ∞ω) ≤ 2) d X h2)⟩
  · exact ⟨hxX, hx2⟩

end RegularAndSingular

/-! ### Theorem 5.1: Pseudo-Euclidean Nash Lemma (`L294-312`) -/

section NashLemma

/-- Every vector in the tangent cone of an $L$-pseudo-Lipschitz set satisfies
$\|v\|_p \le L \|v\|_l$. -/
lemma rightNorm_le_of_mem_tangentConeAt {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)}
    (hLip : IsPseudoLipschitz L X) {x v : PseudoEuclid l p} (hv : v ∈ tangentConeAt ℝ X x) :
    rightNorm l p v ≤ L * leftNorm l p v := by
  obtain ⟨ι, F, _, c, d, hd, hmem, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  have hx_cl : x ∈ closure X := mem_closure_of_tendsto (by simpa using hd.const_add x) hmem
  have hle_cl : ∀ y ∈ X, rightNorm l p (y - x) ≤ L * leftNorm l p (y - x) := fun y hy ↦ by
    obtain ⟨z, hz_mem, hz_lim⟩ := mem_closure_iff_seq_limit.mp hx_cl
    exact le_of_tendsto_of_tendsto
      (((continuous_rightNorm l p).tendsto _).comp (tendsto_const_nhds.sub hz_lim))
      ((((continuous_leftNorm l p).tendsto _).comp (tendsto_const_nhds.sub hz_lim)).const_mul L)
      (Eventually.of_forall fun k ↦ (isPseudoLipschitz_iff.mp hLip).2 hy (hz_mem k))
  have hle_seq : ∀ᶠ n in F, rightNorm l p (c n • d n) ≤ L * leftNorm l p (c n • d n) :=
    hmem.mono fun n hn ↦ by
      have hsub := hle_cl (x + d n) hn
      rw [add_sub_cancel_left] at hsub
      rw [rightNorm_smul, leftNorm_smul]
      nlinarith [abs_nonneg (c n)]
  exact le_of_tendsto_of_tendsto (((continuous_rightNorm l p).tendsto v).comp hcd)
    ((((continuous_leftNorm l p).tendsto v).comp hcd).const_mul L) hle_seq

/-- Quantitative lower bound $(1 - L^2) \|v\|_l^2 \le Q(v)$ for vectors in the tangent cone of an
$L$-pseudo-Lipschitz set. -/
lemma quad_lower_bound_of_mem_tangentConeAt {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)}
    (hLip : IsPseudoLipschitz L X) {x v : PseudoEuclid l p} (hv : v ∈ tangentConeAt ℝ X x) :
    (1 - L ^ 2) * leftNorm l p v ^ 2 ≤ pseudoQuad l p v := by
  have hL0 : 0 ≤ L := (isPseudoLipschitz_iff.mp hLip).1
  have hnr := rightNorm_le_of_mem_tangentConeAt hLip hv
  rw [pseudoQuad_eq_leftNorm_sq_sub_rightNorm_sq]
  nlinarith [rightNorm_nonneg l p v, leftNorm_nonneg l p v]

/-- Nonzero tangent vectors to an $L$-pseudo-Lipschitz set with $L < 1$ are strictly space-like,
with $0 < (1 - L^2) \|v\|_l^2 \le Q(v)$. -/
theorem quad_pos_of_mem_tangentConeAt {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)}
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) {x v : PseudoEuclid l p}
    (hv : v ∈ tangentConeAt ℝ X x) (hv0 : v ≠ 0) :
    0 < (1 - L ^ 2) * leftNorm l p v ^ 2 ∧
      (1 - L ^ 2) * leftNorm l p v ^ 2 ≤ pseudoQuad l p v := by
  have hL0 : 0 ≤ L := (isPseudoLipschitz_iff.mp hLip).1
  have hnr := rightNorm_le_of_mem_tangentConeAt hLip hv
  have hleft_pos : 0 < leftNorm l p v := by
    by_contra hle
    have h0 : leftNorm l p v = 0 := le_antisymm (not_lt.mp hle) (leftNorm_nonneg l p v)
    have hr0 : rightNorm l p v = 0 := by
      rw [h0, mul_zero] at hnr; exact le_antisymm hnr (rightNorm_nonneg l p v)
    exact hv0 (norm_eq_zero.mp (by
      nlinarith [norm_sq_eq_leftNorm_sq_add_rightNorm_sq l p v, h0, hr0, norm_nonneg v]))
  exact ⟨mul_pos (by nlinarith) (sq_pos_of_pos hleft_pos),
    quad_lower_bound_of_mem_tangentConeAt hLip hv⟩

private lemma notMem_closure_medialAxis_of_mem_regSet_two {l p d : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hLip : IsPseudoLipschitz L X)
    (hL : L < 1) {x : PseudoEuclid l p} (hx : x ∈ regSet 2 d X) :
    x ∉ closure (medialAxis X) := by
  obtain ⟨hxX, U, hU_open, hxU, hsub⟩ := mem_regSet_iff.mp hx
  obtain ⟨_, hcharts⟩ :=
    (Manifold.isEmbeddedSubmanifold_iff 𝓘(ℝ, PseudoEuclid l p) 2 d (X ∩ U)).mp hsub
  obtain ⟨e, hx_src, hslice, he_md, hesymm_md⟩ := hcharts x ⟨hxX, hxU⟩
  have he_cd : ContDiffOn ℝ 2 e e.source := contMDiffOn_iff_contDiffOn.mp he_md
  have hesymm_cd : ContDiffOn ℝ 2 e.symm e.target := contMDiffOn_iff_contDiffOn.mp hesymm_md
  let codim := Module.finrank ℝ (PseudoEuclid l p) - d
  let t₀ : Fin d → ℝ := (e x).1
  let ψ : (Fin d → ℝ) → PseudoEuclid l p := fun t ↦ e.symm (t, 0)
  have hx_slice : (e x).2 = 0 := (hslice x hx_src).mp ⟨hxX, hxU⟩
  have ht₀_pair : (t₀, (0 : Fin codim → ℝ)) = e x := by ext i <;> simp [t₀, hx_slice]
  have ht₀_target : (t₀, (0 : Fin codim → ℝ)) ∈ e.target := ht₀_pair ▸ e.map_source hx_src
  have hψ_t₀ : ψ t₀ = x := by change e.symm (t₀, 0) = x; rw [ht₀_pair]; exact e.left_inv hx_src
  have hψ_cd_at : ∀ t, (t, (0 : Fin codim → ℝ)) ∈ e.target → ContDiffAt ℝ 2 ψ t := fun t ht ↦
    (hesymm_cd.contDiffAt (e.open_target.mem_nhds ht)).comp t
      (contDiff_id.prodMk contDiff_const).contDiffAt
  have hψ_mem_at : ∀ t, (t, (0 : Fin codim → ℝ)) ∈ e.target → ∀ᶠ s in 𝓝 t, ψ s ∈ X :=
    fun t ht ↦ by
      refine ((continuousAt_id.prodMk (continuousAt_const (y := (0 : Fin codim → ℝ)))).eventually
        (e.open_target.mem_nhds ht)).mono fun s hs ↦ ?_
      exact ((hslice (ψ s) (e.map_target hs)).mpr (by
        have h := congrArg Prod.snd (e.right_inv hs); simpa using h)).1
  have hψ_cd : ContDiffAt ℝ 2 ψ t₀ := hψ_cd_at t₀ ht₀_target
  have hψ_mem : ∀ᶠ s in 𝓝 t₀, ψ s ∈ X := hψ_mem_at t₀ ht₀_target
  have hψ_inj : Function.Injective (fderiv ℝ ψ t₀) := by
    let g : PseudoEuclid l p → (Fin d → ℝ) := fun z ↦ (e z).1
    have hg_diff : DifferentiableAt ℝ g x :=
      ((contDiffAt_fst.comp x (he_cd.contDiffAt (e.open_source.mem_nhds hx_src))).differentiableAt
        (by decide))
    have hcomp_eq : (fun t ↦ g (ψ t)) =ᶠ[𝓝 t₀] id :=
      ((continuousAt_id.prodMk (continuousAt_const (y := (0 : Fin codim → ℝ)))).eventually
        (e.open_target.mem_nhds ht₀_target)).mono fun t ht ↦ by
        have h := congrArg Prod.fst (e.right_inv ht); simpa using h
    have hg_at : HasFDerivAt g (fderiv ℝ g x) (ψ t₀) := by rw [hψ_t₀]; exact hg_diff.hasFDerivAt
    have hcomp_id : (fderiv ℝ g x).comp (fderiv ℝ ψ t₀) = ContinuousLinearMap.id ℝ (Fin d → ℝ) :=
      (hg_at.comp t₀ (hψ_cd.differentiableAt (by decide)).hasFDerivAt).unique
        ((hasFDerivAt_id t₀).congr_of_eventuallyEq hcomp_eq)
    intro a b hab
    have ha := congrArg (fun L ↦ L a) hcomp_id
    have hb := congrArg (fun L ↦ L b) hcomp_id
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, ← hb, hab]
  let F : PseudoEuclid l p × (Fin d → ℝ) → (Fin d → ℝ) := fun q i ↦
    pseudoInner l p (q.1 - ψ q.2) (fderiv ℝ ψ q.2 (Pi.single i 1))
  have hDψ_cd : ContDiffAt ℝ 1 (fderiv ℝ ψ) t₀ := by
    have hψ_cd' : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) ψ t₀ := by
      simpa only [show ((1 : ℕ∞ω) + 1) = 2 by norm_num] using hψ_cd
    exact hψ_cd'.fderiv_right_succ
  have hF_cd : ContDiffAt ℝ 1 F (x, t₀) := by
    refine contDiffAt_pi.mpr fun i ↦ ?_
    have h1 : ContDiffAt ℝ 1 (fun q : PseudoEuclid l p × (Fin d → ℝ) ↦ q.1 - ψ q.2) (x, t₀) :=
      contDiffAt_fst.sub (ContDiffAt.comp (g := ψ) (x, t₀)
        (hψ_cd.of_le (by norm_num)) contDiffAt_snd)
    have h2 : ContDiffAt ℝ 1 (fun q : PseudoEuclid l p × (Fin d → ℝ) ↦
        fderiv ℝ ψ q.2 (Pi.single i 1)) (x, t₀) :=
      (hDψ_cd.clm_apply contDiffAt_const).comp (x, t₀) contDiffAt_snd
    have hclm := ((pseudoInnerCLM l p).contDiff.contDiffAt.comp (x, t₀) h1).clm_apply h2
    exact hclm.congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ (pseudoInnerCLM_apply l p _ _).symm)
  let T : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    fderiv ℝ F (x, t₀) ∘L ContinuousLinearMap.inr ℝ (PseudoEuclid l p) (Fin d → ℝ)
  have hT_apply : ∀ h i, T h i =
      -pseudoInner l p (fderiv ℝ ψ t₀ h) (fderiv ℝ ψ t₀ (Pi.single i 1)) := fun h i ↦ by
    have hinr : HasFDerivAt (fun t : Fin d → ℝ ↦ (x, t))
        (ContinuousLinearMap.inr ℝ (PseudoEuclid l p) (Fin d → ℝ)) t₀ :=
      ((hasFDerivAt_const x t₀).prodMk (hasFDerivAt_id t₀)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ Prod.ext rfl rfl)
    have hcoord : HasFDerivAt (fun t ↦ F (x, t) i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp T) t₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).hasFDerivAt.comp t₀
        ((hF_cd.differentiableAt (by decide)).hasFDerivAt.comp t₀ hinr)
    have hc : HasFDerivAt (fun t ↦ pseudoInnerCLM l p (x - ψ t))
        ((pseudoInnerCLM l p).comp (-(fderiv ℝ ψ t₀))) t₀ :=
      (pseudoInnerCLM l p).hasFDerivAt.comp t₀
        ((hψ_cd.differentiableAt (by decide)).hasFDerivAt.const_sub x)
    have hu := ((hDψ_cd.clm_apply
      (contDiffAt_const (c := Pi.single i (1 : ℝ)))).differentiableAt (by decide)).hasFDerivAt
    have hprod := hc.clm_apply hu
    have h_eq : (fun t ↦ F (x, t) i) =
        fun t ↦ pseudoInnerCLM l p (x - ψ t) (fderiv ℝ ψ t (Pi.single i 1)) :=
      funext fun t ↦ (pseudoInnerCLM_apply l p _ _).symm
    rw [← h_eq] at hprod
    have hev := congrArg (fun L ↦ L h) (hcoord.unique hprod)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, add_apply,
      ContinuousLinearMap.flip_apply, neg_apply, hψ_t₀, sub_self, map_zero, zero_apply,
      zero_add, pseudoInnerCLM_apply, pseudoInner_neg_left] at hev
    exact hev
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]; intro h hTh; by_contra hh0
    have htan : fderiv ℝ ψ t₀ h ∈ tangentConeAt ℝ X x := by
      have h0_eq : t₀ + (0 : ℝ) • h = t₀ := by simp
      have hψ_at0 : HasFDerivAt ψ (fderiv ℝ ψ t₀) (t₀ + (0 : ℝ) • h) := by
        rw [h0_eq]; exact (hψ_cd.differentiableAt (by decide)).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ t₀ + s • h) h 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add t₀
      have hγ := hψ_at0.comp_hasDerivAt (0 : ℝ) hline
      have hcont : Continuous (fun s : ℝ ↦ t₀ + s • h) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have htend : Tendsto (fun s : ℝ ↦ t₀ + s • h) (𝓝 0) (𝓝 t₀) := by
        simpa [h0_eq] using hcont.continuousAt (x := (0 : ℝ)).tendsto
      have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), ψ (t₀ + s • h) ∈ X := htend.eventually hψ_mem
      simpa [h0_eq, hψ_t₀] using hγ.mem_tangentConeAt hmem
    have hq_pair := quad_pos_of_mem_tangentConeAt hLip hL htan fun hz ↦
      hh0 (hψ_inj (by simpa using hz))
    have hh_sum : h = ∑ i : Fin d, h i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hsum_img : fderiv ℝ ψ t₀ h = ∑ i : Fin d, h i • fderiv ℝ ψ t₀ (Pi.single i 1) := by
      calc fderiv ℝ ψ t₀ h
          = fderiv ℝ ψ t₀ (∑ i : Fin d, h i • Pi.single i (1 : ℝ)) := by rw [← hh_sum]
        _ = ∑ i : Fin d, h i • fderiv ℝ ψ t₀ (Pi.single i 1) := by simp [map_sum, map_smul]
    have hq0 : pseudoQuad l p (fderiv ℝ ψ t₀ h) = 0 := by
      rw [pseudoQuad_apply, pseudoInner_def]
      calc ⟪fderiv ℝ ψ t₀ h, sigOp l p (fderiv ℝ ψ t₀ h)⟫_ℝ
          = ⟪fderiv ℝ ψ t₀ h,
              sigOp l p (∑ i : Fin d, h i • fderiv ℝ ψ t₀ (Pi.single i 1))⟫_ℝ := by
            rw [← hsum_img]
        _ = ∑ i : Fin d, h i * pseudoInner l p (fderiv ℝ ψ t₀ h)
              (fderiv ℝ ψ t₀ (Pi.single i 1)) := by
            simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, pseudoInner_def]
        _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
            have hi0 := congrArg (fun f : Fin d → ℝ ↦ f i) hTh
            rw [hT_apply h i, Pi.zero_apply, neg_eq_zero] at hi0; rw [hi0, mul_zero]
    linarith [hq_pair.1, hq_pair.2]
  have hT_inv : T.IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo T.toLinearMap hT_inj).toContinuousLinearEquiv, rfl⟩
  let τ := hF_cd.implicitFunction (by decide) hT_inv
  have hF_zero : F (x, t₀) = 0 := by ext i; simp [F, hψ_t₀]
  have hev_ift : ∀ᶠ v in 𝓝 (x, t₀), F v = 0 ↔ τ v.1 = v.2 := by
    simpa [hF_zero, τ] using hF_cd.eventually_apply_eq_iff_implicitFunction (by decide) hT_inv
  rw [nhds_prod_eq, eventually_prod_iff] at hev_ift
  obtain ⟨p₁, hp₁, p₂, hp₂, hp_iff⟩ := hev_ift
  have ht₀_nhds : {t : Fin d → ℝ | (t, (0 : Fin codim → ℝ)) ∈ e.target ∧ p₂ t} ∈ 𝓝 t₀ :=
    ((continuousAt_id.prodMk (continuousAt_const (y := (0 : Fin codim → ℝ)))).eventually
      (e.open_target.mem_nhds ht₀_target)).and hp₂
  obtain ⟨T₀, hT₀_sub, hT₀_open, ht₀_T₀⟩ := mem_nhds_iff.mp ht₀_nhds
  let V : Set (PseudoEuclid l p) := (e.source ∩ e ⁻¹' (T₀ ×ˢ Set.univ)) ∩ U
  have hV_open : IsOpen V :=
    (e.continuousOn.isOpen_inter_preimage e.open_source (hT₀_open.prod isOpen_univ)).inter hU_open
  have hclose_sub : ∀ᶠ u in 𝓝 x, closestPoints X u ⊆ V :=
    eventually_closestPoints_subset_of_isOpen hXc ⟨x, hxX⟩ hLip hL hV_open (by
      rw [closestPoints_eq_singleton_of_mem (hLip.isAcausal hL) hxX, singleton_subset_iff]
      exact ⟨⟨hx_src, ht₀_T₀, mem_univ _⟩, hxU⟩)
  have hu_nhds : ∀ᶠ u in 𝓝 x, u ∉ medialAxis X := by
    refine (hp₁.and hclose_sub).mono fun u ⟨hu1, huV⟩ humed ↦ ?_
    obtain ⟨y₁, hy₁, y₂, hy₂, hy₁₂⟩ := mem_medialAxis_iff.mp humed
    have hy_eq : ∀ y ∈ closestPoints X u, y = ψ (τ u) := fun y hy ↦ by
      have hyV := huV hy
      let t : Fin d → ℝ := (e y).1
      have hy_snd : (e y).2 = 0 := (hslice y hyV.1.1).mp ⟨closestPoints_subset X u hy, hyV.2⟩
      have h_ey : e y = (t, 0) := by ext i <;> simp [t, hy_snd]
      have hy_psi : ψ t = y := by
        change e.symm (t, 0) = y; rw [← h_ey]; exact e.left_inv hyV.1.1
      have htan := Metric.range_fderiv_subset_posTangentConeAt
        ((hψ_cd_at t (hT₀_sub hyV.1.2.1).1).differentiableAt (by decide)).hasFDerivAt
        rfl (hψ_mem_at t (hT₀_sub hyV.1.2.1).1)
      have hnorm : u - ψ t ∈ pseudoNormalCone X (ψ t) := normalSet_sub_subset_pseudoNormalCone
        X (ψ t) ⟨u, mem_normalSet_iff.mpr (hy_psi ▸ hy), rfl⟩
      have hF_ut : F (u, t) = 0 := by
        ext i
        have hpos := mem_pseudoNormalCone_iff.mp hnorm _ (htan ⟨Pi.single i 1, rfl⟩)
        have hneg := mem_pseudoNormalCone_iff.mp hnorm _ (htan ⟨-Pi.single i 1, rfl⟩)
        rw [map_neg, pseudoInner_neg_right] at hneg
        simp only [ContinuousLinearMap.coe_coe] at hpos hneg
        change pseudoInner l p (u - ψ t) (fderiv ℝ ψ t (Pi.single i 1)) = 0
        exact le_antisymm hpos (neg_nonpos.mp hneg)
      rw [(hp_iff hu1 (hT₀_sub hyV.1.2.1).2).mp hF_ut, hy_psi]
    exact hy₁₂ ((hy_eq y₁ hy₁).trans (hy_eq y₂ hy₂).symm)
  intro hcl
  obtain ⟨u, hu_not, hu_med⟩ := (mem_closure_iff_nhds.mp hcl) {u | u ∉ medialAxis X} hu_nhds
  exact hu_not hu_med

/-- Theorem 5.1 (`main.tex:294-296`, Pseudo-Euclidean Nash Lemma): For a closed
$L$-pseudo-Lipschitz subset $X \subset \mathbb{R}_{(l,p)}$ with $L < 1$, the closure of the
medial axis is disjoint from the $C^2$ $d$-dimensional regular locus $Reg_2 X$. -/
theorem disjoint_closure_medialAxis_regSet_two {l p d : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hLip : IsPseudoLipschitz L X)
    (hL : L < 1) : Disjoint (closure (medialAxis X)) (regSet 2 d X) :=
  Set.disjoint_right.mpr fun _ hx hcl ↦
    notMem_closure_medialAxis_of_mem_regSet_two hXc hLip hL hx hcl

/-- Corollary of Theorem 5.1 (`main.tex:314`): any contact point between $\overline{M_X}$ and $X$
lies in $Sng_2 X = Sng_1 X \cup (Reg_1 X \cap Sng_2 X)$. -/
theorem closure_medialAxis_inter_X_subset_sngSet_two {l p d : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} (hXc : IsClosed X) (hLip : IsPseudoLipschitz L X)
    (hL : L < 1) : closure (medialAxis X) ∩ X ⊆ sngSet 2 d X := fun _ ⟨hcl, hxX⟩ ↦
  mem_sngSet_iff.mpr ⟨hxX, fun hxreg ↦
    (Set.disjoint_right.mp (disjoint_closure_medialAxis_regSet_two hXc hLip hL) hxreg) hcl⟩

end NashLemma

/-! ### Question 5.2 (`L323-325`) -/

section SkeletonReachQuestion

/-- Question 5.2 (`main.tex:323-325`): Do the pseudo-Euclidean skeletons reach the set $X$ under
the same conditions as when treated as a subset of Euclidean space?
Formalized as whether, for closed $L$-pseudo-Lipschitz sets $X \subset \mathbb{R}_{(l,p)}$ with
$L < 1$, $\overline{M_X} \cap X \neq \emptyset$ iff the Euclidean medial axis
`Metric.medialAxis X` meets $X$. -/
def skeletonReachComparisonQuestion (l p : ℕ) : Prop :=
  ∀ (L : ℝ) (X : Set (PseudoEuclid l p)),
    IsClosed X → IsPseudoLipschitz L X → L < 1 →
      ((closure (medialAxis X) ∩ X).Nonempty ↔ (Metric.medialAxis X ∩ X).Nonempty)

lemma skeletonReachComparisonQuestion_def (l p : ℕ) :
    skeletonReachComparisonQuestion l p =
      (∀ (L : ℝ) (X : Set (PseudoEuclid l p)),
        IsClosed X → IsPseudoLipschitz L X → L < 1 →
          ((closure (medialAxis X) ∩ X).Nonempty ↔ (Metric.medialAxis X ∩ X).Nonempty)) := by rfl

@[simp] lemma skeletonReachComparisonQuestion_iff (l p : ℕ) :
    skeletonReachComparisonQuestion l p ↔
      ∀ (L : ℝ) (X : Set (PseudoEuclid l p)),
        IsClosed X → IsPseudoLipschitz L X → L < 1 →
          ((closure (medialAxis X) ∩ X).Nonempty ↔ (Metric.medialAxis X ∩ X).Nonempty) := by
  exact Iff.rfl

end SkeletonReachQuestion

/-! ### Lemma 5.3: Kuratowski Convergence and Continuity of `ρ_t` (`L327-338`) -/

section KuratowskiContinuity

/-- Any Kuratowski limit $X_0$ ($X_0 \subseteq \liminf X_n$ and $\limsup X_n \subseteq X_0$) is
automatically closed. -/
lemma isClosed_of_kuratowski {α : Type*} [TopologicalSpace α] {X : ℕ → Set α} {X₀ : Set α}
    (hK_inf : X₀ ⊆ TopologicalSpace.seqSetLiminf X)
    (hK_sup : TopologicalSpace.seqSetLimsup X ⊆ X₀) : IsClosed X₀ := by
  have hEq : X₀ = TopologicalSpace.seqSetLimsup X :=
    Subset.antisymm (hK_inf.trans (TopologicalSpace.seqSetLiminf_subset_seqSetLimsup X)) hK_sup
  exact hEq ▸ TopologicalSpace.isClosed_seqSetLimsup X

/-- Automatic inheritance of the $L$-pseudo-Lipschitz condition from $X_0 \subseteq \liminf X_n$.
-/
theorem isPseudoLipschitz_of_subset_seqSetLiminf {l p : ℕ} {L : ℝ}
    {X : ℕ → Set (PseudoEuclid l p)} {X₀ : Set (PseudoEuclid l p)}
    (hXL : ∀ᶠ n in atTop, IsPseudoLipschitz L (X n))
    (hK_inf : X₀ ⊆ TopologicalSpace.seqSetLiminf X) :
    IsPseudoLipschitz L X₀ := by
  have hL0 : 0 ≤ L := let ⟨_, hn⟩ := hXL.exists; (isPseudoLipschitz_iff.mp hn).1
  refine isPseudoLipschitz_iff.mpr ⟨hL0, fun x y hx hy ↦ ?_⟩
  obtain ⟨u, hu_lim, hu_mem⟩ :=
    TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp (hK_inf hx)
  obtain ⟨v, hv_lim, hv_mem⟩ :=
    TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp (hK_inf hy)
  have hle : ∀ᶠ n in atTop, rightNorm l p (u n - v n) ≤ L * leftNorm l p (u n - v n) := by
    filter_upwards [hXL, hu_mem, hv_mem] with n hXn hun hvn
    exact (isPseudoLipschitz_iff.mp hXn).2 hun hvn
  exact le_of_tendsto_of_tendsto
    (((continuous_rightNorm l p).tendsto _).comp (hu_lim.sub hv_lim))
    ((((continuous_leftNorm l p).tendsto _).comp (hu_lim.sub hv_lim)).const_mul L) hle

private lemma bddBelow_pseudoQuad_sub {l p : ℕ} {L : ℝ} {X : Set (PseudoEuclid l p)}
    (hLip : IsPseudoLipschitz L X) (hL : L < 1) (hXne : X.Nonempty) (a : PseudoEuclid l p) :
    BddBelow ((fun x ↦ pseudoQuad l p (x - a)) '' X) := by
  obtain ⟨b, hb⟩ := hXne
  have hL0 : 0 ≤ L := (isPseudoLipschitz_iff.mp hLip).1
  let c₁ : ℝ := 1 - L ^ 2
  let c₂ : ℝ := 2 * (1 + L) * (0 + ‖a - b‖)
  let c₃ : ℝ := (0 + ‖a - b‖) ^ 2
  have hc₁ : 0 < c₁ := by dsimp [c₁]; nlinarith
  refine ⟨-(c₂ ^ 2 / (4 * c₁)) - c₃, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hcoerc := coercive_pseudoQuad_of_isPseudoLipschitz hLip hb a 0
    (Metric.mem_closedBall_self le_rfl) hx
  have hsq : 0 ≤ c₁ * (leftNorm l p (x - b) - c₂ / (2 * c₁)) ^ 2 :=
    mul_nonneg hc₁.le (sq_nonneg _)
  have hid : c₁ * (leftNorm l p (x - b) - c₂ / (2 * c₁)) ^ 2 - c₂ ^ 2 / (4 * c₁) =
      c₁ * leftNorm l p (x - b) ^ 2 - c₂ * leftNorm l p (x - b) := by
    have hc₁0 : c₁ ≠ 0 := hc₁.ne'; field_simp; ring
  dsimp [c₁, c₂, c₃] at hid hsq ⊢; linarith

private lemma exists_uniform_sublevel_seq {l p : ℕ} {L : ℝ}
    {X : ℕ → Set (PseudoEuclid l p)} {X₀ : Set (PseudoEuclid l p)}
    (hne0 : X₀.Nonempty) (hL : L < 1) (hXL : ∀ᶠ n in atTop, IsPseudoLipschitz L (X n))
    (hK_inf : X₀ ⊆ TopologicalSpace.seqSetLiminf X) (a₀ : PseudoEuclid l p) (C_extra : ℝ) :
    ∃ (N : ℕ) (b : ℕ → PseudoEuclid l p) (C R : ℝ), 0 ≤ R ∧
      (∀ n ≥ N, b n ∈ X n ∧ IsPseudoLipschitz L (X n)) ∧
      (∀ n ≥ N, ∀ a ∈ Metric.closedBall a₀ 1, pseudoQuad l p (b n - a) ≤ C) ∧
      (∀ n ≥ N, ∀ a ∈ Metric.closedBall a₀ 1, ∀ x ∈ X n,
        pseudoQuad l p (x - a) ≤ C + C_extra → ‖x‖ ≤ R) := by
  obtain ⟨b₀, hb₀⟩ := hne0
  obtain ⟨b, hb_lim, hb_mem⟩ :=
    TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp (hK_inf hb₀)
  have hb_ball : ∀ᶠ n in atTop, ‖b n - b₀‖ ≤ 1 :=
    ((Metric.tendsto_nhds.mp hb_lim) 1 zero_lt_one).mono fun _ hn ↦
      by simpa [dist_eq_norm] using hn.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb_mem.and (hXL.and hb_ball))
  have hL0 : 0 ≤ L := (isPseudoLipschitz_iff.mp (hN N le_rfl).2.1).1
  let M : ℝ := 1 + (‖a₀ - b₀‖ + 1)
  let C : ℝ := M ^ 2
  let c₁ : ℝ := 1 - L ^ 2; let c₂ : ℝ := 2 * (1 + L) * M; let c₃ : ℝ := M ^ 2 + (C + C_extra)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; nlinarith
  let T : ℝ := max 1 ((c₂ + max c₃ 0) / c₁ + 1)
  have hT0 : 0 ≤ T := le_trans zero_le_one (le_max_left _ _)
  let R : ℝ := (1 + L) * T + (‖b₀‖ + 1)
  refine ⟨N, b, C, R, add_nonneg (mul_nonneg (by linarith) hT0) (by positivity),
    fun n hn ↦ ⟨(hN n hn).1, (hN n hn).2.1⟩, fun n hn a ha ↦ ?_, fun n hn a ha x hx hq ↦ ?_⟩
  · have hbn := (hN n hn).2.2
    have ha0 : ‖a - a₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using ha
    have hba : ‖b n - a‖ ≤ M := by
      rw [show b n - a = (b n - b₀) + (b₀ - a₀) + (a₀ - a) by abel]
      have h1 := norm_add_le ((b n - b₀) + (b₀ - a₀)) (a₀ - a)
      have h2 := norm_add_le (b n - b₀) (b₀ - a₀)
      rw [norm_sub_rev b₀ a₀] at h2; rw [norm_sub_rev a₀ a] at h1
      dsimp [M]; linarith
    exact ((le_abs_self _).trans (abs_pseudoQuad_le_norm_sq l p (b n - a))).trans
      (pow_le_pow_left₀ (norm_nonneg _) hba 2)
  · have hbn_mem := (hN n hn).1; have hLip_n := (hN n hn).2.1; have hbn_dist := (hN n hn).2.2
    have hab_le : 1 + ‖a₀ - b n‖ ≤ M := by
      have htri : ‖a₀ - b n‖ ≤ ‖a₀ - b₀‖ + ‖b n - b₀‖ := by
        rw [show a₀ - b n = (a₀ - b₀) - (b n - b₀) by abel]; exact norm_sub_le _ _
      dsimp [M]; linarith
    have hcoerc := coercive_pseudoQuad_of_isPseudoLipschitz hLip_n hbn_mem a₀ 1 ha hx
    have hquad : c₁ * leftNorm l p (x - b n) ^ 2 - c₂ * leftNorm l p (x - b n) ≤ c₃ := by
      have hmul : 2 * (1 + L) * (1 + ‖a₀ - b n‖) * leftNorm l p (x - b n) ≤
          c₂ * leftNorm l p (x - b n) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hab_le (by linarith)) (leftNorm_nonneg l p _)
      have hsq_le : (1 + ‖a₀ - b n‖) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hab_le 2
      dsimp [c₁, c₃]; linarith
    have ht_le : leftNorm l p (x - b n) ≤ T := by
      by_contra hlt; have hT := not_le.mp hlt
      have h1 := lt_of_le_of_lt (le_max_left _ _) hT
      have h3 := (div_lt_iff₀ hc₁).mp
        (lt_sub_iff_add_lt.mpr (lt_of_le_of_lt (le_max_right _ _) hT))
      nlinarith [lt_mul_left (by linarith [le_max_right c₃ 0] :
        0 < c₁ * leftNorm l p (x - b n) - c₂) h1, le_max_left c₃ 0]
    have hnorm_x : ‖x - b n‖ ≤ (1 + L) * T := (norm_sub_le_one_add_mul_leftNorm hLip_n hx
      hbn_mem).trans (mul_le_mul_of_nonneg_left ht_le (by linarith))
    have hbn_norm : ‖b n‖ ≤ ‖b₀‖ + 1 := by
      linarith [show ‖b n‖ ≤ ‖b n - b₀‖ + ‖b₀‖ by
        simpa [sub_add_cancel] using norm_add_le (b n - b₀) b₀]
    linarith [show ‖x‖ ≤ ‖x - b n‖ + ‖b n‖ by
      simpa [sub_add_cancel] using norm_add_le (x - b n) (b n)]

/-- Uniform local boundedness of `closestPoints (X n)` near `a₀` (`main.tex:332`). -/
theorem uniform_local_bounded_closestPoints_seq {l p : ℕ} {L : ℝ}
    {X : ℕ → Set (PseudoEuclid l p)} {X₀ : Set (PseudoEuclid l p)}
    (hne0 : X₀.Nonempty) (hL : L < 1) (hXL : ∀ n, IsPseudoLipschitz L (X n))
    (hK_inf : X₀ ⊆ TopologicalSpace.seqSetLiminf X) (a₀ : PseudoEuclid l p) :
    ∃ U ∈ 𝓝 a₀, ∃ N : ℕ, ∃ R : ℝ,
      ∀ n ≥ N, ∀ a ∈ U, ∀ y ∈ closestPoints (X n) a, ‖y‖ ≤ R := by
  obtain ⟨N, b, C, R, _, hN_mem, hC_le, hsub⟩ :=
    exists_uniform_sublevel_seq hne0 hL (Eventually.of_forall hXL) hK_inf a₀ 0
  refine ⟨Metric.closedBall a₀ 1, Metric.closedBall_mem_nhds a₀ zero_lt_one, N, R,
    fun n hn a ha y hy ↦ ?_⟩
  rw [mem_closestPoints_iff] at hy
  exact hsub n hn a ha y hy.1
    (by simpa only [add_zero] using (hy.2 (b n) (hN_mem n hn).1).trans (hC_le n hn a ha))

/-- Uniform local Lipschitz continuity of `pseudoDistSq (X n)` near `a₀` (`main.tex:333`). -/
theorem uniform_local_lipschitz_pseudoDistSq_seq {l p : ℕ} {L : ℝ}
    {X : ℕ → Set (PseudoEuclid l p)} {X₀ : Set (PseudoEuclid l p)}
    (hne0 : X₀.Nonempty) (hL : L < 1) (hXL : ∀ n, IsPseudoLipschitz L (X n))
    (hK_inf : X₀ ⊆ TopologicalSpace.seqSetLiminf X) (a₀ : PseudoEuclid l p) :
    ∃ U ∈ 𝓝 a₀, ∃ N : ℕ, ∃ K : ℝ,
      ∀ n ≥ N, LipschitzOnWith K.toNNReal (pseudoDistSq (X n)) U := by
  obtain ⟨N, b, C, R, hR0, hN_mem, hC_le, hsub⟩ :=
    exists_uniform_sublevel_seq hne0 hL (Eventually.of_forall hXL) hK_inf a₀ 0
  let K : ℝ := 2 * ‖a₀‖ + 2 + 2 * R
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨Metric.closedBall a₀ 1, Metric.closedBall_mem_nhds a₀ zero_lt_one, N, K, fun n hn ↦ ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]; intro a₁ ha₁ a₂ ha₂
  have h_one_sided : ∀ u v : PseudoEuclid l p,
      u ∈ Metric.closedBall a₀ 1 → v ∈ Metric.closedBall a₀ 1 →
      pseudoDistSq (X n) u - pseudoDistSq (X n) v ≤ K * ‖u - v‖ := fun u v hu hv ↦ by
    have hbu := bddBelow_pseudoQuad_sub (hN_mem n hn).2 hL ⟨b n, (hN_mem n hn).1⟩ u
    have hbv := bddBelow_pseudoQuad_sub (hN_mem n hn).2 hL ⟨b n, (hN_mem n hn).1⟩ v
    rw [pseudoDistSq_eq_sInf ⟨b n, (hN_mem n hn).1⟩ hbv, sub_le_comm]
    refine le_csInf ⟨_, ⟨b n, (hN_mem n hn).1, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    by_cases hyC : pseudoQuad l p (y - v) ≤ C
    · have hyR : ‖y‖ ≤ R := hsub n hn v hv y hy (by simpa only [add_zero] using hyC)
      have hdiff : pseudoQuad l p (y - u) - pseudoQuad l p (y - v) =
          pseudoInner l p (u - v) (u + v - (2 : ℝ) • y) := by
        rw [show y - u = (y - v) - (u - v) by abel, pseudoQuad_sub,
          pseudoInner_comm l p (y - v) (u - v),
          show u + v - (2 : ℝ) • y = (2 : ℝ) • (v - y) + (u - v) by module,
          pseudoInner_add_right, pseudoInner_smul_right, ← pseudoQuad_apply,
          show v - y = -(y - v) by abel, pseudoInner_neg_right]; ring
      have hbound : ‖u + v - (2 : ℝ) • y‖ ≤ K := by
        have hu' : ‖u - a₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
        have hv' : ‖v - a₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
        rw [show u + v - (2 : ℝ) • y = ((u - a₀) + (v - a₀)) + ((2 : ℝ) • a₀ - (2 : ℝ) • y) by
          module]
        calc ‖((u - a₀) + (v - a₀)) + ((2 : ℝ) • a₀ - (2 : ℝ) • y)‖
            ≤ ‖(u - a₀) + (v - a₀)‖ + ‖(2 : ℝ) • a₀ - (2 : ℝ) • y‖ := norm_add_le _ _
          _ ≤ (‖u - a₀‖ + ‖v - a₀‖) + (‖(2 : ℝ) • a₀‖ + ‖(2 : ℝ) • y‖) :=
            add_le_add (norm_add_le _ _) (norm_sub_le _ _)
          _ = ‖u - a₀‖ + ‖v - a₀‖ + (2 * ‖a₀‖ + 2 * ‖y‖) := by simp [norm_smul]
          _ ≤ K := by dsimp [K]; linarith
      have hle_diff : pseudoQuad l p (y - u) - pseudoQuad l p (y - v) ≤ K * ‖u - v‖ :=
        hdiff ▸ ((le_abs_self _).trans (abs_pseudoInner_le_norm l p _ _)).trans
          (by rw [mul_comm K]; exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _))
      linarith [pseudoDistSq_le_of_mem hy hbu]
    · linarith [pseudoDistSq_le_of_mem (hN_mem n hn).1 hbu, hC_le n hn u hu,
        lt_of_not_ge hyC, mul_nonneg hK0 (norm_nonneg (u - v))]
  rw [Real.dist_eq, Real.coe_toNNReal K hK0, dist_eq_norm]
  exact abs_sub_le_iff.mpr
    ⟨h_one_sided a₁ a₂ ha₁ ha₂, by rw [norm_sub_rev a₁ a₂]; exact h_one_sided a₂ a₁ ha₂ ha₁⟩

private lemma tendsto_pseudoDistSq_seq {l p : ℕ} {L : ℝ}
    {X : ℕ → Set (PseudoEuclid l p)} {X₀ : Set (PseudoEuclid l p)}
    (hne0 : X₀.Nonempty) (hL : L < 1) (hXL : ∀ n, IsPseudoLipschitz L (X n))
    (hK_inf : X₀ ⊆ TopologicalSpace.seqSetLiminf X)
    (hK_sup : TopologicalSpace.seqSetLimsup X ⊆ X₀) (a : PseudoEuclid l p) :
    Tendsto (fun n ↦ pseudoDistSq (X n) a) atTop (𝓝 (pseudoDistSq X₀ a)) := by
  have hclosed0 := isClosed_of_kuratowski hK_inf hK_sup
  have hXL0 := isPseudoLipschitz_of_subset_seqSetLiminf (Eventually.of_forall hXL) hK_inf
  have hbdd0 := bddBelow_pseudoQuad_sub hXL0 hL hne0 a
  rw [Metric.tendsto_atTop]; intro ε hε
  have h_upper : ∀ᶠ n in atTop, pseudoDistSq (X n) a < pseudoDistSq X₀ a + ε := by
    obtain ⟨y₀, hy₀⟩ := nonempty_closestPoints_of_isPseudoLipschitz hclosed0 hne0 hXL0 hL a
    have hy₀X := closestPoints_subset X₀ a hy₀
    have hq_y₀ := (mem_closestPoints_iff_pseudoDistSq hy₀X hbdd0).mp hy₀
    obtain ⟨y, hy_lim, hy_mem⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp
      (hK_inf hy₀X)
    have hq_lim : Tendsto (fun n ↦ pseudoQuad l p (y n - a)) atTop (𝓝 (pseudoDistSq X₀ a)) := by
      rw [← hq_y₀]
      exact ((continuous_pseudoQuad l p).tendsto _).comp (hy_lim.sub tendsto_const_nhds)
    filter_upwards [hy_mem, hq_lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with
      n hyn hlt
    exact (pseudoDistSq_le_of_mem hyn (bddBelow_pseudoQuad_sub (hXL n) hL ⟨y n, hyn⟩ a)).trans_lt
      hlt
  have h_lower : ∀ᶠ n in atTop, pseudoDistSq X₀ a - ε < pseudoDistSq (X n) a := by
    by_contra hnot; rw [not_eventually] at hnot
    obtain ⟨N, b, C, R, _, hN_mem, hC_le, hsub⟩ :=
      exists_uniform_sublevel_seq hne0 hL (Eventually.of_forall hXL) hK_inf a 1
    have hfreq : ∃ᶠ n in atTop, N ≤ n ∧ pseudoDistSq (X n) a ≤ pseudoDistSq X₀ a - ε :=
      (hnot.and_eventually (eventually_ge_atTop N)).mono fun _ ⟨hle, hge⟩ ↦ ⟨hge, not_lt.mp hle⟩
    obtain ⟨φ, hφ_mono, hφ_prop⟩ := extraction_of_frequently_atTop hfreq
    have hstep : ∀ k : ℕ, ∃ z ∈ X (φ k),
        pseudoQuad l p (z - a) < pseudoDistSq (X (φ k)) a + 1 / ((k : ℝ) + 1) := fun k ↦ by
      have hne_k : (X (φ k)).Nonempty := ⟨b (φ k), (hN_mem (φ k) (hφ_prop k).1).1⟩
      rw [pseudoDistSq_eq_sInf hne_k (bddBelow_pseudoQuad_sub (hXL (φ k)) hL hne_k a)]
      have hlt_sInf : sInf ((fun x ↦ pseudoQuad l p (x - a)) '' X (φ k)) <
          sInf ((fun x ↦ pseudoQuad l p (x - a)) '' X (φ k)) + 1 / ((k : ℝ) + 1) :=
        lt_add_of_pos_right _ (by positivity)
      have hne_im : ((fun x ↦ pseudoQuad l p (x - a)) '' X (φ k)).Nonempty :=
        ⟨_, b (φ k), (hN_mem (φ k) (hφ_prop k).1).1, rfl⟩
      obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne_im hlt_sInf
      exact ⟨z, hz, hlt⟩
    choose z hz_mem hz_lt using hstep
    have hz_ball : ∀ k : ℕ, z k ∈ Metric.closedBall (0 : PseudoEuclid l p) R := fun k ↦ by
      have hNφ := (hφ_prop k).1
      have hbdd_k := bddBelow_pseudoQuad_sub (hXL (φ k)) hL ⟨b (φ k), (hN_mem (φ k) hNφ).1⟩ a
      have hle_C : pseudoDistSq (X (φ k)) a ≤ C := (pseudoDistSq_le_of_mem (hN_mem (φ k) hNφ).1
        hbdd_k).trans (hC_le (φ k) hNφ a (Metric.mem_closedBall_self zero_le_one))
      have hk1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hsub (φ k) hNφ a (Metric.mem_closedBall_self zero_le_one) (z k) (hz_mem k)
        (by linarith [hz_lt k])
    obtain ⟨z₀, _, ψ, hψ_mono, hz_lim⟩ :=
      (isCompact_closedBall (0 : PseudoEuclid l p) R).tendsto_subseq hz_ball
    have hz₀X : z₀ ∈ X₀ := hK_sup (TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mpr
      ⟨φ ∘ ψ, fun k ↦ z (ψ k), hφ_mono.comp hψ_mono, hz_lim, fun k ↦ hz_mem (ψ k)⟩)
    have h_dist_le := pseudoDistSq_le_of_mem hz₀X hbdd0
    have h_q_lim : Tendsto (fun k ↦ pseudoQuad l p (z (ψ k) - a)) atTop
        (𝓝 (pseudoQuad l p (z₀ - a))) :=
      ((continuous_pseudoQuad l p).tendsto _).comp (hz_lim.sub tendsto_const_nhds)
    have h_bound_lim : Tendsto (fun k : ℕ ↦ pseudoDistSq X₀ a - ε + 1 / ((ψ k : ℝ) + 1)) atTop
        (𝓝 (pseudoDistSq X₀ a - ε)) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).comp hψ_mono.tendsto_atTop)
    have h_lim_le : pseudoQuad l p (z₀ - a) ≤ pseudoDistSq X₀ a - ε :=
      le_of_tendsto_of_tendsto h_q_lim h_bound_lim (Eventually.of_forall fun k ↦ by
        linarith [hz_lt (ψ k), (hφ_prop (ψ k)).2])
    linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (h_upper.and h_lower)
  exact ⟨N₁, fun n hn ↦ by
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [(hN₁ n hn).1], by linarith [(hN₁ n hn).2]⟩⟩

/-- Lemma 5.3(1) (`main.tex:329`, sequential Kuratowski version): joint continuity
$\lim_{(n, x) \to (\infty, a)} \rho(x, X_n) = \rho(a, X_0)$. -/
theorem tendsto_pseudoDistSq_kuratowski {l p : ℕ} {L : ℝ}
    {X : ℕ → Set (PseudoEuclid l p)} {X₀ : Set (PseudoEuclid l p)}
    (hne0 : X₀.Nonempty) (hL : L < 1) (hXL : ∀ n, IsPseudoLipschitz L (X n))
    (hK_inf : X₀ ⊆ TopologicalSpace.seqSetLiminf X)
    (hK_sup : TopologicalSpace.seqSetLimsup X ⊆ X₀) (a : PseudoEuclid l p) :
    Tendsto (fun p : ℕ × PseudoEuclid l p ↦ pseudoDistSq (X p.1) p.2)
      (atTop ×ˢ 𝓝 a) (𝓝 (pseudoDistSq X₀ a)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨U, hU, N₁, K, hLip_seq⟩ := uniform_local_lipschitz_pseudoDistSq_seq hne0 hL hXL hK_inf a
  obtain ⟨r, hr, hball_U⟩ := Metric.mem_nhds_iff.mp hU
  let K' : ℝ := (K.toNNReal : ℝ)
  have hK'0 : 0 ≤ K' := NNReal.coe_nonneg _
  have hK'1_ne : K' + 1 ≠ 0 := by positivity
  let δ : ℝ := min r (ε / (2 * (K' + 1)))
  have hδ : 0 < δ := lt_min hr (div_pos hε (by positivity))
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp
    (tendsto_pseudoDistSq_seq hne0 hL hXL hK_inf hK_sup a)) (ε / 2) (half_pos hε)
  refine eventually_prod_iff.mpr ⟨fun n ↦ max N₁ N₂ ≤ n, eventually_ge_atTop (max N₁ N₂),
    fun x ↦ x ∈ Metric.ball a δ, Metric.ball_mem_nhds a hδ, ?_⟩
  intro n hn x hx
  have hLip_d : dist (pseudoDistSq (X n) x) (pseudoDistSq (X n) a) ≤ K' * dist x a := by
    have := (lipschitzOnWith_iff_dist_le_mul.mp (hLip_seq n ((le_max_left N₁ N₂).trans hn))) x
      (hball_U (Metric.ball_subset_ball (min_le_left _ _) hx)) a
      (hball_U (Metric.mem_ball_self hr))
    simpa [K'] using this
  have hK'δ : K' * dist x a < ε / 2 := by
    have hdist_lt : dist x a < ε / (2 * (K' + 1)) :=
      (Metric.mem_ball.mp hx).trans_le (min_le_right _ _)
    calc K' * dist x a
        ≤ K' * (ε / (2 * (K' + 1))) := mul_le_mul_of_nonneg_left hdist_lt.le hK'0
      _ = (K' / (K' + 1)) * (ε / 2) := by field_simp
      _ < 1 * (ε / 2) := by gcongr; exact (div_lt_one (by linarith)).mpr (by linarith)
      _ = ε / 2 := one_mul _
  exact (dist_triangle (pseudoDistSq (X n) x) (pseudoDistSq (X n) a) (pseudoDistSq X₀ a)).trans_lt
    (by linarith [hN₂ n ((le_max_right N₁ N₂).trans hn)])

/-- Lemma 5.3(2) (`main.tex:329`, sequential Kuratowski version): upper semicontinuity
$\limsup_{n \to \infty} m(a, X_n) \subseteq m(a, X_0)$. -/
theorem seqSetLimsup_closestPoints_subset {l p : ℕ}
    {X : ℕ → Set (PseudoEuclid l p)} {X₀ : Set (PseudoEuclid l p)}
    (hK_inf : X₀ ⊆ TopologicalSpace.seqSetLiminf X)
    (hK_sup : TopologicalSpace.seqSetLimsup X ⊆ X₀) (a : PseudoEuclid l p) :
    TopologicalSpace.seqSetLimsup (fun n ↦ closestPoints (X n) a) ⊆ closestPoints X₀ a := by
  intro y hy
  obtain ⟨φ, u, hφ_mono, hu_lim, hu_mem⟩ :=
    TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hy
  have hyX₀ : y ∈ X₀ := hK_sup (TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mpr
    ⟨φ, u, hφ_mono, hu_lim, fun k ↦ closestPoints_subset (X (φ k)) a (hu_mem k)⟩)
  refine mem_closestPoints_iff.mpr ⟨hyX₀, fun q hqX₀ ↦ ?_⟩
  obtain ⟨w, hw_lim, hw_mem⟩ :=
    TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp (hK_inf hqX₀)
  have hle : ∀ᶠ k in atTop, pseudoQuad l p (u k - a) ≤ pseudoQuad l p (w (φ k) - a) :=
    (hφ_mono.tendsto_atTop.eventually hw_mem).mono fun k hk ↦
      (mem_closestPoints_iff.mp (hu_mem k)).2 (w (φ k)) hk
  exact le_of_tendsto_of_tendsto
    (((continuous_pseudoQuad l p).tendsto _).comp (hu_lim.sub tendsto_const_nhds))
    (((continuous_pseudoQuad l p).tendsto _).comp
      ((hw_lim.comp hφ_mono.tendsto_atTop).sub tendsto_const_nhds)) hle

private lemma kuratowski_seq_of_nhdsWithin {l p : ℕ} {T : Set ℝ}
    {X : ℝ → Set (PseudoEuclid l p)} {X₀ : Set (PseudoEuclid l p)}
    (hK_inf : ∀ x ∈ X₀, ∀ U ∈ 𝓝 x, ∀ᶠ t in 𝓝[T \ {0}] (0 : ℝ), (U ∩ X t).Nonempty)
    (hK_sup : ∀ x, (∀ U ∈ 𝓝 x, ∃ᶠ t in 𝓝[T \ {0}] (0 : ℝ), (U ∩ X t).Nonempty) → x ∈ X₀)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[T \ {0}] (0 : ℝ))) :
    X₀ ⊆ TopologicalSpace.seqSetLiminf (fun n ↦ X (t n)) ∧
      TopologicalSpace.seqSetLimsup (fun n ↦ X (t n)) ⊆ X₀ := by
  refine ⟨fun x hx U hU ↦ ht.eventually (hK_inf x hx U hU), fun x hx ↦ hK_sup x fun U hU ↦ ?_⟩
  have hfreq := TopologicalSpace.mem_seqSetLimsup_iff.mp hx U hU
  exact fun hev ↦ hfreq ((ht.eventually hev).mono fun _ hn ↦ hn)

/-- Parameter-indexed inheritance of `IsPseudoLipschitz L X₀` along `𝓝[T \ {0}] 0`
(`0 ∈ closure (T \ {0})`). -/
theorem isPseudoLipschitz_of_nhdsWithin_liminf {l p : ℕ} {L : ℝ} {T : Set ℝ}
    (h0 : (0 : ℝ) ∈ closure (T \ {0}))
    {X : ℝ → Set (PseudoEuclid l p)} {X₀ : Set (PseudoEuclid l p)}
    (hXL : ∀ t ∈ T \ {0}, IsPseudoLipschitz L (X t))
    (hK_inf : ∀ x ∈ X₀, ∀ U ∈ 𝓝 x, ∀ᶠ t in 𝓝[T \ {0}] (0 : ℝ), (U ∩ X t).Nonempty) :
    IsPseudoLipschitz L X₀ := by
  have : (𝓝[T \ {0}] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h0
  obtain ⟨t, ht⟩ := (𝓝[T \ {0}] (0 : ℝ)).exists_seq_tendsto
  exact isPseudoLipschitz_of_subset_seqSetLiminf
    ((ht.eventually self_mem_nhdsWithin).mono fun n hn ↦ hXL (t n) hn)
    fun x hx U hU ↦ ht.eventually (hK_inf x hx U hU)

/-- Lemma 5.3(1) (`main.tex:329`, parameter-indexed `T : Set ℝ` corollary):
$\lim_{(t, x) \to (0, a)} \rho(x, X_t) = \rho(a, X_0)$ along `𝓝[T \ {0}] 0 ×ˢ 𝓝 a`. -/
theorem tendsto_pseudoDistSq_kuratowski_nhdsWithin {l p : ℕ} {L : ℝ} {T : Set ℝ}
    {X : ℝ → Set (PseudoEuclid l p)} {X₀ : Set (PseudoEuclid l p)}
    (hne0 : X₀.Nonempty) (hL : L < 1) (hXL : ∀ t ∈ T \ {0}, IsPseudoLipschitz L (X t))
    (hK_inf : ∀ x ∈ X₀, ∀ U ∈ 𝓝 x, ∀ᶠ t in 𝓝[T \ {0}] (0 : ℝ), (U ∩ X t).Nonempty)
    (hK_sup : ∀ x, (∀ U ∈ 𝓝 x, ∃ᶠ t in 𝓝[T \ {0}] (0 : ℝ), (U ∩ X t).Nonempty) → x ∈ X₀)
    (a : PseudoEuclid l p) :
    Tendsto (fun q : ℝ × PseudoEuclid l p ↦ pseudoDistSq (X q.1) q.2)
      (𝓝[T \ {0}] (0 : ℝ) ×ˢ 𝓝 a) (𝓝 (pseudoDistSq X₀ a)) := by
  rw [Filter.tendsto_iff_seq_tendsto]; intro q hq
  have ht := tendsto_fst.comp hq
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually self_mem_nhdsWithin)
  have hK' := kuratowski_seq_of_nhdsWithin hK_inf hK_sup ((tendsto_add_atTop_iff_nat N).mpr ht)
  have hmain := (tendsto_pseudoDistSq_kuratowski hne0 hL
    (fun n ↦ hXL (q (n + N)).1 (hN (n + N) (Nat.le_add_left N n))) hK'.1 hK'.2 a).comp
    (tendsto_id.prodMk ((tendsto_add_atTop_iff_nat N).mpr (tendsto_snd.comp hq)))
  exact (tendsto_add_atTop_iff_nat N).mp hmain

/-- Lemma 5.3(2) (`main.tex:329`, parameter-indexed `T : Set ℝ` corollary):
$\limsup_{t \to 0} m(a, X_t) \subseteq m(a, X_0)$ along `𝓝[T \ {0}] 0`. -/
theorem limsup_closestPoints_subset_nhdsWithin {l p : ℕ} {T : Set ℝ}
    {X : ℝ → Set (PseudoEuclid l p)} {X₀ : Set (PseudoEuclid l p)}
    (hK_inf : ∀ x ∈ X₀, ∀ U ∈ 𝓝 x, ∀ᶠ t in 𝓝[T \ {0}] (0 : ℝ), (U ∩ X t).Nonempty)
    (hK_sup : ∀ x, (∀ U ∈ 𝓝 x, ∃ᶠ t in 𝓝[T \ {0}] (0 : ℝ), (U ∩ X t).Nonempty) → x ∈ X₀)
    (a : PseudoEuclid l p) :
    {y | ∀ U ∈ 𝓝 y, ∃ᶠ t in 𝓝[T \ {0}] (0 : ℝ),
      (U ∩ closestPoints (X t) a).Nonempty} ⊆ closestPoints X₀ a := by
  intro y hy
  have hstep : ∀ k : ℕ, ∃ t ∈ T \ {0}, dist t (0 : ℝ) < 1 / ((k : ℝ) + 1) ∧
      ∃ z ∈ closestPoints (X t) a, dist z y < 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨t, ⟨z, hz_ball, hz_close⟩, ht_mem, ht_ball⟩ :=
      ((hy (Metric.ball y (1 / ((k : ℝ) + 1))) (Metric.ball_mem_nhds y hkpos)).and_eventually
        (eventually_mem_nhdsWithin.and
          (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hkpos)))).exists
    exact ⟨t, ht_mem, ht_ball, z, hz_close, hz_ball⟩
  choose t ht_mem ht_dist z hz_close hz_dist using hstep
  have hbound : ∀ {α : Type} [PseudoMetricSpace α] {f : ℕ → α} {x : α},
      (∀ k : ℕ, dist (f k) x < 1 / ((k : ℝ) + 1)) → Tendsto f atTop (𝓝 x) := fun hf ↦
    Metric.tendsto_atTop.mpr fun ε hε ↦ let ⟨N, hN⟩ := exists_nat_one_div_lt hε
      ⟨N, fun n hn ↦ (hf n).trans_le ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1 : (N : ℝ) + 1 ≤ n + 1)).trans hN.le)⟩
  have ht_lim : Tendsto t atTop (𝓝[T \ {0}] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hbound ht_dist, Eventually.of_forall ht_mem⟩
  have hK' := kuratowski_seq_of_nhdsWithin hK_inf hK_sup ht_lim
  exact seqSetLimsup_closestPoints_subset hK'.1 hK'.2 a
    (TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mpr
      ⟨id, z, strictMono_id, hbound hz_dist, hz_close⟩)

end KuratowskiContinuity

end Papers.arxiv_2502_06746
