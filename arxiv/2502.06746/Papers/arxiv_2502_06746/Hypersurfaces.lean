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

public import Papers.arxiv_2502_06746.RegularityAndNash

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import PaperLib.Geometry.Euclidean.FedererReach
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Medial Axis for Hypersurfaces

Formalizes Section 6 (`L362-391`) of Adam Białożyt, *Medial Axis in Pseudo-Euclidean Spaces*
(`arXiv:2502.06746v1`, `main.tex`) under standard Lean axioms:

- **`L363` (Pseudo-Euclidean hypersurface signature bound)**:
  `negSignature_le_one_of_mem_regSet_hypersurface`: an $L$-pseudo-Lipschitz set ($L \ge 0$) in
  $\mathbb{R}_{(l,p)}$ admitting a $C^1$ hypersurface point satisfies $p \le 1$ ($p = 0$ or
  $p = 1$).
- **`L365-368` (Theorem 6.1)**: `mem_sngSet_of_linearIndependent_closestPoints`: if $a \in X$
  belongs to $m(x_i)$ for $k + 1$ points $x_i$ with linearly independent differences $x_i - a$,
  then $a \in Sng_1^{n - k} X$ (requiring no closedness or pseudo-Lipschitz assumptions).
- **`L374-379` (Theorem 6.2)**: `mem_sngSet_of_mem_closestPoints_nhds`: if $k < l + p$ and
  $a \in m(x)$ for all $x$ in a neighborhood $U$ of $x_0$, then $a \in Sng_1^{n - k} X$.
- **`L381-386` (Repaired Theorem 6.3)**: `injOn_closestPoint_nhds_Γ` and
  `homeomorph_closestPoint_of_hypersurface`: for a nonempty closed $L$-pseudo-Lipschitz set
  ($L < 1$), $a \notin \overline{M_X}$ with $m(a) \in Reg_1^{n-1} X$, and a $C^1$ hypersurface
  $\Gamma$ with $a \in Reg_1^{n-1} \Gamma$ and $a - m(a) \notin T_a \Gamma$, the closest-point
  map restricts to a homeomorphism $S = B(a, r) \cap \Gamma \simeq_t m(S)$ onto an open subset of
  $X$ and of $Reg_1^{n-1} X$.
- **`L389-391` (Remark 6.4)**: `remark_sphere_transversal_hypersurface`: specialization of Theorem
  6.3 to the Euclidean sphere $\Gamma = \mathbb{S}(m(a), \|a - m(a)\|)$ when $a \notin X$.
- **Joint non-vacuity witness**: `exists_hypersurface_joint_witness` constructs a closed definable
  $(1/2)$-pseudo-Lipschitz hyperbola branch in $\mathbb{R}_{(1,1)}$ with nonempty medial axis
  jointly inhabiting the hypotheses of Theorems 5.1 and 6.3 and Remark 6.4.

## Formalization Notes

- `main.tex:381-386` (Theorem 6.3): states $1$-pseudo-Lipschitz and $a \notin M_X$, whereas the
  proof requires $L < 1$ and $a \notin \overline{M_X}$ for local univalence and continuity of
  $m$, $\dim_a \Gamma = l + p - 1$, and collinearity of $x_1 - z, x_2 - z$ in
  $(T_z X)^{\perp_Q}$ for $z = m(x_1) = m(x_2)$ rather than segment inclusion $[x_1, m(a)]$ vs
  $[x_2, m(a)]$.

Standing positive-dimension and non-degeneracy hypotheses added where tacit in the source:
$k < l + p$ in Theorem 6.2 (`main.tex:374-379`, positive dimension $\dim X \ge 1$) and
$a \notin X$ in Remark 6.4 (`main.tex:389-391`, positive sphere radius $\|a - m(a)\| > 0$).
-/

public section

namespace Papers.arxiv_2502_06746

open Filter Manifold Set Topology
open scoped BigOperators ContDiff InnerProductSpace Manifold NNReal
open scoped RealInnerProductSpace Topology

/-! ### Tangent Subspace and Tangent Cone Helpers at `Reg_1` Points -/

section Reg1TangentHelpers

private noncomputable def tangentSubspace {l p : ℕ} (X : Set (PseudoEuclid l p))
    (a : PseudoEuclid l p) : Submodule ℝ (PseudoEuclid l p) :=
  (submanifoldTangentSubspace 𝓘(ℝ, PseudoEuclid l p) X a).map
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) a).toLinearMap

private lemma mem_tangentSubspace_iff {l p : ℕ} {X : Set (PseudoEuclid l p)}
    {a v : PseudoEuclid l p} :
    v ∈ tangentSubspace X a ↔
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) a).symm v ∈
        submanifoldTangentSubspace 𝓘(ℝ, PseudoEuclid l p) X a := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) a).symm
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) a) u) ∈
      submanifoldTangentSubspace 𝓘(ℝ, PseudoEuclid l p) X a
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  · intro hv
    refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) a).symm v, hv, ?_⟩
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) a).apply_symm_apply v

private lemma tangentSubspace_eq_range_fderiv_of_mem_regSet {l p d : ℕ}
    {X : Set (PseudoEuclid l p)} {a : PseudoEuclid l p} (ha : a ∈ regSet 1 d X) :
    ∃ (ψ : (Fin d → ℝ) → PseudoEuclid l p) (t₀ : Fin d → ℝ),
      ψ t₀ = a ∧ ContDiffAt ℝ 1 ψ t₀ ∧ (∀ᶠ s in 𝓝 t₀, ψ s ∈ X) ∧
      Function.Injective (fderiv ℝ ψ t₀) ∧
      tangentSubspace X a = LinearMap.range (fderiv ℝ ψ t₀).toLinearMap := by
  obtain ⟨haX, U, hU_open, haU, hsub⟩ := mem_regSet_iff.mp ha
  obtain ⟨_, hcharts⟩ :=
    (Manifold.isEmbeddedSubmanifold_def 𝓘(ℝ, PseudoEuclid l p) 1 d (X ∩ U)).mp hsub
  obtain ⟨e, ha_src, hslice, he_md, hesymm_md⟩ := hcharts a ⟨haX, haU⟩
  have he_cd : ContDiffOn ℝ 1 e e.source := contMDiffOn_iff_contDiffOn.mp he_md
  have hesymm_cd : ContDiffOn ℝ 1 e.symm e.target := contMDiffOn_iff_contDiffOn.mp hesymm_md
  let codim := Module.finrank ℝ (PseudoEuclid l p) - d
  let t₀ : Fin d → ℝ := (e a).1
  let ψ : (Fin d → ℝ) → PseudoEuclid l p := fun t ↦ e.symm (t, 0)
  have ha_slice : (e a).2 = 0 := by
    simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
      (hslice.mem_iff ha_src).mp ⟨haX, haU⟩
  have ht₀_pair : (t₀, (0 : Fin codim → ℝ)) = e a := by ext i <;> simp [t₀, ha_slice]
  have ht₀_target : (t₀, (0 : Fin codim → ℝ)) ∈ e.target := ht₀_pair ▸ e.map_source ha_src
  have hψ_t₀ : ψ t₀ = a := by
    change e.symm (t₀, 0) = a
    rw [ht₀_pair]
    exact e.left_inv ha_src
  have hψ_cd : ContDiffAt ℝ 1 ψ t₀ :=
    (hesymm_cd.contDiffAt (e.open_target.mem_nhds ht₀_target)).comp t₀
      (contDiff_id.prodMk contDiff_const).contDiffAt
  have hev_target : ∀ᶠ s in 𝓝 t₀, (s, (0 : Fin codim → ℝ)) ∈ e.target :=
    (continuousAt_id.prodMk (continuousAt_const (y := (0 : Fin codim → ℝ)))).eventually
      (e.open_target.mem_nhds ht₀_target)
  have hψ_mem : ∀ᶠ s in 𝓝 t₀, ψ s ∈ X := hev_target.mono fun s hs ↦ by
    have hmem := (hslice.mem_iff (e.map_target hs)).mpr (by
      have h := congrArg Prod.snd (e.right_inv hs)
      simpa using h)
    exact hmem.1
  have hcomp_eq : (fun s ↦ e (ψ s)) =ᶠ[𝓝 t₀] (fun s ↦ (s, (0 : Fin codim → ℝ))) :=
    hev_target.mono fun s hs ↦ e.right_inv hs
  have he_diff : DifferentiableAt ℝ e a :=
    (he_cd.contDiffAt (e.open_source.mem_nhds ha_src)).differentiableAt (by decide)
  have hψ_diff : DifferentiableAt ℝ ψ t₀ := hψ_cd.differentiableAt (by decide)
  have he_at : HasFDerivAt e (fderiv ℝ e a) (ψ t₀) := by
    rw [hψ_t₀]; exact he_diff.hasFDerivAt
  have hcomp_deriv :
      HasFDerivAt (fun s ↦ (s, (0 : Fin codim → ℝ)))
        ((fderiv ℝ e a).comp (fderiv ℝ ψ t₀)) t₀ :=
    (he_at.comp t₀ hψ_diff.hasFDerivAt).congr_of_eventuallyEq hcomp_eq.symm
  have hpair_deriv :
      HasFDerivAt (fun s : Fin d → ℝ ↦ (s, (0 : Fin codim → ℝ)))
        (ContinuousLinearMap.inl ℝ (Fin d → ℝ) (Fin codim → ℝ)) t₀ :=
    (hasFDerivAt_id t₀).prodMk (hasFDerivAt_const (0 : Fin codim → ℝ) t₀)
  have hderiv_eq :
      (fderiv ℝ e a).comp (fderiv ℝ ψ t₀) =
        ContinuousLinearMap.inl ℝ (Fin d → ℝ) (Fin codim → ℝ) :=
    hcomp_deriv.unique hpair_deriv
  have hψ_inj : Function.Injective (fderiv ℝ ψ t₀) := by
    intro u v huv
    have hu := congrArg (fun L ↦ (L u).1) hderiv_eq
    have hv := congrArg (fun L ↦ (L v).1) hderiv_eq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at hu hv
    rw [← hu, ← hv, huv]
  let T : Submodule ℝ (PseudoEuclid l p) := tangentSubspace X a
  have h1 := Manifold.submanifoldTangentSubspace_inter_isOpen
    (I := 𝓘(ℝ, PseudoEuclid l p)) hU_open haU (Z := X)
  have h2 := Manifold.submanifoldTangentSubspace_eq_ker_snd_mfderiv
    (I := 𝓘(ℝ, PseudoEuclid l p)) (r := 1) le_rfl (Z := X ∩ U) (y := a) (e := e)
    ha_src ⟨haX, haU⟩ hslice he_md hesymm_md
  have hle : LinearMap.range (fderiv ℝ ψ t₀).toLinearMap ≤ T := by
    rintro _ ⟨u, rfl⟩
    rw [mem_tangentSubspace_iff, ← h1, h2, LinearMap.mem_ker]
    change (mfderiv 𝓘(ℝ, PseudoEuclid l p)
        𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ (PseudoEuclid l p) - d) → ℝ)) e a
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) a).symm (fderiv ℝ ψ t₀ u))).2 = 0
    have hmf_eq :
        mfderiv 𝓘(ℝ, PseudoEuclid l p)
            𝓘(ℝ, (Fin d → ℝ) × (Fin (Module.finrank ℝ (PseudoEuclid l p) - d) → ℝ)) e a
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) a).symm (fderiv ℝ ψ t₀ u)) =
          fderiv ℝ e a (fderiv ℝ ψ t₀ u) := by
      rw [← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply,
        NormedSpace.fromTangentSpace_symm_apply]
    rw [hmf_eq]
    have hcomp_u := congrArg (fun L ↦ (L u).2) hderiv_eq
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using hcomp_u
  have hfin_range :
      Module.finrank ℝ (LinearMap.range (fderiv ℝ ψ t₀).toLinearMap) = d := by
    rw [LinearMap.finrank_range_of_inj hψ_inj, Module.finrank_fin_fun]
  have hfin_T : Module.finrank ℝ T = d := by
    have hfin_sub := hsub.finrank_submanifoldTangentSubspace (r := 1) le_rfl ⟨haX, haU⟩
    rw [h1] at hfin_sub
    have hfin_map :
        Module.finrank ℝ ((submanifoldTangentSubspace 𝓘(ℝ, PseudoEuclid l p) X a).map
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) a).toLinearMap) = d := by
      rw [LinearEquiv.finrank_map_eq
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) a).toLinearEquiv, hfin_sub]
    exact hfin_map
  exact ⟨ψ, t₀, hψ_t₀, hψ_cd, hψ_mem, hψ_inj,
    (Submodule.eq_of_le_of_finrank_eq hle (hfin_range.trans hfin_T.symm)).symm⟩

private lemma mem_posTangentConeAt_of_mem_tangentSubspace {l p d : ℕ}
    {X : Set (PseudoEuclid l p)} {a w : PseudoEuclid l p} (ha : a ∈ regSet 1 d X)
    (hw : w ∈ tangentSubspace X a) :
    w ∈ tangentConeAt ℝ≥0 X a := by
  obtain ⟨ψ, t₀, hψ_t₀, hψ_cd, hψ_mem, -, hrange⟩ :=
    tangentSubspace_eq_range_fderiv_of_mem_regSet ha
  have hw' : w ∈ LinearMap.range (fderiv ℝ ψ t₀).toLinearMap := hrange ▸ hw
  obtain ⟨u, rfl⟩ := hw'
  exact Metric.range_fderiv_subset_posTangentConeAt
    (hψ_cd.differentiableAt (by decide)).hasFDerivAt hψ_t₀ hψ_mem ⟨u, rfl⟩

private lemma mem_tangentConeAt_of_mem_tangentSubspace {l p d : ℕ}
    {X : Set (PseudoEuclid l p)} {a w : PseudoEuclid l p} (ha : a ∈ regSet 1 d X)
    (hw : w ∈ tangentSubspace X a) :
    w ∈ tangentConeAt ℝ X a := by
  obtain ⟨ψ, t₀, hψ_t₀, hψ_cd, hψ_mem, -, hrange⟩ :=
    tangentSubspace_eq_range_fderiv_of_mem_regSet ha
  have hw' : w ∈ LinearMap.range (fderiv ℝ ψ t₀).toLinearMap := hrange ▸ hw
  obtain ⟨u, rfl⟩ := hw'
  have h0_eq : t₀ + (0 : ℝ) • u = t₀ := by simp
  have hψ_at0 : HasFDerivAt ψ (fderiv ℝ ψ t₀) (t₀ + (0 : ℝ) • u) := by
    rw [h0_eq]; exact (hψ_cd.differentiableAt (by decide)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ t₀ + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add t₀
  have hγ := hψ_at0.comp_hasDerivAt (0 : ℝ) hline
  have hcont : Continuous (fun s : ℝ ↦ t₀ + s • u) := by fun_prop
  have htend : Tendsto (fun s : ℝ ↦ t₀ + s • u) (𝓝 0) (𝓝 t₀) := by
    simpa [h0_eq] using hcont.continuousAt (x := (0 : ℝ)).tendsto
  simpa [h0_eq, hψ_t₀] using hγ.mem_tangentConeAt (htend.eventually hψ_mem)

private lemma finrank_tangentSubspace_of_mem_regSet {l p d : ℕ}
    {X : Set (PseudoEuclid l p)} {a : PseudoEuclid l p} (ha : a ∈ regSet 1 d X) :
    Module.finrank ℝ (tangentSubspace X a) = d := by
  obtain ⟨ψ, t₀, -, -, -, hψ_inj, hrange⟩ :=
    tangentSubspace_eq_range_fderiv_of_mem_regSet ha
  rw [hrange, LinearMap.finrank_range_of_inj hψ_inj, Module.finrank_fin_fun]

end Reg1TangentHelpers

/-! ### Section 6 Opening Observation: Hypersurface Signature Bound (`L363`) -/

section SignatureBound

/-- Section 6 opening observation (`main.tex:363`): if an $L$-pseudo-Lipschitz set $X \subset
\mathbb{R}_{(l,p)}$ ($L \ge 0$) has a $C^1$ hypersurface point $x \in Reg_1^{l+p-1} X$, then
$p \le 1$ (so $p = 0$ or $p = 1$). -/
theorem negSignature_le_one_of_mem_regSet_hypersurface {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} {x : PseudoEuclid l p} (hn : 1 ≤ l + p)
    (hXL : IsPseudoLipschitz L X) (hx : x ∈ regSet 1 (l + p - 1) X) :
    p ≤ 1 := by
  let T : Submodule ℝ (PseudoEuclid l p) := tangentSubspace X x
  let f : T →ₗ[ℝ] EuclideanSpace ℝ (Fin l) := (projLeft l p).toLinearMap.comp T.subtype
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv_tan : (v : PseudoEuclid l p) ∈ tangentConeAt ℝ X x :=
      mem_tangentConeAt_of_mem_tangentSubspace hx v.2
    have hleft0 : leftNorm l p (v : PseudoEuclid l p) = 0 := by
      rw [← norm_projLeft]
      change ‖f v‖ = 0
      rw [hv, norm_zero]
    have hright0 : rightNorm l p (v : PseudoEuclid l p) = 0 := by
      have hnr := rightNorm_le_of_mem_tangentConeAt hXL hv_tan
      rw [hleft0, mul_zero] at hnr
      exact le_antisymm hnr (rightNorm_nonneg l p _)
    have hnorm0 : ‖(v : PseudoEuclid l p)‖ = 0 := by
      nlinarith [norm_sq_eq_leftNorm_sq_add_rightNorm_sq l p (v : PseudoEuclid l p),
        hleft0, hright0, norm_nonneg (v : PseudoEuclid l p)]
    exact Subtype.ext (norm_eq_zero.mp hnorm0)
  have hle := LinearMap.finrank_le_finrank_of_injective hf_inj
  rw [finrank_tangentSubspace_of_mem_regSet hx, finrank_euclideanSpace_fin] at hle
  omega

end SignatureBound

/-! ### Theorems 6.1 and 6.2: Singular Locus from Closest-Point Fibres (`L365-379`) -/

section SingularFibres

/-- Theorem 6.1 (`main.tex:365-368`): if $a \in X$ belongs to $m(x_i)$ for $k + 1$ points
$x_0, \dots, x_k \in \mathbb{R}_{(l,p)}$ such that $x_i - a$ are linearly independent, then
$a \in Sng_1^{l+p-k} X$. (Requires no closedness or pseudo-Lipschitz assumptions.) -/
theorem mem_sngSet_of_linearIndependent_closestPoints {l p k : ℕ}
    {X : Set (PseudoEuclid l p)} {a : PseudoEuclid l p} (hk : k ≤ l + p) (ha : a ∈ X)
    (x : Fin (k + 1) → PseudoEuclid l p) (hx : ∀ i, a ∈ closestPoints X (x i))
    (hli : LinearIndependent ℝ (fun i ↦ x i - a)) :
    a ∈ sngSet 1 (l + p - k) X := by
  refine mem_sngSet_iff.mpr ⟨ha, fun hareg ↦ ?_⟩
  let T : Submodule ℝ (PseudoEuclid l p) := tangentSubspace X a
  let u : Fin (k + 1) → PseudoEuclid l p := fun i ↦ sigOp l p (x i - a)
  have hu_li : LinearIndependent ℝ u :=
    hli.map' (sigOp l p).toLinearMap (LinearEquiv.ker (sigOp l p).toLinearEquiv)
  let S : Submodule ℝ (PseudoEuclid l p) := Submodule.span ℝ (Set.range u)
  have hT_orth : T ≤ Sᗮ := by
    intro w hw
    rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨i, rfl⟩ := hmem
      have hnorm : x i - a ∈ pseudoNormalCone X a :=
        normalSet_sub_subset_pseudoNormalCone X a ⟨x i, mem_normalSet_iff.mpr (hx i), rfl⟩
      have hpos := mem_pseudoNormalCone_iff.mp hnorm w
        (mem_posTangentConeAt_of_mem_tangentSubspace hareg hw)
      have hneg := mem_pseudoNormalCone_iff.mp hnorm (-w)
        (mem_posTangentConeAt_of_mem_tangentSubspace hareg (T.neg_mem hw))
      rw [pseudoInner_neg_right] at hneg
      have hp0 : pseudoInner l p (x i - a) w = 0 := le_antisymm hpos (neg_nonpos.mp hneg)
      rw [pseudoInner_comm, pseudoInner_def] at hp0
      exact (real_inner_comm _ _).trans hp0
    | zero => simp
    | add _ _ _ _ ha' hb' => rw [inner_add_left, ha', hb', add_zero]
    | smul c _ _ ha' => rw [real_inner_smul_left, ha', mul_zero]
  have hfin_T : Module.finrank ℝ T = l + p - k :=
    finrank_tangentSubspace_of_mem_regSet hareg
  have hfin_S : Module.finrank ℝ S = k + 1 := by
    rw [finrank_span_eq_card hu_li, Fintype.card_fin]
  have hfin_orth : Module.finrank ℝ T ≤ Module.finrank ℝ Sᗮ :=
    Submodule.finrank_mono hT_orth
  have hadd := S.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin, hfin_S] at hadd
  have hsub_add : l + p - k + k = l + p := Nat.sub_add_cancel hk
  linarith

private lemma exists_linearIndependent_mem_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {v₀ : E} {r : ℝ} (hr : 0 < r) :
    ∃ w : Fin (Module.finrank ℝ E) → E,
      (∀ i, w i ∈ Metric.ball v₀ r) ∧ LinearIndependent ℝ w := by
  let n := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  by_cases hv0 : v₀ = 0
  · refine ⟨fun i ↦ (r / 2) • b i, fun i ↦ ?_, ?_⟩
    · rw [hv0, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        b.orthonormal.1 i, mul_one]
      exact half_lt_self hr
    · exact b.orthonormal.linearIndependent.units_smul (fun _ ↦ Units.mk0 _ (half_pos hr).ne')
  · have hrepr_ne : ∃ i₀ : Fin n, ⟪b i₀, v₀⟫_ℝ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hv0
      exact b.repr.injective (by
        ext i
        simpa [b.repr_apply_apply] using hnone i)
    obtain ⟨i₀, hi₀⟩ := hrepr_ne
    let w : Fin n → E := fun i ↦ if i = i₀ then v₀ else v₀ + (r / 2) • b i
    refine ⟨w, fun i ↦ ?_, ?_⟩
    · dsimp [w]
      split_ifs with h
      · exact Metric.mem_ball_self hr
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), b.orthonormal.1 i, mul_one]
        exact half_lt_self hr
    · rw [Fintype.linearIndependent_iff]
      intro f hf
      have hdecomp : ∑ i : Fin n, f i • w i =
          (∑ i : Fin n, f i) • v₀ +
            ∑ i : Fin n, (if i = i₀ then (0 : ℝ) else f i * (r / 2)) • b i := by
        calc ∑ i : Fin n, f i • w i
            = ∑ i : Fin n, (f i • v₀ +
                (if i = i₀ then (0 : ℝ) else f i * (r / 2)) • b i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp [w]
              split_ifs <;> simp [smul_add, smul_smul]
          _ = (∑ i : Fin n, f i) • v₀ +
                ∑ i : Fin n, (if i = i₀ then (0 : ℝ) else f i * (r / 2)) • b i := by
              rw [Finset.sum_add_distrib, Finset.sum_smul]
      rw [hf] at hdecomp
      have hdot : ∀ j : Fin n,
          (∑ i : Fin n, f i) * ⟪b j, v₀⟫_ℝ +
            (if j = i₀ then (0 : ℝ) else f j * (r / 2)) = 0 := fun j ↦ by
        have h0 := congrArg (fun z : E ↦ ⟪b j, z⟫_ℝ) hdecomp.symm
        simp only [inner_zero_right, inner_add_right, inner_sum, real_inner_smul_right,
          (orthonormal_iff_ite.mp b.orthonormal) j, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
        exact h0
      have hsum_f : ∑ i : Fin n, f i = 0 := by
        have h0 := hdot i₀
        simp only [↓reduceIte, add_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_right hi₀
      have hfi_ne : ∀ j : Fin n, j ≠ i₀ → f j = 0 := fun j hj ↦ by
        have h0 := hdot j
        rw [hsum_f, zero_mul, zero_add] at h0
        split_ifs at h0 with hji
        · exact absurd hji hj
        · exact (mul_eq_zero.mp h0).resolve_right (half_pos hr).ne'
      intro i
      by_cases hi : i = i₀
      · subst hi
        have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
        have hrest : ∑ x ∈ Finset.univ.erase i, f x = 0 :=
          Finset.sum_eq_zero fun x hx ↦ hfi_ne x (Finset.ne_of_mem_erase hx)
        linarith
      · exact hfi_ne i hi

/-- Repaired Theorem 6.2 (`main.tex:374-379`): if $k < l + p$ (equivalently $\dim X \ge 1$) and
$a \in X$ satisfies $a \in m(x)$ for all $x$ in a neighborhood $U$ of $x_0$, then
$a \in Sng_1^{l+p-k} X$. -/
theorem mem_sngSet_of_mem_closestPoints_nhds {l p k : ℕ} {X U : Set (PseudoEuclid l p)}
    {a x₀ : PseudoEuclid l p} (hk : k < l + p) (ha : a ∈ X) (hU : U ∈ 𝓝 x₀)
    (hmin : ∀ x ∈ U, a ∈ closestPoints X x) :
    a ∈ sngSet 1 (l + p - k) X := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨w, hw_ball, hw_li⟩ :=
    exists_linearIndependent_mem_ball (v₀ := x₀ - a) hr
  have hk_le : k + 1 ≤ Module.finrank ℝ (PseudoEuclid l p) := by
    rw [finrank_euclideanSpace_fin]; exact hk
  let ι : Fin (k + 1) → Fin (Module.finrank ℝ (PseudoEuclid l p)) := Fin.castLE hk_le
  let x : Fin (k + 1) → PseudoEuclid l p := fun i ↦ a + w (ι i)
  have hxU : ∀ i, x i ∈ U := fun i ↦ by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, show x i - x₀ = w (ι i) - (x₀ - a) by dsimp [x]; abel]
    have hwb := hw_ball (ι i)
    rwa [Metric.mem_ball, dist_eq_norm] at hwb
  have hli : LinearIndependent ℝ (fun i ↦ x i - a) := by
    have hfun : (fun i ↦ x i - a) = w ∘ ι := funext fun i ↦ add_sub_cancel_left a (w (ι i))
    rw [hfun]
    exact hw_li.comp ι (Fin.castLE_injective hk_le)
  exact mem_sngSet_of_linearIndependent_closestPoints hk.le ha x (fun i ↦ hmin _ (hxU i)) hli

end SingularFibres

/-! ### Theorem 6.3: Local Homeomorphism on Transversal Hypersurfaces (`L381-386`) -/

section HypersurfaceHomeomorphism

/-- Local injectivity in Repaired Theorem 6.3 (`main.tex:381-386`): under the hypotheses of
Theorem 6.3, `closestPoint X` is injective on `Metric.ball a r ∩ Γ` for sufficiently small
`r > 0`. -/
theorem injOn_closestPoint_nhds_Γ {l p : ℕ} {L : ℝ} {X Γ : Set (PseudoEuclid l p)}
    {a : PseudoEuclid l p} (hn : 1 ≤ l + p) (hXclosed : IsClosed X) (hXne : X.Nonempty)
    (hXL : IsPseudoLipschitz L X) (hL : L < 1) (ha : a ∉ closure (medialAxis X))
    (hm : closestPoint X a ∈ regSet 1 (l + p - 1) X) (hΓ : a ∈ regSet 1 (l + p - 1) Γ)
    (htransv : a - closestPoint X a ∉
      submanifoldTangentSubspace 𝓘(ℝ, PseudoEuclid l p) Γ a) :
    ∃ r > 0, InjOn (closestPoint X) (Metric.ball a r ∩ Γ) := by
  by_contra hnot
  push Not at hnot
  have hstep : ∀ k : ℕ, ∃ x y : PseudoEuclid l p,
      x ∈ Metric.ball a (1 / ((k : ℝ) + 1)) ∩ Γ ∧
      y ∈ Metric.ball a (1 / ((k : ℝ) + 1)) ∩ Γ ∧
      closestPoint X x = closestPoint X y ∧ x ≠ y := fun k ↦ by
    have := hnot (1 / ((k : ℝ) + 1)) (by positivity)
    rw [InjOn] at this
    push Not at this
    rcases this with ⟨x₁, hx₁, x₂, hx₂, heq, hne⟩
    exact ⟨x₁, x₂, hx₁, hx₂, heq, hne⟩
  choose x y hx_ball hy_ball hcp_eq hxy_ne using hstep
  have hx_lim : Tendsto x atTop (𝓝 a) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ (Metric.mem_ball.mp (hx_ball k).1).trans_le ?_⟩
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk 1 : (N : ℝ) + 1 ≤ k + 1)).trans hN.le
  have hy_lim : Tendsto y atTop (𝓝 a) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ (Metric.mem_ball.mp (hy_ball k).1).trans_le ?_⟩
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk 1 : (N : ℝ) + 1 ≤ k + 1)).trans hN.le
  have ha_not_M : a ∉ medialAxis X := fun hM ↦ ha (subset_closure hM)
  have hcont_m : ContinuousAt (closestPoint X) a :=
    continuousAt_closestPoint_of_notMem_medialAxis hXclosed hXne hXL hL ha_not_M
  have hz_lim : Tendsto (fun k ↦ closestPoint X (x k)) atTop (𝓝 (closestPoint X a)) :=
    hcont_m.tendsto.comp hx_lim
  obtain ⟨hmX, VX, hVX_open, hm_VX, hsub_X⟩ := mem_regSet_iff.mp hm
  obtain ⟨haΓ, UΓ, hUΓ_open, ha_UΓ, hsub_Γ⟩ := mem_regSet_iff.mp hΓ
  obtain ⟨W, g, hW_open, haW, hg_md, hZU, -, hker_g⟩ :=
    hsub_Γ.exists_local_submersion (r := 1) le_rfl ⟨haΓ, ha_UΓ⟩
  obtain ⟨ρ, hρ, hball_ρ⟩ :=
    Metric.isOpen_iff.mp (hW_open.inter hUΓ_open) a ⟨haW, ha_UΓ⟩
  let i₀ : Fin (Module.finrank ℝ (PseudoEuclid l p) - (l + p - 1)) :=
    ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩
  let h : PseudoEuclid l p → ℝ := fun z ↦ g z i₀
  have hg_cd : ContDiffOn ℝ 1 g W := contMDiffOn_iff_contDiffOn.mp hg_md
  have hh_cd : ContDiffOn ℝ 1 h W :=
    ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (Module.finrank ℝ (PseudoEuclid l p) - (l + p - 1)) ↦ ℝ)
      i₀).contDiff.contDiffOn.comp hg_cd (fun _ _ ↦ Set.mem_univ _))
  have ha_sub_ne : a - closestPoint X a ≠ 0 := fun h0 ↦ by
    have : a - closestPoint X a ∈ submanifoldTangentSubspace 𝓘(ℝ, PseudoEuclid l p) Γ a := by
      rw [h0]; exact Submodule.zero_mem _
    exact htransv this
  have hev_z_VX : ∀ᶠ k : ℕ in atTop, closestPoint X (x k) ∈ VX :=
    hz_lim.eventually (hVX_open.mem_nhds hm_VX)
  have hev_x_ρ : ∀ᶠ k : ℕ in atTop, x k ∈ Metric.ball a ρ ∧ y k ∈ Metric.ball a ρ :=
    (hx_lim.eventually (Metric.ball_mem_nhds a hρ)).and
      (hy_lim.eventually (Metric.ball_mem_nhds a hρ))
  have hev_sub_ne : ∀ᶠ k : ℕ in atTop, x k - closestPoint X (x k) ≠ 0 := by
    have hdiff_lim :
        Tendsto (fun k ↦ x k - closestPoint X (x k)) atTop (𝓝 (a - closestPoint X a)) :=
      hx_lim.sub hz_lim
    exact hdiff_lim.eventually (isOpen_ne.mem_nhds ha_sub_ne)
  have hstep_w : ∀ᶠ k : ℕ in atTop, ∃ w ∈ Metric.ball a (1 / ((k : ℝ) + 1)),
      fderiv ℝ h w (x k - closestPoint X (x k)) = 0 := by
    filter_upwards [hev_z_VX, hev_x_ρ, hev_sub_ne] with k hkVX ⟨hkxρ, hkyρ⟩ hkx_ne
    let zk := closestPoint X (x k)
    have hzk_mem_x : zk ∈ closestPoints X (x k) :=
      closestPoint_mem (nonempty_closestPoints_of_isPseudoLipschitz hXclosed hXne hXL hL (x k))
    have hzk_mem_y : zk ∈ closestPoints X (y k) := by
      change closestPoint X (x k) ∈ closestPoints X (y k)
      rw [hcp_eq k]
      exact closestPoint_mem
        (nonempty_closestPoints_of_isPseudoLipschitz hXclosed hXne hXL hL (y k))
    have hzk_reg : zk ∈ regSet 1 (l + p - 1) X :=
      mem_regSet_iff.mpr ⟨closestPoints_subset X (x k) hzk_mem_x, VX, hVX_open, hkVX, hsub_X⟩
    let T : Submodule ℝ (PseudoEuclid l p) := tangentSubspace X zk
    have hfin_T : Module.finrank ℝ T = l + p - 1 :=
      finrank_tangentSubspace_of_mem_regSet hzk_reg
    have hfin_orth : Module.finrank ℝ Tᗮ = 1 := by
      have hadd := T.finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace_fin, hfin_T] at hadd
      omega
    have hsig_mem : ∀ z : PseudoEuclid l p,
        zk ∈ closestPoints X z → sigOp l p (z - zk) ∈ Tᗮ := fun z hz_cp ↦ by
      rw [Submodule.mem_orthogonal]
      intro v hv
      have hnorm : z - zk ∈ pseudoNormalCone X zk :=
        normalSet_sub_subset_pseudoNormalCone X zk ⟨z, mem_normalSet_iff.mpr hz_cp, rfl⟩
      have hpos := mem_pseudoNormalCone_iff.mp hnorm v
        (mem_posTangentConeAt_of_mem_tangentSubspace hzk_reg hv)
      have hneg := mem_pseudoNormalCone_iff.mp hnorm (-v)
        (mem_posTangentConeAt_of_mem_tangentSubspace hzk_reg (T.neg_mem hv))
      rw [pseudoInner_neg_right] at hneg
      have hp0 : pseudoInner l p (z - zk) v = 0 := le_antisymm hpos (neg_nonpos.mp hneg)
      rw [pseudoInner_comm, pseudoInner_def] at hp0
      exact hp0
    have hx_orth : sigOp l p (x k - zk) ∈ Tᗮ := hsig_mem (x k) hzk_mem_x
    have hy_orth : sigOp l p (y k - zk) ∈ Tᗮ := hsig_mem (y k) hzk_mem_y
    have hsig_ne : (⟨sigOp l p (x k - zk), hx_orth⟩ : Tᗮ) ≠ 0 := by
      intro h0
      apply hkx_ne
      exact (sigOp l p).injective (by simpa using congrArg Subtype.val h0)
    have hspan_top : Submodule.span ℝ {(⟨sigOp l p (x k - zk), hx_orth⟩ : Tᗮ)} = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_singleton hsig_ne, hfin_orth])
    have hy_span : (⟨sigOp l p (y k - zk), hy_orth⟩ : Tᗮ) ∈
        Submodule.span ℝ {(⟨sigOp l p (x k - zk), hx_orth⟩ : Tᗮ)} :=
      hspan_top ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy_span
    have hsig_eq : sigOp l p (y k - zk) = c • sigOp l p (x k - zk) :=
      (congrArg Subtype.val hc).symm
    have hyz_eq : y k - zk = c • (x k - zk) := by
      apply (sigOp l p).injective
      rw [hsig_eq, map_smul]
    have hyx_eq : y k - x k = (c - 1) • (x k - zk) := by
      calc y k - x k
          = (y k - zk) - (x k - zk) := by abel
        _ = c • (x k - zk) - (x k - zk) := by rw [hyz_eq]
        _ = (c - 1) • (x k - zk) := by rw [sub_smul, one_smul]
    have hc1_ne : c - 1 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul] at hyx_eq
      exact hxy_ne k (sub_eq_zero.mp hyx_eq).symm
    let γ : ℝ → PseudoEuclid l p := fun t ↦ x k + t • (y k - x k)
    have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball a ρ := fun t ht ↦ by
      have hγ_eq : γ t = (1 - t) • x k + t • y k := by
        dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [hγ_eq]
      exact (convex_ball a ρ) hkxρ hkyρ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hγ_ball_k : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball a (1 / ((k : ℝ) + 1)) :=
      fun t ht ↦ by
        have hγ_eq : γ t = (1 - t) • x k + t • y k := by
          dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [hγ_eq]
        exact (convex_ball a (1 / ((k : ℝ) + 1))) (hx_ball k).1 (hy_ball k).1
          (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hh_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ h (γ t) := fun t ht ↦
      (hh_cd.differentiableOn (by decide) (γ t) (hball_ρ (hγ_ball t ht)).1).differentiableAt
        (hW_open.mem_nhds (hball_ρ (hγ_ball t ht)).1)
    have hcomp_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ h (γ s)) (fderiv ℝ h (γ t) (y k - x k)) t := fun t ht ↦ by
      have hline : HasDerivAt γ (y k - x k) t := by
        simpa [γ] using ((hasDerivAt_id t).smul_const (y k - x k)).const_add (x k)
      exact (hh_diff t ht).hasFDerivAt.comp_hasDerivAt t hline
    have h0_eq : h (γ 0) = 0 := by
      have hx_mem : x k ∈ (Γ ∩ UΓ) ∩ W := ⟨⟨(hx_ball k).2, (hball_ρ hkxρ).2⟩, (hball_ρ hkxρ).1⟩
      rw [hZU] at hx_mem
      simp [γ, h, hx_mem.2]
    have h1_eq : h (γ 1) = 0 := by
      have hy_mem : y k ∈ (Γ ∩ UΓ) ∩ W := ⟨⟨(hy_ball k).2, (hball_ρ hkyρ).2⟩, (hball_ρ hkyρ).1⟩
      rw [hZU] at hy_mem
      have hγ1 : γ 1 = y k := by dsimp [γ]; simp
      simp [hγ1, h, hy_mem.2]
    obtain ⟨tk, htk_Ioo, htk_deriv⟩ := exists_hasDerivAt_eq_zero zero_lt_one
      (fun t ht ↦ (hcomp_deriv t ht).continuousAt.continuousWithinAt)
      (h0_eq.trans h1_eq.symm)
      (fun t ht ↦ hcomp_deriv t (Set.Ioo_subset_Icc_self ht))
    refine ⟨γ tk, hγ_ball_k tk (Set.Ioo_subset_Icc_self htk_Ioo), ?_⟩
    rw [hyx_eq, map_smul, smul_eq_mul] at htk_deriv
    exact (mul_eq_zero.mp htk_deriv).resolve_left hc1_ne
  obtain ⟨N, hN⟩ := eventually_atTop.mp hstep_w
  let w : ℕ → PseudoEuclid l p := fun k ↦
    if hk : N ≤ k then (hN k hk).choose else a
  have hw_lim : Tendsto w atTop (𝓝 a) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨max N M, fun k hk ↦ ?_⟩
    have hkN : N ≤ k := (le_max_left N M).trans hk
    have hkM : M ≤ k := (le_max_right N M).trans hk
    dsimp [w]
    rw [dite_eq_left hkN]
    exact (Metric.mem_ball.mp (hN k hkN).choose_spec.1).trans_le
      ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hkM 1 : (M : ℝ) + 1 ≤ k + 1)).trans hM.le)
  have hfderiv_cont : ContinuousAt (fderiv ℝ h) a := by
    have hcontWithin := hh_cd.continuousOn_fderivWithin hW_open.uniqueDiffOn le_rfl
    have heq : fderivWithin ℝ h W =ᶠ[𝓝 a] fderiv ℝ h :=
      Filter.eventually_of_mem (hW_open.mem_nhds haW) fun z hz ↦ fderivWithin_of_isOpen hW_open hz
    exact ((hcontWithin a haW).continuousAt (hW_open.mem_nhds haW)).congr heq
  have heval_lim :
      Tendsto (fun k ↦ fderiv ℝ h (w k) (x k - closestPoint X (x k))) atTop
        (𝓝 (fderiv ℝ h a (a - closestPoint X a))) := by
    have hpair : Tendsto (fun k ↦ (fderiv ℝ h (w k), x k - closestPoint X (x k))) atTop
        (𝓝 (fderiv ℝ h a, a - closestPoint X a)) :=
      (hfderiv_cont.tendsto.comp hw_lim).prodMk_nhds (hx_lim.sub hz_lim)
    exact (isBoundedBilinearMap_apply.continuous.tendsto _).comp hpair
  have heval_zero : ∀ᶠ k : ℕ in atTop, fderiv ℝ h (w k) (x k - closestPoint X (x k)) = 0 :=
    (eventually_ge_atTop N).mono fun k hkN ↦ by
      dsimp [w]
      rw [dite_eq_left hkN]
      exact (hN k hkN).choose_spec.2
  have hh_a0 : fderiv ℝ h a (a - closestPoint X a) = 0 :=
    tendsto_nhds_unique heval_lim (tendsto_const_nhds.congr' (heval_zero.mono fun _ h0 ↦ h0.symm))
  have hg_diff_a : DifferentiableAt ℝ g a :=
    (hg_cd.differentiableOn (by decide) a haW).differentiableAt (hW_open.mem_nhds haW)
  have hh_deriv_eq : fderiv ℝ h a =
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (Module.finrank ℝ (PseudoEuclid l p) - (l + p - 1)) ↦ ℝ)
        i₀).comp (fderiv ℝ g a) :=
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (Module.finrank ℝ (PseudoEuclid l p) - (l + p - 1)) ↦ ℝ)
      i₀).hasFDerivAt.comp a hg_diff_a.hasFDerivAt |>.fderiv
  have hv_ker :
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) a).symm (a - closestPoint X a) ∈
        LinearMap.ker (mfderiv 𝓘(ℝ, PseudoEuclid l p)
          𝓘(ℝ, Fin (Module.finrank ℝ (PseudoEuclid l p) - (l + p - 1)) → ℝ)
          g a).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g a)).injective
    rw [map_zero]
    change mvfderiv 𝓘(ℝ, PseudoEuclid l p) g a
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) a).symm (a - closestPoint X a)) = 0
    rw [TauCeti.mvfderiv_eq_fderiv_apply, NormedSpace.fromTangentSpace_symm_apply]
    funext j
    have hdim1 : Module.finrank ℝ (PseudoEuclid l p) - (l + p - 1) = 1 := by
      rw [finrank_euclideanSpace_fin]; omega
    have hj : j = i₀ := Fin.ext (by have := j.isLt; omega)
    rw [hj]
    have hproj := congrArg (fun L ↦ L (a - closestPoint X a)) hh_deriv_eq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at hproj
    exact hproj.symm.trans hh_a0
  rw [hker_g, Manifold.submanifoldTangentSubspace_inter_isOpen hUΓ_open ha_UΓ] at hv_ker
  change a - closestPoint X a ∈ submanifoldTangentSubspace 𝓘(ℝ, PseudoEuclid l p) Γ a at hv_ker
  exact htransv hv_ker

/-- Repaired Theorem 6.3 (`main.tex:381-386`): for a nonempty closed $L$-pseudo-Lipschitz set
$X \subset \mathbb{R}_{(l,p)}$ ($L < 1$), $a \notin \overline{M_X}$ with
$m(a) \in Reg_1^{l+p-1} X$, and a $C^1$ hypersurface $\Gamma$ ($a \in Reg_1^{l+p-1} \Gamma$)
transversal to $\mathbb{R}(a - m(a))$, `closestPoint X` restricts on
$S = B(a, r) \cap \Gamma$ to a homeomorphism $S \simeq_t m(S)$ onto an open subset of $X$ and of
$Reg_1^{l+p-1} X$. -/
theorem homeomorph_closestPoint_of_hypersurface {l p : ℕ} {L : ℝ}
    {X Γ : Set (PseudoEuclid l p)} {a : PseudoEuclid l p}
    (hn : 1 ≤ l + p) (hXclosed : IsClosed X) (hXne : X.Nonempty)
    (hXL : IsPseudoLipschitz L X) (hL : L < 1) (ha : a ∉ closure (medialAxis X))
    (hm : closestPoint X a ∈ regSet 1 (l + p - 1) X)
    (hΓ : a ∈ regSet 1 (l + p - 1) Γ)
    (htransv : a - closestPoint X a ∉
      submanifoldTangentSubspace 𝓘(ℝ, PseudoEuclid l p) Γ a) :
    ∃ r > 0, let S := Metric.ball a r ∩ Γ
      closestPoint X '' S ⊆ regSet 1 (l + p - 1) X ∧
      IsOpen (Subtype.val ⁻¹' (closestPoint X '' S) : Set X) ∧
      IsOpen (Subtype.val ⁻¹' (closestPoint X '' S) : Set (regSet 1 (l + p - 1) X)) ∧
      ∃ e : S ≃ₜ (closestPoint X '' S),
        ∀ x : S, (e x : PseudoEuclid l p) = closestPoint X x := by
  let d := l + p - 1
  let codim := Module.finrank ℝ (PseudoEuclid l p) - d
  obtain ⟨r₀, hr₀, hinj₀⟩ :=
    injOn_closestPoint_nhds_Γ hn hXclosed hXne hXL hL ha hm hΓ htransv
  obtain ⟨haΓ, UΓ, hUΓ_open, ha_UΓ, hsub_Γ⟩ := mem_regSet_iff.mp hΓ
  obtain ⟨_, hchartsΓ⟩ :=
    (Manifold.isEmbeddedSubmanifold_def 𝓘(ℝ, PseudoEuclid l p) 1 d (Γ ∩ UΓ)).mp hsub_Γ
  obtain ⟨eΓ, ha_srcΓ, hsliceΓ, -, -⟩ := hchartsΓ a ⟨haΓ, ha_UΓ⟩
  obtain ⟨hmX, UX, hUX_open, hm_UX, hsub_X⟩ := mem_regSet_iff.mp hm
  obtain ⟨_, hchartsX⟩ :=
    (Manifold.isEmbeddedSubmanifold_def 𝓘(ℝ, PseudoEuclid l p) 1 d (X ∩ UX)).mp hsub_X
  obtain ⟨eX, hm_srcX, hsliceX, -, -⟩ := hchartsX (closestPoint X a) ⟨hmX, hm_UX⟩
  have ha_not_M : a ∉ medialAxis X := fun hM ↦ ha (subset_closure hM)
  have hcont_m : ContinuousAt (closestPoint X) a :=
    continuousAt_closestPoint_of_notMem_medialAxis hXclosed hXne hXL hL ha_not_M
  let V_dom : Set (PseudoEuclid l p) :=
    Metric.ball a r₀ ∩ (eΓ.source ∩ UΓ) ∩ (closure (medialAxis X))ᶜ ∩
      closestPoint X ⁻¹' (eX.source ∩ UX)
  have hV_nhds : V_dom ∈ 𝓝 a := by
    refine inter_mem (inter_mem (inter_mem (Metric.ball_mem_nhds a hr₀)
      ((eΓ.open_source.inter hUΓ_open).mem_nhds ⟨ha_srcΓ, ha_UΓ⟩))
      (isClosed_closure.isOpen_compl.mem_nhds ha)) ?_
    exact hcont_m ((eX.open_source.inter hUX_open).mem_nhds ⟨hm_srcX, hm_UX⟩)
  obtain ⟨r, hr, hball_V⟩ := Metric.mem_nhds_iff.mp hV_nhds
  refine ⟨r, hr, ?_⟩
  let S : Set (PseudoEuclid l p) := Metric.ball a r ∩ Γ
  have hS_V : ∀ x ∈ S, x ∈ V_dom := fun x hx ↦ hball_V hx.1
  have hS_inj : InjOn (closestPoint X) S :=
    hinj₀.mono (Set.inter_subset_inter_left Γ fun x hx ↦ (hball_V hx).1.1.1)
  have hS_reg : closestPoint X '' S ⊆ regSet 1 d X := by
    rintro _ ⟨x, hx, rfl⟩
    have hxV := hS_V x hx
    have hcp_mem : closestPoint X x ∈ closestPoints X x :=
      closestPoint_mem (nonempty_closestPoints_of_isPseudoLipschitz hXclosed hXne hXL hL x)
    exact mem_regSet_iff.mpr
      ⟨closestPoints_subset X x hcp_mem, UX, hUX_open, hxV.2.2, hsub_X⟩
  let ι : (Fin d → ℝ) → (Fin d → ℝ) × (Fin codim → ℝ) := fun t ↦ (t, 0)
  have hι_cont : Continuous ι := continuous_id.prodMk continuous_const
  let TΓ : Set (Fin d → ℝ) :=
    (ι ⁻¹' eΓ.target) ∩ ((eΓ.symm ∘ ι) ⁻¹' Metric.ball a r)
  have hTΓ_open : IsOpen TΓ := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (eΓ.open_target.preimage hι_cont)
      (Metric.isOpen_ball)
    exact eΓ.continuousOn_symm.comp hι_cont.continuousOn fun t ht ↦ ht
  have hTΓ_mem_S : ∀ t ∈ TΓ, eΓ.symm (ι t) ∈ S := fun t ht ↦ by
    have hsrc : eΓ.symm (ι t) ∈ eΓ.source := eΓ.map_target ht.1
    have hsnd : (eΓ (eΓ.symm (ι t))).2 = 0 := by
      have h := congrArg Prod.snd (eΓ.right_inv ht.1)
      simpa [ι] using h
    have hΓU := (hsliceΓ.mem_iff hsrc).mpr (by
      simp only [mem_prod, mem_univ, mem_singleton_iff, true_and]; exact hsnd)
    exact ⟨ht.2, hΓU.1⟩
  have hS_mem_TΓ : ∀ x ∈ S, (eΓ x).1 ∈ TΓ := fun x hx ↦ by
    have hxV := hS_V x hx
    have hx_src := hxV.1.1.2.1
    have hx_snd : (eΓ x).2 = 0 := by
      simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
        (hsliceΓ.mem_iff hx_src).mp ⟨hx.2, hxV.1.1.2.2⟩
    have hpair : ι (eΓ x).1 = eΓ x := by ext i <;> simp [ι, hx_snd]
    have htgt : ι (eΓ x).1 ∈ eΓ.target := hpair ▸ eΓ.map_source hx_src
    have hsymm : eΓ.symm (ι (eΓ x).1) = x := by rw [hpair]; exact eΓ.left_inv hx_src
    exact ⟨htgt, by change eΓ.symm (ι (eΓ x).1) ∈ Metric.ball a r; rw [hsymm]; exact hx.1⟩
  let f : (Fin d → ℝ) → (Fin d → ℝ) := fun t ↦ (eX (closestPoint X (eΓ.symm (ι t)))).1
  have hf_cont : ContinuousOn f TΓ := by
    have h1 : ContinuousOn (fun t ↦ eΓ.symm (ι t)) TΓ :=
      eΓ.continuousOn_symm.comp hι_cont.continuousOn fun _ ht ↦ ht.1
    have h2 : ContinuousOn (closestPoint X) (Metric.ball a r) := fun x hx ↦
      (continuousAt_closestPoint_of_notMem_medialAxis hXclosed hXne hXL hL
        fun hM ↦ (hball_V hx).1.2 (subset_closure hM)).continuousWithinAt
    have h3 : ContinuousOn (fun t ↦ closestPoint X (eΓ.symm (ι t))) TΓ :=
      h2.comp h1 fun _ ht ↦ ht.2
    have h4 : ContinuousOn (fun z ↦ (eX z).1) eX.source :=
      continuous_fst.comp_continuousOn eX.continuousOn
    exact h4.comp h3 fun t ht ↦ (hS_V _ (hTΓ_mem_S t ht)).2.1
  have hf_inj : InjOn f TΓ := fun t₁ ht₁ t₂ ht₂ hfeq ↦ by
    have hx₁ : eΓ.symm (ι t₁) ∈ S := hTΓ_mem_S t₁ ht₁
    have hx₂ : eΓ.symm (ι t₂) ∈ S := hTΓ_mem_S t₂ ht₂
    have hz₁_src : closestPoint X (eΓ.symm (ι t₁)) ∈ eX.source := (hS_V _ hx₁).2.1
    have hz₂_src : closestPoint X (eΓ.symm (ι t₂)) ∈ eX.source := (hS_V _ hx₂).2.1
    have hz₁_UX : closestPoint X (eΓ.symm (ι t₁)) ∈ X ∩ UX :=
      ⟨closestPoints_subset X _ (closestPoint_mem
        (nonempty_closestPoints_of_isPseudoLipschitz hXclosed hXne hXL hL _)), (hS_V _ hx₁).2.2⟩
    have hz₂_UX : closestPoint X (eΓ.symm (ι t₂)) ∈ X ∩ UX :=
      ⟨closestPoints_subset X _ (closestPoint_mem
        (nonempty_closestPoints_of_isPseudoLipschitz hXclosed hXne hXL hL _)), (hS_V _ hx₂).2.2⟩
    have hsnd₁ : (eX (closestPoint X (eΓ.symm (ι t₁)))).2 = 0 := by
      simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
        (hsliceX.mem_iff hz₁_src).mp hz₁_UX
    have hsnd₂ : (eX (closestPoint X (eΓ.symm (ι t₂)))).2 = 0 := by
      simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
        (hsliceX.mem_iff hz₂_src).mp hz₂_UX
    have heX_eq : eX (closestPoint X (eΓ.symm (ι t₁))) = eX (closestPoint X (eΓ.symm (ι t₂))) :=
      Prod.ext hfeq (hsnd₁.trans hsnd₂.symm)
    have hcp_eq := eX.injOn hz₁_src hz₂_src heX_eq
    have hx_eq := hS_inj hx₁ hx₂ hcp_eq
    have hι_eq := eΓ.symm.injOn (eΓ.symm_source ▸ ht₁.1) (eΓ.symm_source ▸ ht₂.1) hx_eq
    simpa [ι] using congrArg Prod.fst hι_eq
  have h_openEmb : IsOpenEmbedding (TΓ.domRestrict f) :=
    hTΓ_open.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn
      (E := Fin d → ℝ) (F := Fin d → ℝ) hf_cont hf_inj rfl
  have hf_open : IsOpen (f '' TΓ) := by
    rw [← Set.range_domRestrict]
    exact h_openEmb.isOpen_range
  let ψ : TΓ ≃ₜ (f '' TΓ) :=
    (h_openEmb.toIsEmbedding.toHomeomorph).trans
      (Homeomorph.setCongr (Set.range_domRestrict f TΓ))
  have hm_open_X : IsOpen (Subtype.val ⁻¹' (closestPoint X '' S) : Set X) := by
    let W_X : Set X :=
      (Subtype.val ⁻¹' eX.source ∩
        (fun z : X ↦ (eX (z : PseudoEuclid l p)).1) ⁻¹' (f '' TΓ)) ∩
        (Subtype.val ⁻¹' UX)
    have hWX_open : IsOpen W_X := by
      have hsrc_open : IsOpen (Subtype.val ⁻¹' eX.source : Set X) :=
        eX.open_source.preimage continuous_subtype_val
      have hUX_sub_open : IsOpen (Subtype.val ⁻¹' UX : Set X) :=
        hUX_open.preimage continuous_subtype_val
      have hcont_fst : ContinuousOn (fun z : X ↦ (eX (z : PseudoEuclid l p)).1)
          (Subtype.val ⁻¹' eX.source) :=
        (continuous_fst.comp_continuousOn eX.continuousOn).comp
          continuous_subtype_val.continuousOn (fun _ hz ↦ hz)
      exact (hcont_fst.isOpen_inter_preimage hsrc_open hf_open).inter hUX_sub_open
    have hWX_eq : Subtype.val ⁻¹' (closestPoint X '' S) = W_X := by
      ext z
      simp only [W_X, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, hzx⟩
        have hxV := hS_V x hx
        refine ⟨⟨hzx ▸ hxV.2.1, ?_⟩, hzx ▸ hxV.2.2⟩
        refine ⟨(eΓ x).1, hS_mem_TΓ x hx, ?_⟩
        have hx_src := hxV.1.1.2.1
        have hx_snd : (eΓ x).2 = 0 := by
          simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
            (hsliceΓ.mem_iff hx_src).mp ⟨hx.2, hxV.1.1.2.2⟩
        have hpair : ι (eΓ x).1 = eΓ x := by ext i <;> simp [ι, hx_snd]
        dsimp [f]
        rw [hpair, eΓ.left_inv hx_src, hzx]
      · rintro ⟨⟨hz_src, t, ht, hft⟩, hz_UX⟩
        let x := eΓ.symm (ι t)
        have hxS : x ∈ S := hTΓ_mem_S t ht
        have hw_src : closestPoint X x ∈ eX.source := (hS_V x hxS).2.1
        have hw_UX : closestPoint X x ∈ X ∩ UX :=
          ⟨closestPoints_subset X x (closestPoint_mem
            (nonempty_closestPoints_of_isPseudoLipschitz hXclosed hXne hXL hL x)),
            (hS_V x hxS).2.2⟩
        have hzsnd : (eX (z : PseudoEuclid l p)).2 = 0 := by
          simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
            (hsliceX.mem_iff hz_src).mp ⟨z.2, hz_UX⟩
        have hwsnd : (eX (closestPoint X x)).2 = 0 := by
          simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
            (hsliceX.mem_iff hw_src).mp hw_UX
        have heX_eq : eX (z : PseudoEuclid l p) = eX (closestPoint X x) :=
          Prod.ext hft.symm (hzsnd.trans hwsnd.symm)
        exact ⟨x, hxS, (eX.injOn hz_src hw_src heX_eq).symm⟩
    rw [hWX_eq]
    exact hWX_open
  have hm_open_reg : IsOpen (Subtype.val ⁻¹' (closestPoint X '' S) : Set (regSet 1 d X)) := by
    have hincl : Continuous (fun z : regSet 1 d X ↦ (⟨z.1, regSet_subset 1 d X z.2⟩ : X)) :=
      continuous_subtype_val.subtype_mk _
    exact hm_open_X.preimage hincl
  let φ : S ≃ₜ TΓ :=
    { toFun := fun x ↦ ⟨(eΓ x.1).1, hS_mem_TΓ x.1 x.2⟩
      invFun := fun t ↦ ⟨eΓ.symm (ι t.1), hTΓ_mem_S t.1 t.2⟩
      left_inv := fun x ↦ Subtype.ext (by
        have hxV := hS_V x.1 x.2
        have hx_src := hxV.1.1.2.1
        have hx_snd : (eΓ x.1).2 = 0 := by
          simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
            (hsliceΓ.mem_iff hx_src).mp ⟨x.2.2, hxV.1.1.2.2⟩
        have hpair : ι (eΓ x.1).1 = eΓ x.1 := by ext i <;> simp [ι, hx_snd]
        dsimp; rw [hpair]; exact eΓ.left_inv hx_src)
      right_inv := fun t ↦ Subtype.ext (by
        have h := congrArg Prod.fst (eΓ.right_inv t.2.1)
        simpa [ι] using h)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_fst.comp_continuousOn eΓ.continuousOn).comp_continuous
          continuous_subtype_val fun x ↦ (hS_V x.1 x.2).1.1.2.1
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact eΓ.continuousOn_symm.comp_continuous (hι_cont.comp continuous_subtype_val)
          fun t ↦ t.2.1 }
  have hfT_tgt : ∀ y : (f '' TΓ), (y.1, (0 : Fin codim → ℝ)) ∈ eX.target := fun y ↦ by
    obtain ⟨t, ht, hft⟩ := y.2
    have hxS := hTΓ_mem_S t ht
    have hw_src : closestPoint X (eΓ.symm (ι t)) ∈ eX.source := (hS_V _ hxS).2.1
    have hw_UX : closestPoint X (eΓ.symm (ι t)) ∈ X ∩ UX :=
      ⟨closestPoints_subset X _ (closestPoint_mem
        (nonempty_closestPoints_of_isPseudoLipschitz hXclosed hXne hXL hL _)),
        (hS_V _ hxS).2.2⟩
    have hsnd : (eX (closestPoint X (eΓ.symm (ι t)))).2 = 0 := by
      simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
        (hsliceX.mem_iff hw_src).mp hw_UX
    have hpair : (y.1, (0 : Fin codim → ℝ)) = eX (closestPoint X (eΓ.symm (ι t))) :=
      Prod.ext hft.symm hsnd.symm
    rw [hpair]
    exact eX.map_source hw_src
  have hfT_mem : ∀ y : (f '' TΓ), eX.symm (y.1, (0 : Fin codim → ℝ)) ∈ closestPoint X '' S :=
    fun y ↦ by
      obtain ⟨t, ht, hft⟩ := y.2
      have hxS := hTΓ_mem_S t ht
      have hw_src : closestPoint X (eΓ.symm (ι t)) ∈ eX.source := (hS_V _ hxS).2.1
      have hw_UX : closestPoint X (eΓ.symm (ι t)) ∈ X ∩ UX :=
        ⟨closestPoints_subset X _ (closestPoint_mem
          (nonempty_closestPoints_of_isPseudoLipschitz hXclosed hXne hXL hL _)),
          (hS_V _ hxS).2.2⟩
      have hsnd : (eX (closestPoint X (eΓ.symm (ι t)))).2 = 0 := by
        simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
          (hsliceX.mem_iff hw_src).mp hw_UX
      have hpair : (y.1, (0 : Fin codim → ℝ)) = eX (closestPoint X (eΓ.symm (ι t))) :=
        Prod.ext hft.symm hsnd.symm
      rw [hpair, eX.left_inv hw_src]
      exact ⟨_, hxS, rfl⟩
  have hmS_src : ∀ z : closestPoint X '' S, (z : PseudoEuclid l p) ∈ eX.source := fun z ↦ by
    obtain ⟨x, hx, hzx⟩ := z.2
    exact hzx ▸ (hS_V x hx).2.1
  have hmS_mem : ∀ z : closestPoint X '' S, (eX (z : PseudoEuclid l p)).1 ∈ f '' TΓ := fun z ↦ by
    obtain ⟨x, hx, hzx⟩ := z.2
    refine ⟨(eΓ x).1, hS_mem_TΓ x hx, ?_⟩
    have hx_src := (hS_V x hx).1.1.2.1
    have hx_snd : (eΓ x).2 = 0 := by
      simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
        (hsliceΓ.mem_iff hx_src).mp ⟨hx.2, (hS_V x hx).1.1.2.2⟩
    have hpair : ι (eΓ x).1 = eΓ x := by ext i <;> simp [ι, hx_snd]
    dsimp [f]
    rw [hpair, eΓ.left_inv hx_src, hzx]
  let χ : (f '' TΓ) ≃ₜ (closestPoint X '' S) :=
    { toFun := fun y ↦ ⟨eX.symm (y.1, 0), hfT_mem y⟩
      invFun := fun z ↦ ⟨(eX z.1).1, hmS_mem z⟩
      left_inv := fun y ↦ Subtype.ext (by
        have h := congrArg Prod.fst (eX.right_inv (hfT_tgt y))
        simpa using h)
      right_inv := fun z ↦ Subtype.ext (by
        obtain ⟨x, hx, hzx⟩ := z.2
        have hz_src := hmS_src z
        have hz_UX : (z : PseudoEuclid l p) ∈ X ∩ UX :=
          ⟨hzx ▸ closestPoints_subset X x (closestPoint_mem
            (nonempty_closestPoints_of_isPseudoLipschitz hXclosed hXne hXL hL x)),
            hzx ▸ (hS_V x hx).2.2⟩
        have hsnd : (eX (z : PseudoEuclid l p)).2 = 0 := by
          simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
            (hsliceX.mem_iff hz_src).mp hz_UX
        have hpair : ((eX (z : PseudoEuclid l p)).1, (0 : Fin codim → ℝ)) =
            eX (z : PseudoEuclid l p) := by ext i <;> simp [hsnd]
        dsimp; rw [hpair]; exact eX.left_inv hz_src)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact eX.continuousOn_symm.comp_continuous
          (continuous_subtype_val.prodMk continuous_const) hfT_tgt
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_fst.comp_continuousOn eX.continuousOn).comp_continuous
          continuous_subtype_val hmS_src }
  refine ⟨hS_reg, hm_open_X, hm_open_reg, φ.trans (ψ.trans χ), fun x ↦ ?_⟩
  have hxV := hS_V x.1 x.2
  have hx_src := hxV.1.1.2.1
  have hx_snd : (eΓ x.1).2 = 0 := by
    simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
      (hsliceΓ.mem_iff hx_src).mp ⟨x.2.2, hxV.1.1.2.2⟩
  have hpairΓ : ι (eΓ x.1).1 = eΓ x.1 := by ext i <;> simp [ι, hx_snd]
  have hψφ : (ψ (φ x)).1 = (eX (closestPoint X x.1)).1 := by
    change f (eΓ x.1).1 = (eX (closestPoint X x.1)).1
    dsimp [f]
    rw [hpairΓ, eΓ.left_inv hx_src]
  have hw_src := hxV.2.1
  have hw_UX : closestPoint X x.1 ∈ X ∩ UX :=
    ⟨closestPoints_subset X x.1 (closestPoint_mem
      (nonempty_closestPoints_of_isPseudoLipschitz hXclosed hXne hXL hL x.1)), hxV.2.2⟩
  have hw_snd : (eX (closestPoint X x.1)).2 = 0 := by
    simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using
      (hsliceX.mem_iff hw_src).mp hw_UX
  have hpairX : ((ψ (φ x)).1, (0 : Fin codim → ℝ)) = eX (closestPoint X x.1) :=
    Prod.ext hψφ hw_snd.symm
  change eX.symm ((ψ (φ x)).1, 0) = closestPoint X x.1
  rw [hpairX]
  exact eX.left_inv hw_src

end HypersurfaceHomeomorphism

/-! ### Remark 6.4: Transversal Sphere Case (`L389-391`) -/

section SphereRemark

/-- Remark 6.4 (`main.tex:389-391`): when $a \notin X$, Theorem 6.3 applies in particular to the
Euclidean sphere $\Gamma = \mathbb{S}(m(a), \|a - m(a)\|)$. -/
theorem remark_sphere_transversal_hypersurface {l p : ℕ} {L : ℝ}
    {X : Set (PseudoEuclid l p)} {a : PseudoEuclid l p}
    (hn : 1 ≤ l + p) (hXclosed : IsClosed X) (hXne : X.Nonempty)
    (hXL : IsPseudoLipschitz L X) (hL : L < 1) (ha : a ∉ closure (medialAxis X))
    (haX : a ∉ X) (hm : closestPoint X a ∈ regSet 1 (l + p - 1) X) :
    let Γ := Metric.sphere (closestPoint X a) ‖a - closestPoint X a‖
    a ∈ regSet 1 (l + p - 1) Γ ∧
    a - closestPoint X a ∉ submanifoldTangentSubspace 𝓘(ℝ, PseudoEuclid l p) Γ a ∧
    ∃ r > 0, let S := Metric.ball a r ∩ Γ
      closestPoint X '' S ⊆ regSet 1 (l + p - 1) X ∧
      IsOpen (Subtype.val ⁻¹' (closestPoint X '' S) : Set X) ∧
      IsOpen (Subtype.val ⁻¹' (closestPoint X '' S) : Set (regSet 1 (l + p - 1) X)) ∧
      ∃ e : S ≃ₜ (closestPoint X '' S),
        ∀ x : S, (e x : PseudoEuclid l p) = closestPoint X x := by
  let m₀ := closestPoint X a
  let R := ‖a - m₀‖
  let Γ := Metric.sphere m₀ R
  have hm₀_mem : m₀ ∈ X := closestPoints_subset X a
    (closestPoint_mem (nonempty_closestPoints_of_isPseudoLipschitz hXclosed hXne hXL hL a))
  have hsub_ne : a - m₀ ≠ 0 := sub_ne_zero.mpr (fun h ↦ haX (h ▸ hm₀_mem))
  have hR_pos : 0 < R := norm_pos_iff.mpr hsub_ne
  let f : PseudoEuclid l p → ℝ := fun x ↦ ‖x - m₀‖ ^ 2 - R ^ 2
  have hf_pre : Γ = f ⁻¹' {0} := by
    ext x
    simp only [Γ, Metric.mem_sphere, dist_eq_norm, Set.mem_preimage, Set.mem_singleton_iff, f,
      sub_eq_zero]
    exact ⟨fun h ↦ by rw [h], fun h ↦ by
      nlinarith [norm_nonneg (x - m₀), hR_pos]⟩
  have hf_fderiv : ∀ x, HasFDerivAt f ((2 : ℝ) • innerSL ℝ (x - m₀)) x := fun x ↦ by
    have h1 := ((hasFDerivAt_id x).sub_const m₀).norm_sq.sub_const (R ^ 2)
    refine h1.congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
  have hf_cd : ContMDiff 𝓘(ℝ, PseudoEuclid l p) 𝓘(ℝ) 1 f := by
    rw [contMDiff_iff_contDiff]
    have hnormsq : ContDiff ℝ 1 (fun x : PseudoEuclid l p ↦ ‖x - m₀‖ ^ 2) := by
      have heq : (fun x : PseudoEuclid l p ↦ ‖x - m₀‖ ^ 2) = fun x ↦ ⟪x - m₀, x - m₀⟫_ℝ :=
        funext fun x ↦ (real_inner_self_eq_norm_sq _).symm
      rw [heq]
      exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
    exact hnormsq.sub contDiff_const
  have hreg : TauCeti.IsRegularValue 𝓘(ℝ, PseudoEuclid l p) 𝓘(ℝ) f 0 := by
    rw [TauCeti.isRegularValue_iff]
    intro x hx
    rw [TauCeti.isRegularPoint_iff_surjective_fderiv, (hf_fderiv x).fderiv]
    have hx_norm : ‖x - m₀‖ ^ 2 = R ^ 2 := sub_eq_zero.mp hx
    intro c
    refine ⟨(c / (2 * R ^ 2)) • (x - m₀), ?_⟩
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hx_norm]
    have h2R : 2 * R ^ 2 ≠ 0 := by positivity
    field_simp
  have hdim : Module.finrank ℝ ℝ ≤ Module.finrank ℝ (PseudoEuclid l p) := by
    rw [Module.finrank_self, finrank_euclideanSpace_fin]; exact hn
  have hsub_Γ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, PseudoEuclid l p) 1
      (Module.finrank ℝ (PseudoEuclid l p) - Module.finrank ℝ ℝ) Γ := by
    rw [hf_pre]
    exact Manifold.isEmbeddedSubmanifold_preimage_regularValue (r := 1) le_rfl hf_cd
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ)) (x := (0 : ℝ))) hreg hdim
  have hd_eq : Module.finrank ℝ (PseudoEuclid l p) - Module.finrank ℝ ℝ = l + p - 1 := by
    rw [Module.finrank_self, finrank_euclideanSpace_fin]
  rw [hd_eq] at hsub_Γ
  have ha_Γ : a ∈ Γ := by simp [Γ, R]
  have hΓ_reg : a ∈ regSet 1 (l + p - 1) Γ :=
    mem_regSet_iff.mpr ⟨ha_Γ, Set.univ, isOpen_univ, Set.mem_univ a, by simpa using hsub_Γ⟩
  have htransv : a - m₀ ∉ submanifoldTangentSubspace 𝓘(ℝ, PseudoEuclid l p) Γ a := by
    have htan_eq : submanifoldTangentSubspace 𝓘(ℝ, PseudoEuclid l p) Γ a =
        LinearMap.ker (mfderiv 𝓘(ℝ, PseudoEuclid l p) 𝓘(ℝ) f a).toLinearMap := by
      rw [hf_pre]
      exact Manifold.submanifoldTangentSubspace_preimage_regularValue (r := 1) le_rfl hf_cd
        (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ)) (x := (0 : ℝ))) hreg (hf_pre ▸ ha_Γ)
    intro hmem
    have h1 : mfderiv 𝓘(ℝ, PseudoEuclid l p) 𝓘(ℝ) f a
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) a).symm (a - m₀)) = 0 :=
      LinearMap.mem_ker.mp (htan_eq ▸ hmem)
    have h2 : fderiv ℝ f a (a - m₀) = 0 := by
      rw [← NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) a (a - m₀),
        ← TauCeti.mvfderiv_eq_fderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
      exact h1
    rw [(hf_fderiv a).fderiv] at h2
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq] at h2
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hR_pos.ne') h2
  exact ⟨hΓ_reg, htransv,
    homeomorph_closestPoint_of_hypersurface hn hXclosed hXne hXL hL ha hm hΓ_reg htransv⟩

end SphereRemark

/-! ### Joint Non-Vacuity Witness (`exists_hypersurface_joint_witness`) -/

section JointWitness

private lemma pseudoQuad_11_hyperbola {x b : PseudoEuclid 1 1}
    (hx : x 1 = Real.sqrt (1 + x 0 ^ 2) / 2) :
    pseudoQuad 1 1 (x - b) = 3 / 4 * x 0 ^ 2 - 2 * b 0 * x 0 + b 0 ^ 2 -
      1 / 4 - b 1 ^ 2 + b 1 * Real.sqrt (1 + x 0 ^ 2) := by
  have hsq : Real.sqrt (1 + x 0 ^ 2) ^ 2 = 1 + x 0 ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : leftNorm 1 1 (x - b) ^ 2 = (x 0 - b 0) ^ 2 := by simp [leftNorm_sq]
  have h2 : rightNorm 1 1 (x - b) ^ 2 = (x 1 - b 1) ^ 2 := by simp [rightNorm_sq]
  rw [pseudoQuad_eq_leftNorm_sq_sub_rightNorm_sq, h1, h2, hx]
  nlinarith

/-- Joint non-vacuity witness for Section 6 (`Hypersurfaces.lean`) and Theorem 5.1: in
$\mathbb{R}_{(1,1)}$ ($p = 1$), the closed definable $(1/2)$-pseudo-Lipschitz hyperbola branch
$X = \{x \mid x_1 = \sqrt{1 + x_0^2} / 2\}$ has nonempty medial axis ($(0, -2) \in M_X$) and, at
$a = (0, 1) \notin X$, satisfies $a \notin \overline{M_X}$ and
$m(a) = (0, 1/2) \in Reg_2^1 X \subseteq Reg_1^1 X$. -/
theorem exists_hypersurface_joint_witness :
    let X : Set (PseudoEuclid 1 1) := {x | x 1 = Real.sqrt (1 + x 0 ^ 2) / 2}
    let a : PseudoEuclid 1 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    IsClosed X ∧ X.Nonempty ∧ IsPseudoLipschitz (1 / 2) X ∧ ((1 / 2 : ℝ) < 1) ∧
      (∀ D : Real.OMinimalStructure, IsDefinableSet D X) ∧
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -2] : PseudoEuclid 1 1) ∈ medialAxis X ∧
      a ∉ closure (medialAxis X) ∧ a ∉ X ∧
      closestPoint X a = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1 / 2] ∧
      closestPoint X a ∈ regSet 1 1 X ∧
      closestPoint X a ∈ regSet 2 1 X := by
  intro X a
  let m₀ : PseudoEuclid 1 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1 / 2]
  have hm₀X : m₀ ∈ X := by change (1 / 2 : ℝ) = Real.sqrt (1 + 0 ^ 2) / 2; norm_num
  have hXclosed : IsClosed X := isClosed_eq (EuclideanSpace.proj (1 : Fin 2)).continuous
    ((Real.continuous_sqrt.comp (continuous_const.add
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.pow 2))).div_const 2)
  have hLip : IsPseudoLipschitz (1 / 2) X := by
    refine isPseudoLipschitz_iff.mpr ⟨by norm_num, fun x y hx hy ↦ ?_⟩
    have hnormR : rightNorm 1 1 (x - y) = |x 1 - y 1| := by
      rw [rightNorm_def, PiLp.norm_eq_of_L2]
      simp [Real.norm_eq_abs, PiLp.sub_apply, Real.sqrt_sq_eq_abs]
    have hnormL : leftNorm 1 1 (x - y) = |x 0 - y 0| := by
      rw [leftNorm_def, PiLp.norm_eq_of_L2]
      simp [Real.norm_eq_abs, PiLp.sub_apply, Real.sqrt_sq_eq_abs]
    rw [hnormR, hnormL, show x 1 = Real.sqrt (1 + x 0 ^ 2) / 2 from hx,
      show y 1 = Real.sqrt (1 + y 0 ^ 2) / 2 from hy]
    have hrt : 1 + x 0 * y 0 ≤ Real.sqrt (1 + x 0 ^ 2) * Real.sqrt (1 + y 0 ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (x 0 - y 0)])
    have hsq_le : (Real.sqrt (1 + x 0 ^ 2) / 2 - Real.sqrt (1 + y 0 ^ 2) / 2) ^ 2 ≤
        ((1 / 2 : ℝ) * |x 0 - y 0|) ^ 2 := by
      rw [mul_pow, sq_abs]
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + x 0 ^ 2),
        Real.sq_sqrt (by positivity : 0 ≤ 1 + y 0 ^ 2)]
    rw [← Real.sqrt_sq_eq_abs,
      ← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * |x 0 - y 0|)]
    exact Real.sqrt_le_sqrt hsq_le
  have hdef : ∀ D : Real.OMinimalStructure, IsDefinableSet D X := fun D ↦ by
    refine isDefinableSet_iff.mpr (((Real.OMinimalStructure.IsDefinable.poly_le D 0
      (MvPolynomial.X 1)).inter (Real.OMinimalStructure.IsDefinable.poly_zero D
      (MvPolynomial.C 4 * MvPolynomial.X 1 ^ 2 - (1 + MvPolynomial.X 0 ^ 2)))).of_eq ?_)
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, map_zero, MvPolynomial.eval_X, map_sub,
      map_mul, map_add, map_one, map_pow, MvPolynomial.eval_C, mem_preimage]
    change 0 ≤ z 1 ∧ 4 * z 1 ^ 2 - (1 + z 0 ^ 2) = 0 ↔ z 1 = Real.sqrt (1 + z 0 ^ 2) / 2
    refine ⟨fun ⟨_, hq⟩ ↦ ?_, fun hsq ↦ ⟨hsq ▸ div_nonneg (Real.sqrt_nonneg _) (by norm_num), ?_⟩⟩
    · have hrt : 2 * z 1 = Real.sqrt (1 + z 0 ^ 2) := by
        rw [← show (2 * z 1) ^ 2 = 1 + z 0 ^ 2 by linarith, Real.sqrt_sq (by linarith)]
      linarith
    · have h2 : (2 * z 1) ^ 2 = Real.sqrt (1 + z 0 ^ 2) ^ 2 := by rw [hsq]; ring_nf
      rw [Real.sq_sqrt (by positivity)] at h2; linarith
  have hp₀_med :
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -2] : PseudoEuclid 1 1) ∈ medialAxis X := by
    let p₀ : PseudoEuclid 1 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -2]
    let pt : ℝ → PseudoEuclid 1 1 :=
      fun s ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![s * (Real.sqrt 7 / 3), 2 / 3]
    have hptX : ∀ s : ℝ, s ^ 2 = 1 → pt s ∈ X := fun s hs ↦ by
      change (2 / 3 : ℝ) = Real.sqrt (1 + (s * (Real.sqrt 7 / 3)) ^ 2) / 2
      have h7 : 1 + (s * (Real.sqrt 7 / 3)) ^ 2 = (4 / 3 : ℝ) ^ 2 := by
        rw [mul_pow, hs, one_mul, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [h7, Real.sqrt_sq (by norm_num)]; norm_num
    have hne : pt 1 ≠ pt (-1) := fun h ↦ by
      have h0 := congrArg (fun v : PseudoEuclid 1 1 ↦ v 0) h
      change 1 * (Real.sqrt 7 / 3) = -1 * (Real.sqrt 7 / 3) at h0
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7)]
    have hQp₀ : ∀ q ∈ X, pseudoQuad 1 1 (q - p₀) =
        3 / 4 * (Real.sqrt (1 + q 0 ^ 2) - 4 / 3) ^ 2 - 19 / 3 := fun q hq ↦ by
      rw [pseudoQuad_11_hyperbola hq]
      have hsq : Real.sqrt (1 + q 0 ^ 2) ^ 2 = 1 + q 0 ^ 2 := Real.sq_sqrt (by positivity)
      rw [show p₀ 0 = 0 from rfl, show p₀ 1 = -2 from rfl]; nlinarith
    have hQ_ge : ∀ q ∈ X, -19 / 3 ≤ pseudoQuad 1 1 (q - p₀) := fun q hq ↦ by
      rw [hQp₀ q hq]; nlinarith [sq_nonneg (Real.sqrt (1 + q 0 ^ 2) - 4 / 3)]
    have hQ_eq : ∀ s : ℝ, s ^ 2 = 1 → pseudoQuad 1 1 (pt s - p₀) = -19 / 3 := fun s hs ↦ by
      rw [hQp₀ (pt s) (hptX s hs), show Real.sqrt (1 + (pt s) 0 ^ 2) = 4 / 3 by
        linarith [show (pt s) 1 = Real.sqrt (1 + (pt s) 0 ^ 2) / 2 from hptX s hs,
          show (pt s) 1 = 2 / 3 from rfl]]; norm_num
    exact mem_medialAxis_iff.mpr ⟨pt 1, mem_closestPoints_iff.mpr ⟨hptX 1 (by norm_num),
      fun q hq ↦ hQ_eq 1 (by norm_num) ▸ hQ_ge q hq⟩, pt (-1), mem_closestPoints_iff.mpr
      ⟨hptX (-1) (by norm_num), fun q hq ↦ hQ_eq (-1) (by norm_num) ▸ hQ_ge q hq⟩, hne⟩
  have haX : a ∉ X := fun h ↦ by
    have h1 : (1 : ℝ) = Real.sqrt (1 + 0 ^ 2) / 2 := h; norm_num at h1
  have ha_not_cl : a ∉ closure (medialAxis X) := by
    intro hcl
    obtain ⟨b, hb_med, hb_ball⟩ := Metric.mem_closure_iff.mp hcl (1 / 2) (by norm_num)
    have hb1 : 0 ≤ b 1 := by
      have h1 : |b 1 - 1| ≤ ‖b - a‖ := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply, a] using PiLp.norm_apply_le (b - a) 1
      have h2 : ‖b - a‖ < 1 / 2 := by rw [← dist_eq_norm, dist_comm]; exact hb_ball
      linarith [(abs_lt.mp (h1.trans_lt h2)).1]
    obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ := mem_medialAxis_iff.mp hb_med
    have hy₁_mem := mem_closestPoints_iff.mp hy₁
    have hy₂_mem := mem_closestPoints_iff.mp hy₂
    set t₁ := y₁ 0; set t₂ := y₂ 0
    have ht_ne : t₁ ≠ t₂ := fun h0 ↦ hy_ne <| by
      ext i; fin_cases i
      · exact h0
      · exact hy₁_mem.1.trans (by rw [show y₁ 0 = y₂ 0 from h0]; exact hy₂_mem.1.symm)
    let m : ℝ := (t₁ + t₂) / 2
    let qm : PseudoEuclid 1 1 :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![m, Real.sqrt (1 + m ^ 2) / 2]
    have hqm1 := hy₁_mem.2 qm (rfl : qm ∈ X); have hqm2 := hy₂_mem.2 qm (rfl : qm ∈ X)
    have hrt : 1 + t₁ * t₂ ≤ Real.sqrt (1 + t₁ ^ 2) * Real.sqrt (1 + t₂ ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (t₁ - t₂)])
    have hsqrt_m : 2 * Real.sqrt (1 + m ^ 2) ≤
        Real.sqrt (1 + t₁ ^ 2) + Real.sqrt (1 + t₂ ^ 2) := by
      have hm_sq : 4 * (1 + m ^ 2) = (1 + t₁ ^ 2) + (1 + t₂ ^ 2) + 2 * (1 + t₁ * t₂) := by
        dsimp [m]; ring
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + t₁ ^ 2),
        Real.sq_sqrt (by positivity : 0 ≤ 1 + t₂ ^ 2),
        Real.sq_sqrt (by positivity : 0 ≤ 1 + m ^ 2),
        Real.sqrt_nonneg (1 + m ^ 2), Real.sqrt_nonneg (1 + t₁ ^ 2),
        Real.sqrt_nonneg (1 + t₂ ^ 2)]
    rw [pseudoQuad_11_hyperbola hy₁_mem.1, pseudoQuad_11_hyperbola (rfl : qm ∈ X)] at hqm1
    rw [pseudoQuad_11_hyperbola hy₂_mem.1, pseudoQuad_11_hyperbola (rfl : qm ∈ X)] at hqm2
    change _ ≤ 3 / 4 * m ^ 2 - 2 * b 0 * m + b 0 ^ 2 - 1 / 4 - b 1 ^ 2 +
      b 1 * Real.sqrt (1 + m ^ 2) at hqm1 hqm2
    dsimp [m] at hsqrt_m hqm1 hqm2
    linarith [sq_pos_iff.mpr (sub_ne_zero.mpr ht_ne), mul_nonneg hb1 (sub_nonneg.mpr hsqrt_m)]
  have hQ_ge_a : ∀ q ∈ X, pseudoQuad 1 1 (m₀ - a) ≤ pseudoQuad 1 1 (q - a) ∧
      (pseudoQuad 1 1 (q - a) ≤ pseudoQuad 1 1 (m₀ - a) → q = m₀) := fun q hqX ↦ by
    have hu1 : 1 ≤ Real.sqrt (1 + q 0 ^ 2) :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg (q 0)]))
    rw [pseudoQuad_11_hyperbola hm₀X, pseudoQuad_11_hyperbola hqX,
      show m₀ 0 = 0 from rfl, show a 0 = 0 from rfl, show a 1 = 1 from rfl,
      show Real.sqrt (1 + 0 ^ 2) = 1 by norm_num]
    have hsq : Real.sqrt (1 + q 0 ^ 2) ^ 2 = 1 + q 0 ^ 2 := Real.sq_sqrt (by positivity)
    have hprod_nonneg : 0 ≤ (Real.sqrt (1 + q 0 ^ 2) - 1) * (3 * Real.sqrt (1 + q 0 ^ 2) + 7) :=
      mul_nonneg (sub_nonneg.mpr hu1) (by linarith)
    refine ⟨by nlinarith, fun hle ↦ ?_⟩
    have hrt1 : Real.sqrt (1 + q 0 ^ 2) = 1 := le_antisymm
      (by linarith [nonpos_of_mul_nonpos_left (by nlinarith :
        (Real.sqrt (1 + q 0 ^ 2) - 1) * (3 * Real.sqrt (1 + q 0 ^ 2) + 7) ≤ 0) (by linarith)]) hu1
    have hq0 : q 0 = 0 := sq_eq_zero_iff.mp (by nlinarith)
    ext i; fin_cases i
    · exact hq0
    · change q 1 = m₀ 1; rw [hqX, hq0]; norm_num; rfl
  have hcp_eq : closestPoints X a = {m₀} := by
    ext q; rw [mem_closestPoints_iff, mem_singleton_iff]
    exact ⟨fun ⟨hqX, hmin⟩ ↦ (hQ_ge_a q hqX).2 (hmin m₀ hm₀X),
      fun hq ↦ hq ▸ ⟨hm₀X, fun r hr ↦ (hQ_ge_a r hr).1⟩⟩
  have hcp : closestPoint X a = m₀ := by
    simpa [hcp_eq] using closestPoint_mem (X := X) (a := a) ⟨m₀, hcp_eq ▸ mem_singleton m₀⟩
  let hfn : PseudoEuclid 1 1 → ℝ := fun x ↦ x 1 - Real.sqrt (1 + x 0 ^ 2) / 2
  have hhfn_pre : X = hfn ⁻¹' {0} := by ext x; simp [X, hfn, sub_eq_zero]
  have hhfn_cd : ContMDiff 𝓘(ℝ, PseudoEuclid 1 1) 𝓘(ℝ) 2 hfn := by
    rw [contMDiff_iff_contDiff]
    have h0 : ContDiff ℝ 2 (fun x : PseudoEuclid 1 1 ↦ 1 + x 0 ^ 2) :=
      contDiff_const.add ((EuclideanSpace.proj (0 : Fin (1 + 1)) :
        PseudoEuclid 1 1 →L[ℝ] ℝ).contDiff.pow 2)
    exact (EuclideanSpace.proj (1 : Fin (1 + 1)) : PseudoEuclid 1 1 →L[ℝ] ℝ).contDiff.sub
      ((h0.sqrt fun x ↦ by positivity).div_const 2)
  have hhfn_reg : TauCeti.IsRegularValue 𝓘(ℝ, PseudoEuclid 1 1) 𝓘(ℝ) hfn 0 := by
    rw [TauCeti.isRegularValue_iff]; intro x _
    rw [TauCeti.isRegularPoint_iff_surjective_fderiv]
    let e₁ : PseudoEuclid 1 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    have h0x : x + (0 : ℝ) • e₁ = x := by simp
    have hfn_at0 : HasFDerivAt hfn (fderiv ℝ hfn x) (x + (0 : ℝ) • e₁) := by
      rw [h0x]
      exact ((contMDiff_iff_contDiff.mp hhfn_cd).differentiable (by decide) x).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • e₁) e₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_add x
    have hcomp_eq : (fun t : ℝ ↦ hfn (x + t • e₁)) = fun t ↦ hfn x + t := funext fun t ↦ by
      have he0 : e₁ 0 = 0 := rfl; have he1 : e₁ 1 = 1 := rfl
      simp only [hfn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0, he1, mul_zero,
        add_zero, mul_one]; ring
    have hf1 : fderiv ℝ hfn x e₁ = 1 := (hfn_at0.comp_hasDerivAt 0 hline).unique <| by
      change HasDerivAt (fun t : ℝ ↦ hfn (x + t • e₁)) 1 0
      rw [hcomp_eq]; simpa using (hasDerivAt_id (0 : ℝ)).const_add (hfn x)
    exact fun c ↦ ⟨c • e₁, by rw [map_smul, smul_eq_mul, hf1, mul_one]⟩
  have hsub_X2 : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, PseudoEuclid 1 1) 2 1 X := by
    have hdim : Module.finrank ℝ ℝ ≤ Module.finrank ℝ (PseudoEuclid 1 1) := by simp
    have hsub := Manifold.isEmbeddedSubmanifold_preimage_regularValue (r := 2) (by norm_num)
      hhfn_cd (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ)) (x := (0 : ℝ))) hhfn_reg hdim
    simpa [← hhfn_pre, Module.finrank_self, finrank_euclideanSpace_fin] using hsub
  have hm_reg2 : closestPoint X a ∈ regSet 2 1 X := hcp ▸
    mem_regSet_iff.mpr ⟨hm₀X, Set.univ, isOpen_univ, mem_univ m₀, by simpa using hsub_X2⟩
  exact ⟨hXclosed, ⟨m₀, hm₀X⟩, hLip, by norm_num, hdef, hp₀_med, ha_not_cl, haX, hcp,
    regSet_mono_regularity (by norm_num : (1 : ℕ∞ω) ≤ 2) 1 X hm_reg2, hm_reg2⟩

end JointWitness

end Papers.arxiv_2502_06746
