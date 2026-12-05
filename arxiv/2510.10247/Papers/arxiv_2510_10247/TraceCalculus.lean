module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constant Pinteaux, Gijs M. Tuynman, "The
   rolling tangent space, a forgotten vision on parallel transport and geodesics",
   arXiv:2510.10247v2, https://arxiv.org/abs/2510.10247v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10247.RollingSpace
public import Papers.arxiv_2510_10247.VariationalGeodesics
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Trace-Curve Differential Calculus, Covariant Derivatives, and the Main Geodesic Theorem

This module formalizes the $C^1$ and $C^2$ regularity of rolling maps, trace curves, and trace
vector fields, the differentiation formula for curves rolled from a fixed affine tangent space
(together with a unit-circle counterexample to the parenthetical basepoint typo in its printed
statement), the trace-velocity and trace-derivative identities, the trace characterization of
covariant derivatives and parallel vector fields, and the main theorem characterizing geodesics on
an embedded $C^2$ submanifold $M \subset \mathbb{R}^\nu$ as curves whose trace in any fixed affine
tangent space $H_s$ is a straight line, for Constant Pinteaux and Gijs M. Tuynman, *The rolling
tangent space, a forgotten vision on parallel transport and geodesics* (`arXiv:2510.10247v2`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_10247.contDiffOn_rollingCurve`,
  `Papers.arxiv_2510_10247.contDiffOn_parallelTransportVec`,
  `Papers.arxiv_2510_10247.contDiffOn_rollingTangentMap_comp`,
  `Papers.arxiv_2510_10247.contDiffOn_one_traceCurve`,
  `Papers.arxiv_2510_10247.contDiffOn_two_traceCurve`,
  `Papers.arxiv_2510_10247.contDiffOn_one_traceField`: $C^1$ and $C^2$ regularity of rolling
  trajectories, composed rolling maps, trace curves, and trace vector fields.
- `Papers.arxiv_2510_10247.parallelTransportVec_derivWithin_eq_tangentProj`,
  `Papers.arxiv_2510_10247.parallelTransportVec_deriv_eq_tangentProj_isOpen`: parallel transport
  of $f'(t)$ from $H_s$ to $T_{\gamma(t)} M$ equals $\pi_t(g'(t))$ for
  $g(t) = \mathrm{RTS}(t, s)(f(t))$.
- `Papers.arxiv_2510_10247.unitCircleS1`, `Papers.arxiv_2510_10247.circleTangentLineCurve`,
  `Papers.arxiv_2510_10247.counterexample_rollingTangentMap_deriv_proj_at_base`: unit-circle
  counterexample showing that projecting $g'(t)$ onto $T_{\gamma(s)} M$ rather than
  $T_{\gamma(t)} M$ fails.
- `Papers.arxiv_2510_10247.derivWithin_traceCurve_eq_traceField_derivWithin`,
  `Papers.arxiv_2510_10247.norm_derivWithin_traceCurve`,
  `Papers.arxiv_2510_10247.derivWithin_traceCurve_ne_zero_iff`,
  `Papers.arxiv_2510_10247.parallelTransportVec_derivWithin_traceField_eq_tangentProj`,
  `Papers.arxiv_2510_10247.parallelTransportVec_derivWithin_traceField_eq_covariantDerivAlong`,
  `Papers.arxiv_2510_10247.proposition_traceCurve_and_traceField_isOpen`: trace-curve velocity
  and trace-field derivative formulas.
- `Papers.arxiv_2510_10247.traceField_covariantDerivAlong_eq_derivWithin_traceField`,
  `Papers.arxiv_2510_10247.isCovariantParallelAlong_iff_traceField_const`,
  `Papers.arxiv_2510_10247.isCovariantParallelAlong_iff_derivWithin_traceField_eq_zero`: trace
  of the covariant derivative as the ordinary derivative of the trace field, and equivalences for
  parallel vector fields.
- `Papers.arxiv_2510_10247.traceField_normalizedSpeed_eq`,
  `Papers.arxiv_2510_10247.traceField_covariantDerivAlong_normalizedSpeed_eq`,
  `Papers.arxiv_2510_10247.isGeodesicAlong_iff_isStraightLineCurve_traceCurve`,
  `Papers.arxiv_2510_10247.isGeodesicAlong_iff_normalizedSpeed_traceCurve_const`,
  `Papers.arxiv_2510_10247.isGeodesicAlong_iff_curveArcLength_traceCurve_eq_norm_sub`,
  `Papers.arxiv_2510_10247.isGeodesicAlong_iff_isStraightLineCurve_traceCurve_isOpen`: trace
  identities for normalized speed and the main geodesic straight-line characterization.

## Source correspondence

- `RollingTanSpace260520_arXiv.tex` lines 2499–2514: `contDiffOn_rollingCurve`,
  `contDiffOn_parallelTransportVec`, `contDiffOn_rollingTangentMap_comp`,
  `contDiffOn_one_traceCurve`, `contDiffOn_two_traceCurve`, `contDiffOn_one_traceField`.
- `RollingTanSpace260520_arXiv.tex` lines 2520–2560:
  `parallelTransportVec_derivWithin_eq_tangentProj`,
  `parallelTransportVec_deriv_eq_tangentProj_isOpen`.
- `RollingTanSpace260520_arXiv.tex` lines 2566–2610:
  `derivWithin_traceCurve_eq_traceField_derivWithin`, `norm_derivWithin_traceCurve`,
  `derivWithin_traceCurve_ne_zero_iff`,
  `parallelTransportVec_derivWithin_traceField_eq_tangentProj`,
  `proposition_traceCurve_and_traceField_isOpen`.
- `RollingTanSpace260520_arXiv.tex` lines 1746–1783:
  `parallelTransportVec_derivWithin_traceField_eq_covariantDerivAlong`,
  `traceField_covariantDerivAlong_eq_derivWithin_traceField`,
  `isCovariantParallelAlong_iff_traceField_const`,
  `isCovariantParallelAlong_iff_derivWithin_traceField_eq_zero`.
- `RollingTanSpace260520_arXiv.tex` lines 2174–2190 (Section 5 normalized-speed trace identities
  and main geodesic theorem): `traceField_normalizedSpeed_eq`,
  `traceField_covariantDerivAlong_normalizedSpeed_eq`,
  `isGeodesicAlong_iff_isStraightLineCurve_traceCurve`,
  `isGeodesicAlong_iff_normalizedSpeed_traceCurve_const`,
  `isGeodesicAlong_iff_curveArcLength_traceCurve_eq_norm_sub`,
  `isGeodesicAlong_iff_isStraightLineCurve_traceCurve_isOpen`.

## Formalization Notes

- In `\label{DeriverEspTanBasstfsDonneTransportParallelPartieParallele}`
  (`RollingTanSpace260520_arXiv.tex` line 2522, `arXiv:2510.10247v2`), the parenthetical specifies
  "with $\pi$ the orthogonal projection on $T_{\gamma(s)} M$", whereas the proof (line 2559) and
  `\label{TransportparalleleDeGammahpEtGammahsec}` project onto $T_{\gamma(t)} M$. On the unit
  circle $S^1 \subset \mathbb{R}^2$ along $\gamma(\tau) = (\cos \tau, \sin \tau)$ with $s = 0$,
  $t = \pi/2$, and $f(\tau) = (1, \tau) \in H_0$, the rolled curve is $g(\tau) = \gamma(\tau)$, so
  $\mathrm{PT}(\pi/2, 0)(f'(\pi/2)) = (-1, 0) = \pi_{\pi/2}(g'(\pi/2))$ while
  $\pi_0(g'(\pi/2)) = 0 \ne (-1, 0)$ (`counterexample_rollingTangentMap_deriv_proj_at_base`). See
  `README.md#formalization-notes`.
-/

public section

open Set
open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2510_10247

/-! ### Private algebraic and calculus helpers -/

section PrivateHelpers

private theorem parallelTransportVec_sum {ν n : ℕ} {M : Set (EuclideanSpace ℝ (Fin ν))}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    {I : Set ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    {ι : Type*} (S : Finset ι) (c : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin ν)) :
    parallelTransportVec M I γ t s (∑ i ∈ S, c i • v i) =
      ∑ i ∈ S, c i • parallelTransportVec M I γ t s (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    rw [Finset.sum_insert hj, parallelTransportVec_add hM hI hIn hγ hγM hs ht,
      parallelTransportVec_smul hM hI hIn hγ hγM hs ht, ih, Finset.sum_insert hj]

private theorem derivWithin_mem_tangentSubspace_of_mem {ν : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin ν))} {I : Set ℝ}
    {γ f : ℝ → EuclideanSpace ℝ (Fin ν)} {s t : ℝ}
    (hf_diff : DifferentiableWithinAt ℝ f I t)
    (hf_mem : ∀ τ ∈ I, f τ ∈ tangentSubspace M (γ s)) (ht : t ∈ I) :
    derivWithin f I t ∈ tangentSubspace M (γ s) := by
  by_cases hu : UniqueDiffWithinAt ℝ I t
  · rw [← tangentProj_eq_self_iff]
    have hd_proj : HasDerivWithinAt (fun τ ↦ tangentProj M γ s (f τ))
        (tangentProj M γ s (derivWithin f I t)) I t :=
      (tangentProj M γ s).hasFDerivAt.comp_hasDerivWithinAt t hf_diff.hasDerivWithinAt
    have heq : EqOn (fun τ ↦ tangentProj M γ s (f τ)) f I :=
      fun τ hτ ↦ tangentProj_of_mem (hf_mem τ hτ)
    exact ((hd_proj.congr heq.symm (heq ht).symm).derivWithin hu).symm
  · rw [derivWithin_zero_of_not_uniqueDiffWithinAt hu]
    exact (tangentSubspace M (γ s)).zero_mem

private theorem derivWithin_mem_tangentSubspace_of_mem_affineTangentSpace {ν : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin ν))} {I : Set ℝ}
    {γ f : ℝ → EuclideanSpace ℝ (Fin ν)} {s t : ℝ}
    (hf_diff : DifferentiableWithinAt ℝ f I t)
    (hf_mem : ∀ τ ∈ I, f τ ∈ affineTangentSpace M γ s) (ht : t ∈ I) :
    derivWithin f I t ∈ tangentSubspace M (γ s) := by
  by_cases hu : UniqueDiffWithinAt ℝ I t
  · have hd_sub : HasDerivWithinAt (fun τ ↦ f τ - γ s) (derivWithin f I t) I t := by
      simpa using hf_diff.hasDerivWithinAt.sub_const (γ s)
    rw [← hd_sub.derivWithin hu]
    exact derivWithin_mem_tangentSubspace_of_mem hd_sub.differentiableWithinAt
      (fun τ hτ ↦ mem_affineTangentSpace_iff.mp (hf_mem τ hτ)) ht
  · rw [derivWithin_zero_of_not_uniqueDiffWithinAt hu]
    exact (tangentSubspace M (γ s)).zero_mem

private theorem eq_of_derivWithin_eq_zero_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → E} (hf : DifferentiableOn ℝ f I)
    (hzero : ∀ t ∈ I, derivWithin f I t = 0) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    f t = f s :=
  (Set.OrdConnected.convex hI).is_const_of_fderivWithin_eq_zero hf
    (fun τ hτ ↦ by ext1; simp [fderivWithin_derivWithin, hzero τ hτ]) ht hs

end PrivateHelpers

/-! ### Regularity of rolling curves, composed rolling maps, trace curves, and trace fields -/

section Regularity

variable {ν n : ℕ} {M : Set (EuclideanSpace ℝ (Fin ν))} {I : Set ℝ}
  {γ : ℝ → EuclideanSpace ℝ (Fin ν)}

/-- Every rolling trajectory $t \mapsto x_{s, x_0}(t) = \mathrm{RTS}(t, s)(x_0)$ ($s \in I$,
$x_0 \in H_s$) along a $C^1$ curve $\gamma$ on an embedded $C^2$ submanifold $M$ is of class $C^1$
on $I$. -/
theorem contDiffOn_rollingCurve
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s : ℝ} (hs : s ∈ I)
    {x₀ : EuclideanSpace ℝ (Fin ν)} (hx₀ : x₀ ∈ affineTangentSpace M γ s) :
    ContDiffOn ℝ 1 (rollingCurve M I γ s x₀) I := by
  intro t₀ ht₀
  obtain ⟨a, b, e, ha, hb, hJ_ord, hJ_nt, he⟩ := exists_local_movingFrame hM hI hIn hγ hγM ht₀
  let J : Set ℝ := I ∩ Ioo a b
  have ht₀J : t₀ ∈ J := ⟨ht₀, ha, hb⟩
  have he_cd : ∀ i : Fin n, ContDiffOn ℝ 1 (e i) J := ((isMovingFrame_def M n J γ e).mp he).1
  have hB : ContDiffOn ℝ (0 : ℕ) (rollingMatrix J e) J :=
    contDiffOn_zero.mpr (continuousOn_rollingMatrix hJ_ord hJ_nt he)
  have hb_vec : ContDiffOn ℝ (0 : ℕ) (rollingVector J γ e) J :=
    contDiffOn_zero.mpr (continuousOn_rollingVector hJ_ord hJ_nt (hγ.mono inter_subset_left) he)
  obtain ⟨X, hX_cd, -, hX_d, hinhom⟩ :=
    exists_fundamentalMatrix_and_unique_inhomogeneous hJ_ord hJ_nt hB hb_vec
  have hX : ContDiffOn ℝ 1 (fun τ ↦ (X τ : Matrix (Fin n) (Fin n) ℝ)) J := by simpa using hX_cd
  let y₀ : EuclideanSpace ℝ (Fin ν) := rollingTangentMap M I γ t₀ s x₀
  have hy₀ : y₀ ∈ affineTangentSpace M γ t₀ :=
    rollingTangentMap_mem_affineTangentSpace hM hI hIn hγ hγM hs ht₀ hx₀
  let lam₀ : Fin n → ℝ := frameCoord e t₀ (y₀ - γ t₀)
  obtain ⟨hsol_cd, -, -, -⟩ := hinhom t₀ ht₀J lam₀
  have hsol : ContDiffOn ℝ 1 (odeInhomSolution X (rollingVector J γ e) t₀ lam₀) J := by
    simpa using hsol_cd
  let G : ℝ → EuclideanSpace ℝ (Fin ν) := fun t ↦
    γ t + ∑ i : Fin n, odeInhomSolution X (rollingVector J γ e) t₀ lam₀ t i • e i t
  have hG_cd : ContDiffOn ℝ 1 G J :=
    (hγ.mono inter_subset_left).add
      (ContDiffOn.sum fun i _ ↦ (contDiffOn_pi.mp hsol i).smul (he_cd i))
  have hy₀_eq : γ t₀ + ∑ i, lam₀ i • e i t₀ = y₀ := by
    rw [sum_frameCoord_smul_eq he ht₀J (mem_affineTangentSpace_iff.mp hy₀), add_sub_cancel]
  have heq : EqOn (rollingCurve M I γ s x₀) G J := by
    intro t ht
    rw [← rollingTangentMap_def, ← rollingTangentMap_comp hM hI hIn hγ hγM ht.1 ht₀ hs hx₀]
    change rollingTangentMap M I γ t t₀ y₀ = G t
    rw [← hy₀_eq,
      rollingTangentMap_frame_eq hM hI hIn hγ hγM inter_subset_left hJ_ord hJ_nt he hX hX_d
        ht₀J ht lam₀]
    dsimp only [G]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [odeInhomSolution_apply]
    congr 1
    simp [J, Matrix.mulVec, dotProduct, add_comm]
  exact (contDiffWithinAt_inter (Ioo_mem_nhds ha hb)).mp
    ((hG_cd t₀ ht₀J).congr heq (heq ht₀J))

/-- For fixed $s \in I$ and $v \in \mathbb{R}^\nu$, the parallel-transported vector field
$t \mapsto \mathrm{PT}(t, s)(v)$ is of class $C^1$ on $I$. -/
theorem contDiffOn_parallelTransportVec
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s : ℝ} (hs : s ∈ I) (v : EuclideanSpace ℝ (Fin ν)) :
    ContDiffOn ℝ 1 (fun t ↦ parallelTransportVec M I γ t s v) I :=
  ((contDiffOn_rollingCurve hM hI hIn hγ hγM hs
    (add_mem_affineTangentSpace (self_mem_affineTangentSpace M γ s)
      (tangentProj_mem M γ s v))).sub
    (contDiffOn_rollingCurve hM hI hIn hγ hγM hs (self_mem_affineTangentSpace M γ s))).congr
    fun t _ ↦ by rw [parallelTransportVec_def, rollingTangentMap_def, rollingTangentMap_def]

/-- If $f : \mathbb{R} \to \mathbb{R}^\nu$ is $C^1$ on $I$ and maps $I$ into the fixed affine
tangent space $H_s$ ($s \in I$), then the rolled curve $t \mapsto \mathrm{RTS}(t, s)(f(t))$ is of
class $C^1$ on $I$. -/
theorem contDiffOn_rollingTangentMap_comp
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s : ℝ} (hs : s ∈ I)
    {f : ℝ → EuclideanSpace ℝ (Fin ν)} (hf : ContDiffOn ℝ 1 f I)
    (hf_mem : ∀ t ∈ I, f t ∈ affineTangentSpace M γ s) :
    ContDiffOn ℝ 1 (fun t ↦ rollingTangentMap M I γ t s (f t)) I := by
  obtain ⟨a, b, e, ha, hb, -, -, he⟩ := exists_local_movingFrame hM hI hIn hγ hγM hs
  have hsJ : s ∈ I ∩ Ioo a b := ⟨hs, ha, hb⟩
  let L : Fin n → EuclideanSpace ℝ (Fin ν) →L[ℝ] ℝ :=
    fun i ↦ ∑ j : Fin n, invFrameMetric e s i j • innerSL ℝ (e j s)
  have hL_eq : ∀ (i : Fin n) (w : EuclideanSpace ℝ (Fin ν)), L i w = frameCoord e s w i := by
    intro i w
    simp [L, frameCoord_def, Matrix.mulVec, dotProduct]
  let G : ℝ → EuclideanSpace ℝ (Fin ν) := fun t ↦
    rollingCurve M I γ s (γ s) t +
      ∑ i : Fin n, L i (f t - γ s) • parallelTransportVec M I γ t s (e i s)
  have hG_cd : ContDiffOn ℝ 1 G I :=
    (contDiffOn_rollingCurve hM hI hIn hγ hγM hs (self_mem_affineTangentSpace M γ s)).add
      (ContDiffOn.sum fun i _ ↦
        ((L i).contDiff.comp_contDiffOn (hf.sub contDiffOn_const)).smul
          (contDiffOn_parallelTransportVec hM hI hIn hγ hγM hs (e i s)))
  refine hG_cd.congr fun t ht ↦ ?_
  dsimp only [G]
  rw [rollingTangentMap_eq_add_parallelTransportVec hM hI hIn hγ hγM hs ht (hf_mem t ht)
      (self_mem_affineTangentSpace M γ s),
    rollingTangentMap_def]
  nth_rw 1 [← sum_frameCoord_smul_eq he hsJ (mem_affineTangentSpace_iff.mp (hf_mem t ht))]
  rw [parallelTransportVec_sum hM hI hIn hγ hγM hs ht]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hL_eq]

/-- For any $C^1$ curve $\gamma$ on $I$ mapping into an embedded $C^2$ submanifold $M$ and any
fixed $s \in I$, the trace curve $\mathcal{T}_s \gamma$ is of class $C^1$ on $I$. -/
theorem contDiffOn_one_traceCurve
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s : ℝ} (hs : s ∈ I) :
    ContDiffOn ℝ 1 (traceCurve M I γ s) I := by
  intro t₀ ht₀
  obtain ⟨a, b, e, ha, hb, hJ_ord, hJ_nt, he⟩ := exists_local_movingFrame hM hI hIn hγ hγM ht₀
  let J : Set ℝ := I ∩ Ioo a b
  have ht₀J : t₀ ∈ J := ⟨ht₀, ha, hb⟩
  obtain ⟨-, he_pt⟩ := (isMovingFrame_def M n J γ e).mp he
  have hB : ContDiffOn ℝ (0 : ℕ) (rollingMatrix J e) J :=
    contDiffOn_zero.mpr (continuousOn_rollingMatrix hJ_ord hJ_nt he)
  have hb_vec : ContDiffOn ℝ (0 : ℕ) (rollingVector J γ e) J :=
    contDiffOn_zero.mpr (continuousOn_rollingVector hJ_ord hJ_nt (hγ.mono inter_subset_left) he)
  obtain ⟨X, hX_cd, -, hX_d, -⟩ :=
    exists_fundamentalMatrix_and_unique_inhomogeneous hJ_ord hJ_nt hB hb_vec
  have hX1 : ContDiffOn ℝ 1 (fun τ ↦ (X τ : Matrix (Fin n) (Fin n) ℝ)) J := by simpa using hX_cd
  have ha_cd : ContDiffOn ℝ 1 (fun t ↦ odeParticularTerm X (rollingVector J γ e) t₀ t) J := by
    simpa using contDiffOn_succ_odeParticularTerm_right hJ_ord hJ_nt
      (hX1.of_le zero_le_one) hb_vec ht₀J
  let G : ℝ → EuclideanSpace ℝ (Fin ν) := fun t ↦
    rollingTangentMap M I γ s t₀ (γ t₀) +
      ∑ i : Fin n,
        odeParticularTerm X (rollingVector J γ e) t₀ t i •
          parallelTransportVec M I γ s t₀ (e i t₀)
  have hG_cd : ContDiffOn ℝ 1 G J :=
    contDiffOn_const.add
      (ContDiffOn.sum fun i _ ↦ (contDiffOn_pi.mp ha_cd i).smul contDiffOn_const)
  have heq : EqOn (traceCurve M I γ s) G J := by
    intro t ht
    have hframe0 :=
      rollingTangentMap_frame_eq hM hI hIn hγ hγM inter_subset_left hJ_ord hJ_nt he hX1 hX_d
        ht ht₀J 0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, mul_zero] at hframe0
    have hsum_mem :
        ∑ i : Fin n, odeParticularTerm X (rollingVector J γ e) t₀ t i • e i t₀ ∈
          tangentSubspace M (γ t₀) :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ((he_pt t₀ ht₀J).1 i)
    rw [traceCurve_def, ← rollingTangentMap_comp hM hI hIn hγ hγM hs ht₀ ht.1
      (self_mem_affineTangentSpace M γ t), hframe0,
      rollingTangentMap_eq_add_parallelTransportVec hM hI hIn hγ hγM ht₀ hs
        (add_mem_affineTangentSpace (self_mem_affineTangentSpace M γ t₀) hsum_mem)
        (self_mem_affineTangentSpace M γ t₀),
      add_sub_cancel_left, parallelTransportVec_sum hM hI hIn hγ hγM ht₀ hs]
  exact (contDiffWithinAt_inter (Ioo_mem_nhds ha hb)).mp
    ((hG_cd t₀ ht₀J).congr heq (heq ht₀J))

/-- For any $C^2$ curve $\gamma$ on $I$ mapping into an embedded $C^2$ submanifold $M$ and any
fixed $s \in I$, the trace curve $\mathcal{T}_s \gamma$ is of class $C^2$ on $I$. -/
theorem contDiffOn_two_traceCurve
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 2 γ I)
    (hγM : Set.MapsTo γ I M) {s : ℝ} (hs : s ∈ I) :
    ContDiffOn ℝ 2 (traceCurve M I γ s) I := by
  have hγ1 : ContDiffOn ℝ 1 γ I := hγ.of_le one_le_two
  intro t₀ ht₀
  obtain ⟨a, b, e, ha, hb, hJ_ord, hJ_nt, he⟩ := exists_local_movingFrame hM hI hIn hγ1 hγM ht₀
  let J : Set ℝ := I ∩ Ioo a b
  have ht₀J : t₀ ∈ J := ⟨ht₀, ha, hb⟩
  obtain ⟨-, he_pt⟩ := (isMovingFrame_def M n J γ e).mp he
  have hB : ContDiffOn ℝ (0 : ℕ) (rollingMatrix J e) J :=
    contDiffOn_zero.mpr (continuousOn_rollingMatrix hJ_ord hJ_nt he)
  have hb_vec1 : ContDiffOn ℝ 1 (rollingVector J γ e) J :=
    contDiffOn_rollingVector_of_contDiffOn_two hJ_ord hJ_nt (hγ.mono inter_subset_left) he
  obtain ⟨X, hX_cd, -, hX_d, -⟩ :=
    exists_fundamentalMatrix_and_unique_inhomogeneous hJ_ord hJ_nt hB
      (hb_vec1.of_le zero_le_one)
  have hX1 : ContDiffOn ℝ 1 (fun τ ↦ (X τ : Matrix (Fin n) (Fin n) ℝ)) J := by simpa using hX_cd
  have ha_cd : ContDiffOn ℝ 2 (fun t ↦ odeParticularTerm X (rollingVector J γ e) t₀ t) J :=
    contDiffOn_two_odeParticularTerm_right hJ_ord hJ_nt hX1 hb_vec1 ht₀J
  let G : ℝ → EuclideanSpace ℝ (Fin ν) := fun t ↦
    rollingTangentMap M I γ s t₀ (γ t₀) +
      ∑ i : Fin n,
        odeParticularTerm X (rollingVector J γ e) t₀ t i •
          parallelTransportVec M I γ s t₀ (e i t₀)
  have hG_cd : ContDiffOn ℝ 2 G J :=
    contDiffOn_const.add
      (ContDiffOn.sum fun i _ ↦ (contDiffOn_pi.mp ha_cd i).smul contDiffOn_const)
  have heq : EqOn (traceCurve M I γ s) G J := by
    intro t ht
    have hframe0 :=
      rollingTangentMap_frame_eq hM hI hIn hγ1 hγM inter_subset_left hJ_ord hJ_nt he hX1 hX_d
        ht ht₀J 0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, mul_zero] at hframe0
    have hsum_mem :
        ∑ i : Fin n, odeParticularTerm X (rollingVector J γ e) t₀ t i • e i t₀ ∈
          tangentSubspace M (γ t₀) :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ((he_pt t₀ ht₀J).1 i)
    rw [traceCurve_def, ← rollingTangentMap_comp hM hI hIn hγ1 hγM hs ht₀ ht.1
      (self_mem_affineTangentSpace M γ t), hframe0,
      rollingTangentMap_eq_add_parallelTransportVec hM hI hIn hγ1 hγM ht₀ hs
        (add_mem_affineTangentSpace (self_mem_affineTangentSpace M γ t₀) hsum_mem)
        (self_mem_affineTangentSpace M γ t₀),
      add_sub_cancel_left, parallelTransportVec_sum hM hI hIn hγ1 hγM ht₀ hs]
  exact (contDiffWithinAt_inter (Ioo_mem_nhds ha hb)).mp
    ((hG_cd t₀ ht₀J).congr heq (heq ht₀J))

/-- For any $C^1$ curve $\gamma$ on $I$, any $C^1$ tangent vector field $v$ along $\gamma$, and
any fixed $s \in I$, the trace vector field $\mathcal{T}_s v$ is of class $C^1$ on $I$. -/
theorem contDiffOn_one_traceField
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s : ℝ} (hs : s ∈ I)
    {v : ℝ → EuclideanSpace ℝ (Fin ν)} (hv : ContDiffOn ℝ 1 v I)
    (hv_tan : IsTangentFieldAlong M I γ v) :
    ContDiffOn ℝ 1 (traceField M I γ s v) I := by
  intro t₀ ht₀
  obtain ⟨a, b, e, ha, hb, hJ_ord, hJ_nt, he⟩ := exists_local_movingFrame hM hI hIn hγ hγM ht₀
  let J : Set ℝ := I ∩ Ioo a b
  have ht₀J : t₀ ∈ J := ⟨ht₀, ha, hb⟩
  have hB : ContDiffOn ℝ (0 : ℕ) (rollingMatrix J e) J :=
    contDiffOn_zero.mpr (continuousOn_rollingMatrix hJ_ord hJ_nt he)
  have hb_vec : ContDiffOn ℝ (0 : ℕ) (rollingVector J γ e) J :=
    contDiffOn_zero.mpr (continuousOn_rollingVector hJ_ord hJ_nt (hγ.mono inter_subset_left) he)
  obtain ⟨X, hX_cd, hXinv_cd, hX_d, -⟩ :=
    exists_fundamentalMatrix_and_unique_inhomogeneous hJ_ord hJ_nt hB hb_vec
  have hX1 : ContDiffOn ℝ 1 (fun τ ↦ (X τ : Matrix (Fin n) (Fin n) ℝ)) J := by simpa using hX_cd
  have hXinv1 : ContDiffOn ℝ 1
      (fun τ ↦ (((X τ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) J :=
    by simpa using hXinv_cd
  have hA_cd : ContDiffOn ℝ 1
      (fun t ↦ (odeTransitionMatrix X t₀ t : Matrix (Fin n) (Fin n) ℝ)) J := by
    refine contDiffOn_matrix_iff.mpr fun i j ↦ ?_
    have hsum : ContDiffOn ℝ 1
        (fun t ↦ ∑ k : Fin n, (X t₀ : Matrix (Fin n) (Fin n) ℝ) i k *
          (((X t)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ) k j) J :=
      ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul (contDiffOn_matrix_iff.mp hXinv1 k j)
    exact hsum.congr fun t _ ↦ by simp [coe_odeTransitionMatrix, Matrix.mul_apply]
  have hcoord_cd : ContDiffOn ℝ 1 (fun t ↦ frameCoord e t (v t)) J :=
    contDiffOn_frameCoord he (hv.mono inter_subset_left)
  let G : ℝ → EuclideanSpace ℝ (Fin ν) := fun t ↦
    ∑ i : Fin n,
      (∑ j : Fin n, (odeTransitionMatrix X t₀ t : Matrix (Fin n) (Fin n) ℝ) i j *
        frameCoord e t (v t) j) • parallelTransportVec M I γ s t₀ (e i t₀)
  have hG_cd : ContDiffOn ℝ 1 G J :=
    ContDiffOn.sum fun i _ ↦
      (ContDiffOn.sum fun j _ ↦
        (contDiffOn_matrix_iff.mp hA_cd i j).mul (contDiffOn_pi.mp hcoord_cd j)).smul
        contDiffOn_const
  have heq : EqOn (traceField M I γ s v) G J := by
    intro t ht
    rw [traceField_def, ← parallelTransportVec_comp hM hI hIn hγ hγM hs ht₀ ht.1 (v t),
      ← sum_frameCoord_smul_eq he ht ((isTangentFieldAlong_iff.mp hv_tan) t ht.1),
      parallelTransportVec_frame_eq hM hI hIn hγ hγM inter_subset_left hJ_ord hJ_nt he hX1 hX_d
        ht ht₀J (frameCoord e t (v t)),
      parallelTransportVec_sum hM hI hIn hγ hγM ht₀ hs]
  exact (contDiffWithinAt_inter (Ioo_mem_nhds ha hb)).mp
    ((hG_cd t₀ ht₀J).congr heq (heq ht₀J))

end Regularity

/-! ### Differentiation of curves rolled from a fixed affine tangent space and $S^1$ errata -/

section RolledCurveDerivative

variable {ν n : ℕ} {M : Set (EuclideanSpace ℝ (Fin ν))} {I : Set ℝ}
  {γ : ℝ → EuclideanSpace ℝ (Fin ν)}

/-- If $f : \mathbb{R} \to \mathbb{R}^\nu$ is $C^1$ on $I$ and takes values in $H_s$ ($s \in I$),
and $g(t) = \mathrm{RTS}(t, s)(f(t))$, then for every $t \in I$ the parallel transport of
$f'(t)$ from $s$ to $t$ equals the orthogonal projection of $g'(t)$ onto $T_{\gamma(t)} M$. -/
theorem parallelTransportVec_derivWithin_eq_tangentProj
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s : ℝ} (hs : s ∈ I)
    {f : ℝ → EuclideanSpace ℝ (Fin ν)} (hf : ContDiffOn ℝ 1 f I)
    (hf_mem : ∀ t ∈ I, f t ∈ affineTangentSpace M γ s) {t : ℝ} (ht : t ∈ I) :
    parallelTransportVec M I γ t s (derivWithin f I t) =
      tangentProj M γ t (derivWithin (fun τ ↦ rollingTangentMap M I γ τ s (f τ)) I t) := by
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hIn
  obtain ⟨a, b, e, ha, hb, -, -, he⟩ := exists_local_movingFrame hM hI hIn hγ hγM hs
  have hsJ : s ∈ I ∩ Ioo a b := ⟨hs, ha, hb⟩
  let L : Fin n → EuclideanSpace ℝ (Fin ν) →L[ℝ] ℝ :=
    fun i ↦ ∑ j : Fin n, invFrameMetric e s i j • innerSL ℝ (e j s)
  have hL_eq : ∀ (i : Fin n) (w : EuclideanSpace ℝ (Fin ν)), L i w = frameCoord e s w i := by
    intro i w
    simp [L, frameCoord_def, Matrix.mulVec, dotProduct]
  have hdf : HasDerivWithinAt f (derivWithin f I t) I t :=
    (hf.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hdf_sub : HasDerivWithinAt (fun τ ↦ f τ - γ s) (derivWithin f I t) I t := by
    simpa using hdf.sub_const (γ s)
  have hdc : ∀ i : Fin n,
      HasDerivWithinAt (fun τ ↦ L i (f τ - γ s)) (L i (derivWithin f I t)) I t :=
    fun i ↦ (L i).hasFDerivAt.comp_hasDerivWithinAt t hdf_sub
  have hf_exp : EqOn f (fun τ ↦ γ s + ∑ i : Fin n, L i (f τ - γ s) • e i s) I := by
    intro τ hτ
    dsimp only
    have hsum := sum_frameCoord_smul_eq he hsJ (mem_affineTangentSpace_iff.mp (hf_mem τ hτ))
    have hsum' : ∑ i : Fin n, L i (f τ - γ s) • e i s = f τ - γ s := by
      simpa only [hL_eq] using hsum
    rw [hsum', add_sub_cancel]
  have hdf_sum : HasDerivWithinAt (fun τ ↦ γ s + ∑ i : Fin n, L i (f τ - γ s) • e i s)
      (∑ i : Fin n, L i (derivWithin f I t) • e i s) I t := by
    simpa using (HasDerivWithinAt.fun_sum fun i _ ↦ (hdc i).smul_const (e i s)).const_add (γ s)
  have hdf_eq : derivWithin f I t = ∑ i : Fin n, L i (derivWithin f I t) • e i s :=
    (hdf_sum.congr hf_exp (hf_exp ht)).derivWithin (hu t ht)
  let x₀ : ℝ → EuclideanSpace ℝ (Fin ν) := rollingCurve M I γ s (γ s)
  let w : Fin n → ℝ → EuclideanSpace ℝ (Fin ν) :=
    fun i τ ↦ parallelTransportVec M I γ τ s (e i s)
  obtain ⟨hx₀_d, -, hx₀_orth⟩ := (isRollingCurve_def M I γ x₀).mp
    (isRollingCurve_rollingCurve hM hI hIn hγ hγM hs (self_mem_affineTangentSpace M γ s))
  have hproj_x₀ : tangentProj M γ t (derivWithin x₀ I t) = 0 := by
    rw [tangentProj_eq_zero_iff, Submodule.mem_orthogonal']
    exact hx₀_orth t ht
  have hw_par : ∀ i : Fin n,
      DifferentiableOn ℝ (w i) I ∧
        IsTangentFieldAlong M I γ (w i) ∧
        ∀ τ ∈ I, covariantDerivAlong M I γ (w i) τ = 0 :=
    fun i ↦ (isCovariantParallelAlong_def M I γ (w i)).mp
      (isCovariantParallelAlong_parallelTransportVec hM hI hIn hγ hγM hs (e i s))
  have hdg_sum :
      HasDerivWithinAt (fun τ ↦ x₀ τ + ∑ i : Fin n, L i (f τ - γ s) • w i τ)
        (derivWithin x₀ I t +
          ∑ i : Fin n, (L i (f t - γ s) • derivWithin (w i) I t +
            L i (derivWithin f I t) • w i t)) I t :=
    (hx₀_d t ht).hasDerivWithinAt.add
      (HasDerivWithinAt.fun_sum fun i _ ↦ (hdc i).smul (((hw_par i).1 t ht).hasDerivWithinAt))
  have hg_eq : EqOn (fun τ ↦ rollingTangentMap M I γ τ s (f τ))
      (fun τ ↦ x₀ τ + ∑ i : Fin n, L i (f τ - γ s) • w i τ) I := by
    intro τ hτ
    dsimp only [x₀, w]
    rw [rollingTangentMap_eq_add_parallelTransportVec hM hI hIn hγ hγM hs hτ (hf_mem τ hτ)
        (self_mem_affineTangentSpace M γ s),
      rollingTangentMap_def]
    nth_rw 1 [← sum_frameCoord_smul_eq he hsJ (mem_affineTangentSpace_iff.mp (hf_mem τ hτ))]
    rw [parallelTransportVec_sum hM hI hIn hγ hγM hs hτ]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hL_eq]
  have hdg_val : derivWithin (fun τ ↦ rollingTangentMap M I γ τ s (f τ)) I t =
      derivWithin x₀ I t +
        ∑ i : Fin n, (L i (f t - γ s) • derivWithin (w i) I t +
          L i (derivWithin f I t) • w i t) :=
    (hdg_sum.congr hg_eq (hg_eq ht)).derivWithin (hu t ht)
  rw [hdg_val, map_add, hproj_x₀, zero_add, map_sum]
  have hterm : ∀ i : Fin n,
      tangentProj M γ t (L i (f t - γ s) • derivWithin (w i) I t +
        L i (derivWithin f I t) • w i t) = L i (derivWithin f I t) • w i t := by
    intro i
    have hw_cov : tangentProj M γ t (derivWithin (w i) I t) = 0 := by
      rw [← covariantDerivAlong_def]
      exact (hw_par i).2.2 t ht
    have hw_tan : tangentProj M γ t (w i t) = w i t :=
      tangentProj_of_mem ((isTangentFieldAlong_iff.mp (hw_par i).2.1) t ht)
    rw [map_add, map_smul, map_smul, hw_cov, smul_zero, zero_add, hw_tan]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  nth_rw 1 [hdf_eq]
  rw [parallelTransportVec_sum hM hI hIn hγ hγM hs ht]

/-- Open-interval specialization of `parallelTransportVec_derivWithin_eq_tangentProj` in terms of
ordinary derivatives `deriv`, requiring no explicit nondegeneracy binder on $I$. -/
theorem parallelTransportVec_deriv_eq_tangentProj_isOpen
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hIopen : IsOpen I) (hI : I.OrdConnected) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s : ℝ} (hs : s ∈ I)
    {f : ℝ → EuclideanSpace ℝ (Fin ν)} (hf : ContDiffOn ℝ 1 f I)
    (hf_mem : ∀ t ∈ I, f t ∈ affineTangentSpace M γ s) {t : ℝ} (ht : t ∈ I) :
    parallelTransportVec M I γ t s (deriv f t) =
      tangentProj M γ t (deriv (fun τ ↦ rollingTangentMap M I γ τ s (f τ)) t) := by
  have hIn : I.Nontrivial := nontrivial_of_isOpen_nonempty hIopen ⟨s, hs⟩
  rw [← derivWithin_of_isOpen hIopen ht,
    ← derivWithin_of_isOpen hIopen ht (f := fun τ ↦ rollingTangentMap M I γ τ s (f τ))]
  exact parallelTransportVec_derivWithin_eq_tangentProj hM hI hIn hγ hγM hs hf hf_mem ht

end RolledCurveDerivative

/-! ### Unit-circle counterexample to projecting onto $T_{\gamma(s)} M$ -/

section CircleCounterexample

private noncomputable def mkEuclidean2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

private theorem contDiff_mkEuclidean2 {r : ℕ∞ω} {f₀ f₁ : ℝ → ℝ}
    (h0 : ContDiff ℝ r f₀) (h1 : ContDiff ℝ r f₁) :
    ContDiff ℝ r (fun t ↦ mkEuclidean2 (f₀ t) (f₁ t)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact h0
  · exact h1

private theorem mkEuclidean2_eq_sum (a b : ℝ) :
    mkEuclidean2 a b = a • mkEuclidean2 1 0 + b • mkEuclidean2 0 1 := by
  ext i
  fin_cases i <;> simp [mkEuclidean2]

private theorem hasDerivAt_mkEuclidean2 {f₀ f₁ : ℝ → ℝ} {d₀ d₁ t : ℝ}
    (h0 : HasDerivAt f₀ d₀ t) (h1 : HasDerivAt f₁ d₁ t) :
    HasDerivAt (fun τ ↦ mkEuclidean2 (f₀ τ) (f₁ τ)) (mkEuclidean2 d₀ d₁) t := by
  have hsum := (h0.smul_const (mkEuclidean2 1 0)).add (h1.smul_const (mkEuclidean2 0 1))
  rw [← mkEuclidean2_eq_sum d₀ d₁] at hsum
  exact hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ mkEuclidean2_eq_sum (f₀ τ) (f₁ τ))

private theorem inner_mkEuclidean2 (a₀ a₁ b₀ b₁ : ℝ) :
    ⟪mkEuclidean2 a₀ a₁, mkEuclidean2 b₀ b₁⟫_ℝ = a₀ * b₀ + a₁ * b₁ := by
  rw [mkEuclidean2, mkEuclidean2, PiLp.inner_apply, Fin.sum_univ_two]
  change b₀ * a₀ + b₁ * a₁ = a₀ * b₀ + a₁ * b₁
  ring

/-- The standard unit-speed circle parametrization $\gamma(t) = (\cos t, \sin t)$ on
$S^1 \subset \mathbb{R}^2$. -/
noncomputable def unitCircleS1 (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos t, Real.sin t]

/-- Definitional unfolding of `unitCircleS1`. -/
theorem unitCircleS1_def (t : ℝ) :
    unitCircleS1 t = WithLp.toLp 2 ![Real.cos t, Real.sin t] := by
  rfl

/-- The affine-tangent line curve $f(\tau) = (1, \tau) \in H_0$ at $\gamma(0) = (1, 0)$ for the
unit circle $S^1 \subset \mathbb{R}^2$. -/
noncomputable def circleTangentLineCurve (τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, τ]

/-- Definitional unfolding of `circleTangentLineCurve`. -/
theorem circleTangentLineCurve_def (τ : ℝ) :
    circleTangentLineCurve τ = WithLp.toLp 2 ![1, τ] := by
  rfl

private noncomputable def unitCircleTangent (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mkEuclidean2 (-Real.sin t) (Real.cos t)

private theorem unitCircleS1_mem_unitSphere (t : ℝ) :
    unitCircleS1 t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖unitCircleS1 t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪mkEuclidean2 (Real.cos t) (Real.sin t),
      mkEuclidean2 (Real.cos t) (Real.sin t)⟫_ℝ = 1
    rw [inner_mkEuclidean2]
    have htrig := Real.cos_sq_add_sin_sq t
    nlinarith
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (unitCircleS1 t)])

private theorem hasDerivAt_unitCircleS1 (t : ℝ) :
    HasDerivAt unitCircleS1 (unitCircleTangent t) t :=
  hasDerivAt_mkEuclidean2 (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)

private theorem deriv_unitCircleS1_ne_zero (t : ℝ) :
    deriv unitCircleS1 t ≠ 0 := by
  rw [(hasDerivAt_unitCircleS1 t).deriv]
  intro h0
  have hsq : ‖unitCircleTangent t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, unitCircleTangent, inner_mkEuclidean2]
    have htrig := Real.sin_sq_add_cos_sq t
    nlinarith
  rw [h0, norm_zero] at hsq
  norm_num at hsq

private theorem rollingTangentMap_unitCircleS1_apply (y τ : ℝ) :
    rollingTangentMap (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) Set.univ
      unitCircleS1 τ 0 (circleTangentLineCurve y) =
      unitCircleS1 τ + (y - τ) • unitCircleTangent τ := by
  let S1 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let xy : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun r ↦ unitCircleS1 r + (y - r) • unitCircleTangent r
  have hnt : (Set.univ : Set ℝ).Nontrivial :=
    nontrivial_of_isOpen_nonempty isOpen_univ ⟨0, Set.mem_univ 0⟩
  have hd_xy : ∀ r : ℝ, HasDerivAt xy ((r - y) • unitCircleS1 r) r := by
    intro r
    have hd_tan : HasDerivAt unitCircleTangent (-unitCircleS1 r) r := by
      have hd := hasDerivAt_mkEuclidean2 (Real.hasDerivAt_sin r).neg (Real.hasDerivAt_cos r)
      refine hd.congr_deriv ?_
      ext i; fin_cases i <;> simp [mkEuclidean2, unitCircleS1_def]
    have hd_coef : HasDerivAt (fun s ↦ y - s) (-1 : ℝ) r :=
      ((hasDerivAt_const r y).sub (hasDerivAt_id r)).congr_deriv (by ring)
    have hd_sum := (hasDerivAt_unitCircleS1 r).add (hd_coef.smul hd_tan)
    refine hd_sum.congr_deriv ?_
    ext i; fin_cases i <;> simp [unitCircleS1_def, unitCircleTangent, mkEuclidean2] <;> ring
  have hroll : IsRollingCurve S1 Set.univ unitCircleS1 xy := by
    rw [isRollingCurve_def]
    refine ⟨fun r _ ↦ (hd_xy r).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · intro r _
      rw [mem_affineTangentSpace_iff]
      have hsub : xy r - unitCircleS1 r = (y - r) • unitCircleTangent r := add_sub_cancel_left _ _
      rw [hsub]
      refine Submodule.smul_mem _ _ ?_
      rw [mem_tangentSubspace_unitSphere_iff (unitCircleS1_mem_unitSphere r)]
      change ⟪mkEuclidean2 (Real.cos r) (Real.sin r),
        mkEuclidean2 (-Real.sin r) (Real.cos r)⟫_ℝ = 0
      rw [inner_mkEuclidean2]
      ring
    · intro r _ w hw
      rw [derivWithin_univ, (hd_xy r).deriv, inner_smul_left, RCLike.conj_to_real,
        (mem_tangentSubspace_unitSphere_iff (unitCircleS1_mem_unitSphere r) w).mp hw, mul_zero]
  have hxy0 : xy 0 = circleTangentLineCurve y := by
    ext i
    fin_cases i <;>
      simp [xy, unitCircleS1_def, unitCircleTangent, mkEuclidean2, circleTangentLineCurve_def]
  exact eqOn_rollingCurve_of_isRollingCurve Set.ordConnected_univ hnt (Set.mem_univ 0) hroll hxy0
    (Set.mem_univ τ)

/-- Bundled counterexample on the unit circle $S^1 \subset \mathbb{R}^2$: all standing
ambient-dimension, open-interval, $C^2$ embedded-submanifold, $C^2$ regular-curve, and $C^1$
affine-tangent-curve hypotheses hold for `(Metric.sphere 0 1, Set.univ, unitCircleS1)` and
`circleTangentLineCurve`, while at $s = 0$ and $t = \pi / 2$ projecting the derivative of the
rolled curve onto $T_{\gamma(0)} S^1$ rather than $T_{\gamma(\pi / 2)} S^1$ yields a distinct
vector. -/
theorem counterexample_rollingTangentMap_deriv_proj_at_base :
    0 < (2 : ℕ) ∧
      IsOpen (Set.univ : Set ℝ) ∧
      (Set.univ : Set ℝ).OrdConnected ∧
      (Set.univ : Set ℝ).Nontrivial ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2 1
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ContDiffOn ℝ 2 unitCircleS1 Set.univ ∧
      Set.MapsTo unitCircleS1 Set.univ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (∀ τ, deriv unitCircleS1 τ ≠ 0) ∧
      ContDiffOn ℝ 1 circleTangentLineCurve Set.univ ∧
      (∀ τ, circleTangentLineCurve τ ∈
        affineTangentSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) unitCircleS1 0) ∧
      parallelTransportVec (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) Set.univ
          unitCircleS1 (Real.pi / 2) 0 (deriv circleTangentLineCurve (Real.pi / 2)) ≠
        tangentProj (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) unitCircleS1 0
          (deriv (fun τ ↦ rollingTangentMap (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
            Set.univ unitCircleS1 τ 0 (circleTangentLineCurve τ)) (Real.pi / 2)) := by
  let S1 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hnt : (Set.univ : Set ℝ).Nontrivial :=
    nontrivial_of_isOpen_nonempty isOpen_univ ⟨0, Set.mem_univ 0⟩
  have hS1 : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2 1 S1 :=
    isEmbeddedSubmanifold_unitSphere 1 2
  have hγ_cd : ContDiffOn ℝ 2 unitCircleS1 Set.univ :=
    (contDiff_mkEuclidean2 Real.contDiff_cos Real.contDiff_sin).contDiffOn
  have hγM : Set.MapsTo unitCircleS1 Set.univ S1 := fun τ _ ↦ unitCircleS1_mem_unitSphere τ
  have hf_cd : ContDiffOn ℝ 1 circleTangentLineCurve Set.univ :=
    (contDiff_mkEuclidean2 contDiff_const contDiff_id).contDiffOn
  have hf_mem : ∀ τ, circleTangentLineCurve τ ∈ affineTangentSpace S1 unitCircleS1 0 := by
    intro τ
    rw [mem_affineTangentSpace_iff,
      mem_tangentSubspace_unitSphere_iff (unitCircleS1_mem_unitSphere 0)]
    have hsub : circleTangentLineCurve τ - unitCircleS1 0 = mkEuclidean2 0 τ := by
      ext i; fin_cases i <;> simp [circleTangentLineCurve_def, unitCircleS1_def, mkEuclidean2]
    rw [hsub]
    change ⟪mkEuclidean2 (Real.cos 0) (Real.sin 0), mkEuclidean2 0 τ⟫_ℝ = 0
    rw [inner_mkEuclidean2]; simp
  refine ⟨by decide, isOpen_univ, Set.ordConnected_univ, hnt, hS1, hγ_cd, hγM,
    deriv_unitCircleS1_ne_zero, hf_cd, hf_mem, ?_⟩
  have hg_eq : (fun τ ↦ rollingTangentMap S1 Set.univ unitCircleS1 τ 0
      (circleTangentLineCurve τ)) = unitCircleS1 := by
    ext τ i
    rw [rollingTangentMap_unitCircleS1_apply τ τ, sub_self, zero_smul, add_zero]
  have hdg_pi : deriv (fun τ ↦ rollingTangentMap S1 Set.univ unitCircleS1 τ 0
      (circleTangentLineCurve τ)) (Real.pi / 2) = -unitCircleS1 0 := by
    rw [hg_eq, (hasDerivAt_unitCircleS1 (Real.pi / 2)).deriv]
    ext i
    fin_cases i <;> simp [unitCircleTangent, unitCircleS1_def, mkEuclidean2]
  have hproj_zero :
      tangentProj S1 unitCircleS1 0
        (deriv (fun τ ↦ rollingTangentMap S1 Set.univ unitCircleS1 τ 0
          (circleTangentLineCurve τ)) (Real.pi / 2)) = 0 := by
    rw [hdg_pi, tangentProj_eq_zero_iff, Submodule.mem_orthogonal']
    intro w hw
    rw [inner_neg_left, (mem_tangentSubspace_unitSphere_iff (unitCircleS1_mem_unitSphere 0) w).mp
      hw, neg_zero]
  have hdf : deriv circleTangentLineCurve (Real.pi / 2) = mkEuclidean2 0 1 :=
    (hasDerivAt_mkEuclidean2 (hasDerivAt_const (Real.pi / 2) (1 : ℝ))
      (hasDerivAt_id (Real.pi / 2))).deriv
  have he0_mem : mkEuclidean2 0 1 ∈ tangentSubspace S1 (unitCircleS1 0) := by
    rw [mem_tangentSubspace_unitSphere_iff (unitCircleS1_mem_unitSphere 0)]
    change ⟪mkEuclidean2 (Real.cos 0) (Real.sin 0), mkEuclidean2 0 1⟫_ℝ = 0
    rw [inner_mkEuclidean2]; simp
  have hlhs_ne :
      parallelTransportVec S1 Set.univ unitCircleS1 (Real.pi / 2) 0
        (deriv circleTangentLineCurve (Real.pi / 2)) ≠ 0 := by
    rw [hdf]
    intro h0
    have hnorm := norm_parallelTransportVec_eq hS1 Set.ordConnected_univ hnt
      (hγ_cd.of_le one_le_two) hγM (Set.mem_univ 0) (Set.mem_univ (Real.pi / 2)) he0_mem
    have hsq : ‖mkEuclidean2 0 1‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_mkEuclidean2]; ring
    rw [h0, norm_zero] at hnorm
    rw [← hnorm] at hsq
    norm_num at hsq
  rw [hproj_zero]
  exact hlhs_ne

end CircleCounterexample

/-! ### Trace-curve velocity, trace-field derivative, and covariant derivative identities -/

section TraceIdentities

variable {ν n : ℕ} {M : Set (EuclideanSpace ℝ (Fin ν))} {I : Set ℝ}
  {γ : ℝ → EuclideanSpace ℝ (Fin ν)}

/-- For $s, t \in I$, the velocity $(\mathcal{T}_s \gamma)'(t)$ of the trace curve in $H_s$ equals
the trace $(\mathcal{T}_s \gamma')(t)$ of the velocity vector field of $\gamma$. -/
theorem derivWithin_traceCurve_eq_traceField_derivWithin
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    derivWithin (traceCurve M I γ s) I t = traceField M I γ s (derivWithin γ I) t := by
  have hf_cd : ContDiffOn ℝ 1 (traceCurve M I γ s) I :=
    contDiffOn_one_traceCurve hM hI hIn hγ hγM hs
  have hf_mem : ∀ τ ∈ I, traceCurve M I γ s τ ∈ affineTangentSpace M γ s :=
    fun τ hτ ↦ traceCurve_mem_affineTangentSpace hM hI hIn hγ hγM hs hτ
  have hpt_eq :=
    parallelTransportVec_derivWithin_eq_tangentProj hM hI hIn hγ hγM hs hf_cd hf_mem ht
  have hg_congr :
      derivWithin (fun τ ↦ rollingTangentMap M I γ τ s (traceCurve M I γ s τ)) I t =
        derivWithin γ I t :=
    derivWithin_congr (fun τ hτ ↦ rollingTangentMap_traceCurve hM hI hIn hγ hγM hs hτ)
      (rollingTangentMap_traceCurve hM hI hIn hγ hγM hs ht)
  rw [hg_congr,
    tangentProj_of_mem (derivWithin_mem_tangentSubspace hγM
      (hγ.differentiableOn one_ne_zero t ht))] at hpt_eq
  have hd_mem : derivWithin (traceCurve M I γ s) I t ∈ tangentSubspace M (γ s) :=
    derivWithin_mem_tangentSubspace_of_mem_affineTangentSpace
      (hf_cd.differentiableOn one_ne_zero t ht) hf_mem ht
  rw [traceField_def, ← hpt_eq, parallelTransportVec_symm_apply hM hI hIn hγ hγM hs ht hd_mem]

/-- Rolling preserves Euclidean speed: $\|(\mathcal{T}_s \gamma)'(t)\| = \|\gamma'(t)\|$ for all
$s, t \in I$. -/
theorem norm_derivWithin_traceCurve
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    ‖derivWithin (traceCurve M I γ s) I t‖ = ‖derivWithin γ I t‖ := by
  rw [derivWithin_traceCurve_eq_traceField_derivWithin hM hI hIn hγ hγM hs ht]
  exact norm_traceField hM hI hIn hγ hγM hs ht
    (derivWithin_mem_tangentSubspace hγM (hγ.differentiableOn one_ne_zero t ht))

/-- At any $s, t \in I$, the trace curve $\mathcal{T}_s \gamma$ is regular at $t$ if and only if
$\gamma$ is regular at $t$. -/
theorem derivWithin_traceCurve_ne_zero_iff
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    derivWithin (traceCurve M I γ s) I t ≠ 0 ↔ derivWithin γ I t ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_derivWithin_traceCurve hM hI hIn hγ hγM hs ht, norm_ne_zero_iff]

/-- For any $C^1$ tangent vector field $v$ along $\gamma$ and $s, t \in I$, parallel transporting
the ordinary derivative $(\mathcal{T}_s v)'(t)$ from $s$ to $t$ yields the orthogonal projection
$\pi_t(v'(t))$ onto $T_{\gamma(t)} M$. -/
theorem parallelTransportVec_derivWithin_traceField_eq_tangentProj
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {v : ℝ → EuclideanSpace ℝ (Fin ν)}
    (hv : ContDiffOn ℝ 1 v I) (hv_tan : IsTangentFieldAlong M I γ v)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    parallelTransportVec M I γ t s (derivWithin (traceField M I γ s v) I t) =
      tangentProj M γ t (derivWithin v I t) := by
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hIn
  have htf_cd : ContDiffOn ℝ 1 (traceField M I γ s v) I :=
    contDiffOn_one_traceField hM hI hIn hγ hγM hs hv hv_tan
  let f₁ : ℝ → EuclideanSpace ℝ (Fin ν) := fun _ ↦ γ s
  let f₂ : ℝ → EuclideanSpace ℝ (Fin ν) := fun τ ↦ γ s + traceField M I γ s v τ
  have hf₁_cd : ContDiffOn ℝ 1 f₁ I := contDiffOn_const
  have hf₂_cd : ContDiffOn ℝ 1 f₂ I := contDiffOn_const.add htf_cd
  have hf₁_mem : ∀ τ ∈ I, f₁ τ ∈ affineTangentSpace M γ s :=
    fun _ _ ↦ self_mem_affineTangentSpace M γ s
  have hf₂_mem : ∀ τ ∈ I, f₂ τ ∈ affineTangentSpace M γ s :=
    fun τ hτ ↦ add_mem_affineTangentSpace (self_mem_affineTangentSpace M γ s)
      (traceField_mem_tangentSubspace hM hI hIn hγ hγM hs hτ v)
  let g₁ : ℝ → EuclideanSpace ℝ (Fin ν) := fun τ ↦ rollingTangentMap M I γ τ s (f₁ τ)
  let g₂ : ℝ → EuclideanSpace ℝ (Fin ν) := fun τ ↦ rollingTangentMap M I γ τ s (f₂ τ)
  have hg₁_cd : ContDiffOn ℝ 1 g₁ I :=
    contDiffOn_rollingTangentMap_comp hM hI hIn hγ hγM hs hf₁_cd hf₁_mem
  have hg₂_cd : ContDiffOn ℝ 1 g₂ I :=
    contDiffOn_rollingTangentMap_comp hM hI hIn hγ hγM hs hf₂_cd hf₂_mem
  have hv_eq : EqOn v (fun τ ↦ g₂ τ - g₁ τ) I := by
    intro τ hτ
    dsimp only [g₁, g₂, f₁, f₂]
    rw [← parallelTransportVec_eq_rollingTangentMap_add_sub hM hI hIn hγ hγM hs hτ
        (self_mem_affineTangentSpace M γ s)
        (traceField_mem_tangentSubspace hM hI hIn hγ hγM hs hτ v),
      parallelTransportVec_traceField hM hI hIn hγ hγM hs hτ
        ((isTangentFieldAlong_iff.mp hv_tan) τ hτ)]
  have hdv : derivWithin v I t = derivWithin g₂ I t - derivWithin g₁ I t :=
    ((((hg₂_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt).sub
      ((hg₁_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt)).congr
      hv_eq (hv_eq ht)).derivWithin (hu t ht)
  have hdf₁ : derivWithin f₁ I t = 0 :=
    (hasDerivWithinAt_const t I (γ s)).derivWithin (hu t ht)
  have hdf₂ : derivWithin f₂ I t = derivWithin (traceField M I γ s v) I t :=
    (((htf_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt.const_add (γ s)).derivWithin
      (hu t ht))
  have hlem1 :=
    parallelTransportVec_derivWithin_eq_tangentProj hM hI hIn hγ hγM hs hf₁_cd hf₁_mem ht
  have hlem2 :=
    parallelTransportVec_derivWithin_eq_tangentProj hM hI hIn hγ hγM hs hf₂_cd hf₂_mem ht
  rw [hdf₁, parallelTransportVec_zero] at hlem1
  rw [hdf₂] at hlem2
  rw [hdv, map_sub, ← hlem2, ← hlem1, sub_zero]

/-- Parallel transporting $(\mathcal{T}_s v)'(t)$ from $s$ to $t$ yields the covariant derivative
$\frac{Dv}{dt}(t)$ along $\gamma$. -/
theorem parallelTransportVec_derivWithin_traceField_eq_covariantDerivAlong
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {v : ℝ → EuclideanSpace ℝ (Fin ν)}
    (hv : ContDiffOn ℝ 1 v I) (hv_tan : IsTangentFieldAlong M I γ v)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    parallelTransportVec M I γ t s (derivWithin (traceField M I γ s v) I t) =
      covariantDerivAlong M I γ v t := by
  rw [covariantDerivAlong_def]
  exact parallelTransportVec_derivWithin_traceField_eq_tangentProj hM hI hIn hγ hγM hv hv_tan
    hs ht

/-- Open-interval specialization of the trace-curve velocity and trace-field derivative formulas
in terms of ordinary derivatives `deriv`, with no explicit nondegeneracy binder on $I$. -/
theorem proposition_traceCurve_and_traceField_isOpen
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hIopen : IsOpen I) (hI : I.OrdConnected) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {v : ℝ → EuclideanSpace ℝ (Fin ν)}
    (hv : ContDiffOn ℝ 1 v I) (hv_tan : IsTangentFieldAlong M I γ v)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    deriv (traceCurve M I γ s) t = traceField M I γ s (deriv γ) t ∧
      parallelTransportVec M I γ t s (deriv (traceField M I γ s v) t) =
        tangentProj M γ t (deriv v t) := by
  have hIn : I.Nontrivial := nontrivial_of_isOpen_nonempty hIopen ⟨s, hs⟩
  refine ⟨?_, ?_⟩
  · rw [← derivWithin_of_isOpen hIopen ht,
      derivWithin_traceCurve_eq_traceField_derivWithin hM hI hIn hγ hγM hs ht,
      traceField_def, traceField_def, derivWithin_of_isOpen hIopen ht]
  · rw [← derivWithin_of_isOpen hIopen ht,
      ← derivWithin_of_isOpen hIopen ht (f := v)]
    exact parallelTransportVec_derivWithin_traceField_eq_tangentProj hM hI hIn hγ hγM hv hv_tan
      hs ht

/-- The trace of the covariant derivative $\frac{Dv}{dt}$ along $\gamma$ equals the ordinary
derivative of the trace vector field $\mathcal{T}_s v$ inside the fixed tangent space
$T_{\gamma(s)} M$. -/
theorem traceField_covariantDerivAlong_eq_derivWithin_traceField
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {v : ℝ → EuclideanSpace ℝ (Fin ν)}
    (hv : ContDiffOn ℝ 1 v I) (hv_tan : IsTangentFieldAlong M I γ v)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    traceField M I γ s (covariantDerivAlong M I γ v) t =
      derivWithin (traceField M I γ s v) I t := by
  have htf_cd : ContDiffOn ℝ 1 (traceField M I γ s v) I :=
    contDiffOn_one_traceField hM hI hIn hγ hγM hs hv hv_tan
  have hd_mem : derivWithin (traceField M I γ s v) I t ∈ tangentSubspace M (γ s) :=
    derivWithin_mem_tangentSubspace_of_mem (htf_cd.differentiableOn one_ne_zero t ht)
      (fun τ hτ ↦ traceField_mem_tangentSubspace hM hI hIn hγ hγM hs hτ v) ht
  rw [traceField_def, covariantDerivAlong_def,
    ← parallelTransportVec_derivWithin_traceField_eq_tangentProj hM hI hIn hγ hγM hv hv_tan hs ht,
    parallelTransportVec_symm_apply hM hI hIn hγ hγM hs ht hd_mem]

/-- A $C^1$ tangent vector field $v$ along $\gamma$ on $I$ is parallel in the covariant-derivative
sense if and only if the ordinary derivative of its trace field $\mathcal{T}_s v$ vanishes
identically on $I$. -/
theorem isCovariantParallelAlong_iff_derivWithin_traceField_eq_zero
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {v : ℝ → EuclideanSpace ℝ (Fin ν)}
    (hv : ContDiffOn ℝ 1 v I) (hv_tan : IsTangentFieldAlong M I γ v) {s : ℝ} (hs : s ∈ I) :
    IsCovariantParallelAlong M I γ v ↔
      ∀ t ∈ I, derivWithin (traceField M I γ s v) I t = 0 := by
  rw [isCovariantParallelAlong_def]
  have hv_diff : DifferentiableOn ℝ v I := hv.differentiableOn one_ne_zero
  refine ⟨fun h t ht ↦ ?_, fun h ↦ ⟨hv_diff, hv_tan, fun t ht ↦ ?_⟩⟩
  · rw [← traceField_covariantDerivAlong_eq_derivWithin_traceField hM hI hIn hγ hγM hv hv_tan
        hs ht,
      (traceField_eq_zero_iff hM hI hIn hγ hγM hs ht
        (covariantDerivAlong_mem M I γ v t)).mpr (h.2.2 t ht)]
  · rw [← traceField_eq_zero_iff hM hI hIn hγ hγM hs ht (covariantDerivAlong_mem M I γ v t),
      traceField_covariantDerivAlong_eq_derivWithin_traceField hM hI hIn hγ hγM hv hv_tan hs ht]
    exact h t ht

/-- A $C^1$ tangent vector field $v$ along $\gamma$ on $I$ is parallel in the covariant-derivative
sense if and only if its trace vector field $\mathcal{T}_s v$ is identically equal to $v(s)$ on
$I$. -/
theorem isCovariantParallelAlong_iff_traceField_const
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {v : ℝ → EuclideanSpace ℝ (Fin ν)}
    (hv : ContDiffOn ℝ 1 v I) (hv_tan : IsTangentFieldAlong M I γ v) {s : ℝ} (hs : s ∈ I) :
    IsCovariantParallelAlong M I γ v ↔ ∀ t ∈ I, traceField M I γ s v t = v s := by
  rw [isCovariantParallelAlong_iff_derivWithin_traceField_eq_zero hM hI hIn hγ hγM hv hv_tan hs]
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hIn
  have htf_diff : DifferentiableOn ℝ (traceField M I γ s v) I :=
    (contDiffOn_one_traceField hM hI hIn hγ hγM hs hv hv_tan).differentiableOn one_ne_zero
  constructor
  · intro hzero t ht
    exact (eq_of_derivWithin_eq_zero_on hI htf_diff hzero hs ht).trans
      (traceField_self ((isTangentFieldAlong_iff.mp hv_tan) s hs))
  · intro hconst t ht
    exact ((hasDerivWithinAt_const t I (v s)).congr hconst (hconst t ht)).derivWithin (hu t ht)

end TraceIdentities

/-! ### Trace normalized-speed identities and main geodesic straight-line theorem -/

section GeodesicTraceTheorem

variable {ν n : ℕ} {M : Set (EuclideanSpace ℝ (Fin ν))} {I : Set ℝ}
  {γ : ℝ → EuclideanSpace ℝ (Fin ν)}

/-- Rolling preserves arc length: on any subinterval between $a, b \in I$, the Euclidean arc
length of the trace curve $\mathcal{T}_s \gamma$ equals the arc length of $\gamma$. -/
theorem curveArcLength_traceCurve_eq
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s a b : ℝ} (hs : s ∈ I) (ha : a ∈ I) (hb : b ∈ I) :
    curveArcLength I (traceCurve M I γ s) a b = curveArcLength I γ a b := by
  rw [curveArcLength_def, curveArcLength_def]
  exact intervalIntegral.integral_congr fun t ht ↦
    norm_derivWithin_traceCurve hM hI hIn hγ hγM hs (hI.uIcc_subset ha hb ht)

/-- For $s, t \in I$, the trace of the normalized speed $\gamma' / \|\gamma'\|$ equals the
normalized speed $(\mathcal{T}_s \gamma)' / \|(\mathcal{T}_s \gamma)'\|$ of the trace curve. -/
theorem traceField_normalizedSpeed_eq
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    traceField M I γ s (normalizedSpeed I γ) t = normalizedSpeed I (traceCurve M I γ s) t := by
  rw [normalizedSpeed_def, traceField_smul hM hI hIn hγ hγM hs ht,
    ← derivWithin_traceCurve_eq_traceField_derivWithin hM hI hIn hγ hγM hs ht,
    ← norm_derivWithin_traceCurve hM hI hIn hγ hγM hs ht, ← normalizedSpeed_apply]

/-- For a regular $C^2$ curve $\gamma$ on $I$ and $s, t \in I$, the trace of the covariant
derivative of $\gamma' / \|\gamma'\|$ equals the ordinary derivative of the normalized speed of
the trace curve $\mathcal{T}_s \gamma$. -/
theorem traceField_covariantDerivAlong_normalizedSpeed_eq
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 2 γ I)
    (hγM : Set.MapsTo γ I M) (hreg : ∀ t ∈ I, derivWithin γ I t ≠ 0)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    traceField M I γ s (covariantDerivAlong M I γ (normalizedSpeed I γ)) t =
      derivWithin (normalizedSpeed I (traceCurve M I γ s)) I t := by
  have hγ1 : ContDiffOn ℝ 1 γ I := hγ.of_le one_le_two
  have hns_cd : ContDiffOn ℝ 1 (normalizedSpeed I γ) I :=
    contDiffOn_normalizedSpeed hI hIn hγ hreg
  have hns_tan : IsTangentFieldAlong M I γ (normalizedSpeed I γ) :=
    isTangentFieldAlong_iff.mpr fun τ hτ ↦
      normalizedSpeed_mem_tangentSubspace hγM (hγ1.differentiableOn one_ne_zero τ hτ)
  rw [traceField_covariantDerivAlong_eq_derivWithin_traceField hM hI hIn hγ1 hγM hns_cd hns_tan
    hs ht]
  exact derivWithin_congr
    (fun τ hτ ↦ traceField_normalizedSpeed_eq hM hI hIn hγ1 hγM hs hτ)
    (traceField_normalizedSpeed_eq hM hI hIn hγ1 hγM hs ht)

/-- Main geodesic trace theorem: a regular $C^2$ curve $\gamma$ mapping a nondegenerate interval
$I \subset \mathbb{R}$ into an $n$-dimensional $C^2$ embedded submanifold
$M \subset \mathbb{R}^\nu$ is a geodesic along $M$ if and only if its trace curve
$\mathcal{T}_s \gamma$ in the fixed affine tangent space $H_s$ ($s \in I$) is an oriented
straight-line curve. -/
theorem isGeodesicAlong_iff_isStraightLineCurve_traceCurve
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 2 γ I)
    (hγM : Set.MapsTo γ I M) (hreg : ∀ t ∈ I, derivWithin γ I t ≠ 0) {s : ℝ} (hs : s ∈ I) :
    IsGeodesicAlong M I γ ↔ IsStraightLineCurve I (traceCurve M I γ s) := by
  have hγ1 : ContDiffOn ℝ 1 γ I := hγ.of_le one_le_two
  have htc_cd2 : ContDiffOn ℝ 2 (traceCurve M I γ s) I :=
    contDiffOn_two_traceCurve hM hI hIn hγ hγM hs
  have htc_reg : ∀ t ∈ I, derivWithin (traceCurve M I γ s) I t ≠ 0 :=
    fun t ht ↦ (derivWithin_traceCurve_ne_zero_iff hM hI hIn hγ1 hγM hs ht).mpr (hreg t ht)
  rw [isGeodesicAlong_iff_covariantDerivAlong_eq_zero hI hIn hγ hγM hreg,
    isStraightLineCurve_iff_derivWithin_normalizedSpeed_eq_zero hI hIn htc_cd2 htc_reg]
  refine forall₂_congr fun t ht ↦ ?_
  rw [← traceField_eq_zero_iff hM hI hIn hγ1 hγM hs ht
      (covariantDerivAlong_mem M I γ (normalizedSpeed I γ) t),
    traceField_covariantDerivAlong_normalizedSpeed_eq hM hI hIn hγ hγM hreg hs ht]

/-- A regular $C^2$ curve $\gamma$ mapping $I$ into $M$ is a geodesic along $M$ if and only if the
normalized speed of its trace curve $\mathcal{T}_s \gamma$ ($s \in I$) is constant on $I$. -/
theorem isGeodesicAlong_iff_normalizedSpeed_traceCurve_const
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 2 γ I)
    (hγM : Set.MapsTo γ I M) (hreg : ∀ t ∈ I, derivWithin γ I t ≠ 0) {s : ℝ} (hs : s ∈ I) :
    IsGeodesicAlong M I γ ↔
      ∃ u₀ : EuclideanSpace ℝ (Fin ν),
        ∀ t ∈ I, normalizedSpeed I (traceCurve M I γ s) t = u₀ := by
  have hγ1 : ContDiffOn ℝ 1 γ I := hγ.of_le one_le_two
  have htc_cd1 : ContDiffOn ℝ 1 (traceCurve M I γ s) I :=
    contDiffOn_one_traceCurve hM hI hIn hγ1 hγM hs
  have htc_reg : ∀ t ∈ I, derivWithin (traceCurve M I γ s) I t ≠ 0 :=
    fun t ht ↦ (derivWithin_traceCurve_ne_zero_iff hM hI hIn hγ1 hγM hs ht).mpr (hreg t ht)
  rw [isGeodesicAlong_iff_isStraightLineCurve_traceCurve hM hI hIn hγ hγM hreg hs,
    isStraightLineCurve_iff_normalizedSpeed_const hI hIn htc_cd1 htc_reg]

/-- A regular $C^2$ curve $\gamma$ mapping $I$ into $M$ is a geodesic along $M$ if and only if its
trace curve $\mathcal{T}_s \gamma$ ($s \in I$) realizes the shortest Euclidean chord distance
between every pair of ordered parameters $a \le b$ in $I$. -/
theorem isGeodesicAlong_iff_curveArcLength_traceCurve_eq_norm_sub
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 2 γ I)
    (hγM : Set.MapsTo γ I M) (hreg : ∀ t ∈ I, derivWithin γ I t ≠ 0) {s : ℝ} (hs : s ∈ I) :
    IsGeodesicAlong M I γ ↔
      ∀ a ∈ I, ∀ b ∈ I, a ≤ b →
        curveArcLength I (traceCurve M I γ s) a b =
          ‖traceCurve M I γ s b - traceCurve M I γ s a‖ := by
  have hγ1 : ContDiffOn ℝ 1 γ I := hγ.of_le one_le_two
  have htc_cd1 : ContDiffOn ℝ 1 (traceCurve M I γ s) I :=
    contDiffOn_one_traceCurve hM hI hIn hγ1 hγM hs
  have htc_reg : ∀ t ∈ I, derivWithin (traceCurve M I γ s) I t ≠ 0 :=
    fun t ht ↦ (derivWithin_traceCurve_ne_zero_iff hM hI hIn hγ1 hγM hs ht).mpr (hreg t ht)
  rw [isGeodesicAlong_iff_isStraightLineCurve_traceCurve hM hI hIn hγ hγM hreg hs,
    isStraightLineCurve_iff_curveArcLength_eq_norm_sub hI hIn htc_cd1 htc_reg]

/-- Open-interval specialization of the main geodesic trace theorem, requiring no explicit
nondegeneracy binder on $I$. -/
theorem isGeodesicAlong_iff_isStraightLineCurve_traceCurve_isOpen
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M)
    (hIopen : IsOpen I) (hI : I.OrdConnected) (hγ : ContDiffOn ℝ 2 γ I)
    (hγM : Set.MapsTo γ I M) (hreg : ∀ t ∈ I, deriv γ t ≠ 0) {s : ℝ} (hs : s ∈ I) :
    IsGeodesicAlong M I γ ↔ IsStraightLineCurve I (traceCurve M I γ s) := by
  have hIn : I.Nontrivial := nontrivial_of_isOpen_nonempty hIopen ⟨s, hs⟩
  refine isGeodesicAlong_iff_isStraightLineCurve_traceCurve hM hI hIn hγ hγM (fun t ht ↦ ?_) hs
  rw [derivWithin_of_isOpen hIopen ht]
  exact hreg t ht

end GeodesicTraceTheorem

end Papers.arxiv_2510_10247
