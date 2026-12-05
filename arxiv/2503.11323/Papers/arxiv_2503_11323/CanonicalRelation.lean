module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Andre, Venky P. Krishnan, Clifford
   Nolan, "Artefact Analysis of Multistatic Three-Dimensional SAR Imaging with Two Linear
   Trajectories", arXiv:2503.11323, https://arxiv.org/abs/2503.11323v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Maps.Proper.Basic
public import Papers.arxiv_2503_11323.ForwardModel
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic

/-!
# Canonical Relations, Bölker Projection Condition, and Kinematic Surface Equations

Formalizes the microlocal canonical-relation framework of Section 2 and Section 4 of Daniel Andre,
Venkateswaran P. Krishnan, and Clifford Nolan, *Artefact Analysis of Multistatic Three-Dimensional
SAR Imaging with Two Linear Trajectories* (`arXiv:2503.11323v1`,
`JMIV.tex`):

1. **Cotangent canonical relation $C$ and global $(s, r, x, \nu)$ parameterization**:
   cotangent mirror involution `cotangentReflectZ`, canonical relation `canonicalRelationOnROI` and
   `canonicalRelation` on `TauCeti.CotangentBundle` (`JMIV.tex` §2 line 354, §4 eq.
   `\label{Eqs4.2}`), and global parameterization equivalence `canonicalParamEquiv` (`JMIV.tex` §4
   line 743).
2. **Projections $\pi_L, \pi_R$, composition $C^t \circ C$, and Bölker condition**:
   left/right canonical projections `projLeft` and `projRight` (`JMIV.tex` Fig. 2), transpose
   `relTranspose`, relation composition `relComp` (`JMIV.tex` eq. `\label{CR-composition}`), smooth
   manifold Bölker condition `IsBolkerProjection` (`Manifold.IsImmersion` + `Function.Injective` +
   `IsProperMap`, implying `Topology.IsClosedEmbedding`), and diagonal reduction
   `relComp_transpose_self_eq_diag_of_injective_projLeft`.
3. **Kinematic and slow-time Doppler surface equations**: `KinematicEquationsAt` and
   `KinematicEquations` (`JMIV.tex` eqs. `\label{Eq1}`–`\label{Eq3}` and `\label{Eq2.1}`–
   `\label{Eq2.3}`), vertical altitude-shift invariance (`kinematicEquationsAt_iff_sub_height`),
   reflexive and transceiver-plane mirror invariance (`KinematicEquationsAt.refl`,
   `KinematicEquationsAt.reflectHorizontalPlane_left`), and the exact equivalences between
   $C_U^t \circ C_U$ / $\pi_L$-fibres and `KinematicEquations`
   (`mem_relComp_canonicalRelationOnROI_iff`, `projLeft_canonicalRelationOnROI_eq_iff`,
   `eq_of_projLeft_eq_of_space_proj_eq`).

## Main declarations

* `Papers.arxiv_2503_11323.reflectZCLM`, `Papers.arxiv_2503_11323.cotangentReflectZ`.
* `Papers.arxiv_2503_11323.canonicalRelationOnROI`,
  `Papers.arxiv_2503_11323.canonicalRelation`,
  `Papers.arxiv_2503_11323.canonicalParamSet`,
  `Papers.arxiv_2503_11323.canonicalParamEquiv`.
* `Papers.arxiv_2503_11323.projLeft`, `Papers.arxiv_2503_11323.projRight`,
  `Papers.arxiv_2503_11323.relTranspose`, `Papers.arxiv_2503_11323.relComp`,
  `Papers.arxiv_2503_11323.IsBolkerProjection`,
  `Papers.arxiv_2503_11323.IsBolkerProjection.isClosedEmbedding`,
  `Papers.arxiv_2503_11323.relComp_transpose_self_eq_diag_of_injective_projLeft`.
* `Papers.arxiv_2503_11323.KinematicEquationsAt`,
  `Papers.arxiv_2503_11323.KinematicEquations`,
  `Papers.arxiv_2503_11323.kinematicEquationsAt_iff_sub_height`,
  `Papers.arxiv_2503_11323.mem_relComp_canonicalRelationOnROI_iff`,
  `Papers.arxiv_2503_11323.projLeft_canonicalRelationOnROI_eq_iff`,
  `Papers.arxiv_2503_11323.eq_of_projLeft_eq_of_space_proj_eq`.

## Source correspondence

* `JMIV.tex` (`arXiv:2503.11323v1`):
  - §2 (lines 352–376), `\label{Fig2}`: `canonicalRelation`, `projLeft`,
    `projRight`, `relTranspose`, `relComp`, `IsBolkerProjection`,
    `relComp_transpose_self_eq_diag_of_injective_projLeft`.
  - §3 (lines 389–404), `\label{Eq4}`:
    `KinematicEquationsAt`, `KinematicEquations`, `kinematicEquationsAt_iff_sub_height`,
    `KinematicEquations.refl`, `KinematicEquations.reflectZ_left`.
  - §4 (lines 733–755), `\label{Eq2.3}`:
    `canonicalParamEquiv`, `mem_relComp_canonicalRelationOnROI_iff`,
    `projLeft_canonicalRelationOnROI_eq_iff`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2503_11323

open Bundle EuclideanGeometry Set TauCeti TopologicalSpace
open scoped InnerProductSpace Manifold

private lemma innerSL_eq_iff {u v : EuclideanSpace ℝ (Fin 3)} :
    innerSL ℝ u = innerSL ℝ v ↔ u = v := by
  constructor
  · intro h
    have hsub : ⟪u - v, u - v⟫_ℝ = 0 := by
      rw [inner_sub_left, ← innerSL_apply_apply ℝ u, ← innerSL_apply_apply ℝ v,
        DFunLike.congr_fun h (u - v), sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub)
  · rintro rfl; rfl

/-! ### 1. Cotangent canonical relation $C$ and global $(s, r, x, \nu)$ parameterization -/

/-- Continuous linear involution `(x₀, x₁, x₂) ↦ (x₀, x₁, -x₂)` realizing `reflectZ` on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def reflectZCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := reflectZ
      map_add' := fun x y ↦ by rw [ext_iff_three]; simp [add_comm]
      map_smul' := fun c x ↦ by rw [ext_iff_three]; simp }

@[simp, grind =]
theorem reflectZCLM_apply (x : EuclideanSpace ℝ (Fin 3)) : reflectZCLM x = reflectZ x := by rfl

/-- Cotangent involution on $T^*\mathbb{R}^3$ induced by horizontal reflection `reflectZ`. -/
noncomputable def cotangentReflectZ :
    CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ≃
      CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) where
  toFun z := TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (reflectZ z.proj)
    ((z.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp reflectZCLM)
  invFun z := TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (reflectZ z.proj)
    ((z.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp reflectZCLM)
  left_inv z := by
    refine CotangentBundle.ext (reflectZ_apply_apply z.proj) fun v ↦ ?_
    let u : EuclideanSpace ℝ (Fin 3) := v
    change (z.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (reflectZCLM (reflectZCLM u)) =
      (z.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) u
    rw [reflectZCLM_apply, reflectZCLM_apply, reflectZ_apply_apply]
  right_inv z := by
    refine CotangentBundle.ext (reflectZ_apply_apply z.proj) fun v ↦ ?_
    let u : EuclideanSpace ℝ (Fin 3) := v
    change (z.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (reflectZCLM (reflectZCLM u)) =
      (z.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) u
    rw [reflectZCLM_apply, reflectZCLM_apply, reflectZ_apply_apply]

@[simp, grind =]
theorem cotangentReflectZ_proj
    (z : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    (cotangentReflectZ z).proj = reflectZ z.proj := by rfl

@[simp, grind =]
theorem cotangentReflectZ_mk_innerSL (x w : EuclideanSpace ℝ (Fin 3)) :
    cotangentReflectZ (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x (innerSL ℝ w)) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (reflectZ x) (innerSL ℝ (reflectZ w)) := by
  refine CotangentBundle.ext rfl fun v ↦ ?_
  let u : EuclideanSpace ℝ (Fin 3) := v
  change ⟪w, reflectZ u⟫_ℝ = ⟪reflectZ w, u⟫_ℝ
  rw [inner_eq_three, inner_eq_three]
  simp

/-- Canonical relation $C \subseteq T^*\mathcal{M} \times T^*\mathbb{R}^3$ restricted to a scene
region of interest $U \subseteq \mathbb{R}^3$, defined directly via `fderiv ℝ` and `deriv` of
`bornPhase` on `TauCeti.CotangentBundle`. -/
def canonicalRelationOnROI (δ c₀ sMin sMax rMin rMax T : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 3))) :
    Set (CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (acquisitionManifold sMin sMax rMin rMax T) ×
        CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :=
  { q | q.2.proj ∈ U ∧
      q.2.proj ≠ txTrajectory δ (q.1.proj.1 0) ∧
      q.2.proj ≠ rxTrajectory (q.1.proj.1 1) ∧
      ∃ ν : ℝ, ν ≠ 0 ∧
        deriv (fun ν' ↦
          bornPhase δ c₀ (q.1.proj.1 0) (q.1.proj.1 1) (q.1.proj.1 2) q.2.proj ν') ν = 0 ∧
        (q.1.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) =
          fderiv ℝ (fun m : EuclideanSpace ℝ (Fin 3) ↦
            bornPhase δ c₀ (m 0) (m 1) (m 2) q.2.proj ν) q.1.proj.1 ∧
        (q.2.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) =
          -fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
            bornPhase δ c₀ (q.1.proj.1 0) (q.1.proj.1 1) (q.1.proj.1 2) y ν) q.2.proj }

/-- Full canonical relation $C \subseteq T^*\mathcal{M} \times T^*\mathbb{R}^3$ ($U = \top$). -/
def canonicalRelation (δ c₀ sMin sMax rMin rMax T : ℝ) :
    Set (CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (acquisitionManifold sMin sMax rMin rMax T) ×
        CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :=
  canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T univ

theorem canonicalRelation_def (δ c₀ sMin sMax rMin rMax T : ℝ) :
    canonicalRelation δ c₀ sMin sMax rMin rMax T =
      canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T univ := by rfl

/-- Global parameter domain $\{(s, r, x, \nu)\}$ for `canonicalRelationOnROI` (`JMIV.tex` §4,
line 743). -/
def canonicalParamSet (δ c₀ sMin sMax rMin rMax T : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 3))) :
    Set (ℝ × ℝ × EuclideanSpace ℝ (Fin 3) × ℝ) :=
  { p | p.1 ∈ Ioo sMin sMax ∧
      p.2.1 ∈ Ioo rMin rMax ∧
      bistaticRange δ p.1 p.2.1 p.2.2.1 / c₀ ∈ Ioo 0 T ∧
      p.2.2.1 ∈ U ∧
      p.2.2.1 ≠ txTrajectory δ p.1 ∧
      p.2.2.1 ≠ rxTrajectory p.2.1 ∧
      p.2.2.2 ≠ 0 }

@[simp, grind =]
theorem mem_canonicalParamSet_iff {δ c₀ sMin sMax rMin rMax T : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} {p : ℝ × ℝ × EuclideanSpace ℝ (Fin 3) × ℝ} :
    p ∈ canonicalParamSet δ c₀ sMin sMax rMin rMax T U ↔
      p.1 ∈ Ioo sMin sMax ∧
        p.2.1 ∈ Ioo rMin rMax ∧
        bistaticRange δ p.1 p.2.1 p.2.2.1 / c₀ ∈ Ioo 0 T ∧
        p.2.2.1 ∈ U ∧
        p.2.2.1 ≠ txTrajectory δ p.1 ∧
        p.2.2.1 ≠ rxTrajectory p.2.1 ∧
        p.2.2.2 ≠ 0 := by rfl

/-- Global parameterization bijection `(s, r, x, ν) ≃ C` onto `canonicalRelationOnROI` (`JMIV.tex`
§4, line 743). -/
noncomputable def canonicalParamEquiv (δ c₀ sMin sMax rMin rMax T : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 3))) :
    canonicalParamSet δ c₀ sMin sMax rMin rMax T U ≃
      canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U where
  toFun p :=
    let s := p.1.1
    let r := p.1.2.1
    let x := p.1.2.2.1
    let ν := p.1.2.2.2
    let t := bistaticRange δ s r x / c₀
    have hm : euclid3 s r t ∈ acquisitionManifold sMin sMax rMin rMax T :=
      mem_acquisitionManifold_iff.mpr ⟨by simpa using p.2.1, by simpa using p.2.2.1,
        by simpa using p.2.2.2.1⟩
    ⟨(TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ⟨euclid3 s r t, hm⟩
        (innerSL ℝ (bornDataGradVec δ c₀ s r x ν)),
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x
        (innerSL ℝ (bornSpaceCovec δ c₀ s r x ν))),
      by
        refine ⟨p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, ν, p.2.2.2.2.2.2.2, ?_, ?_, ?_⟩
        · simp [t]
        · exact (fderiv_bornPhase_data (m := euclid3 s r t) ν p.2.2.2.2.2.1
            p.2.2.2.2.2.2.1).symm
        · exact (neg_fderiv_bornPhase_space (s := s) (r := r) (t := t) ν
            p.2.2.2.2.2.1 p.2.2.2.2.2.2.1).symm⟩
  invFun q :=
    ⟨(q.1.1.proj.1 0, q.1.1.proj.1 1, q.1.2.proj,
        (q.1.1.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (euclid3 0 0 1)), by
      rcases q.2 with ⟨hxU, htx, hrx, ν, hν, hstat, hdata, -⟩
      rcases mem_acquisitionManifold_iff.mp q.1.1.proj.2 with ⟨hs_mem, hr_mem, ht_mem⟩
      have ht : q.1.1.proj.1 2 =
          bistaticRange δ (q.1.1.proj.1 0) (q.1.1.proj.1 1) q.1.2.proj / c₀ :=
        (deriv_bornPhase_omega_eq_zero_iff _ _ _ _ _ _ _).mp hstat
      have hν_eq : (q.1.1.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (euclid3 0 0 1) = ν := by
        have hd := hdata.trans (fderiv_bornPhase_data ν htx hrx)
        exact (DFunLike.congr_fun hd (euclid3 0 0 1)).trans (innerSL_bornDataGradVec_e3 _ _ _ _ _ _)
      exact ⟨hs_mem, hr_mem, ht ▸ ht_mem, hxU, htx, hrx, hν_eq ▸ hν⟩⟩
  left_inv p := by
    apply Subtype.ext
    rcases p with ⟨⟨s, r, x, ν⟩, hp⟩
    simp only [euclid3_apply_zero, euclid3_apply_one, Prod.mk.injEq, true_and]
    exact innerSL_bornDataGradVec_e3 δ c₀ s r x ν
  right_inv q := by
    rcases q with ⟨⟨zM, zX⟩, hxU, htx, hrx, ν, hν, hstat, hdata, hspace⟩
    have ht : zM.proj.1 2 = bistaticRange δ (zM.proj.1 0) (zM.proj.1 1) zX.proj / c₀ :=
      (deriv_bornPhase_omega_eq_zero_iff _ _ _ _ _ _ _).mp hstat
    have hν_eq : (zM.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (euclid3 0 0 1) = ν := by
      have hd := hdata.trans (fderiv_bornPhase_data ν htx hrx)
      exact (DFunLike.congr_fun hd (euclid3 0 0 1)).trans (innerSL_bornDataGradVec_e3 _ _ _ _ _ _)
    apply Subtype.ext
    apply Prod.ext
    · refine CotangentBundle.ext (Subtype.ext ?_) fun v ↦ ?_
      · rw [ext_iff_three]; exact ⟨rfl, rfl, ht.symm⟩
      · have hd := hdata.trans (fderiv_bornPhase_data ν htx hrx)
        let u : EuclideanSpace ℝ (Fin 3) := v
        change innerSL ℝ (bornDataGradVec δ c₀ (zM.proj.1 0) (zM.proj.1 1) zX.proj
            ((zM.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (euclid3 0 0 1))) u =
          (zM.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) u
        rw [hν_eq]
        exact DFunLike.congr_fun hd.symm u
    · refine CotangentBundle.ext rfl fun v ↦ ?_
      have hs := hspace.trans (neg_fderiv_bornPhase_space ν htx hrx)
      let u : EuclideanSpace ℝ (Fin 3) := v
      change innerSL ℝ (bornSpaceCovec δ c₀ (zM.proj.1 0) (zM.proj.1 1) zX.proj
          ((zM.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (euclid3 0 0 1))) u =
        (zX.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) u
      rw [hν_eq]
      exact DFunLike.congr_fun hs.symm u

/-! ### 2. Projections $\pi_L, \pi_R$, composition $C^t \circ C$, and Bölker condition -/

/-- Left canonical projection $\pi_L \colon R \to A$ (`JMIV.tex` Fig. 2). -/
def projLeft {A B : Type*} (R : Set (A × B)) (c : R) : A := c.1.1

/-- Right canonical projection $\pi_R \colon R \to B$ (`JMIV.tex` Fig. 2). -/
def projRight {A B : Type*} (R : Set (A × B)) (c : R) : B := c.1.2

@[simp, grind =]
theorem projLeft_apply {A B : Type*} (R : Set (A × B)) (c : R) : projLeft R c = c.1.1 := by rfl

@[simp, grind =]
theorem projRight_apply {A B : Type*} (R : Set (A × B)) (c : R) : projRight R c = c.1.2 := by rfl

/-- Transpose relation $R^t = \{(b, a) \mid (a, b) \in R\}$ (`JMIV.tex` §2, line 358). -/
def relTranspose {A B : Type*} (R : Set (A × B)) : Set (B × A) :=
  { p | (p.2, p.1) ∈ R }

@[simp, grind =]
theorem mem_relTranspose_iff {A B : Type*} {R : Set (A × B)} {p : B × A} :
    p ∈ relTranspose R ↔ (p.2, p.1) ∈ R := by rfl

/-- Relation composition $S \circ R = \{(b_1, b_2) \mid \exists a,\; (b_1, a) \in S \wedge
(a, b_2) \in R\}$ (`JMIV.tex` eq. `\label{CR-composition}`). -/
def relComp {A B C : Type*} (S : Set (B × A)) (R : Set (A × C)) : Set (B × C) :=
  { p | ∃ a : A, (p.1, a) ∈ S ∧ (a, p.2) ∈ R }

@[simp, grind =]
theorem mem_relComp_iff {A B C : Type*} {S : Set (B × A)} {R : Set (A × C)} {p : B × C} :
    p ∈ relComp S R ↔ ∃ a : A, (p.1, a) ∈ S ∧ (a, p.2) ∈ R := by rfl

/-- Characterization of $R^t \circ R$ via shared left-projection fibres $\pi_L(c_1) = \pi_L(c_2)$.
-/
theorem mem_relComp_transpose_self_iff {A B : Type*} {R : Set (A × B)} {p : B × B} :
    p ∈ relComp (relTranspose R) R ↔
      ∃ c₁ c₂ : R, projLeft R c₁ = projLeft R c₂ ∧ p = (projRight R c₁, projRight R c₂) := by
  constructor
  · rintro ⟨a, hc₁, hc₂⟩
    exact ⟨⟨(a, p.1), hc₁⟩, ⟨(a, p.2), hc₂⟩, rfl, rfl⟩
  · rintro ⟨⟨⟨a₁, b₁⟩, hc₁⟩, ⟨⟨a₂, b₂⟩, hc₂⟩, ha, rfl⟩
    rw [projLeft_apply, projLeft_apply] at ha
    subst ha
    exact ⟨a₁, hc₁, hc₂⟩

/-- Smooth manifold Bölker condition (`JMIV.tex` §2, line 375): a map $f \colon C \to Y$ between
manifolds is a proper injective smooth immersion (`Manifold.IsImmersion`, `Function.Injective`, and
`IsProperMap`). -/
structure IsBolkerProjection {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G}
    {C Y : Type*} [TopologicalSpace C] [ChartedSpace H C]
    [TopologicalSpace Y] [ChartedSpace G Y] (n : WithTop ℕ∞) (f : C → Y) : Prop where
  /-- Smooth immersion condition (`Manifold.IsImmersion`). -/
  isImmersion : Manifold.IsImmersion I J n f
  /-- Global injectivity of the projection. -/
  injective : Function.Injective f
  /-- Properness of the projection. -/
  isProperMap : IsProperMap f

/-- Every `IsBolkerProjection` is a closed topological embedding (`Topology.IsClosedEmbedding`). -/
theorem IsBolkerProjection.isClosedEmbedding {E H G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G}
    {C Y : Type*} [TopologicalSpace C] [ChartedSpace H C]
    [TopologicalSpace Y] [ChartedSpace G Y]
    {n : WithTop ℕ∞} {f : C → Y} (hf : IsBolkerProjection (I := I) (J := J) n f) :
    Topology.IsClosedEmbedding f :=
  Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨hf.isProperMap.continuous, hf.injective, hf.isProperMap.isClosedMap⟩

/-- Whenever $\pi_L \colon R \to A$ is injective (in particular under `IsBolkerProjection`),
$R^t \circ R$ reduces strictly to the image diagonal $\{(\pi_R(c), \pi_R(c)) \mid c \in R\}$,
eliminating all off-diagonal imaging artefacts (`JMIV.tex` §1 line 294, §2 line 375). -/
theorem relComp_transpose_self_eq_diag_of_injective_projLeft {A B : Type*} {R : Set (A × B)}
    (hinj : Function.Injective (projLeft R)) :
    relComp (relTranspose R) R = Set.range (fun c : R ↦ (projRight R c, projRight R c)) := by
  ext p
  rw [mem_relComp_transpose_self_iff, Set.mem_range]
  constructor
  · rintro ⟨c₁, c₂, hL, hp⟩
    obtain rfl := hinj hL
    exact ⟨c₁, hp.symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, c, rfl, rfl⟩

/-! ### 3. Kinematic surface equations and microlocal-to-geometric equivalence -/

/-- The three kinematic and slow-time Doppler surface equations (`JMIV.tex` eqs. `\label{Eq1}`–
`\label{Eq3}` at $\delta = 0$, and eqs. `\label{Eq2.1}`–`\label{Eq2.3}` for general
$\delta = \cot \beta$) at transceiver altitude $h$. -/
structure KinematicEquationsAt (δ h r s : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- $x$ avoids the transmitter position $\gamma_1(s)$. -/
  x_ne_tx : x ≠ txTrajectoryAt δ h s
  /-- $x$ avoids the receiver position $\gamma_2(r)$. -/
  x_ne_rx : x ≠ rxTrajectoryAt h r
  /-- $y$ avoids the transmitter position $\gamma_1(s)$. -/
  y_ne_tx : y ≠ txTrajectoryAt δ h s
  /-- $y$ avoids the receiver position $\gamma_2(r)$. -/
  y_ne_rx : y ≠ rxTrajectoryAt h r
  /-- Equal bistatic range sum. -/
  range_eq : bistaticRangeAt δ h s r x = bistaticRangeAt δ h s r y
  /-- Equal transmitter slow-time Doppler cosine. -/
  tx_doppler_eq :
    (δ * (x 0 - 2 * s * δ) + (x 1 - 2 * s)) / dist x (txTrajectoryAt δ h s) =
      (δ * (y 0 - 2 * s * δ) + (y 1 - 2 * s)) / dist y (txTrajectoryAt δ h s)
  /-- Equal receiver slow-time Doppler cosine. -/
  rx_doppler_eq :
    (x 0 - 2 * r) / dist x (rxTrajectoryAt h r) =
      (y 0 - 2 * r) / dist y (rxTrajectoryAt h r)

/-- Altitude-zero kinematic and slow-time Doppler equations (`JMIV.tex` §3–§4). -/
def KinematicEquations (δ r s : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) : Prop :=
  KinematicEquationsAt δ 0 r s x y

theorem kinematicEquations_def (δ r s : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    KinematicEquations δ r s x y = KinematicEquationsAt δ 0 r s x y := by rfl

/-- Explicit altitude-zero expansion of `KinematicEquations` in terms of `txTrajectory`,
`rxTrajectory`, and `bistaticRange`. -/
theorem kinematicEquations_iff {δ r s : ℝ} {x y : EuclideanSpace ℝ (Fin 3)} :
    KinematicEquations δ r s x y ↔
      x ≠ txTrajectory δ s ∧
        x ≠ rxTrajectory r ∧
        y ≠ txTrajectory δ s ∧
        y ≠ rxTrajectory r ∧
        bistaticRange δ s r x = bistaticRange δ s r y ∧
        (δ * (x 0 - 2 * s * δ) + (x 1 - 2 * s)) / dist x (txTrajectory δ s) =
          (δ * (y 0 - 2 * s * δ) + (y 1 - 2 * s)) / dist y (txTrajectory δ s) ∧
        (x 0 - 2 * r) / dist x (rxTrajectory r) =
          (y 0 - 2 * r) / dist y (rxTrajectory r) := by
  rw [kinematicEquations_def]
  constructor
  · rintro ⟨hx1, hx2, hy1, hy2, hrng, htx_d, hrx_d⟩
    simp only [txTrajectoryAt_zero_height, rxTrajectoryAt_zero_height,
      bistaticRangeAt_zero_height] at hx1 hx2 hy1 hy2 hrng htx_d hrx_d
    exact ⟨hx1, hx2, hy1, hy2, hrng, htx_d, hrx_d⟩
  · rintro ⟨hx1, hx2, hy1, hy2, hrng, htx_d, hrx_d⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simpa only [txTrajectoryAt_zero_height, rxTrajectoryAt_zero_height,
        bistaticRangeAt_zero_height]

/-- Vertical translation reduces `KinematicEquationsAt δ h r s x y` to altitude-zero
`KinematicEquations δ r s (x - (0, 0, h)) (y - (0, 0, h))` (`JMIV.tex` §3, line 389). -/
theorem kinematicEquationsAt_iff_sub_height {δ h r s : ℝ} {x y : EuclideanSpace ℝ (Fin 3)} :
    KinematicEquationsAt δ h r s x y ↔
      KinematicEquations δ r s (x - euclid3 0 0 h) (y - euclid3 0 0 h) := by
  have htx_iff : ∀ z : EuclideanSpace ℝ (Fin 3),
      z ≠ txTrajectoryAt δ h s ↔ z - euclid3 0 0 h ≠ txTrajectory δ s := by
    intro z
    refine not_congr ?_
    rw [ext_iff_three, ext_iff_three]
    simp only [txTrajectoryAt_apply_zero, txTrajectoryAt_apply_one, txTrajectoryAt_apply_two,
      PiLp.sub_apply, euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two, sub_zero,
      txTrajectory_apply_zero, txTrajectory_apply_one, txTrajectory_apply_two, sub_eq_zero]
  have hrx_iff : ∀ z : EuclideanSpace ℝ (Fin 3),
      z ≠ rxTrajectoryAt h r ↔ z - euclid3 0 0 h ≠ rxTrajectory r := by
    intro z
    refine not_congr ?_
    rw [ext_iff_three, ext_iff_three]
    simp only [rxTrajectoryAt_apply_zero, rxTrajectoryAt_apply_one, rxTrajectoryAt_apply_two,
      PiLp.sub_apply, euclid3_apply_zero, euclid3_apply_one, euclid3_apply_two, sub_zero,
      rxTrajectory_apply_zero, rxTrajectory_apply_one, rxTrajectory_apply_two, sub_eq_zero]
  rw [kinematicEquations_def]
  constructor
  · rintro ⟨hx1, hx2, hy1, hy2, hrange, htx_dop, hrx_dop⟩
    refine ⟨by simpa using (htx_iff x).mp hx1, by simpa using (hrx_iff x).mp hx2,
      by simpa using (htx_iff y).mp hy1, by simpa using (hrx_iff y).mp hy2, ?_, ?_, ?_⟩
    · simpa only [bistaticRangeAt_zero_height, ← bistaticRangeAt_eq_bistaticRange_sub] using hrange
    · simpa only [PiLp.sub_apply, euclid3_apply_zero, euclid3_apply_one, sub_zero,
        txTrajectoryAt_zero_height, ← dist_txTrajectoryAt_eq_dist_txTrajectory] using htx_dop
    · simpa only [PiLp.sub_apply, euclid3_apply_zero, sub_zero,
        rxTrajectoryAt_zero_height, ← dist_rxTrajectoryAt_eq_dist_rxTrajectory] using hrx_dop
  · rintro ⟨hx1, hx2, hy1, hy2, hrange, htx_dop, hrx_dop⟩
    refine ⟨(htx_iff x).mpr (by simpa using hx1), (hrx_iff x).mpr (by simpa using hx2),
      (htx_iff y).mpr (by simpa using hy1), (hrx_iff y).mpr (by simpa using hy2), ?_, ?_, ?_⟩
    · rw [bistaticRangeAt_eq_bistaticRange_sub, bistaticRangeAt_eq_bistaticRange_sub]
      simpa using hrange
    · rw [dist_txTrajectoryAt_eq_dist_txTrajectory, dist_txTrajectoryAt_eq_dist_txTrajectory]
      simpa using htx_dop
    · rw [dist_rxTrajectoryAt_eq_dist_rxTrajectory, dist_rxTrajectoryAt_eq_dist_rxTrajectory]
      simpa using hrx_dop

/-- Reflexive solution $x = y$ of `KinematicEquationsAt` (`JMIV.tex` eq. `\label{Eq4}`). -/
theorem KinematicEquationsAt.refl {δ h r s : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (htx : x ≠ txTrajectoryAt δ h s) (hrx : x ≠ rxTrajectoryAt h r) :
    KinematicEquationsAt δ h r s x x :=
  ⟨htx, hrx, htx, hrx, rfl, rfl, rfl⟩

/-- Transceiver-plane mirror solution $x = R_h(y)$ of `KinematicEquationsAt` (`JMIV.tex` eq.
`\label{Eq4}`). -/
theorem KinematicEquationsAt.reflectHorizontalPlane_left {δ h r s : ℝ}
    {y : EuclideanSpace ℝ (Fin 3)}
    (htx : y ≠ txTrajectoryAt δ h s) (hrx : y ≠ rxTrajectoryAt h r) :
    KinematicEquationsAt δ h r s (reflectHorizontalPlane h y) y := by
  have htx' : reflectHorizontalPlane h y ≠ txTrajectoryAt δ h s := by
    intro heq
    apply htx
    have := congrArg (reflectHorizontalPlane h) heq
    rwa [reflectHorizontalPlane_apply_apply,
      reflectHorizontalPlane_eq_self_iff.mpr (txTrajectoryAt_apply_two δ h s)] at this
  have hrx' : reflectHorizontalPlane h y ≠ rxTrajectoryAt h r := by
    intro heq
    apply hrx
    have := congrArg (reflectHorizontalPlane h) heq
    rwa [reflectHorizontalPlane_apply_apply,
      reflectHorizontalPlane_eq_self_iff.mpr (rxTrajectoryAt_apply_two h r)] at this
  refine ⟨htx', hrx', htx, hrx, bistaticRangeAt_reflectHorizontalPlane δ h s r y, ?_, ?_⟩
  · simp [dist_reflectHorizontalPlane_of_two_eq (txTrajectoryAt_apply_two δ h s)]
  · simp [dist_reflectHorizontalPlane_of_two_eq (rxTrajectoryAt_apply_two h r)]

/-- Reflexive solution $x = y$ of altitude-zero `KinematicEquations`. -/
theorem KinematicEquations.refl {δ r s : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (htx : x ≠ txTrajectory δ s) (hrx : x ≠ rxTrajectory r) :
    KinematicEquations δ r s x x :=
  kinematicEquations_iff.mpr ⟨htx, hrx, htx, hrx, rfl, rfl, rfl⟩

/-- Mirror solution $x = R_0(y)$ of altitude-zero `KinematicEquations` (`JMIV.tex` eq.
`\label{Eq4}`). -/
theorem KinematicEquations.reflectZ_left {δ r s : ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (htx : y ≠ txTrajectory δ s) (hrx : y ≠ rxTrajectory r) :
    KinematicEquations δ r s (reflectZ y) y := by
  rw [kinematicEquations_def, reflectZ_def]
  have htx0 : y ≠ txTrajectoryAt δ 0 s := by simpa using htx
  have hrx0 : y ≠ rxTrajectoryAt 0 r := by simpa using hrx
  exact KinematicEquationsAt.reflectHorizontalPlane_left htx0 hrx0

/-- Exact microlocal-to-geometric bridge (`JMIV.tex` §2 eq. `\label{CR-composition}`, §3 eqs.
`\label{Eq1}`–`\label{Eq3}`, §4 eqs. `\label{Eq2.1}`–`\label{Eq2.3}`): for $c_0 > 0$, a pair
$(z_x, z_y) \in T^*\mathbb{R}^3 \times T^*\mathbb{R}^3$ belongs to $C_U^t \circ C_U$ if and only if
$z_x.\mathrm{proj}, z_y.\mathrm{proj} \in U$ satisfy `KinematicEquations δ r s` for some admissible
$(s, r, \nu)$ in the acquisition window and their covector fibres equal the corresponding Born
spatial differentials. -/
theorem mem_relComp_canonicalRelationOnROI_iff {δ c₀ sMin sMax rMin rMax T : ℝ} (hc₀ : 0 < c₀)
    {U : Set (EuclideanSpace ℝ (Fin 3))}
    {z₁ z₂ : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} :
    (z₁, z₂) ∈ relComp (relTranspose (canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U))
        (canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U) ↔
      z₁.proj ∈ U ∧ z₂.proj ∈ U ∧
      ∃ s ∈ Ioo sMin sMax, ∃ r ∈ Ioo rMin rMax, ∃ ν : ℝ, ν ≠ 0 ∧
        bistaticRange δ s r z₁.proj / c₀ ∈ Ioo 0 T ∧
        KinematicEquations δ r s z₁.proj z₂.proj ∧
        (z₁.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) =
          innerSL ℝ (bornSpaceCovec δ c₀ s r z₁.proj ν) ∧
        (z₂.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) =
          innerSL ℝ (bornSpaceCovec δ c₀ s r z₂.proj ν) := by
  constructor
  · rintro ⟨zM, hz₁, hz₂⟩
    rcases hz₁ with ⟨hx₁U, htx₁, hrx₁, ν₁, hν₁, hstat₁, hdata₁, hspace₁⟩
    rcases hz₂ with ⟨hx₂U, htx₂, hrx₂, ν₂, hν₂, hstat₂, hdata₂, hspace₂⟩
    rcases mem_acquisitionManifold_iff.mp zM.proj.2 with ⟨hs_mem, hr_mem, ht_mem⟩
    set s := zM.proj.1 0
    set r := zM.proj.1 1
    set t := zM.proj.1 2
    have ht₁ : t = bistaticRange δ s r z₁.proj / c₀ :=
      (deriv_bornPhase_omega_eq_zero_iff _ _ _ _ _ _ _).mp hstat₁
    have ht₂ : t = bistaticRange δ s r z₂.proj / c₀ :=
      (deriv_bornPhase_omega_eq_zero_iff _ _ _ _ _ _ _).mp hstat₂
    have hgrad_eq : bornDataGradVec δ c₀ s r z₁.proj ν₁ = bornDataGradVec δ c₀ s r z₂.proj ν₂ := by
      apply innerSL_eq_iff.mp
      rw [← fderiv_bornPhase_data (m := zM.proj.1) ν₁ htx₁ hrx₁,
        ← fderiv_bornPhase_data (m := zM.proj.1) ν₂ htx₂ hrx₂, ← hdata₁, ← hdata₂]
    have hν_eq : ν₁ = ν₂ := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hgrad_eq
    subst hν_eq
    have hrange : bistaticRange δ s r z₁.proj = bistaticRange δ s r z₂.proj :=
      (div_left_inj₀ hc₀.ne').mp (ht₁.symm.trans ht₂)
    have hfactor : 2 * ν₁ / c₀ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hν₁) hc₀.ne'
    have htx_dop :
        (δ * (z₁.proj 0 - 2 * s * δ) + (z₁.proj 1 - 2 * s)) / dist z₁.proj (txTrajectory δ s) =
          (δ * (z₂.proj 0 - 2 * s * δ) + (z₂.proj 1 - 2 * s)) /
            dist z₂.proj (txTrajectory δ s) := by
      have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hgrad_eq
      simp only [bornDataGradVec_apply_zero] at hc0
      apply mul_left_cancel₀ hfactor
      calc
        2 * ν₁ / c₀ *
            ((δ * (z₁.proj 0 - 2 * s * δ) + (z₁.proj 1 - 2 * s)) /
              dist z₁.proj (txTrajectory δ s))
          = 2 * ν₁ / c₀ * (δ * (z₁.proj 0 - 2 * s * δ) + (z₁.proj 1 - 2 * s)) /
              dist z₁.proj (txTrajectory δ s) := (mul_div_assoc _ _ _).symm
        _ = 2 * ν₁ / c₀ * (δ * (z₂.proj 0 - 2 * s * δ) + (z₂.proj 1 - 2 * s)) /
              dist z₂.proj (txTrajectory δ s) := hc0
        _ = 2 * ν₁ / c₀ *
            ((δ * (z₂.proj 0 - 2 * s * δ) + (z₂.proj 1 - 2 * s)) /
              dist z₂.proj (txTrajectory δ s)) := mul_div_assoc _ _ _
    have hrx_dop :
        (z₁.proj 0 - 2 * r) / dist z₁.proj (rxTrajectory r) =
          (z₂.proj 0 - 2 * r) / dist z₂.proj (rxTrajectory r) := by
      have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hgrad_eq
      simp only [bornDataGradVec_apply_one] at hc1
      apply mul_left_cancel₀ hfactor
      calc
        2 * ν₁ / c₀ * ((z₁.proj 0 - 2 * r) / dist z₁.proj (rxTrajectory r))
          = 2 * ν₁ / c₀ * (z₁.proj 0 - 2 * r) / dist z₁.proj (rxTrajectory r) :=
              (mul_div_assoc _ _ _).symm
        _ = 2 * ν₁ / c₀ * (z₂.proj 0 - 2 * r) / dist z₂.proj (rxTrajectory r) := hc1
        _ = 2 * ν₁ / c₀ * ((z₂.proj 0 - 2 * r) / dist z₂.proj (rxTrajectory r)) :=
              mul_div_assoc _ _ _
    refine ⟨hx₁U, hx₂U, s, hs_mem, r, hr_mem, ν₁, hν₁, ht₁ ▸ ht_mem, ?_, ?_, ?_⟩
    · exact kinematicEquations_iff.mpr ⟨htx₁, hrx₁, htx₂, hrx₂, hrange, htx_dop, hrx_dop⟩
    · exact hspace₁.trans (neg_fderiv_bornPhase_space ν₁ htx₁ hrx₁)
    · exact hspace₂.trans (neg_fderiv_bornPhase_space ν₁ htx₂ hrx₂)
  · rintro ⟨hx₁U, hx₂U, s, hs, r, hr, ν, hν, ht_mem, hkin, hz₁_cov, hz₂_cov⟩
    rcases kinematicEquations_iff.mp hkin with ⟨htx₁, hrx₁, htx₂, hrx₂, hrange, htx_dop, hrx_dop⟩
    set t := bistaticRange δ s r z₁.proj / c₀
    have hm_mem : euclid3 s r t ∈ acquisitionManifold sMin sMax rMin rMax T :=
      mem_acquisitionManifold_iff.mpr ⟨by simpa using hs, by simpa using hr, by simpa using ht_mem⟩
    let zM : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (acquisitionManifold sMin sMax rMin rMax T) :=
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ⟨euclid3 s r t, hm_mem⟩
        (innerSL ℝ (bornDataGradVec δ c₀ s r z₁.proj ν))
    have hgrad_eq : bornDataGradVec δ c₀ s r z₁.proj ν = bornDataGradVec δ c₀ s r z₂.proj ν := by
      rw [ext_iff_three]
      simp only [bornDataGradVec_apply_zero, bornDataGradVec_apply_one, bornDataGradVec_apply_two,
        and_true]
      refine ⟨?_, ?_⟩
      · rw [mul_div_assoc, htx_dop, ← mul_div_assoc]
      · rw [mul_div_assoc, hrx_dop, ← mul_div_assoc]
    refine ⟨zM, ?_, ?_⟩
    · refine ⟨hx₁U, htx₁, hrx₁, ν, hν, ?_, ?_, ?_⟩
      · simp [zM, t]
      · exact (fderiv_bornPhase_data (m := euclid3 s r t) ν htx₁ hrx₁).symm
      · exact hz₁_cov.trans
          (neg_fderiv_bornPhase_space (s := s) (r := r) (t := t) ν htx₁ hrx₁).symm
    · refine ⟨hx₂U, htx₂, hrx₂, ν, hν, ?_, ?_, ?_⟩
      · change deriv (fun ν' ↦ bornPhase δ c₀ s r t z₂.proj ν') ν = 0
        rw [deriv_bornPhase_omega, ← hrange, sub_self]
      · change innerSL ℝ (bornDataGradVec δ c₀ s r z₁.proj ν) =
          fderiv ℝ (fun m : EuclideanSpace ℝ (Fin 3) ↦ bornPhase δ c₀ (m 0) (m 1) (m 2) z₂.proj ν)
            (euclid3 s r t)
        rw [fderiv_bornPhase_data (m := euclid3 s r t) ν htx₂ hrx₂,
          euclid3_apply_zero, euclid3_apply_one, hgrad_eq]
      · exact hz₂_cov.trans
          (neg_fderiv_bornPhase_space (s := s) (r := r) (t := t) ν htx₂ hrx₂).symm

/-- Left-projection equality characterization on `canonicalRelationOnROI`: for $c_0 > 0$, two
elements $c_1, c_2 \in C_U$ share the same data covector $\pi_L(c_1) = \pi_L(c_2)$ if and only if
they share the same data base point and frequency component and their scene base points satisfy
`KinematicEquations`. -/
theorem projLeft_canonicalRelationOnROI_eq_iff {δ c₀ sMin sMax rMin rMax T : ℝ} (hc₀ : 0 < c₀)
    {U : Set (EuclideanSpace ℝ (Fin 3))}
    {c₁ c₂ : canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U} :
    projLeft _ c₁ = projLeft _ c₂ ↔
      c₁.1.1.proj = c₂.1.1.proj ∧
        (c₁.1.1.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (euclid3 0 0 1) =
          (c₂.1.1.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (euclid3 0 0 1) ∧
        KinematicEquations δ (c₁.1.1.proj.1 1) (c₁.1.1.proj.1 0) c₁.1.2.proj c₂.1.2.proj := by
  rcases c₁ with ⟨⟨⟨m₁, η₁⟩, zX₁⟩, hx₁U, htx₁, hrx₁, ν₁, hν₁, hstat₁, hdata₁, -⟩
  rcases c₂ with ⟨⟨⟨m₂, η₂⟩, zX₂⟩, hx₂U, htx₂, hrx₂, ν₂, hν₂, hstat₂, hdata₂, -⟩
  constructor
  · intro hL
    have hL' : (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) m₁ η₁ :
        CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (acquisitionManifold sMin sMax rMin rMax T)) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) m₂ η₂ := hL
    cases hL'
    refine ⟨rfl, rfl, ?_⟩
    have ht₁ : m₁.1 2 = bistaticRange δ (m₁.1 0) (m₁.1 1) zX₁.proj / c₀ :=
      (deriv_bornPhase_omega_eq_zero_iff _ _ _ _ _ _ _).mp hstat₁
    have ht₂ : m₁.1 2 = bistaticRange δ (m₁.1 0) (m₁.1 1) zX₂.proj / c₀ :=
      (deriv_bornPhase_omega_eq_zero_iff _ _ _ _ _ _ _).mp hstat₂
    have hgrad_eq :
        bornDataGradVec δ c₀ (m₁.1 0) (m₁.1 1) zX₁.proj ν₁ =
          bornDataGradVec δ c₀ (m₁.1 0) (m₁.1 1) zX₂.proj ν₂ := by
      apply innerSL_eq_iff.mp
      rw [← fderiv_bornPhase_data (m := m₁.1) ν₁ htx₁ hrx₁,
        ← fderiv_bornPhase_data (m := m₁.1) ν₂ htx₂ hrx₂, ← hdata₁, ← hdata₂]
    have hν_eq : ν₁ = ν₂ := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hgrad_eq
    subst hν_eq
    have hfactor : 2 * ν₁ / c₀ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hν₁) hc₀.ne'
    rw [kinematicEquations_iff]
    refine ⟨htx₁, hrx₁, htx₂, hrx₂, (div_left_inj₀ hc₀.ne').mp (ht₁.symm.trans ht₂), ?_, ?_⟩
    · have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hgrad_eq
      simp only [bornDataGradVec_apply_zero] at hc0 ⊢
      apply mul_left_cancel₀ hfactor
      rw [← mul_div_assoc, hc0, mul_div_assoc]
    · have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hgrad_eq
      simp only [bornDataGradVec_apply_one] at hc1 ⊢
      apply mul_left_cancel₀ hfactor
      rw [← mul_div_assoc, hc1, mul_div_assoc]
  · rintro ⟨hproj, hν_eval, hkin⟩
    change m₁ = m₂ at hproj
    subst hproj
    have hν₁_eq : (η₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (euclid3 0 0 1) = ν₁ := by
      have hd := hdata₁.trans (fderiv_bornPhase_data ν₁ htx₁ hrx₁)
      exact (DFunLike.congr_fun hd (euclid3 0 0 1)).trans (innerSL_bornDataGradVec_e3 _ _ _ _ _ _)
    have hν₂_eq : (η₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (euclid3 0 0 1) = ν₂ := by
      have hd := hdata₂.trans (fderiv_bornPhase_data ν₂ htx₂ hrx₂)
      exact (DFunLike.congr_fun hd (euclid3 0 0 1)).trans (innerSL_bornDataGradVec_e3 _ _ _ _ _ _)
    have hν : ν₁ = ν₂ := by
      change (η₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (euclid3 0 0 1) =
        (η₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (euclid3 0 0 1) at hν_eval
      linarith
    subst hν
    rcases kinematicEquations_iff.mp hkin with ⟨-, -, -, -, -, htx_dop, hrx_dop⟩
    refine CotangentBundle.ext rfl fun v ↦ ?_
    have hgrad_eq :
        bornDataGradVec δ c₀ (m₁.1 0) (m₁.1 1) zX₁.proj ν₁ =
          bornDataGradVec δ c₀ (m₁.1 0) (m₁.1 1) zX₂.proj ν₁ := by
      rw [ext_iff_three]
      simp only [bornDataGradVec_apply_zero, bornDataGradVec_apply_one, bornDataGradVec_apply_two,
        and_true]
      exact ⟨by rw [mul_div_assoc, htx_dop, ← mul_div_assoc],
        by rw [mul_div_assoc, hrx_dop, ← mul_div_assoc]⟩
    have hd₁ := hdata₁.trans (fderiv_bornPhase_data ν₁ htx₁ hrx₁)
    have hd₂ := hdata₂.trans (fderiv_bornPhase_data ν₁ htx₂ hrx₂)
    have heq_clm : (η₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) =
        (η₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
      hd₁.trans ((congrArg (innerSL ℝ) hgrad_eq).trans hd₂.symm)
    exact DFunLike.congr_fun heq_clm v

/-- Two elements $c_1, c_2 \in C_U$ sharing $\pi_L(c_1) = \pi_L(c_2)$ and having equal spatial
base points $c_1.1.2.\mathrm{proj} = c_2.1.2.\mathrm{proj}$ are equal in $C_U$. -/
theorem eq_of_projLeft_eq_of_space_proj_eq {δ c₀ sMin sMax rMin rMax T : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))}
    {c₁ c₂ : canonicalRelationOnROI δ c₀ sMin sMax rMin rMax T U}
    (hL : projLeft _ c₁ = projLeft _ c₂) (hx : c₁.1.2.proj = c₂.1.2.proj) :
    c₁ = c₂ := by
  apply (canonicalParamEquiv δ c₀ sMin sMax rMin rMax T U).symm.injective
  apply Subtype.ext
  have hL' : c₁.1.1 = c₂.1.1 := hL
  have he3 : (c₁.1.1.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (euclid3 0 0 1) =
      (c₂.1.1.2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (euclid3 0 0 1) := by rw [hL']
  simp only [canonicalParamEquiv, Equiv.coe_fn_symm_mk, Prod.mk.injEq]
  exact ⟨by rw [hL'], by rw [hL'], hx, he3⟩

end Papers.arxiv_2503_11323
