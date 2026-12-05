module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvester G. A. Borsboom, Hessel B.
   Posthuma, "Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions in Yang-Mills
   Theory", arXiv:2502.16151, https://arxiv.org/abs/2502.16151v4, DOI:
   https://doi.org/10.21468/SciPostPhys.20.6.185. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16151.LocalizableQuotientMaps
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.SmoothApprox

/-!
# Physical Gauge Group Quotient `𝒢^∞ / 𝒢^∞_0 ≃* π₃(G, 1)`

Formalization of the basepoint-trivial physical gauge quotient theorem in Section 4.3
(`SciPostversion2__1_.tex:538-544`) of Borsboom and Posthuma (`arXiv:2502.16151v4`):

* `boundaryTrivialModExpEquivPiThree`: `𝒢^∞ / 𝒢^∞_0 ≃* π_ 3 G 1`.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2502_16151

open scoped Papers.arxiv_2502_16151

section GroupQuotients

section HomotopyGroupQuotient

open scoped unitInterval Topology.Homotopy

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [LieGroup IG ∞ G]

theorem boundaryTrivialToPiThree_surjective
    [FiniteDimensional ℝ EG] [IG.Boundaryless] :
    Function.Surjective (boundaryTrivialToPiThree IG G) := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  intro a
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  let f : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, G) := GenLoop.toSphere p
  have hf_pole : f (TauCeti.sphereNorthPole 3) = 1 := GenLoop.toSphere_sphereNorthPole p
  let P : C(I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨fun q ↦ ⟨sphereCollarMapFun q, mem_sphere_zero_iff_norm.mpr (norm_sphereCollarMapFun q)⟩,
      continuous_sphereCollarMapFun.subtype_mk _⟩
  let f' : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, G) :=
    ⟨fun y ↦ f (P (1, y)),
      f.continuous.comp (P.continuous.comp (continuous_const.prodMk continuous_id))⟩
  have hf_hom_f' : f.HomotopicRel f' {TauCeti.sphereNorthPole 3} := by
    refine ⟨⟨⟨⟨fun q ↦ f (P q), f.continuous.comp P.continuous⟩, fun y ↦ ?_, fun y ↦ rfl⟩,
      fun t y hy ↦ ?_⟩⟩
    · have h0 : P (0, y) = y := Subtype.ext (sphereCollarMapFun_zero y)
      change f (P (0, y)) = f y; rw [h0]
    · obtain rfl := mem_singleton_iff.mp hy
      have hpole : P (t, TauCeti.sphereNorthPole 3) = TauCeti.sphereNorthPole 3 := by
        rw [TauCeti.eq_sphereNorthPole_iff]
        change (sphereCollarMapFun (t, TauCeti.sphereNorthPole 3)) (Fin.last 3) = 1
        rw [sphereCollarMapFun_last]
        simp only [TauCeti.coe_sphereNorthPole, PiLp.single_apply, ↓reduceIte]
        rw [sphereCollarHeight_eq_one (by norm_num)]; ring
      change f (P (t, TauCeti.sphereNorthPole 3)) = f (TauCeti.sphereNorthPole 3); rw [hpole]
  let S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    {y | 3 / 4 ≤ (y : EuclideanSpace ℝ (Fin 4)) (Fin.last 3)}
  let U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    {y | 1 / 2 < (y : EuclideanSpace ℝ (Fin 4)) (Fin.last 3)}
  have hS_closed : IsClosed S := isClosed_le continuous_const
    ((EuclideanSpace.proj (Fin.last 3)).continuous.comp continuous_subtype_val)
  have hU_open : IsOpen U := isOpen_lt continuous_const
    ((EuclideanSpace.proj (Fin.last 3)).continuous.comp continuous_subtype_val)
  have hSU : S ⊆ U := fun y hy ↦ by dsimp [S, U] at hy ⊢; linarith
  have hf'_const : ∀ y ∈ U, f' y = 1 := fun y hy ↦ by
    have hpy : P (1, y) = TauCeti.sphereNorthPole 3 := by
      rw [TauCeti.eq_sphereNorthPole_iff]
      change sphereCollarMapFun (1, y) (Fin.last 3) = 1
      rw [sphereCollarMapFun_last, sphereCollarHeight_eq_one (le_of_lt hy)]; simp
    change f (P (1, y)) = 1; rw [hpy, hf_pole]
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hf'_U : ContMDiffOn (𝓡 3) IG ∞ f' U := fun y hy ↦ by
    have hev : f' =ᶠ[𝓝 y] (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ (1 : G)) := by
      filter_upwards [hU_open.mem_nhds hy] with z hz; exact hf'_const z hz
    exact (contMDiff_const.contMDiffAt.congr_of_eventuallyEq hev).contMDiffWithinAt
  have _ : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hf'_compact : IsCompact (closure (range f')) := by
    rw [(isCompact_range f'.continuous).isClosed.closure_eq]; exact isCompact_range f'.continuous
  obtain ⟨fTilde, hfTilde_smooth, hf'Tilde⟩ :=
    f'.exists_contMDiff_homotopicRel_of_isCompact_closure_range (⊤ : ℕ∞) hf'_compact hS_closed
      (hU_open.mem_nhdsSet.mpr hSU) hf'_U
  have hfTilde_S : ∀ y ∈ S, fTilde y = 1 := fun y hy ↦ by
    rw [← hf'Tilde.fst_eq_snd hy]; exact hf'_const y (hSU hy)
  let gFun : CompactSpace3 → G := fun x ↦ fTilde (TauCeti.closedBallToSphere 3 x)
  have : Fact (Module.finrank ℝ Space3 = 3) := ⟨finrank_euclideanSpace_fin⟩
  have hg_smooth : ContMDiff (𝓡∂ 3) IG ∞ gFun := by
    refine contMDiff_of_locally_contMDiffOn fun x ↦ ?_
    by_cases hx : ‖(x : Space3)‖ < 1
    · let V : TopologicalSpace.Opens CompactSpace3 :=
        ⟨{z : CompactSpace3 | ‖(z : Space3)‖ < 1},
          isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const⟩
      have hcompV : ContMDiff (𝓡∂ 3) IG ∞ (fun z : V ↦ gFun z.1) :=
        hfTilde_smooth.comp contMDiff_closedBallToSphere_interior
      exact ⟨V, V.isOpen, hx, fun z hz ↦ ((contMDiffAt_subtype_iff (f := gFun)
        (x := ⟨z, hz⟩)).mp (hcompV ⟨z, hz⟩)).contMDiffWithinAt⟩
    · have hx1 : ‖(x : Space3)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp hx)
      let V : Set CompactSpace3 := {z : CompactSpace3 | 7 / 8 < ‖(z : Space3)‖ ^ 2}
      refine ⟨V, isOpen_lt continuous_const ((continuous_norm.comp continuous_subtype_val).pow 2),
        by dsimp [V]; rw [hx1]; norm_num, (contMDiffOn_const (c := (1 : G))).congr fun z hz ↦
          hfTilde_S _ <| by
            change 3 / 4 ≤
              (TauCeti.closedBallToSphere 3 z : EuclideanSpace ℝ (Fin 4)) (Fin.last 3)
            rw [TauCeti.closedBallToSphere_apply_last]; dsimp [V] at hz; linarith⟩
  have h_pole_mem_S : TauCeti.sphereNorthPole 3 ∈ S := by
    change 3 / 4 ≤ (TauCeti.sphereNorthPole 3 : EuclideanSpace ℝ (Fin 4)) (Fin.last 3)
    simp only [TauCeti.coe_sphereNorthPole, PiLp.single_apply, ↓reduceIte]; norm_num
  let g : boundaryTrivialGaugeSubgroup IG G :=
    ⟨⟨gFun, hg_smooth⟩, (mem_boundaryTrivialGaugeSubgroup_iff IG G ⟨gFun, hg_smooth⟩).mpr
      fun x hx ↦ by
        change fTilde (TauCeti.closedBallToSphere 3 x) = 1
        rw [TauCeti.closedBallToSphere_eq_sphereNorthPole_iff.mpr hx]
        exact hfTilde_S _ h_pole_mem_S⟩
  refine ⟨g, ?_⟩
  rw [boundaryTrivialToPiThree_apply]
  refine Quotient.sound ?_
  change GenLoop.Homotopic (boundaryTrivialToGenLoop IG G g) p
  rw [GenLoop.homotopic_iff_toSphere]
  have htoSph : GenLoop.toSphere (boundaryTrivialToGenLoop IG G g) = fTilde := by
    ext s; obtain ⟨x, rfl⟩ := TauCeti.closedBallToSphere_surjective (n := 3) s
    exact toSphere_boundaryTrivialToGenLoop_comp IG G g x
  rw [htoSph]
  exact (hf_hom_f'.trans (hf'Tilde.mono (singleton_subset_iff.mpr h_pole_mem_S))).symm

theorem boundaryTrivialToPiThree_ker
    [CompleteSpace EG] [FiniteDimensional ℝ EG] [IG.Boundaryless] :
    (boundaryTrivialToPiThree IG G).ker = expGeneratedTrivialSubgroup IG G := by
  ext g
  rw [MonoidHom.mem_ker, boundaryTrivialToPiThree_apply, mem_expGeneratedTrivialSubgroup_iff,
    mem_expGeneratedSubgroup_iff_isNullhomotopicRelBoundary, isNullhomotopicRelBoundary_def]
  have hpi : (boundaryTrivialToPiThree IG G g = 1) ↔
      (GenLoop.toSphere (boundaryTrivialToGenLoop IG G g)).Nullhomotopic := by
    rw [boundaryTrivialToPiThree_apply]
    exact HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere (boundaryTrivialToGenLoop IG G g)
  rw [← boundaryTrivialToPiThree_apply, hpi]
  constructor
  · rintro ⟨c, ⟨H⟩⟩
    let γ : I → G := fun t ↦ H (t, TauCeti.sphereNorthPole 3)
    have hγ_cont : Continuous γ := H.continuous.comp (continuous_id.prodMk continuous_const)
    have hγ0 : γ 0 = 1 := by dsimp [γ]; rw [H.apply_zero, GenLoop.toSphere_sphereNorthPole]
    have hγ1 : γ 1 = c := by dsimp [γ]; rw [H.apply_one]; rfl
    let _ : T2Space G := IG.t2Space_of_lieGroup ∞
    have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
    let H' : C(I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, G) :=
      ⟨fun q ↦ (γ q.1)⁻¹ * H q, (hγ_cont.comp continuous_fst).inv.mul H.continuous⟩
    let K : C(I × CompactSpace3, G) :=
      H'.comp ((ContinuousMap.id I).prodMap (TauCeti.closedBallToSphere 3))
    refine ⟨⟨⟨K, fun x ↦ ?_, fun x ↦ ?_⟩, fun t x hx ↦ ?_⟩⟩
    · change (γ 0)⁻¹ * H (0, TauCeti.closedBallToSphere 3 x) = g.1 x
      rw [hγ0, inv_one, one_mul, H.apply_zero, toSphere_boundaryTrivialToGenLoop_comp]
    · change (γ 1)⁻¹ * H (1, TauCeti.closedBallToSphere 3 x) = 1
      rw [hγ1, H.apply_one]; exact inv_mul_cancel c
    · change (γ t)⁻¹ * H (t, TauCeti.closedBallToSphere 3 x) = g.1 x
      rw [TauCeti.closedBallToSphere_eq_sphereNorthPole_iff.mpr hx]
      change (γ t)⁻¹ * γ t = g.1 x
      rw [inv_mul_cancel, (mem_boundaryTrivialGaugeSubgroup_iff IG G g.1).mp g.2 x hx]
  · intro hnull
    obtain ⟨H⟩ := hnull.precomp ballOfCube
    have hH_bdy (t : I) (y : I^(Fin 3)) (hy : y ∈ Cube.boundary (Fin 3))
        (z : I^(Fin 3)) (hz : z ∈ Cube.boundary (Fin 3)) : H (t, y) = H (t, z) := by
      rw [H.eq_fst t ((norm_ballOfCube_eq_one_iff y).mpr hy),
        H.eq_fst t ((norm_ballOfCube_eq_one_iff z).mpr hz)]
      change g.1 (ballOfCube y) = g.1 (ballOfCube z)
      rw [(mem_boundaryTrivialGaugeSubgroup_iff IG G g.1).mp g.2 _
          ((norm_ballOfCube_eq_one_iff y).mpr hy),
        (mem_boundaryTrivialGaugeSubgroup_iff IG G g.1).mp g.2 _
          ((norm_ballOfCube_eq_one_iff z).mpr hz)]
    refine ⟨1, ⟨⟨TauCeti.liftProdCubeToSphere H.toContinuousMap hH_bdy, fun s ↦ ?_, fun s ↦ ?_⟩⟩⟩
    · obtain ⟨y, rfl⟩ := TauCeti.cubeToSphere_surjective 3 s
      change TauCeti.liftProdCubeToSphere H.toContinuousMap hH_bdy (0, TauCeti.cubeToSphere 3 y) =
        GenLoop.toSphere (boundaryTrivialToGenLoop IG G g) (TauCeti.cubeToSphere 3 y)
      rw [TauCeti.liftProdCubeToSphere_apply, GenLoop.toSphere_cubeToSphere,
        boundaryTrivialToGenLoop_apply]
      exact H.apply_zero y
    · obtain ⟨y, rfl⟩ := TauCeti.cubeToSphere_surjective 3 s
      change TauCeti.liftProdCubeToSphere H.toContinuousMap hH_bdy
        (1, TauCeti.cubeToSphere 3 y) = 1
      rw [TauCeti.liftProdCubeToSphere_apply]; exact H.apply_one y

/-- Group isomorphism `𝒢^∞ / 𝒢^∞_0 ≃* π_3(G, 1)` (`SciPostversion2__1_.tex:542`). -/
def boundaryTrivialModExpEquivPiThree
    [CompleteSpace EG] [FiniteDimensional ℝ EG] [IG.Boundaryless] :
    (boundaryTrivialGaugeSubgroup IG G ⧸ expGeneratedTrivialSubgroup IG G) ≃*
      HomotopyGroup (Fin 3) G 1 :=
  (QuotientGroup.quotientMulEquivOfEq (boundaryTrivialToPiThree_ker IG G).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (boundaryTrivialToPiThree IG G)
      (boundaryTrivialToPiThree_surjective IG G))

end HomotopyGroupQuotient

end GroupQuotients

end Papers.arxiv_2502_16151
