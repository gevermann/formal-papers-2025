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

public import Papers.arxiv_2502_16151.LocalizableQuotient
public import Papers.arxiv_2502_16151.ConnectionAffineWitnesses
public import PaperLib.AlgebraicTopology.Sphere.HopfHomotopy
public import TauCeti.Topology.Algebra.Quaternion.Unitary
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy

/-!
# Direct-Product Physical Gauge Quotient and Concrete `π₃(G)` Instantiations

Formalization of the physical gauge quotient product decomposition and concrete `U(1)` / `SU(2)`
specializations in Section 4.3 (`SciPostversion2__1_.tex:538-544`) of Borsboom and Posthuma
(`arXiv:2502.16151v4`):

* `boundaryConstantModExpEquivPiThreeProd`: direct-product decomposition
  `𝒢^I / 𝒢^∞_0 ≃* π_ 3 G 1 × G` for path-connected `G`.
* Concrete instantiations `circleQuotientEquiv` (`G = Circle`, `≃* Circle`),
  `su2PiThreeEquiv` (`π_ 3 SU(2) 1 ≃* Multiplicative ℤ`), and `su2QuotientEquiv`
  (`G = TauCeti.SU2`, `≃* Multiplicative ℤ × TauCeti.SU2`).
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2502_16151

open scoped Papers.arxiv_2502_16151

section PhysicalQuotientProduct

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [LieGroup IG ∞ G]

private def boundaryTrivialToConstantSubgroup :
    boundaryTrivialGaugeSubgroup IG G →* boundaryConstantGaugeSubgroup IG G :=
  Subgroup.inclusion (boundaryTrivialGaugeSubgroup_le_boundaryConstantGaugeSubgroup IG G)

private lemma comm_with_const_mem_expGeneratedSubgroup
    [CompleteSpace EG] [FiniteDimensional ℝ EG] [IG.Boundaryless] [PathConnectedSpace G]
    (h : boundaryTrivialGaugeSubgroup IG G) (c : G) :
    let hI : boundaryConstantGaugeSubgroup IG G := boundaryTrivialToConstantSubgroup IG G h
    let cI : boundaryConstantGaugeSubgroup IG G :=
      ⟨⟨fun _ ↦ c, contMDiff_const⟩,
        (mem_boundaryConstantGaugeSubgroup_iff IG G ⟨fun _ ↦ c, contMDiff_const⟩).mpr
          fun _ _ ↦ rfl⟩
    hI * cI * hI⁻¹ * cI⁻¹ ∈ expGeneratedSubgroup IG G := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  rw [mem_expGeneratedSubgroup_iff_isNullhomotopicRelBoundary, isNullhomotopicRelBoundary_def]
  let p : Path (1 : G) c := PathConnectedSpace.somePath 1 c
  let Hfun : unitInterval × CompactSpace3 → G := fun q ↦
    h.1 q.2 * p (unitInterval.symm q.1) * (h.1 q.2)⁻¹ * (p (unitInterval.symm q.1))⁻¹
  have hp : Continuous (fun q : unitInterval × CompactSpace3 ↦ p (unitInterval.symm q.1)) :=
    p.continuous.comp (unitInterval.continuous_symm.comp continuous_fst)
  refine ⟨⟨⟨⟨Hfun, (((h.1.contMDiff.continuous.comp continuous_snd).mul hp).mul
      (h.1.contMDiff.continuous.comp continuous_snd).inv).mul hp.inv⟩,
    fun x ↦ ?_, fun x ↦ ?_⟩, fun t x hx ↦ ?_⟩⟩
  · simp only [Hfun, unitInterval.symm_zero, p.target]; rfl
  · simp only [Hfun, unitInterval.symm_one, p.source]
    change h.1 x * 1 * (h.1 x)⁻¹ * 1⁻¹ = 1; group
  · have hx1 : h.1 x = 1 := (mem_boundaryTrivialGaugeSubgroup_iff IG G h.1).mp h.2 x hx
    change h.1 x * p (unitInterval.symm t) * (h.1 x)⁻¹ * (p (unitInterval.symm t))⁻¹ =
      (boundaryTrivialToConstantSubgroup IG G h).1 x * c *
        ((boundaryTrivialToConstantSubgroup IG G h).1 x)⁻¹ * c⁻¹
    have hx1' : (boundaryTrivialToConstantSubgroup IG G h).1 x = 1 := hx1
    rw [hx1, hx1']; group

/-- Direct-product decomposition `𝒢^I / 𝒢^∞_0 ≃* π_3(G, 1) × G` when `G` is path-connected
(`SciPostversion2__1_.tex:540-542`). -/
def boundaryConstantModExpEquivPiThreeProd
    [CompleteSpace EG] [FiniteDimensional ℝ EG] [IG.Boundaryless] [PathConnectedSpace G] :
    (boundaryConstantGaugeSubgroup IG G ⧸ expGeneratedSubgroup IG G) ≃*
      HomotopyGroup (Fin 3) G 1 × G := by
  let constMap : G →* boundaryConstantGaugeSubgroup IG G :=
    { toFun := fun c ↦
        ⟨⟨fun _ ↦ c, contMDiff_const⟩,
          (mem_boundaryConstantGaugeSubgroup_iff IG G ⟨fun _ ↦ c, contMDiff_const⟩).mpr
            fun _ _ ↦ rfl⟩
      map_one' := by ext x; rfl
      map_mul' := fun _ _ ↦ by ext x; rfl }
  have hconst_bdy (c : G) : boundaryGaugeValue IG G (constMap c) = c :=
    boundaryGaugeValue_def IG G (constMap c)
  let qTriv := QuotientGroup.mk' (expGeneratedTrivialSubgroup IG G)
  let mkTriv (g : boundaryConstantGaugeSubgroup IG G) : boundaryTrivialGaugeSubgroup IG G :=
    ⟨g.1 * (constMap (boundaryGaugeValue IG G g))⁻¹.1,
      (mem_boundaryTrivialGaugeSubgroup_iff IG G _).mpr fun x hx ↦ by
        change g.1 x * (boundaryGaugeValue IG G g)⁻¹ = 1
        rw [boundaryGaugeValue_apply IG G g hx, mul_inv_cancel]⟩
  let projTriv : boundaryConstantGaugeSubgroup IG G →*
      boundaryTrivialGaugeSubgroup IG G ⧸ expGeneratedTrivialSubgroup IG G :=
    { toFun := fun g ↦ qTriv (mkTriv g)
      map_one' := by
        have h1 : mkTriv 1 = 1 := by ext x; simp [mkTriv]
        change qTriv (mkTriv 1) = 1; rw [h1, map_one]
      map_mul' := fun g₁ g₂ ↦ by
        change qTriv (mkTriv (g₁ * g₂)) = qTriv (mkTriv g₁) * qTriv (mkTriv g₂)
        rw [← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
          mem_expGeneratedTrivialSubgroup_iff]
        let c₁ := boundaryGaugeValue IG G g₁; let c₂ := boundaryGaugeValue IG G g₂
        have heq :
            (⟨((mkTriv (g₁ * g₂))⁻¹ * (mkTriv g₁ * mkTriv g₂)).1,
              boundaryTrivialGaugeSubgroup_le_boundaryConstantGaugeSubgroup IG G
                ((mkTriv (g₁ * g₂))⁻¹ * (mkTriv g₁ * mkTriv g₂)).2⟩ :
              boundaryConstantGaugeSubgroup IG G) =
            constMap c₁ * (boundaryTrivialToConstantSubgroup IG G (mkTriv g₂))⁻¹ *
              (constMap c₁)⁻¹ * boundaryTrivialToConstantSubgroup IG G (mkTriv g₂) := by
          ext x
          have h_g₁ : g₁.1 x = (mkTriv g₁).1 x * c₁ := by
            change g₁.1 x = (g₁.1 x * c₁⁻¹) * c₁; rw [inv_mul_cancel_right]
          have h_g₂ : g₂.1 x = (mkTriv g₂).1 x * c₂ := by
            change g₂.1 x = (g₂.1 x * c₂⁻¹) * c₂; rw [inv_mul_cancel_right]
          simp only [boundaryTrivialToConstantSubgroup, Subgroup.coe_inclusion, Subgroup.coe_mul,
            InvMemClass.coe_inv, mkTriv, constMap, ContMDiffMap.coe_mul, ContMDiffMap.coe_inv,
            Pi.mul_apply, Pi.inv_apply, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, c₁]
          change (g₁.1 x * g₂.1 x * (c₁ * c₂)⁻¹)⁻¹ * (g₁.1 x * c₁⁻¹ * (g₂.1 x * c₂⁻¹)) =
            c₁ * (g₂.1 x * c₂⁻¹)⁻¹ * c₁⁻¹ * (g₂.1 x * c₂⁻¹)
          rw [h_g₁, h_g₂]; group
        rw [heq]
        have hcomm_inv :
            boundaryTrivialToConstantSubgroup IG G (mkTriv g₂)⁻¹ * constMap c₁⁻¹ *
              (boundaryTrivialToConstantSubgroup IG G (mkTriv g₂)⁻¹)⁻¹ * (constMap c₁⁻¹)⁻¹ ∈
              expGeneratedSubgroup IG G := by
          convert comm_with_const_mem_expGeneratedSubgroup IG G (mkTriv g₂)⁻¹ c₁⁻¹
        have hconj := (instNormalExpGeneratedSubgroup IG G).conj_mem _ hcomm_inv (constMap c₁)
        convert hconj using 1; simp only [map_inv]; group }
  let φ : boundaryConstantGaugeSubgroup IG G →* HomotopyGroup (Fin 3) G 1 × G :=
    ((boundaryTrivialModExpEquivPiThree IG G).toMonoidHom.comp projTriv).prod
      (boundaryGaugeValue IG G)
  have hker : φ.ker = expGeneratedSubgroup IG G := by
    ext g
    simp only [MonoidHom.mem_ker, MonoidHom.prod_apply, Prod.mk_eq_one,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff, φ]
    constructor
    · rintro ⟨hp, hc⟩
      change qTriv (mkTriv g) = 1 at hp
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_expGeneratedTrivialSubgroup_iff]
        at hp
      convert hp using 1
      ext x; change g.1 x = g.1 x * (boundaryGaugeValue IG G g)⁻¹; rw [hc, inv_one, mul_one]
    · intro hg
      have hc1 : boundaryGaugeValue IG G g = 1 := by
        rw [← MonoidHom.mem_ker, boundaryGaugeValue_ker]
        exact expGeneratedSubgroup_le_boundaryTrivial IG G hg
      refine ⟨?_, hc1⟩
      change qTriv (mkTriv g) = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_expGeneratedTrivialSubgroup_iff]
      convert hg using 1
      ext x; change g.1 x * (boundaryGaugeValue IG G g)⁻¹ = g.1 x; rw [hc1, inv_one, mul_one]
  have hsurj : Function.Surjective φ := by
    rintro ⟨a, c⟩
    obtain ⟨h, ha⟩ := (boundaryTrivialModExpEquivPiThree IG G).surjective a
    obtain ⟨h₀, hh₀⟩ := QuotientGroup.mk_surjective h
    have hb0 : boundaryGaugeValue IG G (boundaryTrivialToConstantSubgroup IG G h₀) = 1 := by
      rw [boundaryGaugeValue_def]
      exact (mem_boundaryTrivialGaugeSubgroup_iff IG G h₀.1).mp h₀.2 northPole3 northPole3_norm
    refine ⟨boundaryTrivialToConstantSubgroup IG G h₀ * constMap c, Prod.ext ?_ ?_⟩
    · simp only [φ, MonoidHom.prod_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      have hb :
          boundaryGaugeValue IG G (boundaryTrivialToConstantSubgroup IG G h₀ * constMap c) = c :=
        by rw [map_mul, hb0, one_mul, hconst_bdy]
      have hproj : projTriv (boundaryTrivialToConstantSubgroup IG G h₀ * constMap c) =
          qTriv h₀ := by
        change qTriv (mkTriv (boundaryTrivialToConstantSubgroup IG G h₀ * constMap c)) = qTriv h₀
        congr 1; ext x; change (h₀.1 x * c) * (boundaryGaugeValue IG G _)⁻¹ = h₀.1 x
        rw [hb, mul_inv_cancel_right]
      rw [hproj, show qTriv h₀ = h from hh₀, ha]
    · simp only [φ, MonoidHom.prod_apply]; rw [map_mul, hb0, one_mul, hconst_bdy]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)

end PhysicalQuotientProduct

section ConcreteGaugeGroups

/-- For `G = Circle` (`U(1)`), `π_3(U(1)) = 1`, so `𝒢^I / 𝒢^∞_0 ≃* Circle`
(`SciPostversion2__1_.tex:542`). -/
def circleQuotientEquiv :
    (boundaryConstantGaugeSubgroup (𝓡 1) Circle ⧸
      expGeneratedSubgroup (𝓡 1) Circle) ≃* Circle :=
  let _ : Subsingleton (HomotopyGroup (Fin 3) Circle (1 : Circle)) :=
    ⟨fun a b ↦ by
      rw [Circle.homotopyGroup_eq_one (1 : Circle) a,
        Circle.homotopyGroup_eq_one (1 : Circle) b]⟩
  let _ : Unique (HomotopyGroup (Fin 3) Circle (1 : Circle)) := uniqueOfSubsingleton 1
  (boundaryConstantModExpEquivPiThreeProd (𝓡 1) Circle).trans MulEquiv.uniqueProd

/-- Identification `π_3(SU(2), 1) ≃* Multiplicative ℤ` (`SciPostversion2__1_.tex:542`). -/
def su2PiThreeEquiv :
    HomotopyGroup (Fin 3) TauCeti.SU2 (1 : TauCeti.SU2) ≃* Multiplicative ℤ :=
  let e₁ : TauCeti.SU2 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    (Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm.toHomeomorph.trans
      Quaternion.unitaryHomeomorphSphere).trans
      (TauCeti.unitQuaternionHomeomorphSphere3At (TauCeti.sphereNorthPole 3))
  have he₁ : e₁ (1 : TauCeti.SU2) = TauCeti.sphereNorthPole 3 := by
    dsimp [e₁]
    have hq1 :
        Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm (1 : TauCeti.SU2) = 1 :=
      map_one _
    have hs1 : Quaternion.unitaryHomeomorphSphere (1 : unitary (Quaternion ℝ)) =
        (1 : sphere (0 : Quaternion ℝ) 1) := by
      ext1; exact Quaternion.coe_unitaryHomeomorphSphere_apply 1
    change (TauCeti.unitQuaternionHomeomorphSphere3At (TauCeti.sphereNorthPole 3))
      (Quaternion.unitaryHomeomorphSphere
        (Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm (1 : TauCeti.SU2))) =
      TauCeti.sphereNorthPole 3
    rw [hq1, hs1, TauCeti.unitQuaternionHomeomorphSphere3At_one]
  let e_pi : HomotopyGroup (Fin 3) TauCeti.SU2 1 ≃*
      π_ (1 + 2) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (TauCeti.sphereNorthPole 3) :=
    (HomotopyGroup.homeomorphMulEquivOfEq e₁ he₁).trans
      (HomotopyGroup.congrMulEquiv (Equiv.refl (Fin 3)))
  let e_add : Additive (HomotopyGroup (Fin 3) TauCeti.SU2 1) ≃+ ℤ :=
    e_pi.toAdditive.trans
      (TauCeti.homotopyGroupSphereAddEquiv (n := 1) (EuclideanSpace.basisFun (Fin 4) ℝ)
        (TauCeti.sphereNorthPole 3))
  AddEquiv.toMultiplicativeRight e_add

/-- For `G = SU(2)`, `𝒢^I / 𝒢^∞_0 ≃* Multiplicative ℤ × SU(2)` (`SciPostversion2__1_.tex:542`). -/
def su2QuotientEquiv :
    (boundaryConstantGaugeSubgroup su2Model TauCeti.SU2 ⧸
      expGeneratedSubgroup su2Model TauCeti.SU2) ≃* Multiplicative ℤ × TauCeti.SU2 :=
  (boundaryConstantModExpEquivPiThreeProd su2Model TauCeti.SU2).trans
    (su2PiThreeEquiv.prodCongr (MulEquiv.refl TauCeti.SU2))

end ConcreteGaugeGroups

end Papers.arxiv_2502_16151
