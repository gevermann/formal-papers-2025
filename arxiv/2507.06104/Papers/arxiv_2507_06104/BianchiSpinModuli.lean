module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bruno, Gabriele Peluso, "Moduli
   space of spin connections on three-dimensional homogeneous spaces", arXiv:2507.06104 (v1),
   https://arxiv.org/abs/2507.06104. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06104.BianchiModuli
public import Papers.arxiv_2507_06104.BianchiReduction
public import Papers.arxiv_2507_06104.InvariantGauge

/-!
# Bianchi Invariant Gauge Group and Spin Moduli Reduction (Propositions 3.1 and 3.2)

Formalizes Propositions 3.1 and 3.2 and the spin-connection lifting bijection from Section 3
(`paper.tex`, lines 217–266) of Matteo Bruno and Gabriele Peluso, *"Moduli space of spin
connections on three-dimensional homogeneous spaces"* (`arXiv:2507.06104v1`), under standard
Lean axioms.

## Main declarations

* `invariantGauge_division_smul`, `invariantGauge_basepoint_conjugation`: fiber conjugation law
  `u(op k • q) = k⁻¹ * u(p₀) * k` along lifted `G`-orbits (`paper.tex`, Eq. 6).
* `bianchiInvariantGaugeMulEquivSO3`, `bianchiSpinInvariantGaugeMulEquivSU2`: Proposition 3.1
  identifying the `G`-invariant gauge group `𝒢^G` of `bianchiFrameBundle G` with `SO(3)` (and of
  `bianchiSpinBundle G` with `SU(2)`).
* `bianchiSpinPullbackEquiv`: bijection between `G`-invariant metric-compatible `SO(3)`-connections
  and `G`-invariant spin connections on `G`.
* `bianchiConnectionsOrbitEquivMatrixQuotientSO3`,
  `bianchiHomogeneousSU2ModuliEquivMatrixQuotientSO3`, `bianchiModuliEquivHomogeneousSU2Moduli`,
  `bianchiContinuousSU2ModuliHomeomorphMatrixQuotientSO3`,
  `bianchiContinuousSU2ModuliHomeomorphFin6`: Proposition 3.2 giving
  `𝒜^G / 𝒢^G ≃ ℳ ≃ₜ M₃(ℝ) / SO(3) ≃ₜ ℝ⁶`.

## Source correspondence

`arXiv:2507.06104v1`, Section 3 (`paper.tex`, lines 217–266):
Proposition 3.1, spin lifting correspondence, and Proposition 3.2.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_06104

open Bundle Function MulOpposite Set Topology TauCeti
open scoped ContDiff Manifold Matrix

section BianchiModuliReduction

attribute [local instance] su2ChartedSpace isManifold_su2 lieGroup_su2

/-- Under right multiplication in a fiber `P b`, the gauge transition element `u(op k • p)` of any
vertical gauge automorphism `f` conjugates by `k`: `u(op k • p) = k⁻¹ * u(p) * k`. -/
theorem invariantGauge_division_smul {M K : Type*} [TopologicalSpace M] [Group K]
    [TopologicalSpace K] {P : M → Type*} [TopologicalSpace (TotalSpace K P)]
    [∀ b, TopologicalSpace (P b)] [FiberBundle K P] [∀ b, MulAction Kᵐᵒᵖ (P b)]
    [PrincipalBundle K P] (f : TauCeti.PrincipalBundle.GaugeGroup K P) (b : M) (p : P b)
    (k : K) :
    PrincipalBundle.division K (op k • p) (f.equivAt b (op k • p)) =
      k⁻¹ * PrincipalBundle.division K p (f.equivAt b p) * k := by
  let u := PrincipalBundle.division K p (f.equivAt b p)
  have hp : f.equivAt b p = op u • p := (PrincipalBundle.smul_division p (f.equivAt b p)).symm
  have h1 : f.equivAt b (op k • p) = op (k⁻¹ * u * k) • (op k • p) := by
    rw [f.equivAt_op_smul, hp, smul_smul, smul_smul, ← op_mul, ← op_mul,
      mul_assoc k⁻¹ u k, mul_inv_cancel_left]
  rw [PrincipalBundle.division_eq_iff, h1]

/-- Along the lifted `G`-orbit `A.Ltilde g ⟨o, p₀⟩ = ⟨g • o, q⟩`, any `G`-invariant gauge
transformation `f ∈ invariantGaugeGroup A` satisfies `u(op k • q) = k⁻¹ * u(p₀) * k`
(`paper.tex`, Eq. 6). -/
theorem invariantGauge_basepoint_conjugation {EG HG EB HB EK HK G M K : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    {IB : ModelWithCorners ℝ EB HB}
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK}
    [Group G] [TopologicalSpace G] [ChartedSpace HG G]
    [TopologicalSpace M] [ChartedSpace HB M]
    [Group K] [TopologicalSpace K] [ChartedSpace HK K]
    {P : M → Type*} [TopologicalSpace (TotalSpace K P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle K P] [∀ b, MulAction Kᵐᵒᵖ (P b)] [PrincipalBundle K P] [MulAction G M]
    (A : EquivariantPrincipalAction IG IB IK G K P) (o : M) (p₀ : P o)
    (f : invariantGaugeGroup A) (g : G) (q : P (g • o))
    (hq : A.Ltilde g (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩) =
      ManifoldTotalSpace.homeomorph K P ⟨g • o, q⟩) (k : K) :
    PrincipalBundle.division K (op k • q) (f.1.equivAt (g • o) (op k • q)) =
      k⁻¹ * gaugeBasepointEval A o p₀ f * k := by
  rw [invariantGauge_division_smul]
  suffices hq0 : PrincipalBundle.division K q (f.1.equivAt (g • o) q) =
      gaugeBasepointEval A o p₀ f by rw [hq0]
  rw [PrincipalBundle.division_eq_iff]
  apply TotalSpace.mk_inj.mp
  apply (ManifoldTotalSpace.homeomorph K P).injective
  have h1 : ManifoldTotalSpace.homeomorph K P ⟨g • o, f.1.equivAt (g • o) q⟩ =
      ManifoldTotalSpace.fiberwiseMap (F := K) (fun b ↦ f.1.equivAt b)
        (A.Ltilde g (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩)) := by
    rw [hq, ManifoldTotalSpace.fiberwiseMap_homeomorph]
  rw [h1, (mem_invariantGaugeGroup_iff A f.1).mp f.2 g, ManifoldTotalSpace.fiberwiseMap_homeomorph,
    gaugeBasepointEval_spec A o p₀ f,
    ← ManifoldTotalSpace.smul_homeomorph (E := P) (op (gaugeBasepointEval A o p₀ f))
      (⟨o, p₀⟩ : TotalSpace K P),
    A.Ltilde_op_smul, hq,
    ManifoldTotalSpace.smul_homeomorph (E := P) (op (gaugeBasepointEval A o p₀ f))
      (⟨g • o, q⟩ : TotalSpace K P)]

section BianchiGroupContext

variable (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) G]
  [LieGroup (𝓡 3) ∞ G]

/-- **Proposition 3.1** (`paper.tex`): on a Bianchi Lie group `G`, the group
`𝒢^G` of `G`-invariant gauge transformations of the frame bundle `bianchiFrameBundle G` is
isomorphic to `SO(3)` via evaluation at `(1, 1)`. -/
def bianchiInvariantGaugeMulEquivSO3 :
    invariantGaugeGroup (bianchiFrameAction G) ≃*
      Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  MulEquiv.ofBijective
    (gaugeBasepointEval (bianchiFrameAction G) (1 : G)
      (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ))
    ⟨gaugeBasepointEval_injective (bianchiFrameAction G) (1 : G) 1,
     fun O ↦ gaugeBasepointEval_surjective_centralizer (bianchiReductiveSpace G)
      (bianchiFrameAction G) 1 O (Subgroup.mem_centralizer_iff.mpr fun _ ⟨h, hh⟩ ↦ by
        rw [← hh, bianchiFrameAction_isotropyHom_eq_one, one_mul, mul_one])⟩

@[simp]
theorem bianchiInvariantGaugeMulEquivSO3_apply
    (f : invariantGaugeGroup (bianchiFrameAction G)) :
    bianchiInvariantGaugeMulEquivSO3 G f =
      gaugeBasepointEval (bianchiFrameAction G) (1 : G)
        (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) f := by
  rfl

/-- Group isomorphism `𝒢^G(PSpin) ≃* SU(2)` on the homogeneous spin bundle of a Bianchi group. -/
def bianchiSpinInvariantGaugeMulEquivSU2 :
    invariantGaugeGroup (bianchiHomogeneousSpinStructure G).ABar ≃* TauCeti.SU2 :=
  MulEquiv.ofBijective
    (gaugeBasepointEval (bianchiHomogeneousSpinStructure G).ABar (1 : G) (1 : TauCeti.SU2))
    ⟨gaugeBasepointEval_injective (bianchiHomogeneousSpinStructure G).ABar (1 : G) 1,
     fun s ↦ gaugeBasepointEval_surjective_centralizer (bianchiReductiveSpace G)
      (bianchiHomogeneousSpinStructure G).ABar 1 s
      (Subgroup.mem_centralizer_iff.mpr fun _ ⟨h, hh⟩ ↦ by
        rw [← hh, bianchiHomogeneousSpinStructure_isotropyHom_eq_one, one_mul, mul_one])⟩

/-- Because `stabilizer G (1 : G)` is trivial, every linear map on `(bianchiReductiveSpace G).m`
satisfies Wang's `Ad_H`-equivariance condition. -/
theorem bianchi_isWangMap {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
    [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [Group K] [TopologicalSpace K]
    [ChartedSpace HK K] [LieGroup IK ∞ K]
    {P : G → Type*} [TopologicalSpace (TotalSpace K P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle K P] [∀ b, MulAction Kᵐᵒᵖ (P b)] [PrincipalBundle K P]
    (A : EquivariantPrincipalAction (𝓡 3) (𝓡 3) IK G K P) (p₀ : P (1 : G))
    (Λ : (bianchiReductiveSpace G).𝔪 →ₗ[ℝ] GroupLieAlgebra IK K) :
    IsWangMap (bianchiReductiveSpace G) A p₀ Λ := by
  rw [isWangMap_iff]
  intro h v
  have _ := subsingleton_stabilizer_one G
  have hh : h = 1 := Subsingleton.elim h 1
  subst hh
  have hv : (⟨TauCeti.Lie.adjointContinuousLinearMap (I := 𝓡 3)
      (1 : MulAction.stabilizer G (1 : G)).1 v.1,
      (bianchiReductiveSpace G).ad_mem_m 1 v.1 v.2⟩ :
      (bianchiReductiveSpace G).𝔪) = v := by
    apply Subtype.ext
    dsimp only
    rw [OneMemClass.coe_one, TauCeti.Lie.adjointContinuousLinearMap_one,
      ContinuousLinearMap.id_apply]
  rw [hv, map_one, TauCeti.Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply]

private theorem bianchi_conn_congr {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
    [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [Group K] [TopologicalSpace K]
    [ChartedSpace HK K] [LieGroup IK ∞ K]
    {P : G → Type*} [TopologicalSpace (TotalSpace K P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle K P] [∀ b, MulAction Kᵐᵒᵖ (P b)] [ContMDiffFiberBundle ∞ K P (𝓡 3) IK]
    (θ : PrincipalConnection (𝓡 3) IK K P)
    {z₁ z₂ : ManifoldTotalSpace K P} (hz : z₁ = z₂)
    {u₁ : TangentSpace ((𝓡 3).prod IK) z₁} {u₂ : TangentSpace ((𝓡 3).prod IK) z₂}
    (hu : (u₁ : EuclideanSpace ℝ (Fin 3) × EK) = (u₂ : EuclideanSpace ℝ (Fin 3) × EK)) :
    θ z₁ u₁ = θ z₂ u₂ := by
  subst hz; exact congrArg _ hu

/-- Pullback along `bianchiHomogeneousSpinStructure G` intertwines Wang maps via
`toSO3LieAlgebraCLE.symm`. -/
theorem bianchiSpinPullback_wangEquiv
    (θ : {θ : PrincipalConnection (𝓡 3) (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (bianchiFrameBundle G) // θ.IsInvariant (bianchiFrameAction G)})
    (v : (bianchiReductiveSpace G).𝔪) :
    (wangEquiv (bianchiReductiveSpace G) (bianchiHomogeneousSpinStructure G).ABar
        (1 : TauCeti.SU2)
        ⟨(bianchiHomogeneousSpinStructure G).spinConnectionPullback θ.1,
          (bianchiHomogeneousSpinStructure G).isInvariant_spinConnectionPullback θ.2⟩).1 v =
      toSO3LieAlgebraCLE.symm
        ((wangEquiv (bianchiReductiveSpace G) (bianchiFrameAction G)
          (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) θ).1 v) := by
  let H := bianchiHomogeneousSpinStructure G
  let x₀S := ManifoldTotalSpace.homeomorph TauCeti.SU2 (bianchiSpinBundle G)
    ⟨(1 : G), (1 : TauCeti.SU2)⟩
  let x₀F := ManifoldTotalSpace.homeomorph (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (bianchiFrameBundle G) ⟨(1 : G), (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)⟩
  have hx₀ : H.ρBarTotal x₀S = x₀F := by
    change (bianchiHomogeneousSpinStructure G).toSpinStructure.ρBarTotal x₀S = x₀F
    dsimp only [x₀S, x₀F]
    rw [bianchiHomogeneousSpinStructure_toSpinStructure,
      bianchiSpinStructure_ρBarTotal_homeomorph, map_one]
  let orbS : G → ManifoldTotalSpace TauCeti.SU2 (bianchiSpinBundle G) :=
    fun g ↦ H.ABar.Ltilde g x₀S
  let orbF : G → ManifoldTotalSpace (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (bianchiFrameBundle G) := fun g ↦ (bianchiFrameAction G).Ltilde g x₀F
  have horb_eq : H.ρBarTotal ∘ orbS = orbF := funext fun g ↦ by
    simp only [Function.comp_apply, orbS, orbF, H.ρBarTotal_LBar, hx₀]
  have horbS : MDifferentiableAt (𝓡 3) ((𝓡 3).prod (𝓡 3)) orbS 1 :=
    (H.ABar.contMDiff_Ltilde.comp
      (contMDiff_id.prodMk (contMDiff_const (c := x₀S)))).mdifferentiable (by simp) 1
  have hρBar : MDifferentiableAt ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) H.ρBarTotal x₀S :=
    H.contMDiff_ρBarTotal_map.mdifferentiable (by simp) x₀S
  have hm := mfderiv_comp_apply_of_eq (1 : G) hρBar horbS (H.ABar.Ltilde_one_apply x₀S) v.1
  have hc := congrArg (fun φ : G → ManifoldTotalSpace (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (bianchiFrameBundle G) ↦ (mfderiv (𝓡 3) ((𝓡 3).prod (𝓡 3)) φ 1 v.1 :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) horb_eq
  rw [hm] at hc
  rw [wangEquiv_apply_val, wangToLinearMap_apply, wangEquiv_apply_val, wangToLinearMap_apply]
  let uS : TangentSpace ((𝓡 3).prod (𝓡 3)) x₀S :=
    (mfderiv (𝓡 3) ((𝓡 3).prod (𝓡 3)) orbS 1 v.1 :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
  let uF : TangentSpace ((𝓡 3).prod (𝓡 3)) x₀F :=
    (mfderiv (𝓡 3) ((𝓡 3).prod (𝓡 3)) orbF 1 v.1 :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
  change H.toSpinStructure.spinConnectionPullback θ.1 x₀S uS =
    toSO3LieAlgebraCLE.symm (θ.1 x₀F uF)
  rw [SpinStructure.spinConnectionPullback_apply,
    show H.dρ = toSO3LieAlgebraCLE from by
      change (bianchiHomogeneousSpinStructure G).toSpinStructure.dρ = _
      rw [bianchiHomogeneousSpinStructure_toSpinStructure, bianchiSpinStructure_dρ]]
  exact congrArg toSO3LieAlgebraCLE.symm (bianchi_conn_congr G θ.1 hx₀ hc)

/-- Bijection between `G`-invariant principal `SO(3)`-connections on `bianchiFrameBundle G` and
`G`-invariant spin connections on `bianchiSpinBundle G` (`paper.tex`, lines 237–245). -/
def bianchiSpinPullbackEquiv :
    {θ : PrincipalConnection (𝓡 3) (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (bianchiFrameBundle G) // θ.IsInvariant (bianchiFrameAction G)} ≃
      {θ' : PrincipalConnection (𝓡 3) (𝓡 3) TauCeti.SU2 (bianchiSpinBundle G) //
        θ'.IsInvariant (bianchiHomogeneousSpinStructure G).ABar} :=
  Equiv.ofBijective
    (fun θ ↦ ⟨(bianchiHomogeneousSpinStructure G).spinConnectionPullback θ.1,
      (bianchiHomogeneousSpinStructure G).isInvariant_spinConnectionPullback θ.2⟩)
    ⟨fun θ₁ θ₂ h ↦ Subtype.ext
      ((bianchiHomogeneousSpinStructure G).toSpinStructure.spinConnectionPullback_injective
        (congrArg Subtype.val h)),
     fun θ' ↦ by
       let R := bianchiReductiveSpace G
       let ΛS := (wangEquiv R (bianchiHomogeneousSpinStructure G).ABar (1 : TauCeti.SU2) θ').1
       let ΛF : R.𝔪 →ₗ[ℝ] GroupLieAlgebra (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
         toSO3LieAlgebraCLE.toLinearMap.comp ΛS
       let θ := (wangEquiv R (bianchiFrameAction G)
         (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)).symm
         ⟨ΛF, bianchi_isWangMap G (bianchiFrameAction G) 1 ΛF⟩
       refine ⟨θ, (wangEquiv R (bianchiHomogeneousSpinStructure G).ABar
         (1 : TauCeti.SU2)).injective (Subtype.ext (LinearMap.ext fun v ↦ ?_))⟩
       rw [bianchiSpinPullback_wangEquiv G θ v, Equiv.apply_symm_apply]
       exact toSO3LieAlgebraCLE.symm_apply_apply (ΛS v)⟩

/-- Linear isomorphism identifying `wangSubmodule` of `bianchiFrameAction G` with `M₃(ℝ)` relative
to a basis `u₀ : (Fin 3 → ℝ) ≃ₗ[ℝ] GroupLieAlgebra (𝓡 3) G`. -/
def bianchiWangMatrixLinearEquiv
    (u₀ : (Fin 3 → ℝ) ≃ₗ[ℝ] GroupLieAlgebra (𝓡 3) G) :
    wangSubmodule (bianchiReductiveSpace G) (bianchiFrameAction G)
      (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) ≃ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  let topEquiv : (bianchiReductiveSpace G).𝔪 ≃ₗ[ℝ] GroupLieAlgebra (𝓡 3) G :=
    LinearEquiv.ofTop (bianchiReductiveSpace G).𝔪 (bianchiReductiveSpace_𝔪 G)
  let domEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (bianchiReductiveSpace G).𝔪 := u₀.trans topEquiv.symm
  { toFun := fun Λ ↦
      LinearMap.toMatrix'
        (soThreeLieAlgebraEquiv.toLinearMap.comp (Λ.1.comp domEquiv.toLinearMap))
    invFun := fun M ↦
      ⟨soThreeLieAlgebraEquiv.symm.toLinearMap.comp
          ((Matrix.toLin' M).comp domEquiv.symm.toLinearMap),
        (mem_wangSubmodule_iff (bianchiReductiveSpace G) (bianchiFrameAction G) 1 _).mpr
          (bianchi_isWangMap G (bianchiFrameAction G) 1 _)⟩
    left_inv := fun Λ ↦ Subtype.ext (LinearMap.ext fun v ↦ by
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [Matrix.toLin'_toMatrix']
      simp)
    right_inv := fun M ↦ by
      apply LinearMap.toMatrix'.symm.injective
      apply LinearMap.ext; intro v
      dsimp only [LinearMap.toMatrix'_symm, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      simp
    map_add' := fun Λ₁ Λ₂ ↦ by
      change LinearMap.toMatrix' (soThreeLieAlgebraEquiv.toLinearMap.comp
        ((Λ₁.1 + Λ₂.1).comp domEquiv.toLinearMap)) = _
      rw [LinearMap.add_comp, LinearMap.comp_add, map_add]
    map_smul' := fun c Λ ↦ by
      change LinearMap.toMatrix' (soThreeLieAlgebraEquiv.toLinearMap.comp
        ((c • Λ.1).comp domEquiv.toLinearMap)) = _
      rw [LinearMap.smul_comp, LinearMap.comp_smul, map_smul, RingHom.id_apply] }

theorem bianchiWangMatrixLinearEquiv_smul
    (u₀ : (Fin 3 → ℝ) ≃ₗ[ℝ] GroupLieAlgebra (𝓡 3) G)
    (b : Subgroup.centralizer
      (Set.range ((bianchiFrameAction G).isotropyHom (1 : G)
        (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ))))
    (Λ : wangSubmodule (bianchiReductiveSpace G) (bianchiFrameAction G)
      (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    let _ := centralizerWangMulAction (bianchiReductiveSpace G) (bianchiFrameAction G)
      (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    bianchiWangMatrixLinearEquiv G u₀ (b • Λ) =
      b.1 • bianchiWangMatrixLinearEquiv G u₀ Λ := by
  let _ := centralizerWangMulAction (bianchiReductiveSpace G) (bianchiFrameAction G)
    (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [specialOrthogonalGroup_smul_matrix, ← Matrix.mulVec_mulVec]
  dsimp only [bianchiWangMatrixLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change soThreeLieAlgebraEquiv (((centralizerWangMulAction (bianchiReductiveSpace G)
      (bianchiFrameAction G) (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)).smul b Λ).1 _) = _
  rw [centralizerWangMulAction_smul_apply]
  exact soThreeLieAlgebraEquiv_adjoint b.1 _

/-- Orbit-space bijection between `𝒢^G`-orbits of `G`-invariant `SO(3)`-connections on `G` and
`MatrixQuotientSO3 = M₃(ℝ) / SO(3)` (`paper.tex`, Proposition 3.2). -/
def bianchiConnectionsOrbitEquivMatrixQuotientSO3
    (u₀ : (Fin 3 → ℝ) ≃ₗ[ℝ] GroupLieAlgebra (𝓡 3) G) :
    @MulAction.orbitRel.Quotient (invariantGaugeGroup (bianchiFrameAction G))
      {θ : PrincipalConnection (𝓡 3) (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
        (bianchiFrameBundle G) // θ.IsInvariant (bianchiFrameAction G)}
      inferInstance
      (invariantGaugeMulAction (bianchiReductiveSpace G) (bianchiFrameAction G)
        (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)) ≃
      MatrixQuotientSO3 :=
  let R := bianchiReductiveSpace G
  let A := bianchiFrameAction G
  let p₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ := 1
  let _ := invariantGaugeMulAction R A p₀
  let _ := centralizerWangMulAction R A p₀
  (wangOrbitQuotientCentralizerEquiv R A p₀).trans
    (Quotient.congr (bianchiWangMatrixLinearEquiv G u₀).toEquiv fun Λ₁ Λ₂ ↦ by
      change (∃ b : Subgroup.centralizer (Set.range (A.isotropyHom (1 : G) p₀)), b • Λ₂ = Λ₁) ↔
        ∃ O : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
          O • bianchiWangMatrixLinearEquiv G u₀ Λ₂ = bianchiWangMatrixLinearEquiv G u₀ Λ₁
      constructor
      · rintro ⟨b, rfl⟩
        exact ⟨b.1, (bianchiWangMatrixLinearEquiv_smul G u₀ b Λ₂).symm⟩
      · rintro ⟨O, hO⟩
        have hmem : O ∈ Subgroup.centralizer (Set.range (A.isotropyHom (1 : G) p₀)) :=
          Subgroup.mem_centralizer_iff.mpr fun _ ⟨h, hh⟩ ↦ by
            rw [← hh, bianchiFrameAction_isotropyHom_eq_one, one_mul, mul_one]
        refine ⟨⟨O, hmem⟩, (bianchiWangMatrixLinearEquiv G u₀).injective ?_⟩
        rw [bianchiWangMatrixLinearEquiv_smul G u₀ ⟨O, hmem⟩ Λ₂, hO])

end BianchiGroupContext

section SubsingletonIsotropyModuli

/-- For any trivial (`Subsingleton`) isotropy group `H`, `HomogeneousSU2Pair lam` is in canonical
bijection with `M₃(ℝ)` via `p ↦ su2VecToSo3MatCLE p.Λ`. -/
def subsingletonHomogeneousSU2PairEquivMatrix {H : Type*} [Group H] [Subsingleton H]
    (lam : H →* Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    HomogeneousSU2Pair lam ≃ Matrix (Fin 3) (Fin 3) ℝ where
  toFun p := su2VecToSo3MatCLE p.Λ
  invFun M :=
    { μ := 1
      Λ := su2VecToSo3MatCLE.symm M
      equivariant := fun h v ↦ by
        rw [Subsingleton.elim h 1, map_one, map_one, su2Adjoint_one]
        change (su2VecToSo3MatCLE.symm M) ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) = _
        rw [Matrix.one_mulVec] }
  left_inv p := HomogeneousSU2Pair.ext
    (MonoidHom.ext fun h ↦ by rw [Subsingleton.elim h 1, map_one, map_one])
    (su2VecToSo3MatCLE.symm_apply_apply p.Λ)
  right_inv M := su2VecToSo3MatCLE.apply_symm_apply M

/-- For any trivial (`Subsingleton`) isotropy group `H`, `HomogeneousSU2Moduli H lam` is in
canonical bijection with `MatrixQuotientSO3 = M₃(ℝ) / SO(3)`. -/
def bianchiHomogeneousSU2ModuliEquivMatrixQuotientSO3 {H : Type*} [Group H] [Subsingleton H]
    (lam : H →* Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    HomogeneousSU2Moduli H lam ≃ MatrixQuotientSO3 :=
  Quotient.congr (subsingletonHomogeneousSU2PairEquivMatrix lam) fun p₁ p₂ ↦ by
    change (∃ s : TauCeti.SU2, s • p₂ = p₁) ↔
      ∃ O : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        O • su2VecToSo3MatCLE p₂.Λ = su2VecToSo3MatCLE p₁.Λ
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨TauCeti.SU2.toSO3 s, ?_⟩
      rw [specialOrthogonalGroup_smul_matrix]
      exact (su2VecToSo3MatCLE_adjoint s p₂.Λ).symm
    · rintro ⟨O, hO⟩
      obtain ⟨s, rfl⟩ := TauCeti.SU2.toSO3_surjective O
      refine ⟨s, HomogeneousSU2Pair.ext
        (MonoidHom.ext fun h ↦ by rw [Subsingleton.elim h 1, map_one, map_one])
        (su2VecToSo3MatCLE.injective ?_)⟩
      change su2VecToSo3MatCLE ((su2AdjointLM s).comp p₂.Λ) = su2VecToSo3MatCLE p₁.Λ
      rw [su2VecToSo3MatCLE_adjoint, ← specialOrthogonalGroup_smul_matrix, hO]

/-- **Proposition 3.2** (set-theoretic correspondence): on a Bianchi Lie group `G`, the moduli
space `𝒜^G / 𝒢^G` of homogeneous metric-compatible connections is isomorphic to the moduli space
`ℳ` of homogeneous `SU(2)` connections. -/
def bianchiModuliEquivHomogeneousSU2Moduli (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) G] [LieGroup (𝓡 3) ∞ G]
    (u₀ : (Fin 3 → ℝ) ≃ₗ[ℝ] GroupLieAlgebra (𝓡 3) G) :
    @MulAction.orbitRel.Quotient (invariantGaugeGroup (bianchiFrameAction G))
      {θ : PrincipalConnection (𝓡 3) (𝓡 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
        (bianchiFrameBundle G) // θ.IsInvariant (bianchiFrameAction G)}
      inferInstance
      (invariantGaugeMulAction (bianchiReductiveSpace G) (bianchiFrameAction G)
        (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)) ≃
      HomogeneousSU2Moduli (MulAction.stabilizer G (1 : G))
        ((bianchiFrameAction G).isotropyHom (1 : G)
          (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :=
  have _ := subsingleton_stabilizer_one G
  (bianchiConnectionsOrbitEquivMatrixQuotientSO3 G u₀).trans
    (bianchiHomogeneousSU2ModuliEquivMatrixQuotientSO3 _).symm

/-- For any trivial (`Subsingleton`) topological isotropy group `H`,
`ContinuousHomogeneousSU2Pair H lam` is homeomorphic to `M₃(ℝ)`. -/
def subsingletonContinuousSU2PairHomeomorphMatrix {H : Type*} [Group H] [TopologicalSpace H]
    [Subsingleton H] (lam : H →* Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ContinuousHomogeneousSU2Pair H lam ≃ₜ Matrix (Fin 3) (Fin 3) ℝ where
  toFun p := su2VecToSo3MatCLE p.Λ
  invFun M :=
    { μ := 1
      Λ := su2VecToSo3MatCLE.symm M
      equivariant := fun h v ↦ by
        rw [Subsingleton.elim h 1, map_one, map_one, su2Adjoint_one]
        change (su2VecToSo3MatCLE.symm M) ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) = _
        rw [Matrix.one_mulVec] }
  left_inv p := ContinuousHomogeneousSU2Pair.ext
    (ContinuousMonoidHom.ext fun h ↦ by
      rw [Subsingleton.elim h 1, map_one, map_one])
    (su2VecToSo3MatCLE.symm_apply_apply p.Λ)
  right_inv M := su2VecToSo3MatCLE.apply_symm_apply M
  continuous_toFun := ContinuousHomogeneousSU2Pair.continuous_su2VecToSo3MatCLE_Λ
  continuous_invFun := by
    rw [ContinuousHomogeneousSU2Pair.isInducing_toProd.continuous_iff]
    refine ((continuous_const (y := (1 : ContinuousMonoidHom H TauCeti.SU2))).prodMk
      continuous_id).congr fun M ↦ ?_
    simp

/-- **Proposition 3.2** (topological moduli identification): for any trivial (`Subsingleton`)
topological isotropy group `H`, `ContinuousHomogeneousSU2Moduli H lam` is homeomorphic to
`MatrixQuotientSO3 = M₃(ℝ) / SO(3)`. -/
def bianchiContinuousSU2ModuliHomeomorphMatrixQuotientSO3 {H : Type*} [Group H]
    [TopologicalSpace H] [Subsingleton H]
    (lam : H →* Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ContinuousHomogeneousSU2Moduli H lam ≃ₜ MatrixQuotientSO3 where
  toFun := Quotient.lift
    (fun p ↦ (⟦su2VecToSo3MatCLE p.Λ⟧ : MatrixQuotientSO3))
    (fun p₁ p₂ h ↦ by
      obtain ⟨s, rfl⟩ := h
      apply Quotient.sound
      refine ⟨TauCeti.SU2.toSO3 s, ?_⟩
      dsimp only
      rw [ContinuousHomogeneousSU2Pair.su2VecToSo3MatCLE_smul_Λ,
        specialOrthogonalGroup_smul_matrix])
  invFun := Quotient.lift
    (fun M ↦ (⟦(subsingletonContinuousSU2PairHomeomorphMatrix lam).symm M⟧ :
      ContinuousHomogeneousSU2Moduli H lam))
    (fun M₁ M₂ h ↦ by
      obtain ⟨O, rfl⟩ := h
      obtain ⟨s, rfl⟩ := TauCeti.SU2.toSO3_surjective O
      apply Quotient.sound
      refine ⟨s, ContinuousHomogeneousSU2Pair.ext
        (ContinuousMonoidHom.ext fun h' ↦ by rw [Subsingleton.elim h' 1, map_one, map_one])
        (su2VecToSo3MatCLE.injective ?_)⟩
      rw [ContinuousHomogeneousSU2Pair.su2VecToSo3MatCLE_smul_Λ]
      have hsymm (A : Matrix (Fin 3) (Fin 3) ℝ) :
          su2VecToSo3MatCLE ((subsingletonContinuousSU2PairHomeomorphMatrix lam).symm A).Λ = A :=
        (subsingletonContinuousSU2PairHomeomorphMatrix lam).apply_symm_apply A
      rw [hsymm M₂, hsymm (TauCeti.SU2.toSO3 s • M₂), specialOrthogonalGroup_smul_matrix])
  left_inv q := Quotient.inductionOn' q fun p ↦
    congrArg Quotient.mk'' ((subsingletonContinuousSU2PairHomeomorphMatrix lam).symm_apply_apply p)
  right_inv q := Quotient.inductionOn' q fun M ↦
    congrArg Quotient.mk'' ((subsingletonContinuousSU2PairHomeomorphMatrix lam).apply_symm_apply M)
  continuous_toFun :=
    Continuous.quotient_lift
      (continuous_quotient_mk'.comp ContinuousHomogeneousSU2Pair.continuous_su2VecToSo3MatCLE_Λ) _
  continuous_invFun :=
    Continuous.quotient_lift
      (continuous_quotient_mk'.comp
        (subsingletonContinuousSU2PairHomeomorphMatrix lam).symm.continuous) _

/-- Global homeomorphism `ContinuousHomogeneousSU2Moduli H lam ≃ₜ ℝ⁶` for a Bianchi space
(`paper.tex`, Proposition 3.2 and Section 3). -/
def bianchiContinuousSU2ModuliHomeomorphFin6 {H : Type*} [Group H] [TopologicalSpace H]
    [Subsingleton H] (lam : H →* Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ContinuousHomogeneousSU2Moduli H lam ≃ₜ EuclideanSpace ℝ (Fin 6) :=
  (bianchiContinuousSU2ModuliHomeomorphMatrixQuotientSO3 lam).trans bianchiModuliHomeomorphFin6

end SubsingletonIsotropyModuli

end BianchiModuliReduction

end Papers.arxiv_2507_06104
