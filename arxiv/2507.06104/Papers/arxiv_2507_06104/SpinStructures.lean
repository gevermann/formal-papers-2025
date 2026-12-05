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

public import PaperLib.Topology.Covering.DoubleCover
public import Papers.arxiv_2507_06104.HomogeneousPrincipal
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Equivariant
import TauCeti.Topology.Covering.Prod

/-!
# Spin Structures and Homogeneous Spin Connections

Formalizes spin structures on principal `K`-bundles, twofold covering maps on total spaces,
injective pullbacks of principal connections, and preservation of `G`-invariance on homogeneous
spin structures from Section 2 of Matteo Bruno and Gabriele Peluso, *"Moduli space of spin
connections on three-dimensional homogeneous spaces"* (`arXiv:2507.06104v1`), under standard
Lean axioms.

## Main declarations

* `SpinStructure`, `SpinStructure.ρBarTotal`, `SpinStructure.isDoubleCover_ρBarTotal`,
  `SpinStructure.spinConnectionPullback`, `SpinStructure.spinConnectionPullback_injective`:
  principal `Spin`-structures double-covering a principal `K`-bundle and the injective pullback of
  principal connections.
* `HomogeneousSpinStructure`, `HomogeneousSpinStructure.ρBarTotal_LBar`,
  `HomogeneousSpinStructure.isInvariant_spinConnectionPullback`,
  `HomogeneousSpinStructure.isInvariant_spinConnectionPullback_iff`: `G`-equivariant homogeneous
  spin structures and invariance of pulled-back spin connections.

## Source correspondence

`arXiv:2507.06104v1`, Section 2 (`paper.tex`, lines 146–157):
spin structures `(P^{Spin}(M), ρ̄)`, homogeneous spin structures `(P^{Spin}(M), ρ̄, L̄)`, and
injective pullbacks `ω̄ = ρ_*⁻¹ ρ̄^* ω`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_06104

open Bundle Function MulOpposite Set Topology TauCeti
open scoped ContDiff Manifold

section ConnectionHelpers

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HB M] [IsManifold IB ∞ M]
  {K : Type*} [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  {P : M → Type*} [TopologicalSpace (TotalSpace K P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle K P] [∀ b, MulAction Kᵐᵒᵖ (P b)] [ContMDiffFiberBundle ∞ K P IB IK]

private theorem conn_congr (θ : PrincipalConnection IB IK K P)
    {z₁ z₂ : ManifoldTotalSpace K P} (hz : z₁ = z₂)
    {u₁ : TangentSpace (IB.prod IK) z₁} {u₂ : TangentSpace (IB.prod IK) z₂}
    (hu : (u₁ : EB × EK) = (u₂ : EB × EK)) : θ z₁ u₁ = θ z₂ u₂ := by
  subst hz; exact congrArg _ hu

end ConnectionHelpers

section SpinStructureDef

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HB M]
  {Spin : Type*} [Group Spin] [TopologicalSpace Spin] [ChartedSpace HS Spin]
  {K : Type*} [Group K] [TopologicalSpace K] [ChartedSpace HK K]
  {PSpin : M → Type*} [TopologicalSpace (TotalSpace Spin PSpin)] [∀ b, TopologicalSpace (PSpin b)]
  [FiberBundle Spin PSpin] [∀ b, MulAction Spinᵐᵒᵖ (PSpin b)]
  {P : M → Type*} [TopologicalSpace (TotalSpace K P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle K P] [∀ b, MulAction Kᵐᵒᵖ (P b)]

variable (IB IS IK Spin K PSpin P) in
/-- A spin structure on a principal `K`-bundle `P → M` relative to a smooth twofold covering
homomorphism `ρ : Spin →* K`. -/
structure SpinStructure where
  /-- Covering group homomorphism `ρ : Spin →* K`. -/
  ρ : Spin →* K
  /-- Smoothness of `ρ`. -/
  contMDiff_ρ : ContMDiff IS IK ∞ ρ
  /-- Twofold covering property of `ρ`. -/
  isDoubleCover_ρ : IsDoubleCover ρ
  /-- Induced Lie-algebra isomorphism `dρ : Lie(Spin) ≃L[ℝ] Lie(K)`. -/
  dρ : GroupLieAlgebra IS Spin ≃L[ℝ] GroupLieAlgebra IK K
  /-- Compatibility of `dρ` with `ρ.groupLieAlgebraMap`. -/
  hdρ : ∀ ξ, dρ ξ = ρ.groupLieAlgebraMap IS IK ξ
  /-- Fiberwise covering map `ρ̄ : PSpin b → P b`. -/
  ρBar : ∀ b : M, PSpin b → P b
  /-- Right equivariance `ρ̄ (p · s) = ρ̄(p) · ρ(s)`. -/
  ρBar_op_smul : ∀ (b : M) (s : Spin) (p : PSpin b), ρBar b (op s • p) = op (ρ s) • ρBar b p
  /-- Smoothness of the induced map `ManifoldTotalSpace Spin PSpin → ManifoldTotalSpace K P`. -/
  contMDiff_ρBarTotal : ContMDiff (IB.prod IS) (IB.prod IK) ∞
    (fun z : ManifoldTotalSpace Spin PSpin ↦
      let u := (ManifoldTotalSpace.homeomorph Spin PSpin).symm z
      ManifoldTotalSpace.homeomorph K P ⟨u.proj, ρBar u.proj u.2⟩)

namespace SpinStructure

variable (S : SpinStructure IB IS IK Spin K PSpin P)

/-- Total-space map `ManifoldTotalSpace Spin PSpin → ManifoldTotalSpace K P` induced by `S.ρBar`. -/
def ρBarTotal : ManifoldTotalSpace Spin PSpin → ManifoldTotalSpace K P :=
  fun z ↦
    let u := (ManifoldTotalSpace.homeomorph Spin PSpin).symm z
    ManifoldTotalSpace.homeomorph K P ⟨u.proj, S.ρBar u.proj u.2⟩

theorem ρBarTotal_def :
    S.ρBarTotal = fun z : ManifoldTotalSpace Spin PSpin ↦
      let u := (ManifoldTotalSpace.homeomorph Spin PSpin).symm z
      ManifoldTotalSpace.homeomorph K P ⟨u.proj, S.ρBar u.proj u.2⟩ := by
  rfl

theorem contMDiff_ρBarTotal_map :
    ContMDiff (IB.prod IS) (IB.prod IK) ∞ S.ρBarTotal := by
  rw [S.ρBarTotal_def]
  exact S.contMDiff_ρBarTotal

@[simp]
theorem ρBarTotal_homeomorph (b : M) (p : PSpin b) :
    S.ρBarTotal (ManifoldTotalSpace.homeomorph Spin PSpin ⟨b, p⟩) =
      ManifoldTotalSpace.homeomorph K P ⟨b, S.ρBar b p⟩ := by
  rw [S.ρBarTotal_def]
  dsimp only
  rw [Homeomorph.symm_apply_apply]

@[simp, grind =]
theorem ρBarTotal_op_smul (s : Spin) (x : ManifoldTotalSpace Spin PSpin) :
    S.ρBarTotal (op s • x) = op (S.ρ s) • S.ρBarTotal x := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph Spin PSpin).surjective x
  rw [ManifoldTotalSpace.smul_homeomorph, S.ρBarTotal_homeomorph, S.ρBarTotal_homeomorph,
    S.ρBar_op_smul, ManifoldTotalSpace.smul_homeomorph]

@[simp]
theorem ρBarTotal_proj (x : ManifoldTotalSpace Spin PSpin) :
    ((ManifoldTotalSpace.homeomorph K P).symm (S.ρBarTotal x)).proj =
      ((ManifoldTotalSpace.homeomorph Spin PSpin).symm x).proj := by
  rw [S.ρBarTotal_def]
  dsimp only
  rw [Homeomorph.symm_apply_apply]

section CoveringAndPullback

variable [PrincipalBundle Spin PSpin] [PrincipalBundle K P]

omit [PrincipalBundle Spin PSpin] in
theorem ρBarTotal_surjective : Function.Surjective S.ρBarTotal := by
  intro y
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph K P).surjective y
  let q₀ : PSpin b := (FiberBundle.homeomorphAt Spin PSpin b).symm 1
  obtain ⟨s, hs⟩ := S.isDoubleCover_ρ.surjective (PrincipalBundle.division K (S.ρBar b q₀) p)
  refine ⟨ManifoldTotalSpace.homeomorph Spin PSpin ⟨b, op s • q₀⟩, ?_⟩
  rw [S.ρBarTotal_homeomorph, S.ρBar_op_smul, hs, PrincipalBundle.smul_division]

theorem isDoubleCover_ρBarTotal [LieGroup IS ∞ Spin] [LieGroup IK ∞ K] :
    IsDoubleCover S.ρBarTotal := by
  let _ : IsTopologicalGroup Spin := topologicalGroup_of_lieGroup IS ∞
  let _ : IsTopologicalGroup K := topologicalGroup_of_lieGroup IK ∞
  have _ : ∀ b : M, Nonempty (PSpin b) :=
    fun b ↦ ⟨(FiberBundle.homeomorphAt Spin PSpin b).symm 1⟩
  have _ : ∀ b : M, Nonempty (P b) := fun b ↦ ⟨(FiberBundle.homeomorphAt K P b).symm 1⟩
  rw [isDoubleCover_iff]
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨⟨b₀, p₀⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph K P).surjective y
    let eS := trivializationAt Spin PSpin b₀
    let eP := trivializationAt K P b₀
    let U₀ : Set M := eS.baseSet ∩ eP.baseSet
    have hb₀ : b₀ ∈ U₀ :=
      ⟨mem_baseSet_trivializationAt Spin PSpin b₀, mem_baseSet_trivializationAt K P b₀⟩
    have hU₀ : IsOpen U₀ := eS.open_baseSet.inter eP.open_baseSet
    let σ : M → K := fun b ↦ (eP ⟨b, S.ρBar b (eS.symm b 1)⟩).2
    have hσ_cont : ContinuousOn σ U₀ := by
      have hsecS : ContinuousOn (fun b ↦ (⟨b, eS.symm b 1⟩ : TotalSpace Spin PSpin)) U₀ :=
        eS.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hb ↦ ⟨hb.1, Set.mem_univ _⟩
      have hsecP : ContinuousOn (fun b ↦ (⟨b, S.ρBar b (eS.symm b 1)⟩ : TotalSpace K P)) U₀ :=
        (((ManifoldTotalSpace.homeomorph K P).symm.continuous.comp
          (S.contMDiff_ρBarTotal_map.continuous.comp
            (ManifoldTotalSpace.homeomorph Spin PSpin).continuous)).comp_continuousOn
            hsecS).congr
          fun _ _ ↦ by
            dsimp only [Function.comp_apply]
            rw [S.ρBarTotal_homeomorph, Homeomorph.symm_apply_apply]
      exact continuous_snd.comp_continuousOn
        (eP.continuousOn_toFun.comp hsecP fun _ hb ↦ eP.mem_source.mpr hb.2)
    let projP : ManifoldTotalSpace K P → M :=
      fun z ↦ ((ManifoldTotalSpace.homeomorph K P).symm z).proj
    have hprojP : Continuous projP :=
      (FiberBundle.continuous_proj K P).comp (ManifoldTotalSpace.homeomorph K P).symm.continuous
    let U : Set (ManifoldTotalSpace K P) := projP ⁻¹' U₀
    have hU_open : IsOpen U := hU₀.preimage hprojP
    have hyU : ManifoldTotalSpace.homeomorph K P ⟨b₀, p₀⟩ ∈ U := by
      simpa only [Set.mem_preimage, U, projP, Homeomorph.symm_apply_apply] using hb₀
    have hpre_open : IsOpen (S.ρBarTotal ⁻¹' U) :=
      hU_open.preimage S.contMDiff_ρBarTotal_map.continuous
    let ΦS : (S.ρBarTotal ⁻¹' U) ≃ₜ U₀ × Spin :=
      { toFun := fun x ↦
          let u := (ManifoldTotalSpace.homeomorph Spin PSpin).symm x.1
          (⟨u.proj, by
            simpa only [Set.mem_preimage, U, projP, S.ρBarTotal_proj] using x.2⟩, (eS u).2)
        invFun := fun q ↦
          ⟨ManifoldTotalSpace.homeomorph Spin PSpin ⟨q.1.1, op q.2 • eS.symm q.1.1 1⟩, by
            simpa only [Set.mem_preimage, U, projP, S.ρBarTotal_homeomorph,
              Homeomorph.symm_apply_apply] using q.1.2⟩
        left_inv := fun x ↦ by
          rcases x with ⟨x₁, hx₁⟩
          obtain ⟨⟨b, q⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph Spin PSpin).surjective x₁
          have hmem : b ∈ U₀ := by
            simpa only [Set.mem_preimage, U, projP, S.ρBarTotal_proj,
              Homeomorph.symm_apply_apply] using hx₁
          apply Subtype.ext
          apply congrArg (ManifoldTotalSpace.homeomorph Spin PSpin)
          have haux : ∀ (u : TotalSpace Spin PSpin), u = ⟨b, q⟩ →
              (⟨u.proj, op (eS u).2 • eS.symm u.proj 1⟩ : TotalSpace Spin PSpin) = ⟨b, q⟩ := by
            rintro _ rfl
            congr 1
            dsimp only
            rw [← eS.symm_apply_mul hmem.1 1 (eS ⟨b, q⟩).2,
              one_mul, eS.symm_apply_apply_mk hmem.1]
          exact haux _ (Homeomorph.symm_apply_apply _ _)
        right_inv := fun q ↦ by
          refine Prod.ext (Subtype.ext (by simp)) ?_
          simp only [Homeomorph.symm_apply_apply]
          rw [eS.snd_apply_smul q.1.2.1, eS.apply_mk_symm q.1.2.1, one_mul]
        continuous_toFun := by
          have hx : Continuous (fun x : S.ρBarTotal ⁻¹' U ↦
              (ManifoldTotalSpace.homeomorph Spin PSpin).symm x.1) :=
            (ManifoldTotalSpace.homeomorph Spin PSpin).symm.continuous.comp continuous_subtype_val
          refine Continuous.prodMk (Continuous.subtype_mk
            ((FiberBundle.continuous_proj Spin PSpin).comp hx) _) ?_
          exact continuous_snd.comp (eS.continuousOn_toFun.comp_continuous hx fun x ↦
            eS.mem_source.mpr (by
              have h := x.2; simp only [Set.mem_preimage, U, projP, S.ρBarTotal_proj] at h
              exact h.1))
        continuous_invFun := by
          refine Continuous.subtype_mk
            ((ManifoldTotalSpace.homeomorph Spin PSpin).continuous.comp ?_) _
          have hsec : Continuous (fun q : U₀ × Spin ↦
              (⟨q.1.1, eS.symm q.1.1 (1 : Spin)⟩ : TotalSpace Spin PSpin)) :=
            eS.continuousOn_symm.comp_continuous
              ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)
              fun q ↦ ⟨q.1.2.1, Set.mem_univ _⟩
          exact hsec.totalSpaceMk_smul continuous_snd }
    let ΦP : U ≃ₜ U₀ × K :=
      { toFun := fun z ↦
          let v := (ManifoldTotalSpace.homeomorph K P).symm z.1
          (⟨v.proj, z.2⟩, (σ v.proj)⁻¹ * (eP v).2)
        invFun := fun q ↦
          ⟨ManifoldTotalSpace.homeomorph K P ⟨q.1.1, op (σ q.1.1 * q.2) • eP.symm q.1.1 1⟩, by
            simpa only [Set.mem_preimage, U, projP, Homeomorph.symm_apply_apply] using q.1.2⟩
        left_inv := fun z ↦ by
          rcases z with ⟨z₁, hz₁⟩
          obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph K P).surjective z₁
          have hz : b ∈ eP.baseSet := by
            have h := hz₁.2
            simp only [projP, Homeomorph.symm_apply_apply] at h
            exact h
          apply Subtype.ext
          apply congrArg (ManifoldTotalSpace.homeomorph K P)
          have haux : ∀ (v : TotalSpace K P), v = ⟨b, p⟩ →
              (⟨v.proj, op (σ v.proj * ((σ v.proj)⁻¹ * (eP v).2)) • eP.symm v.proj 1⟩ :
                TotalSpace K P) = ⟨b, p⟩ := by
            rintro _ rfl
            congr 1
            dsimp only
            rw [mul_inv_cancel_left, ← eP.symm_apply_mul hz 1 (eP ⟨b, p⟩).2,
              one_mul, eP.symm_apply_apply_mk hz]
          exact haux _ (Homeomorph.symm_apply_apply _ _)
        right_inv := fun q ↦ by
          refine Prod.ext (Subtype.ext (by simp)) ?_
          simp only [Homeomorph.symm_apply_apply]
          rw [eP.snd_apply_smul q.1.2.2, eP.apply_mk_symm q.1.2.2, one_mul, inv_mul_cancel_left]
        continuous_toFun := by
          have hv : Continuous (fun z : U ↦ (ManifoldTotalSpace.homeomorph K P).symm z.1) :=
            (ManifoldTotalSpace.homeomorph K P).symm.continuous.comp continuous_subtype_val
          have hσv :
              Continuous (fun z : U ↦ σ ((ManifoldTotalSpace.homeomorph K P).symm z.1).proj) :=
            hσ_cont.comp_continuous ((FiberBundle.continuous_proj K P).comp hv) fun z ↦ z.2
          have hePv :
              Continuous (fun z : U ↦ (eP ((ManifoldTotalSpace.homeomorph K P).symm z.1)).2) :=
            continuous_snd.comp (eP.continuousOn_toFun.comp_continuous hv
              fun z ↦ eP.mem_source.mpr z.2.2)
          exact Continuous.prodMk (Continuous.subtype_mk
            ((FiberBundle.continuous_proj K P).comp hv) _) (hσv.inv.mul hePv)
        continuous_invFun := by
          refine Continuous.subtype_mk ((ManifoldTotalSpace.homeomorph K P).continuous.comp ?_) _
          have hsec : Continuous (fun q : U₀ × K ↦
              (⟨q.1.1, eP.symm q.1.1 (1 : K)⟩ : TotalSpace K P)) :=
            eP.continuousOn_symm.comp_continuous
              ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)
              fun q ↦ ⟨q.1.2.2, Set.mem_univ _⟩
          have hσq : Continuous (fun q : U₀ × K ↦ σ q.1.1) :=
            hσ_cont.comp_continuous (continuous_subtype_val.comp continuous_fst) fun q ↦ q.1.2
          exact hsec.totalSpaceMk_smul (hσq.mul continuous_snd) }
    have hcov_prod : IsCoveringMap (Prod.map (@id U₀) S.ρ) :=
      IsCoveringMap.id.prodMap S.isDoubleCover_ρ.isCoveringMap
    have hcomp_eq : ΦP.symm ∘ Prod.map (@id U₀) S.ρ ∘ ΦS = U.restrictPreimage S.ρBarTotal := by
      ext x
      rcases x with ⟨x₁, hx₁⟩
      obtain ⟨⟨b, q⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph Spin PSpin).surjective x₁
      have hu : b ∈ U₀ := by
        simpa only [Set.mem_preimage, U, projP, S.ρBarTotal_proj,
          Homeomorph.symm_apply_apply] using hx₁
      have hS : ΦS ⟨ManifoldTotalSpace.homeomorph Spin PSpin ⟨b, q⟩, hx₁⟩ =
          (⟨b, hu⟩, (eS ⟨b, q⟩).2) := by
        dsimp only [ΦS]
        have h1 : (ManifoldTotalSpace.homeomorph Spin PSpin).symm
            (ManifoldTotalSpace.homeomorph Spin PSpin ⟨b, q⟩) = ⟨b, q⟩ :=
          Homeomorph.symm_apply_apply _ _
        refine Prod.ext (Subtype.ext ?_) ?_
        · exact congrArg TotalSpace.proj h1
        · exact congrArg (fun v ↦ (eS v).2) h1
      dsimp only [Function.comp_apply, Set.restrictPreimage]
      rw [hS, Prod.map_apply, id_eq]
      change ManifoldTotalSpace.homeomorph K P
          ⟨b, op (σ b * S.ρ (eS ⟨b, q⟩).2) • eP.symm b 1⟩ =
        S.ρBarTotal (ManifoldTotalSpace.homeomorph Spin PSpin ⟨b, q⟩)
      rw [S.ρBarTotal_homeomorph]
      congr 1
      have hq : q = op (eS ⟨b, q⟩).2 • eS.symm b 1 := by
        rw [← eS.symm_apply_mul hu.1 1 (eS ⟨b, q⟩).2, one_mul,
          eS.symm_apply_apply_mk hu.1]
      have hl : op (σ b * S.ρ (eS ⟨b, q⟩).2) • eP.symm b 1 =
          eP.symm b (σ b * S.ρ (eS ⟨b, q⟩).2) := by
        rw [← eP.symm_apply_mul hu.2 1 (σ b * S.ρ (eS ⟨b, q⟩).2), one_mul]
      have hr : S.ρBar b q = eP.symm b (σ b * S.ρ (eS ⟨b, q⟩).2) := by
        conv_lhs => rw [hq, S.ρBar_op_smul]
        rw [← eP.symm_apply_apply_mk hu.2 (op (S.ρ (eS ⟨b, q⟩).2) • S.ρBar b (eS.symm b 1)),
          eP.snd_apply_smul hu.2]
      rw [hl, hr]
    have hcov_U : IsCoveringMap (U.restrictPreimage S.ρBarTotal) := by
      rw [← hcomp_eq]
      exact (hcov_prod.comp_homeomorph ΦS).homeomorph_comp ΦP.symm
    exact IsCoveringMapOn.of_isCoveringMap_restrictPreimage U hU_open hpre_open hcov_U _ hyU
  · obtain ⟨x₀, rfl⟩ := S.ρBarTotal_surjective y
    obtain ⟨⟨b₀, q₀⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph Spin PSpin).surjective x₀
    let φ : (S.ρ ⁻¹' {1}) →
        (S.ρBarTotal ⁻¹' {S.ρBarTotal (ManifoldTotalSpace.homeomorph Spin PSpin ⟨b₀, q₀⟩)}) :=
      fun ⟨s, hs⟩ ↦ ⟨ManifoldTotalSpace.homeomorph Spin PSpin ⟨b₀, op s • q₀⟩, by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hs ⊢
        rw [S.ρBarTotal_homeomorph, S.ρBarTotal_homeomorph, S.ρBar_op_smul, hs, op_one, one_smul]⟩
    have hbij : Function.Bijective φ := by
      refine ⟨fun ⟨s₁, _⟩ ⟨s₂, _⟩ h ↦ Subtype.ext ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · have h1 := TotalSpace.mk_inj.mp
          ((ManifoldTotalSpace.homeomorph Spin PSpin).injective (congrArg Subtype.val h))
        exact PrincipalBundle.smul_eq_smul_iff.mp h1
      · obtain ⟨⟨b, q⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph Spin PSpin).surjective x
        have hp : b = b₀ := by
          have h := S.ρBarTotal_proj (ManifoldTotalSpace.homeomorph Spin PSpin ⟨b, q⟩)
          rw [hx, S.ρBarTotal_homeomorph, Homeomorph.symm_apply_apply,
            Homeomorph.symm_apply_apply] at h
          exact h.symm
        subst hp
        have hbar : S.ρBar b q = S.ρBar b q₀ := by
          have h1 := congrArg (ManifoldTotalSpace.homeomorph K P).symm hx
          rw [S.ρBarTotal_homeomorph, S.ρBarTotal_homeomorph, Homeomorph.symm_apply_apply,
            Homeomorph.symm_apply_apply] at h1
          exact TotalSpace.mk_inj.mp h1
        let s : Spin := PrincipalBundle.division Spin q₀ q
        have hs : s ∈ S.ρ ⁻¹' {1} := by
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          rw [← PrincipalBundle.smul_division (G := Spin) q₀ q, S.ρBar_op_smul] at hbar
          exact PrincipalBundle.smul_eq_self_iff.mp hbar
        refine ⟨⟨s, hs⟩, Subtype.ext ?_⟩
        simp [φ, s, PrincipalBundle.smul_division]
    exact (Nat.card_congr (Equiv.ofBijective φ hbij).symm).trans
      (S.isDoubleCover_ρ.natCard_fiber (1 : K))

section SpinConnection

variable [IsManifold IB ∞ M] [LieGroup IS ∞ Spin] [LieGroup IK ∞ K]
  [ContMDiffFiberBundle ∞ Spin PSpin IB IS] [ContMDiffFiberBundle ∞ K P IB IK]

/-- Pullback `ρ_*⁻¹ ∘ ρ̄^* θ` of a principal connection on `P` to a spin connection on `PSpin`. -/
def spinConnectionPullback (θ : PrincipalConnection IB IK K P) :
    PrincipalConnection IB IS Spin PSpin :=
  θ.pullbackOfEquivariant S.ρ S.contMDiff_ρ S.dρ S.hdρ S.ρBarTotal S.contMDiff_ρBarTotal_map
    S.ρBarTotal_op_smul

@[grind =]
theorem spinConnectionPullback_apply (θ : PrincipalConnection IB IK K P)
    (x : ManifoldTotalSpace Spin PSpin) (v : TangentSpace (IB.prod IS) x) :
    S.spinConnectionPullback θ x v =
      S.dρ.symm (θ (S.ρBarTotal x) (mfderiv (IB.prod IS) (IB.prod IK) S.ρBarTotal x v)) :=
  θ.pullbackOfEquivariant_apply S.ρ S.contMDiff_ρ S.dρ S.hdρ S.ρBarTotal S.contMDiff_ρBarTotal_map
    S.ρBarTotal_op_smul x v

omit [IsManifold IB ∞ M] [ContMDiffFiberBundle ∞ Spin PSpin IB IS] in
theorem mfderiv_ρBarTotal_surjective (x : ManifoldTotalSpace Spin PSpin)
    (w : TangentSpace (IB.prod IK) (S.ρBarTotal x)) :
    ∃ u : TangentSpace (IB.prod IS) x,
      (mfderiv (IB.prod IS) (IB.prod IK) S.ρBarTotal x u : EB × EK) = w := by
  have _ : ∀ b : M, Nonempty (PSpin b) :=
    fun b ↦ ⟨(FiberBundle.homeomorphAt Spin PSpin b).symm 1⟩
  obtain ⟨⟨b, q⟩, hbx⟩ := (ManifoldTotalSpace.homeomorph Spin PSpin).surjective x
  let eS := trivializationAt Spin PSpin b
  let s₀ : Spin := PrincipalBundle.division Spin (eS.symm b 1) q
  let σ : M → ManifoldTotalSpace Spin PSpin := fun b' ↦
    op s₀ • ManifoldTotalSpace.homeomorph Spin PSpin ⟨b', eS.symm b' 1⟩
  have hσb : σ b = x := by
    simp only [σ, s₀, ManifoldTotalSpace.smul_homeomorph, PrincipalBundle.smul_division, hbx]
  have hσ_diff : MDifferentiableAt IB (IB.prod IS) σ b := by
    have h1 : ContMDiffAt IB (IB.prod IS) ∞
        (fun b' ↦ ManifoldTotalSpace.homeomorph Spin PSpin ⟨b', eS.symm b' 1⟩) b :=
      ManifoldTotalSpace.contMDiffAt_totalSpaceMk_trivializationAt_symm b (1 : Spin)
    exact (((contMDiff_const_smul (I := IB.prod IS) (n := ∞) (op s₀)).contMDiffAt).comp b
      h1).mdifferentiableAt (by simp)
  let projP : ManifoldTotalSpace K P → M :=
    fun z ↦ ((ManifoldTotalSpace.homeomorph K P).symm z).proj
  have hprojP : MDifferentiableAt (IB.prod IK) IB projP (S.ρBarTotal x) :=
    (ManifoldTotalSpace.contMDiff_proj ∞ K P IB IK).mdifferentiable (by simp) (S.ρBarTotal x)
  have hρBar_diff : MDifferentiableAt (IB.prod IS) (IB.prod IK) S.ρBarTotal x :=
    S.contMDiff_ρBarTotal_map.mdifferentiable (by simp) x
  let u₁ : TangentSpace (IB.prod IS) x :=
    mfderiv IB (IB.prod IS) σ b (mfderiv (IB.prod IK) IB projP (S.ρBarTotal x) w)
  have hcomp_id : projP ∘ (S.ρBarTotal ∘ σ) = id := funext fun b' ↦ by
    simp [projP, σ, ManifoldTotalSpace.smul_homeomorph]
  have hproj_u₁ : mfderiv (IB.prod IK) IB projP (S.ρBarTotal x)
      (mfderiv (IB.prod IS) (IB.prod IK) S.ρBarTotal x u₁) =
      mfderiv (IB.prod IK) IB projP (S.ρBarTotal x) w := by
    have haux : ∀ (x' : ManifoldTotalSpace Spin PSpin) (_ : σ b = x')
        (hproj' : MDifferentiableAt (IB.prod IK) IB projP (S.ρBarTotal x'))
        (hρ' : MDifferentiableAt (IB.prod IS) (IB.prod IK) S.ρBarTotal x')
        (w' : TangentSpace (IB.prod IK) (S.ρBarTotal x')),
        mfderiv (IB.prod IK) IB projP (S.ρBarTotal x')
          (mfderiv (IB.prod IS) (IB.prod IK) S.ρBarTotal x'
            (mfderiv IB (IB.prod IS) σ b (mfderiv (IB.prod IK) IB projP (S.ρBarTotal x') w'))) =
          mfderiv (IB.prod IK) IB projP (S.ρBarTotal x') w' := by
      rintro _ rfl hproj' hρ' w'
      have h1 : mfderiv IB (IB.prod IK) (S.ρBarTotal ∘ σ) b =
          (mfderiv (IB.prod IS) (IB.prod IK) S.ρBarTotal (σ b)).comp
            (mfderiv IB (IB.prod IS) σ b) := mfderiv_comp b hρ' hσ_diff
      have h2 : mfderiv IB IB (projP ∘ (S.ρBarTotal ∘ σ)) b =
          (mfderiv (IB.prod IK) IB projP (S.ρBarTotal (σ b))).comp
            (mfderiv IB (IB.prod IK) (S.ρBarTotal ∘ σ) b) :=
        mfderiv_comp b hproj' (hρ'.comp b hσ_diff)
      have hid : mfderiv IB IB (projP ∘ (S.ρBarTotal ∘ σ)) b =
          ContinuousLinearMap.id ℝ (TangentSpace IB b) := by
        rw [hcomp_id, mfderiv_id]
      have h3 := congrArg (fun f : TangentSpace IB b →L[ℝ] TangentSpace IB b ↦
        f (mfderiv (IB.prod IK) IB projP (S.ρBarTotal (σ b)) w')) (hid.symm.trans h2)
      rw [h1] at h3
      exact h3.symm
    exact haux x hσb hprojP hρBar_diff w
  have hw_ker : w - mfderiv (IB.prod IS) (IB.prod IK) S.ρBarTotal x u₁ ∈
      (mfderiv (IB.prod IK) IB projP (S.ρBarTotal x)).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hproj_u₁, sub_self]
  let η : GroupLieAlgebra IK K :=
    (PrincipalBundle.verticalLinearEquiv IB IK (S.ρBarTotal x)).symm ⟨_, hw_ker⟩
  let ξ : GroupLieAlgebra IS Spin := S.dρ.symm η
  let u₂ : TangentSpace (IB.prod IS) x := TauCeti.rightFundamentalVectorField (IB.prod IS) ξ x
  have hu₂ : (mfderiv (IB.prod IS) (IB.prod IK) S.ρBarTotal x u₂ : EB × EK) =
      w - mfderiv (IB.prod IS) (IB.prod IK) S.ρBarTotal x u₁ := by
    have hm := mfderiv_equivariant_rightFundamentalVectorField S.contMDiff_ρ
      S.contMDiff_ρBarTotal_map S.ρBarTotal_op_smul x ξ
    rw [← S.hdρ, ContinuousLinearEquiv.apply_symm_apply] at hm
    have hv := PrincipalBundle.rightFundamentalVectorField_verticalLinearEquiv_symm (IB := IB)
      (IG := IK) (S.ρBarTotal x) ⟨_, hw_ker⟩
    exact (congrArg (fun z : TangentSpace (IB.prod IK) (S.ρBarTotal x) ↦ (z : EB × EK)) hm).trans
      hv
  refine ⟨u₁ + u₂, ?_⟩
  rw [ContinuousLinearMap.map_add, hu₂]
  exact add_sub_cancel _ _

/-- Pullback of principal connections along a spin structure is injective. -/
theorem spinConnectionPullback_injective : Function.Injective S.spinConnectionPullback := by
  intro θ₁ θ₂ hθ
  apply PrincipalConnection.ext
  intro y w
  obtain ⟨x, rfl⟩ := S.ρBarTotal_surjective y
  obtain ⟨u, hu⟩ := S.mfderiv_ρBarTotal_surjective x w
  have h12 := congrArg (fun c : PrincipalConnection IB IS Spin PSpin ↦ S.dρ (c x u)) hθ
  rw [S.spinConnectionPullback_apply, S.spinConnectionPullback_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h12
  exact (conn_congr θ₁ rfl hu).symm.trans (h12.trans (conn_congr θ₂ rfl hu))

end SpinConnection

end CoveringAndPullback

end SpinStructure

end SpinStructureDef

section HomogeneousSpinStructureDef

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HB M]
  {Spin : Type*} [Group Spin] [TopologicalSpace Spin] [ChartedSpace HS Spin]
  {K : Type*} [Group K] [TopologicalSpace K] [ChartedSpace HK K]
  {PSpin : M → Type*} [TopologicalSpace (TotalSpace Spin PSpin)] [∀ b, TopologicalSpace (PSpin b)]
  [FiberBundle Spin PSpin] [∀ b, MulAction Spinᵐᵒᵖ (PSpin b)]
  {P : M → Type*} [TopologicalSpace (TotalSpace K P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle K P] [∀ b, MulAction Kᵐᵒᵖ (P b)] [MulAction G M]

variable (IG IB IS IK G Spin K PSpin P) in
/-- A homogeneous spin structure over an equivariant principal `K`-bundle `(P, A)`: a spin
structure equipped with a lifted smooth left `G`-action `ABar` compatible with `ρ̄`. -/
structure HomogeneousSpinStructure (A : EquivariantPrincipalAction IG IB IK G K P)
    extends SpinStructure IB IS IK Spin K PSpin P where
  /-- Lifted smooth left `G`-action on `PSpin`. -/
  ABar : EquivariantPrincipalAction IG IB IS G Spin PSpin
  /-- Compatibility `ρ̄ ∘ L̄_g = L̃_g ∘ ρ̄`. -/
  ρBarTotal_LBar' : ∀ (g : G) (x : ManifoldTotalSpace Spin PSpin),
    (let u := (ManifoldTotalSpace.homeomorph Spin PSpin).symm (ABar.Ltilde g x)
     ManifoldTotalSpace.homeomorph K P ⟨u.proj, ρBar u.proj u.2⟩) =
      A.Ltilde g (let u := (ManifoldTotalSpace.homeomorph Spin PSpin).symm x
        ManifoldTotalSpace.homeomorph K P ⟨u.proj, ρBar u.proj u.2⟩)

namespace HomogeneousSpinStructure

variable {A : EquivariantPrincipalAction IG IB IK G K P}
  (H : HomogeneousSpinStructure IG IB IS IK G Spin K PSpin P A)

@[simp, grind =]
theorem ρBarTotal_LBar (g : G) (x : ManifoldTotalSpace Spin PSpin) :
    H.ρBarTotal (H.ABar.Ltilde g x) = A.Ltilde g (H.ρBarTotal x) := by
  rw [H.toSpinStructure.ρBarTotal_def]
  exact H.ρBarTotal_LBar' g x

section SpinConnectionInvariance

variable [IsManifold IB ∞ M] [LieGroup IS ∞ Spin] [LieGroup IK ∞ K]
  [PrincipalBundle Spin PSpin] [ContMDiffFiberBundle ∞ Spin PSpin IB IS]
  [PrincipalBundle K P] [ContMDiffFiberBundle ∞ K P IB IK]

/-- Pulling back a `G`-invariant connection along a homogeneous spin structure produces a
`G`-invariant spin connection. -/
theorem isInvariant_spinConnectionPullback {θ : PrincipalConnection IB IK K P}
    (hθ : θ.IsInvariant A) : (H.spinConnectionPullback θ).IsInvariant H.ABar := by
  rw [PrincipalConnection.isInvariant_iff]
  intro g x v
  rw [SpinStructure.spinConnectionPullback_apply, SpinStructure.spinConnectionPullback_apply]
  have hfeq : H.ρBarTotal ∘ H.ABar.Ltilde g = A.Ltilde g ∘ H.ρBarTotal :=
    funext (H.ρBarTotal_LBar g)
  have hLBar := (H.ABar.Ltilde g).contMDiff.mdifferentiable (by simp) x
  have hL := (A.Ltilde g).contMDiff.mdifferentiable (by simp) (H.ρBarTotal x)
  have hρBar₁ := H.contMDiff_ρBarTotal_map.mdifferentiable (by simp) (H.ABar.Ltilde g x)
  have hρBar₂ := H.contMDiff_ρBarTotal_map.mdifferentiable (by simp) x
  have hm : (mfderiv (IB.prod IS) (IB.prod IK) H.ρBarTotal (H.ABar.Ltilde g x)
      (mfderiv (IB.prod IS) (IB.prod IS) (H.ABar.Ltilde g) x v) : EB × EK) =
      mfderiv (IB.prod IK) (IB.prod IK) (A.Ltilde g) (H.ρBarTotal x)
        (mfderiv (IB.prod IS) (IB.prod IK) H.ρBarTotal x v) := by
    have h1 := (mfderiv_comp x hρBar₁ hLBar).symm
    have h2 : mfderiv (IB.prod IS) (IB.prod IK) (H.ρBarTotal ∘ H.ABar.Ltilde g) x =
        mfderiv (IB.prod IS) (IB.prod IK) (A.Ltilde g ∘ H.ρBarTotal) x := by rw [hfeq]
    have h3 := mfderiv_comp x hL hρBar₂
    exact congrArg (fun f : (EB × ES) →L[ℝ] (EB × EK) ↦ f v) (h1.trans (h2.trans h3))
  have hc := conn_congr θ (H.ρBarTotal_LBar g x) hm
  exact congrArg H.dρ.symm (hc.trans ((PrincipalConnection.isInvariant_iff A θ).mp hθ g
    (H.ρBarTotal x) (mfderiv (IB.prod IS) (IB.prod IK) H.ρBarTotal x v)))

theorem isInvariant_spinConnectionPullback_iff {θ : PrincipalConnection IB IK K P} :
    (H.spinConnectionPullback θ).IsInvariant H.ABar ↔ θ.IsInvariant A := by
  refine ⟨fun hinv ↦ (PrincipalConnection.isInvariant_iff A θ).mpr fun g y w ↦ ?_,
    H.isInvariant_spinConnectionPullback⟩
  obtain ⟨x, rfl⟩ := H.toSpinStructure.ρBarTotal_surjective y
  obtain ⟨u, hu⟩ := H.toSpinStructure.mfderiv_ρBarTotal_surjective x w
  have h1 := congrArg (H.dρ) ((PrincipalConnection.isInvariant_iff H.ABar _).mp hinv g x u)
  rw [SpinStructure.spinConnectionPullback_apply, SpinStructure.spinConnectionPullback_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h1
  have hfeq : H.ρBarTotal ∘ H.ABar.Ltilde g = A.Ltilde g ∘ H.ρBarTotal :=
    funext (H.ρBarTotal_LBar g)
  have hLBar := (H.ABar.Ltilde g).contMDiff.mdifferentiable (by simp) x
  have hL := (A.Ltilde g).contMDiff.mdifferentiable (by simp) (H.ρBarTotal x)
  have hρBar₁ := H.contMDiff_ρBarTotal_map.mdifferentiable (by simp) (H.ABar.Ltilde g x)
  have hρBar₂ := H.contMDiff_ρBarTotal_map.mdifferentiable (by simp) x
  have hm : (mfderiv (IB.prod IS) (IB.prod IK) H.ρBarTotal (H.ABar.Ltilde g x)
      (mfderiv (IB.prod IS) (IB.prod IS) (H.ABar.Ltilde g) x u) : EB × EK) =
      mfderiv (IB.prod IK) (IB.prod IK) (A.Ltilde g) (H.ρBarTotal x) w := by
    have h1' := (mfderiv_comp x hρBar₁ hLBar).symm
    have h2' : mfderiv (IB.prod IS) (IB.prod IK) (H.ρBarTotal ∘ H.ABar.Ltilde g) x =
        mfderiv (IB.prod IS) (IB.prod IK) (A.Ltilde g ∘ H.ρBarTotal) x := by rw [hfeq]
    have h3' := mfderiv_comp x hL hρBar₂
    have hcomp := congrArg (fun f : (EB × ES) →L[ℝ] (EB × EK) ↦ f u) (h1'.trans (h2'.trans h3'))
    exact hcomp.trans (congrArg (mfderiv (IB.prod IK) (IB.prod IK) (A.Ltilde g) (H.ρBarTotal x)) hu)
  have hc := conn_congr θ (H.ρBarTotal_LBar g x) hm
  exact hc.symm.trans (h1.trans (conn_congr θ rfl hu))

end SpinConnectionInvariance

end HomogeneousSpinStructure

end HomogeneousSpinStructureDef

end Papers.arxiv_2507_06104
