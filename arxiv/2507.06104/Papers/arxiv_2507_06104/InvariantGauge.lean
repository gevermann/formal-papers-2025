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

public import PaperLib.Topology.FiberBundle.PrincipalEquiv.GaugeGroup
public import Papers.arxiv_2507_06104.HomogeneousPrincipal
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Equivariant

/-!
# Invariant Gauge Group and Orbit Correspondence via Wang's Theorem

Formalizes the `G`-invariant gauge group `𝒢^G`, automatic smoothness of `G`-equivariant gauge
transformations on reductive homogeneous spaces, the left pushforward action of `𝒢^G` on
`G`-invariant principal connections, and the orbit-space correspondence with Wang maps under
standard Lean axioms.

## Main declarations

* `invariantGaugeGroup`, `mem_invariantGaugeGroup_iff`: the subgroup `𝒢^G` of `G`-equivariant
  vertical bundle automorphisms of `(P, A)`.
* `gaugeBasepointEval`, `gaugeBasepointEval_injective`, `gaugeBasepointEval_mem_centralizer`,
  `gaugeRange_le_centralizer`: the evaluation homomorphism `𝒢^G →* K` at a basepoint `p₀ ∈ P o`,
  injectivity under transitivity, and image inside the centralizer of `λ(H)`.
* `contMDiff_invariantGauge`, `gaugeDiffeomorph`, `invariantGaugeSMul`, `invariantGaugeMulAction`:
  automatic `C^∞` smoothness of invariant gauge automorphisms, induced bundle diffeomorphisms, and
  left pushforward action `(f, θ) ↦ (f⁻¹)^* θ` on `G`-invariant connections.
* `wangEquiv_gauge_smul`, `centralizerWangMulAction`, `subgroupWangMulAction`,
  `wangOrbitQuotientEquiv`: intertwining with the adjoint action on `wangSubmodule R A p₀` and the
  resulting orbit-space bijection.

## Source correspondence

`arXiv:2507.06104v1`, Section 2 (`paper.tex`, lines 159–163):
the `G`-invariant gauge group `𝒢^G = {f ∈ 𝒢 | f ∘ L̃_g = L̃_g ∘ f ∀ g ∈ G}` and its action on
homogeneous metric-compatible connections.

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

private theorem conn_comp {EN HN N EJ HJ J : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
    [NormedAddCommGroup EJ] [NormedSpace ℝ EJ] [TopologicalSpace HJ] {IJ : ModelWithCorners ℝ EJ HJ}
    [TopologicalSpace J] [ChartedSpace HJ J] (θ : PrincipalConnection IB IK K P)
    {g : J → ManifoldTotalSpace K P} {f : N → J} {z : N}
    (hg : MDifferentiableAt IJ (IB.prod IK) g (f z)) (hf : MDifferentiableAt IN IJ f z)
    (u : TangentSpace IN z) :
    θ (g (f z)) (mfderiv IN (IB.prod IK) (g ∘ f) z u) =
      θ (g (f z)) (mfderiv IJ (IB.prod IK) g (f z) (mfderiv IN IJ f z u)) := by
  rw [mfderiv_comp z hg hf]; rfl

end ConnectionHelpers

section GaugeTotal

variable {M K : Type*} [TopologicalSpace M] [Group K] [TopologicalSpace K] {P : M → Type*}
  [TopologicalSpace (TotalSpace K P)] [∀ b, TopologicalSpace (P b)] [FiberBundle K P]
  [∀ b, MulAction Kᵐᵒᵖ (P b)]

private def gaugeTotalMap (f : TauCeti.PrincipalBundle.GaugeGroup K P) :
    ManifoldTotalSpace K P → ManifoldTotalSpace K P :=
  ManifoldTotalSpace.fiberwiseMap (F := K) (fun b ↦ f.equivAt b)

omit [TopologicalSpace M] [∀ b, TopologicalSpace (P b)] [FiberBundle K P] in
private theorem gaugeTotalMap_homeomorph (f : TauCeti.PrincipalBundle.GaugeGroup K P) (b : M)
    (p : P b) :
    gaugeTotalMap f (ManifoldTotalSpace.homeomorph K P ⟨b, p⟩) =
      ManifoldTotalSpace.homeomorph K P ⟨b, f.equivAt b p⟩ :=
  ManifoldTotalSpace.fiberwiseMap_homeomorph (fun b ↦ f.equivAt b) ⟨b, p⟩

omit [TopologicalSpace M] [∀ b, TopologicalSpace (P b)] [FiberBundle K P] in
private theorem gaugeTotalMap_op_smul (f : TauCeti.PrincipalBundle.GaugeGroup K P) (k : K)
    (x : ManifoldTotalSpace K P) :
    gaugeTotalMap f (op k • x) = op k • gaugeTotalMap f x := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph K P).surjective x
  rw [ManifoldTotalSpace.smul_homeomorph, gaugeTotalMap_homeomorph, f.equivAt_op_smul,
    gaugeTotalMap_homeomorph, ManifoldTotalSpace.smul_homeomorph]

omit [TopologicalSpace M] [∀ b, TopologicalSpace (P b)] [FiberBundle K P] in
private theorem gaugeTotalMap_one (x : ManifoldTotalSpace K P) :
    gaugeTotalMap (1 : TauCeti.PrincipalBundle.GaugeGroup K P) x = x := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph K P).surjective x
  simp [gaugeTotalMap_homeomorph]

omit [TopologicalSpace M] [∀ b, TopologicalSpace (P b)] [FiberBundle K P] in
private theorem gaugeTotalMap_mul (f₁ f₂ : TauCeti.PrincipalBundle.GaugeGroup K P)
    (x : ManifoldTotalSpace K P) :
    gaugeTotalMap (f₁ * f₂) x = gaugeTotalMap f₁ (gaugeTotalMap f₂ x) := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph K P).surjective x
  simp [gaugeTotalMap_homeomorph]

omit [TopologicalSpace M] [∀ b, TopologicalSpace (P b)] [FiberBundle K P] in
private theorem gaugeTotalMap_injective (f : TauCeti.PrincipalBundle.GaugeGroup K P) :
    Function.Injective (gaugeTotalMap f) := fun x₁ x₂ h ↦ by
  obtain ⟨⟨b₁, p₁⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph K P).surjective x₁
  obtain ⟨⟨b₂, p₂⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph K P).surjective x₂
  simp only [gaugeTotalMap_homeomorph] at h
  have htot := (ManifoldTotalSpace.homeomorph K P).injective h
  have hb : b₁ = b₂ := congrArg TotalSpace.proj htot
  subst hb
  have hp : f.equivAt b₁ p₁ = f.equivAt b₁ p₂ := TotalSpace.mk_inj.mp htot
  rw [(f.equivAt b₁).injective hp]

end GaugeTotal

section InvariantGaugeDef

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HB M]
  {K : Type*} [Group K] [TopologicalSpace K] [ChartedSpace HK K]
  {P : M → Type*} [TopologicalSpace (TotalSpace K P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle K P] [∀ b, MulAction Kᵐᵒᵖ (P b)] [MulAction G M]

/-- The subgroup `𝒢^G` of `G`-equivariant gauge transformations of `(P, A)`. -/
def invariantGaugeGroup (A : EquivariantPrincipalAction IG IB IK G K P) :
    Subgroup (TauCeti.PrincipalBundle.GaugeGroup K P) where
  carrier := {f | ∀ (g : G) (x : ManifoldTotalSpace K P),
    ManifoldTotalSpace.fiberwiseMap (F := K) (fun b ↦ f.equivAt b) (A.Ltilde g x) =
      A.Ltilde g (ManifoldTotalSpace.fiberwiseMap (F := K) (fun b ↦ f.equivAt b) x)}
  one_mem' g x := by
    change gaugeTotalMap (1 : TauCeti.PrincipalBundle.GaugeGroup K P) (A.Ltilde g x) =
      A.Ltilde g (gaugeTotalMap (1 : TauCeti.PrincipalBundle.GaugeGroup K P) x)
    rw [gaugeTotalMap_one, gaugeTotalMap_one]
  mul_mem' {f₁ f₂} h₁ h₂ g x := by
    change gaugeTotalMap (f₁ * f₂) (A.Ltilde g x) = A.Ltilde g (gaugeTotalMap (f₁ * f₂) x)
    have h₁' : ∀ g' x', gaugeTotalMap f₁ (A.Ltilde g' x') = A.Ltilde g' (gaugeTotalMap f₁ x') :=
      h₁
    have h₂' : ∀ g' x', gaugeTotalMap f₂ (A.Ltilde g' x') = A.Ltilde g' (gaugeTotalMap f₂ x') :=
      h₂
    rw [gaugeTotalMap_mul, gaugeTotalMap_mul, h₂', h₁']
  inv_mem' {f} hf g x := by
    change gaugeTotalMap f⁻¹ (A.Ltilde g x) = A.Ltilde g (gaugeTotalMap f⁻¹ x)
    apply gaugeTotalMap_injective f
    have h := hf g (gaugeTotalMap f⁻¹ x)
    change gaugeTotalMap f (A.Ltilde g (gaugeTotalMap f⁻¹ x)) =
      A.Ltilde g (gaugeTotalMap f (gaugeTotalMap f⁻¹ x)) at h
    rw [← gaugeTotalMap_mul, mul_inv_cancel, gaugeTotalMap_one, h,
      ← gaugeTotalMap_mul, mul_inv_cancel, gaugeTotalMap_one]

@[simp, grind =]
theorem mem_invariantGaugeGroup_iff (A : EquivariantPrincipalAction IG IB IK G K P)
    (f : TauCeti.PrincipalBundle.GaugeGroup K P) :
    f ∈ invariantGaugeGroup A ↔ ∀ (g : G) (x : ManifoldTotalSpace K P),
      ManifoldTotalSpace.fiberwiseMap (F := K) (fun b ↦ f.equivAt b) (A.Ltilde g x) =
        A.Ltilde g (ManifoldTotalSpace.fiberwiseMap (F := K) (fun b ↦ f.equivAt b) x) :=
  Iff.rfl

section GaugeBasepoint

variable [PrincipalBundle K P]

/-- Group homomorphism evaluating `f ∈ invariantGaugeGroup A` at a reference point `p₀ ∈ P o`
via `f(p₀) = op (gaugeBasepointEval A o p₀ f) • p₀`. -/
def gaugeBasepointEval (A : EquivariantPrincipalAction IG IB IK G K P)
    (o : M) (p₀ : P o) : invariantGaugeGroup A →* K where
  toFun f := PrincipalBundle.division K p₀ (f.1.equivAt o p₀)
  map_one' := by simp
  map_mul' f₁ f₂ := by
    rw [PrincipalBundle.division_eq_iff, Subgroup.coe_mul,
      TauCeti.PrincipalBundle.GaugeGroup.mul_equivAt]
    have h1 := PrincipalBundle.smul_division (G := K) p₀ (f₁.1.equivAt o p₀)
    have h2 := PrincipalBundle.smul_division (G := K) p₀ (f₂.1.equivAt o p₀)
    conv_rhs => rw [← h2, f₁.1.equivAt_op_smul, ← h1, smul_smul, ← op_mul]

@[simp, grind =]
theorem gaugeBasepointEval_apply (A : EquivariantPrincipalAction IG IB IK G K P)
    (o : M) (p₀ : P o) (f : invariantGaugeGroup A) :
    gaugeBasepointEval A o p₀ f = PrincipalBundle.division K p₀ (f.1.equivAt o p₀) := by rfl

theorem gaugeBasepointEval_spec (A : EquivariantPrincipalAction IG IB IK G K P)
    (o : M) (p₀ : P o) (f : invariantGaugeGroup A) :
    f.1.equivAt o p₀ = op (gaugeBasepointEval A o p₀ f) • p₀ :=
  (PrincipalBundle.smul_division p₀ (f.1.equivAt o p₀)).symm

theorem mem_range_gaugeBasepointEval_iff (A : EquivariantPrincipalAction IG IB IK G K P)
    (o : M) (p₀ : P o) (b : K) :
    b ∈ (gaugeBasepointEval A o p₀).range ↔
      ∃ f : invariantGaugeGroup A, f.1.equivAt o p₀ = op b • p₀ := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, ?_⟩, fun ⟨f, hf⟩ ↦ ⟨f, ?_⟩⟩
  · rw [← hf, gaugeBasepointEval_spec]
  · rw [gaugeBasepointEval_apply, PrincipalBundle.division_eq_iff, hf]

/-- On a transitive homogeneous space, `gaugeBasepointEval A o p₀` is injective. -/
theorem gaugeBasepointEval_injective [MulAction.IsPretransitive G M]
    (A : EquivariantPrincipalAction IG IB IK G K P) (o : M) (p₀ : P o) :
    Function.Injective (gaugeBasepointEval A o p₀) := by
  rw [injective_iff_map_eq_one]
  intro f hf
  have hfp₀ : f.1.equivAt o p₀ = p₀ := by
    rw [gaugeBasepointEval_spec, hf, op_one, one_smul]
  apply Subtype.ext; apply TauCeti.PrincipalBundle.Equiv.ext; intro b p
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G o b
  let x₀ := ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩
  let x := ManifoldTotalSpace.homeomorph K P ⟨g • o, p⟩
  obtain ⟨⟨b', q⟩, hbq⟩ := (ManifoldTotalSpace.homeomorph K P).surjective (A.Ltilde g x₀)
  have hb' : b' = g • o := by
    have hp := A.proj_Ltilde g x₀
    rw [← hbq, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at hp
    exact hp
  subst hb'
  let k : K := PrincipalBundle.division K q p
  have hx : x = op k • A.Ltilde g x₀ := by
    rw [← hbq, ManifoldTotalSpace.smul_homeomorph, PrincipalBundle.smul_division]
  have hfx₀ : gaugeTotalMap f.1 x₀ = x₀ := by
    rw [gaugeTotalMap_homeomorph, hfp₀]
  have hfg : gaugeTotalMap f.1 (A.Ltilde g x₀) = A.Ltilde g (gaugeTotalMap f.1 x₀) := f.2 g x₀
  have hfx : gaugeTotalMap f.1 x = x := by
    rw [hx, gaugeTotalMap_op_smul, hfg, hfx₀]
  dsimp only [x] at hfx
  rw [gaugeTotalMap_homeomorph] at hfx
  have hmk := TotalSpace.mk_inj.mp ((ManifoldTotalSpace.homeomorph K P).injective hfx)
  simpa only [Subgroup.coe_one, TauCeti.PrincipalBundle.GaugeGroup.one_equivAt, Equiv.refl_apply]
    using hmk

/-- Every value `gaugeBasepointEval A o p₀ f` centralizes `Set.range (A.isotropyHom o p₀)`. -/
theorem gaugeBasepointEval_mem_centralizer
    (A : EquivariantPrincipalAction IG IB IK G K P) (o : M) (p₀ : P o)
    (f : invariantGaugeGroup A) :
    gaugeBasepointEval A o p₀ f ∈ Subgroup.centralizer (Set.range (A.isotropyHom o p₀)) := by
  rw [Subgroup.mem_centralizer_iff]
  rintro _ ⟨h, rfl⟩
  let x₀ := ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩
  have h1 : gaugeTotalMap f.1 (A.Ltilde h.1 x₀) =
      ManifoldTotalSpace.homeomorph K P
        ⟨o, op (gaugeBasepointEval A o p₀ f * A.isotropyHom o p₀ h) • p₀⟩ := by
    rw [A.Ltilde_homeomorph_basepoint, gaugeTotalMap_homeomorph, f.1.equivAt_op_smul,
      gaugeBasepointEval_spec, smul_smul, ← op_mul]
  have hsm : ManifoldTotalSpace.homeomorph K P
      ⟨o, op (gaugeBasepointEval A o p₀ f) • p₀⟩ = op (gaugeBasepointEval A o p₀ f) • x₀ :=
    (ManifoldTotalSpace.smul_homeomorph (E := P) _ (⟨o, p₀⟩ : TotalSpace K P)).symm
  have h2 : A.Ltilde h.1 (gaugeTotalMap f.1 x₀) =
      ManifoldTotalSpace.homeomorph K P
        ⟨o, op (A.isotropyHom o p₀ h * gaugeBasepointEval A o p₀ f) • p₀⟩ := by
    dsimp only [x₀]
    rw [gaugeTotalMap_homeomorph, gaugeBasepointEval_spec A o p₀ f, hsm,
      A.Ltilde_op_smul, A.Ltilde_homeomorph_basepoint, ManifoldTotalSpace.smul_homeomorph,
      smul_smul, ← op_mul]
  have h3 := (h1.symm.trans (f.2 h.1 x₀)).trans h2
  have h4 := TotalSpace.mk_inj.mp ((ManifoldTotalSpace.homeomorph K P).injective h3)
  exact (PrincipalBundle.smul_eq_smul_iff.mp h4).symm

theorem gaugeRange_le_centralizer
    (A : EquivariantPrincipalAction IG IB IK G K P) (o : M) (p₀ : P o) :
    (gaugeBasepointEval A o p₀).range ≤ Subgroup.centralizer (Set.range (A.isotropyHom o p₀)) := by
  rintro b ⟨f, rfl⟩
  exact gaugeBasepointEval_mem_centralizer A o p₀ f

end GaugeBasepoint

section GaugeSmoothAndAction

variable [IsManifold IB ∞ M] [LieGroup IG ∞ G] [LieGroup IK ∞ K]
  [ContMDiffFiberBundle ∞ K P IB IK] [PrincipalBundle K P]

omit [IsManifold IB ∞ M] in
/-- Every `G`-equivariant gauge transformation on a reductive homogeneous space is `C^∞`. -/
theorem contMDiff_invariantGauge {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) (f : invariantGaugeGroup A) :
    ContMDiff (IB.prod IK) (IB.prod IK) ∞
      (ManifoldTotalSpace.fiberwiseMap (F := K) (fun b ↦ f.1.equivAt b)) := by
  intro x
  set x₀ := ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩
  obtain ⟨V, hV, hxV, sg, sk, hsg, hsk, hsec⟩ := exists_totalSpace_local_section R A p₀ x
  let b₀ : K := PrincipalBundle.division K p₀ (f.1.equivAt o p₀)
  have hdiv : f.1.equivAt o p₀ = op b₀ • p₀ :=
    (PrincipalBundle.smul_division (G := K) p₀ (f.1.equivAt o p₀)).symm
  have hfx₀ : gaugeTotalMap f.1 x₀ = op b₀ • x₀ := by
    dsimp only [x₀]
    rw [gaugeTotalMap_homeomorph, hdiv, ManifoldTotalSpace.smul_homeomorph]
  have hL : ContMDiffAt (IB.prod IK) (IB.prod IK) ∞ (fun y ↦ A.Ltilde (sg y) x₀) x :=
    A.contMDiff_Ltilde.contMDiffAt.comp x
      ((hsg.contMDiffAt (hV.mem_nhds hxV)).prodMk contMDiffAt_const)
  have hk : ContMDiffAt (IB.prod IK) IK ∞ (fun y ↦ b₀ * sk y) x :=
    contMDiffAt_const.mul (hsk.contMDiffAt (hV.mem_nhds hxV))
  have hsmul : ContMDiffAt (IB.prod IK) (IB.prod IK) ∞
      (fun y ↦ op (b₀ * sk y) • A.Ltilde (sg y) x₀) x :=
    ((PrincipalBundle.contMDiff_op_smul (IB := IB) (IG := IK) (P := P) (n := ∞)).contMDiffAt).comp
      x (hL.prodMk hk)
  refine hsmul.congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hxV] with y hyV
  change gaugeTotalMap f.1 y = op (b₀ * sk y) • A.Ltilde (sg y) x₀
  have hfg : gaugeTotalMap f.1 (A.Ltilde (sg y) x₀) =
      A.Ltilde (sg y) (gaugeTotalMap f.1 x₀) := f.2 (sg y) x₀
  conv_lhs => rw [← hsec y hyV]
  rw [gaugeTotalMap_op_smul, hfg, hfx₀, A.Ltilde_op_smul, smul_smul, ← op_mul]

omit [IsManifold IB ∞ M] [LieGroup IG ∞ G] [LieGroup IK ∞ K]
  [ContMDiffFiberBundle ∞ K P IB IK] in
private theorem orbit_smul_eq_iff' {o : M} (A : EquivariantPrincipalAction IG IB IK G K P)
    (p₀ : P o) {g₁ g₂ : G} {k₁ k₂ : K} :
    op k₁ • A.Ltilde g₁ (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩) =
      op k₂ • A.Ltilde g₂ (ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩) ↔
      ∃ h : MulAction.stabilizer G o,
        g₂ = g₁ * h.1 ∧ k₂ = (A.isotropyHom o p₀ h)⁻¹ * k₁ := by
  set x₀ := ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩
  refine ⟨fun heq ↦ ?_, fun ⟨h, hg, hk⟩ ↦ ?_⟩
  · have hproj : g₁ • o = g₂ • o := by
      simpa only [ManifoldTotalSpace.homeomorph_symm_smul, A.proj_Ltilde, x₀,
        Homeomorph.symm_apply_apply] using
        congrArg (fun z ↦ ((ManifoldTotalSpace.homeomorph K P).symm z).proj) heq
    let h : MulAction.stabilizer G o :=
      ⟨g₁⁻¹ * g₂, MulAction.mem_stabilizer_iff.mpr (by rw [mul_smul, ← hproj, inv_smul_smul])⟩
    have hg₂ : g₂ = g₁ * h.1 := by simp [h]
    refine ⟨h, hg₂, ?_⟩
    rw [hg₂, A.Ltilde_mul_apply, A.Ltilde_basepoint_eq_op_smul, A.Ltilde_op_smul, smul_smul,
      ← op_mul] at heq
    obtain ⟨⟨b, q⟩, hbq⟩ := (ManifoldTotalSpace.homeomorph K P).surjective (A.Ltilde g₁ x₀)
    rw [← hbq, ManifoldTotalSpace.smul_homeomorph, ManifoldTotalSpace.smul_homeomorph] at heq
    have hq : op k₁ • q = op (A.isotropyHom o p₀ h * k₂) • q := by
      simpa using (ManifoldTotalSpace.homeomorph K P).injective heq
    rw [PrincipalBundle.smul_eq_smul_iff.mp hq, inv_mul_cancel_left]
  · rw [hg, hk, A.Ltilde_mul_apply, A.Ltilde_basepoint_eq_op_smul, A.Ltilde_op_smul, smul_smul,
      ← op_mul, mul_inv_cancel_left]

omit [TopologicalSpace M] [Group K] [TopologicalSpace K] [TopologicalSpace (TotalSpace K P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle K P] [∀ b, MulAction Kᵐᵒᵖ (P b)]
  [PrincipalBundle K P] in
private theorem totalSpace_mk_cast_snd' {b : M} (z : TotalSpace K P) (hz : z.proj = b) :
    (⟨b, hz ▸ z.2⟩ : TotalSpace K P) = z := by
  rcases z with ⟨b', p'⟩
  dsimp only at hz ⊢
  cases hz
  rfl

omit [IsManifold IB ∞ M] in
/-- On a reductive homogeneous space, every element of the centralizer of `λ(H)` arises from a
(smooth) `G`-invariant gauge transformation via `gaugeBasepointEval A o p₀`. -/
theorem gaugeBasepointEval_surjective_centralizer {o : M}
    (R : ReductiveHomogeneousSpace IG IB G M o) (A : EquivariantPrincipalAction IG IB IK G K P)
    (p₀ : P o) (b : K) (hb : b ∈ Subgroup.centralizer (Set.range (A.isotropyHom o p₀))) :
    ∃ f : invariantGaugeGroup A, gaugeBasepointEval A o p₀ f = b := by
  set x₀ := ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩
  have hwell : ∀ {g₁ g₂ : G} {k₁ k₂ : K},
      op k₁ • A.Ltilde g₁ x₀ = op k₂ • A.Ltilde g₂ x₀ →
      op (b * k₁) • A.Ltilde g₁ x₀ = op (b * k₂) • A.Ltilde g₂ x₀ := by
    intro g₁ g₂ k₁ k₂ h
    obtain ⟨s, rfl, rfl⟩ := (orbit_smul_eq_iff' A p₀).mp h
    have hcomm : A.isotropyHom o p₀ s * b = b * A.isotropyHom o p₀ s :=
      Subgroup.mem_centralizer_iff.mp hb _ ⟨s, rfl⟩
    rw [A.Ltilde_mul_apply, A.Ltilde_basepoint_eq_op_smul, A.Ltilde_op_smul, smul_smul, ← op_mul,
      ← mul_assoc (A.isotropyHom o p₀ s), hcomm, mul_assoc b, mul_inv_cancel_left]
  have hex : ∀ x : ManifoldTotalSpace K P, ∃ gk : G × K, op gk.2 • A.Ltilde gk.1 x₀ = x :=
    fun x ↦ by
      obtain ⟨V, -, hxV, sg, sk, -, -, hsec⟩ := exists_totalSpace_local_section R A p₀ x
      exact ⟨(sg x, sk x), hsec x hxV⟩
  let Ψ : ManifoldTotalSpace K P → ManifoldTotalSpace K P := fun x ↦
    let gk := (hex x).choose
    op (b * gk.2) • A.Ltilde gk.1 x₀
  have hΨ_eq : ∀ (x : ManifoldTotalSpace K P) (g : G) (k : K),
      op k • A.Ltilde g x₀ = x → Ψ x = op (b * k) • A.Ltilde g x₀ := fun x g k h ↦
    hwell ((hex x).choose_spec.trans h.symm)
  have hΨ_proj : ∀ x : ManifoldTotalSpace K P,
      ((ManifoldTotalSpace.homeomorph K P).symm (Ψ x)).proj =
        ((ManifoldTotalSpace.homeomorph K P).symm x).proj := fun x ↦ by
    obtain ⟨⟨g, k⟩, hgk⟩ := hex x
    rw [hΨ_eq x g k hgk, ← hgk, ManifoldTotalSpace.homeomorph_symm_smul,
      ManifoldTotalSpace.homeomorph_symm_smul, A.proj_Ltilde]
  have hΨ_cont : Continuous Ψ := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨V, hV, hxV, sg, sk, hsg, hsk, hsec⟩ := exists_totalSpace_local_section R A p₀ x
    have hL : ContMDiffAt (IB.prod IK) (IB.prod IK) ∞ (fun y ↦ A.Ltilde (sg y) x₀) x :=
      A.contMDiff_Ltilde.contMDiffAt.comp x
        ((hsg.contMDiffAt (hV.mem_nhds hxV)).prodMk contMDiffAt_const)
    have hk : ContMDiffAt (IB.prod IK) IK ∞ (fun y ↦ b * sk y) x :=
      contMDiffAt_const.mul (hsk.contMDiffAt (hV.mem_nhds hxV))
    have hsmul : ContMDiffAt (IB.prod IK) (IB.prod IK) ∞
        (fun y ↦ op (b * sk y) • A.Ltilde (sg y) x₀) x :=
      ((PrincipalBundle.contMDiff_op_smul (IB := IB) (IG := IK) (P := P)
        (n := ∞)).contMDiffAt).comp x (hL.prodMk hk)
    refine hsmul.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hxV] with y hyV
    exact hΨ_eq y (sg y) (sk y) (hsec y hyV)
  have hΨ_op_smul : ∀ (k' : K) (x : ManifoldTotalSpace K P), Ψ (op k' • x) = op k' • Ψ x := by
    intro k' x
    obtain ⟨⟨g, k⟩, hgk⟩ := hex x
    have hgk' : op (k * k') • A.Ltilde g x₀ = op k' • x := by
      rw [op_mul, mul_smul, hgk]
    rw [hΨ_eq (op k' • x) g (k * k') hgk', hΨ_eq x g k hgk, ← mul_assoc, op_mul, mul_smul]
  have hΨ_Ltilde : ∀ (g' : G) (x : ManifoldTotalSpace K P),
      Ψ (A.Ltilde g' x) = A.Ltilde g' (Ψ x) := by
    intro g' x
    obtain ⟨⟨g, k⟩, hgk⟩ := hex x
    have hgk' : op k • A.Ltilde (g' * g) x₀ = A.Ltilde g' x := by
      rw [A.Ltilde_mul_apply, ← A.Ltilde_op_smul, hgk]
    rw [hΨ_eq (A.Ltilde g' x) (g' * g) k hgk', hΨ_eq x g k hgk, A.Ltilde_mul_apply,
      A.Ltilde_op_smul]
  let ϕ : ∀ m : M, P m → P m := fun m p ↦
    let z := (ManifoldTotalSpace.homeomorph K P).symm (Ψ (ManifoldTotalSpace.homeomorph K P ⟨m, p⟩))
    have hz : z.proj = m := by
      simpa only [z, Homeomorph.symm_apply_apply] using
        hΨ_proj (ManifoldTotalSpace.homeomorph K P ⟨m, p⟩)
    hz ▸ z.2
  have hϕ_eq : ∀ (m : M) (p : P m),
      ManifoldTotalSpace.homeomorph K P ⟨m, ϕ m p⟩ = Ψ (ManifoldTotalSpace.homeomorph K P ⟨m, p⟩) :=
    fun m p ↦ by
      have hz := totalSpace_mk_cast_snd'
        ((ManifoldTotalSpace.homeomorph K P).symm (Ψ (ManifoldTotalSpace.homeomorph K P ⟨m, p⟩)))
        (by
          simpa only [Homeomorph.symm_apply_apply] using
            hΨ_proj (ManifoldTotalSpace.homeomorph K P ⟨m, p⟩))
      exact (congrArg (ManifoldTotalSpace.homeomorph K P) hz).trans
        ((ManifoldTotalSpace.homeomorph K P).apply_symm_apply _)
  have hϕ_smul : ∀ (m : M) (p : P m) (k : K), ϕ m (op k • p) = op k • ϕ m p := fun m p k ↦ by
    apply TotalSpace.mk_inj.mp
    apply (ManifoldTotalSpace.homeomorph K P).injective
    have hsmul (q : P m) : ManifoldTotalSpace.homeomorph K P ⟨m, op k • q⟩ =
        op k • ManifoldTotalSpace.homeomorph K P ⟨m, q⟩ :=
      (ManifoldTotalSpace.smul_homeomorph (E := P) (op k) (⟨m, q⟩ : TotalSpace K P)).symm
    rw [hϕ_eq, hsmul, hΨ_op_smul, ← hϕ_eq, ← hsmul]
  have hϕ_cont : Continuous (fun u : TotalSpace K P ↦ (⟨u.proj, ϕ u.proj u.2⟩ : TotalSpace K P)) :=
    by
      have heq : (fun u : TotalSpace K P ↦ (⟨u.proj, ϕ u.proj u.2⟩ : TotalSpace K P)) =
          fun u ↦ (ManifoldTotalSpace.homeomorph K P).symm
            (Ψ (ManifoldTotalSpace.homeomorph K P u)) := funext fun ⟨m, p⟩ ↦ by
        apply (ManifoldTotalSpace.homeomorph K P).injective
        rw [(ManifoldTotalSpace.homeomorph K P).apply_symm_apply]
        exact hϕ_eq m p
      rw [heq]
      exact ((ManifoldTotalSpace.homeomorph K P).symm.continuous.comp hΨ_cont).comp
        (ManifoldTotalSpace.homeomorph K P).continuous
  let _ : IsTopologicalGroup K := topologicalGroup_of_lieGroup IK ∞
  let f₀ : TauCeti.PrincipalBundle.GaugeGroup K P :=
    TauCeti.PrincipalBundle.Equiv.ofEquivariant K ϕ hϕ_smul hϕ_cont
  have hf₀_tot : ∀ x : ManifoldTotalSpace K P, gaugeTotalMap f₀ x = Ψ x := fun x ↦ by
    obtain ⟨⟨m, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph K P).surjective x
    rw [gaugeTotalMap_homeomorph, TauCeti.PrincipalBundle.Equiv.equivAt_ofEquivariant, hϕ_eq]
  have hf₀_mem : f₀ ∈ invariantGaugeGroup A := fun g x ↦ by
    change gaugeTotalMap f₀ (A.Ltilde g x) = A.Ltilde g (gaugeTotalMap f₀ x)
    rw [hf₀_tot, hf₀_tot, hΨ_Ltilde]
  refine ⟨⟨f₀, hf₀_mem⟩, ?_⟩
  rw [gaugeBasepointEval_apply, PrincipalBundle.division_eq_iff]
  apply TotalSpace.mk_inj.mp
  apply (ManifoldTotalSpace.homeomorph K P).injective
  have hx₀ : op (1 : K) • A.Ltilde (1 : G) x₀ = x₀ := by simp
  symm
  change ManifoldTotalSpace.homeomorph K P ⟨o, f₀.equivAt o p₀⟩ = _
  rw [TauCeti.PrincipalBundle.Equiv.equivAt_ofEquivariant, hϕ_eq, hΨ_eq x₀ 1 1 hx₀, mul_one,
    A.Ltilde_one_apply]
  exact ManifoldTotalSpace.smul_homeomorph (E := P) (op b) (⟨o, p₀⟩ : TotalSpace K P)

omit [IsManifold IB ∞ M] in
theorem range_gaugeBasepointEval {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) :
    (gaugeBasepointEval A o p₀).range = Subgroup.centralizer (Set.range (A.isotropyHom o p₀)) :=
  le_antisymm (gaugeRange_le_centralizer A o p₀)
    fun b hb ↦ gaugeBasepointEval_surjective_centralizer R A p₀ b hb

omit [IsManifold IB ∞ M] in
/-- Group isomorphism `𝒢^G ≃* Z_K(λ(H))` onto the centralizer of `λ(H)` in `K`. -/
def invariantGaugeGroupMulEquivCentralizer {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) :
    invariantGaugeGroup A ≃* Subgroup.centralizer (Set.range (A.isotropyHom o p₀)) :=
  let _ : MulAction.IsPretransitive G M := R.trans
  (MulEquiv.ofBijective
    ((gaugeBasepointEval A o p₀).codRestrict _ (gaugeBasepointEval_mem_centralizer A o p₀))
    ⟨fun f₁ f₂ h ↦ gaugeBasepointEval_injective A o p₀ (congrArg Subtype.val h),
     fun ⟨b, hb⟩ ↦ by
       obtain ⟨f, hf⟩ := gaugeBasepointEval_surjective_centralizer R A p₀ b hb
       exact ⟨f, Subtype.ext hf⟩⟩)

omit [IsManifold IB ∞ M] in
@[simp]
theorem coe_invariantGaugeGroupMulEquivCentralizer_apply {o : M}
    (R : ReductiveHomogeneousSpace IG IB G M o) (A : EquivariantPrincipalAction IG IB IK G K P)
    (p₀ : P o) (f : invariantGaugeGroup A) :
    (invariantGaugeGroupMulEquivCentralizer R A p₀ f : K) = gaugeBasepointEval A o p₀ f := by
  rfl

/-- Smooth bundle diffeomorphism associated to an element of `invariantGaugeGroup A`. -/
def gaugeDiffeomorph {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) (f : invariantGaugeGroup A) :
    ManifoldTotalSpace K P ≃ₘ⟮IB.prod IK, IB.prod IK⟯ ManifoldTotalSpace K P :=
  TauCeti.PrincipalBundle.diffeomorphOfEquivariant K f.1.equivAt
    (fun b k p ↦ f.1.equivAt_op_smul b p k) (contMDiff_invariantGauge R A p₀ f)

omit [IsManifold IB ∞ M] in
@[simp, grind =]
theorem gaugeDiffeomorph_apply {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) (f : invariantGaugeGroup A)
    (p : TotalSpace K P) :
    gaugeDiffeomorph R A p₀ f (ManifoldTotalSpace.homeomorph K P p) =
      ManifoldTotalSpace.homeomorph K P ⟨p.proj, f.1.equivAt p.proj p.2⟩ :=
  TauCeti.PrincipalBundle.diffeomorphOfEquivariant_apply f.1.equivAt _ _ p

omit [IsManifold IB ∞ M] in
@[simp, grind =]
theorem gaugeDiffeomorph_symm_apply {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) (f : invariantGaugeGroup A)
    (p : TotalSpace K P) :
    (gaugeDiffeomorph R A p₀ f).symm (ManifoldTotalSpace.homeomorph K P p) =
      ManifoldTotalSpace.homeomorph K P ⟨p.proj, (f.1.equivAt p.proj).symm p.2⟩ :=
  TauCeti.PrincipalBundle.diffeomorphOfEquivariant_symm_apply f.1.equivAt _ _ p

omit [IsManifold IB ∞ M] in
theorem gaugeDiffeomorph_symm_op_smul {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) (f : invariantGaugeGroup A)
    (k : K) (x : ManifoldTotalSpace K P) :
    (gaugeDiffeomorph R A p₀ f).symm (op k • x) =
      op k • (gaugeDiffeomorph R A p₀ f).symm x := by
  obtain ⟨⟨b, q⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph K P).surjective x
  rw [ManifoldTotalSpace.smul_homeomorph, gaugeDiffeomorph_symm_apply, f.1.equivAt_symm_op_smul,
    gaugeDiffeomorph_symm_apply, ManifoldTotalSpace.smul_homeomorph]

omit [IsManifold IB ∞ M] in
theorem gaugeDiffeomorph_symm_Ltilde {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) (f : invariantGaugeGroup A)
    (g : G) (x : ManifoldTotalSpace K P) :
    (gaugeDiffeomorph R A p₀ f).symm (A.Ltilde g x) =
      A.Ltilde g ((gaugeDiffeomorph R A p₀ f).symm x) := by
  apply (gaugeDiffeomorph R A p₀ f).injective
  change (gaugeDiffeomorph R A p₀ f) ((gaugeDiffeomorph R A p₀ f).symm (A.Ltilde g x)) =
    (gaugeDiffeomorph R A p₀ f) (A.Ltilde g ((gaugeDiffeomorph R A p₀ f).symm x))
  rw [(gaugeDiffeomorph R A p₀ f).apply_symm_apply]
  have hf : ∀ y : ManifoldTotalSpace K P, gaugeDiffeomorph R A p₀ f y = gaugeTotalMap f.1 y :=
    fun y ↦ by
      obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph K P).surjective y
      rw [gaugeDiffeomorph_apply, gaugeTotalMap_homeomorph]
  have hfg : gaugeTotalMap f.1 (A.Ltilde g ((gaugeDiffeomorph R A p₀ f).symm x)) =
      A.Ltilde g (gaugeTotalMap f.1 ((gaugeDiffeomorph R A p₀ f).symm x)) :=
    f.2 g ((gaugeDiffeomorph R A p₀ f).symm x)
  rw [hf, hfg, ← hf, (gaugeDiffeomorph R A p₀ f).apply_symm_apply]

omit [IsManifold IB ∞ M] in
theorem gaugeDiffeomorph_symm_one {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) (x : ManifoldTotalSpace K P) :
    (gaugeDiffeomorph R A p₀ 1).symm x = x := by
  obtain ⟨⟨b, q⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph K P).surjective x
  rw [gaugeDiffeomorph_symm_apply]
  congr 2
  rw [← TauCeti.PrincipalBundle.GaugeGroup.inv_equivAt, Subgroup.coe_one, inv_one,
    TauCeti.PrincipalBundle.GaugeGroup.one_equivAt]

omit [IsManifold IB ∞ M] in
theorem gaugeDiffeomorph_symm_mul {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (f₁ f₂ : invariantGaugeGroup A) (x : ManifoldTotalSpace K P) :
    (gaugeDiffeomorph R A p₀ (f₁ * f₂)).symm x =
      (gaugeDiffeomorph R A p₀ f₂).symm ((gaugeDiffeomorph R A p₀ f₁).symm x) := by
  obtain ⟨⟨b, q⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph K P).surjective x
  rw [gaugeDiffeomorph_symm_apply, gaugeDiffeomorph_symm_apply, gaugeDiffeomorph_symm_apply]
  congr 2
  rw [← TauCeti.PrincipalBundle.GaugeGroup.inv_equivAt, Subgroup.coe_mul, mul_inv_rev,
    TauCeti.PrincipalBundle.GaugeGroup.mul_equivAt,
    TauCeti.PrincipalBundle.GaugeGroup.inv_equivAt,
    TauCeti.PrincipalBundle.GaugeGroup.inv_equivAt]

/-- Left pushforward action `(f, θ) ↦ (f⁻¹)^* θ` of `invariantGaugeGroup A` on `G`-invariant
principal connections. -/
def invariantGaugeSMul {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) (f : invariantGaugeGroup A)
    (θ : {θ : PrincipalConnection IB IK K P // θ.IsInvariant A}) :
    {θ : PrincipalConnection IB IK K P // θ.IsInvariant A} :=
  let F := (gaugeDiffeomorph R A p₀ f).symm
  have hF : ContMDiff (IB.prod IK) (IB.prod IK) ∞ F := F.contMDiff
  have hsmul : ∀ (k : K) (x : ManifoldTotalSpace K P), F (op k • x) = op k • F x :=
    gaugeDiffeomorph_symm_op_smul R A p₀ f
  ⟨θ.1.pullbackOfEquivariant (MonoidHom.id K) contMDiff_id (ContinuousLinearEquiv.refl ℝ _)
      (fun ξ ↦ by rw [MonoidHom.groupLieAlgebraMap_id]; rfl) F hF hsmul,
    (PrincipalConnection.isInvariant_iff A _).mpr fun g x v ↦ by
      rw [PrincipalConnection.pullbackOfEquivariant_apply,
        PrincipalConnection.pullbackOfEquivariant_apply]
      congr 1
      have hfeq : F ∘ A.Ltilde g = A.Ltilde g ∘ F :=
        funext (gaugeDiffeomorph_symm_Ltilde R A p₀ f g)
      have hc : (mfderiv (IB.prod IK) (IB.prod IK) (F ∘ A.Ltilde g) x v : EB × EK) =
          mfderiv (IB.prod IK) (IB.prod IK) (A.Ltilde g ∘ F) x v :=
        congrArg (fun φ : ManifoldTotalSpace K P → ManifoldTotalSpace K P ↦
          (mfderiv (IB.prod IK) (IB.prod IK) φ x v : EB × EK)) hfeq
      have hF₁ := hF.mdifferentiable (by simp) (A.Ltilde g x)
      have hL₁ := (A.Ltilde g).contMDiff.mdifferentiable (by simp) x
      have hL₂ := (A.Ltilde g).contMDiff.mdifferentiable (by simp) (F x)
      have hF₂ := hF.mdifferentiable (by simp) x
      have hd₁ : (mfderiv (IB.prod IK) (IB.prod IK) (F ∘ A.Ltilde g) x v : EB × EK) =
          mfderiv (IB.prod IK) (IB.prod IK) F (A.Ltilde g x)
            (mfderiv (IB.prod IK) (IB.prod IK) (A.Ltilde g) x v) := by
        rw [mfderiv_comp x hF₁ hL₁]; rfl
      have hd₂ : (mfderiv (IB.prod IK) (IB.prod IK) (A.Ltilde g ∘ F) x v : EB × EK) =
          mfderiv (IB.prod IK) (IB.prod IK) (A.Ltilde g) (F x)
            (mfderiv (IB.prod IK) (IB.prod IK) F x v) := by
        rw [mfderiv_comp x hL₂ hF₂]; rfl
      have hpt := conn_congr θ.1 (gaugeDiffeomorph_symm_Ltilde R A p₀ f g x)
        (hd₁.symm.trans (hc.trans hd₂))
      exact hpt.trans ((PrincipalConnection.isInvariant_iff A θ.1).mp θ.2 g (F x) _)⟩

@[grind =]
theorem invariantGaugeSMul_coe_apply {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) (f : invariantGaugeGroup A)
    (θ : {θ : PrincipalConnection IB IK K P // θ.IsInvariant A})
    (x : ManifoldTotalSpace K P) (v : TangentSpace (IB.prod IK) x) :
    (invariantGaugeSMul R A p₀ f θ).1 x v =
      θ.1 ((gaugeDiffeomorph R A p₀ f).symm x)
        (mfderiv (IB.prod IK) (IB.prod IK) (gaugeDiffeomorph R A p₀ f).symm x v) :=
  θ.1.pullbackOfEquivariant_apply (MonoidHom.id K) contMDiff_id (ContinuousLinearEquiv.refl ℝ _)
    (fun ξ ↦ by rw [MonoidHom.groupLieAlgebraMap_id]; rfl)
    (gaugeDiffeomorph R A p₀ f).symm (gaugeDiffeomorph R A p₀ f).symm.contMDiff
    (gaugeDiffeomorph_symm_op_smul R A p₀ f) x v

/-- Left `MulAction` of `invariantGaugeGroup A` on `G`-invariant principal connections. -/
@[instance_reducible]
def invariantGaugeMulAction {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) :
    MulAction (invariantGaugeGroup A) {θ : PrincipalConnection IB IK K P // θ.IsInvariant A} where
  smul := invariantGaugeSMul R A p₀
  one_smul θ := by
    apply Subtype.ext; apply PrincipalConnection.ext; intro x v
    change (invariantGaugeSMul R A p₀ 1 θ).1 x v = θ.1 x v
    rw [invariantGaugeSMul_coe_apply]
    have h1 : (⇑(gaugeDiffeomorph R A p₀ (1 : invariantGaugeGroup A)).symm) = id :=
      funext (gaugeDiffeomorph_symm_one R A p₀)
    have h2 : (mfderiv (IB.prod IK) (IB.prod IK)
        (gaugeDiffeomorph R A p₀ (1 : invariantGaugeGroup A)).symm x v : EB × EK) = v := by
      have hm := congrArg (fun φ : ManifoldTotalSpace K P → ManifoldTotalSpace K P ↦
        (mfderiv (IB.prod IK) (IB.prod IK) φ x v : EB × EK)) h1
      rw [mfderiv_id, ContinuousLinearMap.id_apply] at hm
      exact hm
    exact conn_congr θ.1 (gaugeDiffeomorph_symm_one R A p₀ x) h2
  mul_smul f₁ f₂ θ := by
    apply Subtype.ext; apply PrincipalConnection.ext; intro x v
    change (invariantGaugeSMul R A p₀ (f₁ * f₂) θ).1 x v =
      (invariantGaugeSMul R A p₀ f₁ (invariantGaugeSMul R A p₀ f₂ θ)).1 x v
    rw [invariantGaugeSMul_coe_apply, invariantGaugeSMul_coe_apply, invariantGaugeSMul_coe_apply]
    have hfeq : (⇑(gaugeDiffeomorph R A p₀ (f₁ * f₂)).symm :
          ManifoldTotalSpace K P → ManifoldTotalSpace K P) =
        (gaugeDiffeomorph R A p₀ f₂).symm ∘ (gaugeDiffeomorph R A p₀ f₁).symm :=
      funext (gaugeDiffeomorph_symm_mul R A p₀ f₁ f₂)
    have hF₁ := (gaugeDiffeomorph R A p₀ f₁).symm.contMDiff.mdifferentiable (by simp) x
    have hF₂ := (gaugeDiffeomorph R A p₀ f₂).symm.contMDiff.mdifferentiable (by simp)
      ((gaugeDiffeomorph R A p₀ f₁).symm x)
    have hm : (mfderiv (IB.prod IK) (IB.prod IK) (gaugeDiffeomorph R A p₀ (f₁ * f₂)).symm x v :
          EB × EK) =
        mfderiv (IB.prod IK) (IB.prod IK) (gaugeDiffeomorph R A p₀ f₂).symm
          ((gaugeDiffeomorph R A p₀ f₁).symm x)
          (mfderiv (IB.prod IK) (IB.prod IK) (gaugeDiffeomorph R A p₀ f₁).symm x v) := by
      have hc := congrArg (fun φ : ManifoldTotalSpace K P → ManifoldTotalSpace K P ↦
        (mfderiv (IB.prod IK) (IB.prod IK) φ x v : EB × EK)) hfeq
      rw [mfderiv_comp x hF₂ hF₁] at hc
      exact hc
    exact conn_congr θ.1 (gaugeDiffeomorph_symm_mul R A p₀ f₁ f₂ x) hm

section WangGaugeAction

variable [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EK]

/-- `wangEquiv` intertwines the invariant gauge action with the adjoint action by
`gaugeBasepointEval A o p₀ f`. -/
theorem wangEquiv_gauge_smul {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (f : invariantGaugeGroup A) (θ : {θ : PrincipalConnection IB IK K P // θ.IsInvariant A})
    (v : R.𝔪) :
    (wangEquiv R A p₀ (invariantGaugeSMul R A p₀ f θ)).1 v =
      TauCeti.Lie.adjointContinuousLinearMap (I := IK) (gaugeBasepointEval A o p₀ f)
        ((wangEquiv R A p₀ θ).1 v) := by
  let x₀ := ManifoldTotalSpace.homeomorph K P ⟨o, p₀⟩
  let b : K := gaugeBasepointEval A o p₀ f
  let F := (gaugeDiffeomorph R A p₀ f).symm
  let orb : G → ManifoldTotalSpace K P := fun g ↦ A.Ltilde g x₀
  have horb : MDifferentiableAt IG (IB.prod IK) orb 1 :=
    (A.contMDiff_Ltilde.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) 1
  have hF_diff : ∀ y, MDifferentiableAt (IB.prod IK) (IB.prod IK) F y :=
    F.contMDiff.mdifferentiable (by simp)
  have hp₀ : (f.1.equivAt o).symm p₀ = op b⁻¹ • p₀ := by
    apply (f.1.equivAt o).injective
    rw [Equiv.apply_symm_apply, f.1.equivAt_op_smul, gaugeBasepointEval_spec A o p₀ f, smul_smul,
      ← op_mul, mul_inv_cancel, op_one, one_smul]
  have hFx₀ : F x₀ = op b⁻¹ • x₀ := by
    dsimp only [F, x₀]
    rw [gaugeDiffeomorph_symm_apply, hp₀, ManifoldTotalSpace.smul_homeomorph]
  have hfeq : F ∘ orb = (fun y ↦ op b⁻¹ • y) ∘ orb := funext fun g ↦ by
    simp only [Function.comp_apply, F, orb, gaugeDiffeomorph_symm_Ltilde, hFx₀, A.Ltilde_op_smul]
  have hRk : MDifferentiableAt (IB.prod IK) (IB.prod IK)
      (fun y : ManifoldTotalSpace K P ↦ op b⁻¹ • y) x₀ :=
    (contMDiff_const_smul (I := IB.prod IK) (n := ∞) (op b⁻¹)).mdifferentiable (by simp) x₀
  have hm1 := mfderiv_comp_apply_of_eq (1 : G) (hF_diff x₀) horb (A.Ltilde_one_apply x₀) v.1
  have hm2 := mfderiv_comp_apply_of_eq (1 : G) hRk horb (A.Ltilde_one_apply x₀) v.1
  have hc := congrArg (fun φ : G → ManifoldTotalSpace K P ↦
    (mfderiv IG (IB.prod IK) φ 1 v.1 : EB × EK)) hfeq
  rw [hm1, hm2] at hc
  let w : TangentSpace (IB.prod IK) x₀ :=
    (mfderiv IG (IB.prod IK) orb 1 v.1 : EB × EK)
  rw [wangEquiv_apply_val, wangToLinearMap_apply, wangEquiv_apply_val, wangToLinearMap_apply]
  change (invariantGaugeSMul R A p₀ f θ).1 x₀ w =
    TauCeti.Lie.adjointContinuousLinearMap (I := IK) b (θ.1 x₀ w)
  rw [invariantGaugeSMul_coe_apply]
  refine (conn_congr θ.1 hFx₀ hc).trans ?_
  have heq := θ.1.equivariant b⁻¹ x₀ w
  rw [inv_inv] at heq
  exact heq

theorem wangEquiv_gauge_smul_of_eq {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (f : invariantGaugeGroup A) {b : K} (hb : f.1.equivAt o p₀ = op b • p₀)
    (θ : {θ : PrincipalConnection IB IK K P // θ.IsInvariant A}) (v : R.𝔪) :
    (wangEquiv R A p₀ (invariantGaugeSMul R A p₀ f θ)).1 v =
      TauCeti.Lie.adjointContinuousLinearMap (I := IK) b ((wangEquiv R A p₀ θ).1 v) := by
  have hgb : gaugeBasepointEval A o p₀ f = b := by
    rw [gaugeBasepointEval_apply, PrincipalBundle.division_eq_iff, hb]
  rw [← hgb]
  exact wangEquiv_gauge_smul R A p₀ f θ v

omit [IsManifold IB ∞ M] [ContMDiffFiberBundle ∞ K P IB IK]
  [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EK] in
/-- Action of the centralizer subgroup of `A.isotropyHom o p₀` on `wangSubmodule R A p₀` via
`b • Λ := Ad_b ∘ Λ`. -/
@[instance_reducible]
def centralizerWangMulAction {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) :
    MulAction (Subgroup.centralizer (Set.range (A.isotropyHom o p₀))) (wangSubmodule R A p₀) where
  smul b Λ :=
    ⟨(TauCeti.Lie.adjointContinuousLinearMap (I := IK) b.1).toLinearMap.comp Λ.1, by
      rw [mem_wangSubmodule_iff, isWangMap_iff]
      intro h v
      change TauCeti.Lie.adjointContinuousLinearMap (I := IK) b.1
          (Λ.1 ⟨TauCeti.Lie.adjointContinuousLinearMap (I := IG) h.1 v.1,
            R.ad_mem_m h v.1 v.2⟩) =
        TauCeti.Lie.adjointContinuousLinearMap (I := IK) (A.isotropyHom o p₀ h)
          (TauCeti.Lie.adjointContinuousLinearMap (I := IK) b.1 (Λ.1 v))
      have hΛ := (isWangMap_iff R A p₀ Λ.1).mp ((mem_wangSubmodule_iff R A p₀ Λ.1).mp Λ.2) h v
      rw [hΛ, ← ContinuousLinearMap.comp_apply,
        ← TauCeti.Lie.adjointContinuousLinearMap_mul,
        ← ContinuousLinearMap.comp_apply, ← TauCeti.Lie.adjointContinuousLinearMap_mul]
      have hcomm : b.1 * A.isotropyHom o p₀ h = A.isotropyHom o p₀ h * b.1 :=
        (Subgroup.mem_centralizer_iff.mp b.2 _ ⟨h, rfl⟩).symm
      rw [hcomm]⟩
  one_smul Λ := by
    apply Subtype.ext; ext v
    change TauCeti.Lie.adjointContinuousLinearMap (I := IK) (1 : K) (Λ.1 v) = Λ.1 v
    rw [TauCeti.Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply]
  mul_smul b₁ b₂ Λ := by
    apply Subtype.ext; ext v
    change TauCeti.Lie.adjointContinuousLinearMap (I := IK) (b₁.1 * b₂.1) (Λ.1 v) =
      TauCeti.Lie.adjointContinuousLinearMap (I := IK) b₁.1
        (TauCeti.Lie.adjointContinuousLinearMap (I := IK) b₂.1 (Λ.1 v))
    rw [TauCeti.Lie.adjointContinuousLinearMap_mul, ContinuousLinearMap.comp_apply]

omit [IsManifold IB ∞ M] [ContMDiffFiberBundle ∞ K P IB IK]
  [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EK] in
@[simp]
theorem centralizerWangMulAction_smul_apply {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (b : Subgroup.centralizer (Set.range (A.isotropyHom o p₀)))
    (Λ : wangSubmodule R A p₀) (v : R.𝔪) :
    ((centralizerWangMulAction R A p₀).smul b Λ).1 v =
      TauCeti.Lie.adjointContinuousLinearMap (I := IK) b.1 (Λ.1 v) := by
  rfl

omit [IsManifold IB ∞ M] [ContMDiffFiberBundle ∞ K P IB IK]
  [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EK] in
/-- Action of any subgroup `J ≤ Subgroup.centralizer (Set.range (A.isotropyHom o p₀))` on
`wangSubmodule R A p₀`. -/
@[instance_reducible]
def subgroupWangMulAction {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    {J : Subgroup K} (hJ : J ≤ Subgroup.centralizer (Set.range (A.isotropyHom o p₀))) :
    MulAction J (wangSubmodule R A p₀) :=
  let _ := centralizerWangMulAction R A p₀
  MulAction.compHom (wangSubmodule R A p₀) (Subgroup.inclusion hJ)

omit [IsManifold IB ∞ M] [ContMDiffFiberBundle ∞ K P IB IK]
  [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EK] in
@[simp]
theorem subgroupWangMulAction_smul_apply {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    {J : Subgroup K} (hJ : J ≤ Subgroup.centralizer (Set.range (A.isotropyHom o p₀)))
    (b : J) (Λ : wangSubmodule R A p₀) (v : R.𝔪) :
    ((subgroupWangMulAction R A p₀ hJ).smul b Λ).1 v =
      TauCeti.Lie.adjointContinuousLinearMap (I := IK) b.1 (Λ.1 v) := by
  rfl

theorem invariantGaugeSMul_eq_iff {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) (f : invariantGaugeGroup A)
    (θ₁ θ₂ : {θ : PrincipalConnection IB IK K P // θ.IsInvariant A}) :
    invariantGaugeSMul R A p₀ f θ₁ = θ₂ ↔
      ∀ v : R.𝔪, TauCeti.Lie.adjointContinuousLinearMap (I := IK) (gaugeBasepointEval A o p₀ f)
        ((wangEquiv R A p₀ θ₁).1 v) = (wangEquiv R A p₀ θ₂).1 v := by
  refine ⟨fun h v ↦ ?_, fun h ↦ ?_⟩
  · rw [← wangEquiv_gauge_smul R A p₀ f θ₁ v, h]
  · apply (wangEquiv R A p₀).injective
    apply Subtype.ext; ext v
    exact (wangEquiv_gauge_smul R A p₀ f θ₁ v).trans (h v)

theorem exists_invariantGaugeSMul_eq_iff {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (θ₁ θ₂ : {θ : PrincipalConnection IB IK K P // θ.IsInvariant A}) :
    (∃ f : invariantGaugeGroup A, invariantGaugeSMul R A p₀ f θ₁ = θ₂) ↔
      ∃ b : K, (∃ f : invariantGaugeGroup A, f.1.equivAt o p₀ = op b • p₀) ∧
        ∀ v : R.𝔪, TauCeti.Lie.adjointContinuousLinearMap (I := IK) b
          ((wangEquiv R A p₀ θ₁).1 v) = (wangEquiv R A p₀ θ₂).1 v := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨gaugeBasepointEval A o p₀ f, ⟨f, gaugeBasepointEval_spec A o p₀ f⟩,
      (invariantGaugeSMul_eq_iff R A p₀ f θ₁ θ₂).mp hf⟩,
    fun ⟨b, ⟨f, hfb⟩, h⟩ ↦ ⟨f, (invariantGaugeSMul_eq_iff R A p₀ f θ₁ θ₂).mpr fun v ↦ ?_⟩⟩
  have hgb : gaugeBasepointEval A o p₀ f = b := by
    rw [gaugeBasepointEval_apply, PrincipalBundle.division_eq_iff, hfb]
  rw [hgb]; exact h v

private def toWangSubmod {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (Λ : {Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K // IsWangMap R A p₀ Λ}) :
    wangSubmodule R A p₀ :=
  ⟨Λ.1, (mem_wangSubmodule_iff R A p₀ Λ.1).mpr Λ.2⟩

private def ofWangSubmod {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (Λ : wangSubmodule R A p₀) :
    {Λ : R.𝔪 →ₗ[ℝ] GroupLieAlgebra IK K // IsWangMap R A p₀ Λ} :=
  ⟨Λ.1, (mem_wangSubmodule_iff R A p₀ Λ.1).mp Λ.2⟩

/-- Orbit-space bijection between `𝒢^G`-orbits of `G`-invariant principal connections and
`J`-orbits in `wangSubmodule R A p₀` whenever `J = (gaugeBasepointEval A o p₀).range`. -/
def wangOrbitQuotientEquiv {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) {J : Subgroup K}
    (hJ_eq : J = (gaugeBasepointEval A o p₀).range) :
    @MulAction.orbitRel.Quotient (invariantGaugeGroup A)
      {θ : PrincipalConnection IB IK K P // θ.IsInvariant A}
      inferInstance (invariantGaugeMulAction R A p₀) ≃
      @MulAction.orbitRel.Quotient J (wangSubmodule R A p₀)
        inferInstance
        (subgroupWangMulAction R A p₀ (hJ_eq.symm ▸ gaugeRange_le_centralizer A o p₀)) :=
  let _ := invariantGaugeMulAction R A p₀
  let _ := subgroupWangMulAction R A p₀ (hJ_eq.symm ▸ gaugeRange_le_centralizer A o p₀)
  { toFun := Quotient.lift
      (fun θ ↦ Quotient.mk'' (toWangSubmod R A p₀ (wangEquiv R A p₀ θ)))
      (fun θ₁ θ₂ h ↦ by
        obtain ⟨f, hf⟩ := h
        have hf' : invariantGaugeSMul R A p₀ f θ₂ = θ₁ := hf
        apply Quotient.sound
        have hmem : gaugeBasepointEval A o p₀ f ∈ J := hJ_eq ▸ ⟨f, rfl⟩
        refine ⟨⟨gaugeBasepointEval A o p₀ f, hmem⟩, Subtype.ext (LinearMap.ext fun v ↦ ?_)⟩
        change ((subgroupWangMulAction R A p₀ _).smul _ _).1 v = _
        rw [subgroupWangMulAction_smul_apply]
        change TauCeti.Lie.adjointContinuousLinearMap (I := IK) (gaugeBasepointEval A o p₀ f)
            ((wangEquiv R A p₀ θ₂).1 v) = (wangEquiv R A p₀ θ₁).1 v
        rw [← wangEquiv_gauge_smul R A p₀ f θ₂ v, hf'])
    invFun := Quotient.lift
      (fun Λ ↦ Quotient.mk'' ((wangEquiv R A p₀).symm (ofWangSubmod R A p₀ Λ)))
      (fun Λ₁ Λ₂ h ↦ by
        obtain ⟨b, hb⟩ := h
        have hmem : b.1 ∈ (gaugeBasepointEval A o p₀).range := hJ_eq ▸ b.2
        obtain ⟨f, hfb⟩ := hmem
        apply Quotient.sound
        refine ⟨f, (wangEquiv R A p₀).injective (Subtype.ext (LinearMap.ext fun v ↦ ?_))⟩
        change (wangEquiv R A p₀ (invariantGaugeSMul R A p₀ f
            ((wangEquiv R A p₀).symm (ofWangSubmod R A p₀ Λ₂)))).1 v =
          (wangEquiv R A p₀ ((wangEquiv R A p₀).symm (ofWangSubmod R A p₀ Λ₁))).1 v
        rw [wangEquiv_gauge_smul R A p₀ f, hfb, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact congrArg (fun μ : wangSubmodule R A p₀ ↦ μ.1 v) hb)
    left_inv := fun q ↦ Quotient.inductionOn' q fun θ ↦ by
      change Quotient.mk'' ((wangEquiv R A p₀).symm
        (ofWangSubmod R A p₀ (toWangSubmod R A p₀ (wangEquiv R A p₀ θ)))) = Quotient.mk'' θ
      have h1 : ofWangSubmod R A p₀ (toWangSubmod R A p₀ (wangEquiv R A p₀ θ)) =
          wangEquiv R A p₀ θ := rfl
      rw [h1, Equiv.symm_apply_apply]
    right_inv := fun q ↦ Quotient.inductionOn' q fun Λ ↦ by
      change Quotient.mk'' (toWangSubmod R A p₀
        (wangEquiv R A p₀ ((wangEquiv R A p₀).symm (ofWangSubmod R A p₀ Λ)))) = Quotient.mk'' Λ
      rw [Equiv.apply_symm_apply]
      rfl }

/-- Orbit-space bijection between `𝒢^G`-orbits of `G`-invariant principal connections and
centralizer orbits in `wangSubmodule R A p₀`. -/
def wangOrbitQuotientCentralizerEquiv {o : M} (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o) :
    @MulAction.orbitRel.Quotient (invariantGaugeGroup A)
      {θ : PrincipalConnection IB IK K P // θ.IsInvariant A}
      inferInstance (invariantGaugeMulAction R A p₀) ≃
      @MulAction.orbitRel.Quotient (Subgroup.centralizer (Set.range (A.isotropyHom o p₀)))
        (wangSubmodule R A p₀) inferInstance (centralizerWangMulAction R A p₀) :=
  let _ := invariantGaugeMulAction R A p₀
  let _ := centralizerWangMulAction R A p₀
  (wangOrbitQuotientEquiv R A p₀ (range_gaugeBasepointEval R A p₀).symm).trans
    (Quotient.congr (_root_.Equiv.refl (wangSubmodule R A p₀)) fun Λ₁ Λ₂ ↦ by
      change (∃ b : Subgroup.centralizer (Set.range (A.isotropyHom o p₀)),
          ((subgroupWangMulAction R A p₀ _).smul b Λ₂) = Λ₁) ↔
        (∃ b : Subgroup.centralizer (Set.range (A.isotropyHom o p₀)), b • Λ₂ = Λ₁)
      exact exists_congr fun b ↦ by
        simp only [Subtype.ext_iff, LinearMap.ext_iff, subgroupWangMulAction_smul_apply]
        rfl)

@[simp]
theorem wangOrbitQuotientCentralizerEquiv_mk {o : M}
    (R : ReductiveHomogeneousSpace IG IB G M o)
    (A : EquivariantPrincipalAction IG IB IK G K P) (p₀ : P o)
    (θ : {θ : PrincipalConnection IB IK K P // θ.IsInvariant A}) :
    let _ := invariantGaugeMulAction R A p₀
    let _ := centralizerWangMulAction R A p₀
    wangOrbitQuotientCentralizerEquiv R A p₀ (Quotient.mk'' θ) =
      Quotient.mk'' ⟨(wangEquiv R A p₀ θ).1,
        (mem_wangSubmodule_iff R A p₀ _).mpr (wangEquiv R A p₀ θ).2⟩ := by
  rfl

end WangGaugeAction

end GaugeSmoothAndAction

end InvariantGaugeDef

end Papers.arxiv_2507_06104
