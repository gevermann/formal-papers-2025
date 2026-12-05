module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rusiru Gambheera, Daniel Vallières,
   "Iwasawa theory for branched $\mathbb{Z}_{p}$-towers of finite graphs and Ihara zeta and
   $L$-functions", arXiv:2508.07373, https://arxiv.org/abs/2508.07373v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Graph.Serre.Aut
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Defs
public import PaperLib.GroupTheory.GraphOfGroups.QuotientTree
public import Papers.arxiv_2508_07373.GroupRepPerm
public import Papers.arxiv_2508_07373.SerreGraphLaplacian

/-!
# Group Actions on Serre Graphs, Quotient Covers, and Voltage Graphs

Formalizes §4.1–§4.2 and Equation `(4.1)` of Gambheera and Vallières (`arXiv:2508.07373v1`)
under standard Lean
axioms on `TauCeti.SerreGraph`: group actions without inversion and free dart actions, quotient
Serre graphs and quotient branched covers, voltage assignments and voltage graphs
$X(G, \mathcal{G}, \alpha)$, and the intermediate $(G / H)$-equivariant quotient isomorphism
$Y_H \simeq X(G / H, \pi_H(\mathcal{G}), \pi_H \circ \alpha)$.

## Main declarations

- `IsSerreGraphAction`, `ActsWithoutInversion`, `ActsFreelyOnDarts`, `toSerreGraphAutHom`:
  group actions on `TauCeti.SerreGraph` and correspondence with `G →* Y.Aut`.
- `quotientGraph`, `quotientGraphHom`, `quotientGraph_connected`, `quotientBranchedCover`,
  `quotientBranchedCover_degree_eq_card`: quotient Serre graph $Y_G = G \backslash Y$, quotient
  actions of $G / H$ on $Y_H$, and the natural branched cover $Y \to Y_G$ of degree $|G|$ when $G$
  acts freely on darts.
- `IsVoltageAssignment`, `VoltageVertex`, `VoltageDart`, `voltageGraph`, `voltageBranchedCover`,
  `EquivariantGraphIso`, `quotientVoltageGraphIso`, `quotientTopVoltageGraphIso`:
  voltage graphs $X(G, \mathcal{G}, \alpha)$ and the $(G / H)$-equivariant isomorphism
  $Y_H \simeq X(G / H, \pi_H(\mathcal{G}), \pi_H \circ \alpha)$.

## Source correspondence

- §4.1: `IsSerreGraphAction`, `ActsWithoutInversion`, `ActsFreelyOnDarts`,
  `quotientGraph`, `quotientBranchedCover`, `quotientBranchedCover_degree_eq_card`.
- §4.2, Equation `(4.1)`: `IsVoltageAssignment`,
  `voltageGraph`, `voltageBranchedCover`, `quotientVoltageGraphIso`, `quotientTopVoltageGraphIso`.

## Formalization Notes

None.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2508_07373
noncomputable section
open Finset TauCeti TauCeti.SerreGraph

/-! ### §4.1 Groups Acting on Serre Graphs and Quotient Graphs -/

/-- Compatibility of left `G`-actions on `Y.V` and `Y.E` with Serre graph incidence and
inversion, backed by `TauCeti.SerreGraph.IsGraphAction`. -/
abbrev IsSerreGraphAction (G : Type*) [Group G] (Y : SerreGraph)
    [MulAction G Y.V] [MulAction G Y.E] : Prop :=
  Y.IsGraphAction G

section GraphActionBasic
variable {G : Type*} [Group G] {Y : SerreGraph} [MulAction G Y.V] [MulAction G Y.E]
  [IsSerreGraphAction G Y]

@[scoped simp] theorem serre_src_smul (σ : G) (e : Y.E) : Y.src (σ • e) = σ • Y.src e :=
  IsGraphAction.src_smul σ e

@[scoped simp] theorem serre_rev_smul (σ : G) (e : Y.E) : Y.rev (σ • e) = σ • Y.rev e :=
  IsGraphAction.rev_smul σ e

@[scoped simp] theorem serre_tgt_smul (σ : G) (e : Y.E) : Y.tgt (σ • e) = σ • Y.tgt e :=
  IsGraphAction.tgt_smul σ e

/-- Restriction of a Serre graph `G`-action to any subgroup `H ≤ G`. -/
scoped instance instSubgroupIsSerreGraphAction (H : Subgroup G) : IsSerreGraphAction H Y where
  src_smul σ e := IsGraphAction.src_smul (σ : G) e
  rev_smul σ e := IsGraphAction.rev_smul (σ : G) e

variable (G Y) in
/-- Canonical group homomorphism `G →* Y.Aut` associated to a `G`-action on `Y`. -/
def toSerreGraphAutHom : G →* Y.Aut where
  toFun σ :=
    { equivV := MulAction.toPerm σ
      equivE := MulAction.toPerm σ
      map_src := fun e ↦ serre_src_smul σ e
      map_rev := fun e ↦ (serre_rev_smul σ e).symm }
  map_one' := SerreGraph.Iso.ext (fun _ ↦ one_smul G _) (fun _ ↦ one_smul G _)
  map_mul' σ τ := SerreGraph.Iso.ext (fun _ ↦ mul_smul σ τ _) (fun _ ↦ mul_smul σ τ _)

@[simp] theorem toSerreGraphAutHom_smul_vertex (σ : G) (v : Y.V) :
    toSerreGraphAutHom G Y σ • v = σ • v := by
  unfold toSerreGraphAutHom; rfl

@[simp] theorem toSerreGraphAutHom_smul_dart (σ : G) (e : Y.E) :
    toSerreGraphAutHom G Y σ • e = σ • e := by
  unfold toSerreGraphAutHom; rfl

/-- Outgoing dart bijection `σ • · : {e : Y.E // Y.src e = w} ≃ {e : Y.E // Y.src e = σ • w}`. -/
def outgoingDartsMulEquiv (σ : G) (w : Y.V) :
    {e : Y.E // Y.src e = w} ≃ {e : Y.E // Y.src e = σ • w} where
  toFun e := ⟨σ • e.1, by rw [serre_src_smul, e.2]⟩
  invFun e := ⟨σ⁻¹ • e.1, by rw [serre_src_smul, e.2, inv_smul_smul]⟩
  left_inv e := Subtype.ext (inv_smul_smul σ e.1)
  right_inv e := Subtype.ext (smul_inv_smul σ e.1)

/-- Vertex valency is `G`-invariant: `val_Y(σ • w) = val_Y(w)`. -/
@[simp] theorem valency_smul (σ : G) (w : Y.V) : valency Y (σ • w) = valency Y w := by
  rw [valency_def, valency_def]
  exact (Nat.card_congr (outgoingDartsMulEquiv σ w)).symm
end GraphActionBasic

/-- Stabilizer of a reversed dart equals the stabilizer of the dart itself. -/
theorem stabilizer_rev_eq {G : Type*} [Group G] {Y : SerreGraph} [MulAction G Y.V]
    [MulAction G Y.E] [IsSerreGraphAction G Y] (e : Y.E) :
    MulAction.stabilizer G (Y.rev e) = MulAction.stabilizer G e := by
  ext σ
  simp only [MulAction.mem_stabilizer_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← serre_rev_smul, h]⟩
  have h1 := congrArg Y.rev h
  simpa [serre_rev_smul, Y.rev_rev] using h1

/-- Orbit stabilizer of a reversed dart orbit equals that of the dart orbit. -/
theorem orbitStabilizer_quotient_rev {G : Type*} [CommGroup G] {Y : SerreGraph}
    [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y] (e : Y.E) :
    orbitStabilizer G (Quotient.mk (MulAction.orbitRel G Y.E) (Y.rev e)) =
      orbitStabilizer G (Quotient.mk (MulAction.orbitRel G Y.E) e) := by
  rw [orbitStabilizer_mk, orbitStabilizer_mk, stabilizer_rev_eq]

/-- A `G`-action on `Y` is without inversion if `σ • e ≠ Y.rev e` for all `σ ∈ G` and
`e ∈ Y.E`, backed by `TauCeti.SerreGraph.HasNoInversions`. -/
abbrev ActsWithoutInversion (G : Type*) [Group G] (Y : SerreGraph)
    [MulAction G Y.E] : Prop :=
  Y.HasNoInversions G

/-- Unfolding characterization of `ActsWithoutInversion`. -/
theorem actsWithoutInversion_iff (G : Type*) [Group G] (Y : SerreGraph) [MulAction G Y.E] :
    ActsWithoutInversion G Y ↔ ∀ (σ : G) (e : Y.E), σ • e ≠ Y.rev e :=
  Y.hasNoInversions_iff G

/-- Subgroups inherit `ActsWithoutInversion`. -/
scoped instance instSubgroupActsWithoutInversion {G : Type*} [Group G] {Y : SerreGraph}
    [MulAction G Y.E] [ActsWithoutInversion G Y] (H : Subgroup G) : ActsWithoutInversion H Y where
  no_inversion σ e := HasNoInversions.no_inversion (σ : G) e

/-- A `G`-action on `Y` is free on directed edges if `σ • e = e → σ = 1` for all `σ ∈ G` and
`e ∈ Y.E`. -/
class ActsFreelyOnDarts (G : Type*) [One G] (Y : SerreGraph) [SMul G Y.E] : Prop where
  /-- Only the identity fixes any dart. -/
  eq_one_of_smul_eq : ∀ {σ : G} {e : Y.E}, σ • e = e → σ = 1

/-- Unfolding characterization of `ActsFreelyOnDarts`. -/
theorem actsFreelyOnDarts_iff (G : Type*) [One G] (Y : SerreGraph) [SMul G Y.E] :
    ActsFreelyOnDarts G Y ↔ ∀ (σ : G) (e : Y.E), σ • e = e → σ = 1 :=
  ⟨fun h _ _ he ↦ h.1 he, fun h ↦ ⟨fun he ↦ h _ _ he⟩⟩

/-- Subgroups inherit `ActsFreelyOnDarts`. -/
scoped instance instSubgroupActsFreelyOnDarts {G : Type*} [Group G] {Y : SerreGraph}
    [MulAction G Y.E] [ActsFreelyOnDarts G Y] (H : Subgroup G) : ActsFreelyOnDarts H Y where
  eq_one_of_smul_eq he := Subtype.ext (ActsFreelyOnDarts.eq_one_of_smul_eq (G := G) he)

/-- Under a free dart action, every dart stabilizer is trivial. -/
@[scoped simp] theorem stabilizer_dart_eq_bot {G : Type*} [Group G] {Y : SerreGraph}
    [MulAction G Y.E] [ActsFreelyOnDarts G Y] (e : Y.E) :
    MulAction.stabilizer G e = ⊥ := by
  ext σ; simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  exact ⟨ActsFreelyOnDarts.eq_one_of_smul_eq, fun h ↦ by rw [h, one_smul]⟩

/-- Under an abelian free dart action, every dart-orbit stabilizer is trivial. -/
@[simp] theorem orbitStabilizer_dart_eq_bot {G : Type*} [CommGroup G] {Y : SerreGraph}
    [MulAction G Y.E] [ActsFreelyOnDarts G Y] (s : MulAction.orbitRel.Quotient G Y.E) :
    orbitStabilizer G s = ⊥ := by
  induction s using Quotient.inductionOn' with
  | h e => rw [orbitStabilizer_mk, stabilizer_dart_eq_bot]

/-- The quotient Serre graph `Y_G = G \ Y = (G \ V_Y, G \ 𝐄_Y)` associated to a group action
without inversion, backed by `TauCeti.SerreGraph.quotientGraph`. -/
abbrev quotientGraph (G : Type*) [Group G] (Y : SerreGraph)
    [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y] [ActsWithoutInversion G Y] :
    SerreGraph :=
  Y.quotientGraph G

section QuotientGraphAPI
variable (G : Type*) [Group G] (Y : SerreGraph)
  [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y] [ActsWithoutInversion G Y]

/-- Natural quotient morphism of Serre graphs `f : Y → Y_G`, backed by
`TauCeti.SerreGraph.quotientHom`. -/
abbrev quotientGraphHom : Y.Hom (quotientGraph G Y) :=
  Y.quotientHom G

@[simp] theorem quotientGraph_src_mk (e : Y.E) :
    (quotientGraph G Y).src (Quotient.mk (MulAction.orbitRel G Y.E) e) =
      Quotient.mk (MulAction.orbitRel G Y.V) (Y.src e) := rfl

@[simp] theorem quotientGraph_rev_mk (e : Y.E) :
    (quotientGraph G Y).rev (Quotient.mk (MulAction.orbitRel G Y.E) e) =
      Quotient.mk (MulAction.orbitRel G Y.E) (Y.rev e) := rfl

@[simp] theorem quotientGraph_tgt_mk (e : Y.E) :
    (quotientGraph G Y).tgt (Quotient.mk (MulAction.orbitRel G Y.E) e) =
      Quotient.mk (MulAction.orbitRel G Y.V) (Y.tgt e) := rfl

/-- The quotient of a connected Serre graph `Y` is connected. -/
theorem quotientGraph_connected (hY : Y.Connected) : (quotientGraph G Y).Connected :=
  Y.quotientGraph_connected G hY

/-- When `G` acts freely on directed edges of `Y`, the quotient projection `Y → Y_G` is a
branched cover with ramification index `m_w = |Stab_G(w)|`. -/
def quotientBranchedCover [Finite G] [ActsFreelyOnDarts G Y] :
    BranchedCover Y (quotientGraph G Y) where
  toHom := quotientGraphHom G Y
  ramIdx w := Nat.card (MulAction.stabilizer G w)
  ramIdx_pos _ := Nat.card_pos
  card_dart_fiber w s hs := by
    induction s using Quotient.inductionOn' with
    | h e₀ =>
      rw [Y.quotientHom_mapV_def G w] at hs
      have horb : Quotient.mk (MulAction.orbitRel G Y.V) (Y.src e₀) =
          Quotient.mk (MulAction.orbitRel G Y.V) w := hs
      obtain ⟨σ₀, hσ₀⟩ := Quotient.exact horb
      change σ₀ • w = Y.src e₀ at hσ₀
      let e₁ : Y.E := σ₀⁻¹ • e₀
      have hsrc₁ : Y.src e₁ = w := by simp [e₁, ← hσ₀]
      let toStab (x : {e : Y.E // Y.src e = w ∧ (quotientGraphHom G Y).mapE e =
            Quotient.mk (MulAction.orbitRel G Y.E) e₀}) : MulAction.stabilizer G w :=
        let hex : ∃ τ : G, τ • e₀ = x.1 :=
          Quotient.exact ((Y.quotientHom_mapE_def G x.1).symm.trans x.2.2)
        ⟨Classical.choose hex * σ₀, by
          change (Classical.choose hex * σ₀) • w = w
          have hτ : Classical.choose hex • e₀ = x.1 := Classical.choose_spec hex
          have h1 : Y.src (Classical.choose hex • e₀) = Y.src x.1 := congrArg Y.src hτ
          rw [serre_src_smul, ← hσ₀, x.2.1, ← mul_smul] at h1
          exact h1⟩
      let fromStab (h : MulAction.stabilizer G w) :
          {e : Y.E // Y.src e = w ∧ (quotientGraphHom G Y).mapE e =
            Quotient.mk (MulAction.orbitRel G Y.E) e₀} :=
        ⟨h.1 • e₁, ⟨by rw [serre_src_smul, hsrc₁, h.2],
          (Y.quotientHom_mapE_def G (h.1 • e₁)).trans
            (Quotient.sound ⟨h.1 * σ₀⁻¹, by
              change (h.1 * σ₀⁻¹) • e₀ = h.1 • e₁
              simp [e₁, mul_smul]⟩)⟩⟩
      refine Nat.card_congr
        { toFun := toStab
          invFun := fromStab
          left_inv := fun x ↦ by
            apply Subtype.ext
            let hex : ∃ τ : G, τ • e₀ = x.1 :=
              Quotient.exact ((Y.quotientHom_mapE_def G x.1).symm.trans x.2.2)
            have hτ : Classical.choose hex • e₀ = x.1 := Classical.choose_spec hex
            change (Classical.choose hex * σ₀) • e₁ = x.1
            simp [e₁, mul_smul, hτ]
          right_inv := fun h ↦ by
            apply Subtype.ext
            let hmk : Quotient.mk (MulAction.orbitRel G Y.E) (h.1 • e₁) =
                Quotient.mk (MulAction.orbitRel G Y.E) e₀ :=
              (Y.quotientHom_mapE_def G (h.1 • e₁)).symm.trans (fromStab h).2.2
            let hex : ∃ τ : G, τ • e₀ = h.1 • e₁ := Quotient.exact hmk
            have hτ : Classical.choose hex • e₀ = h.1 • e₁ := Classical.choose_spec hex
            change Classical.choose hex * σ₀ = h.1
            have hfree : ((h.1)⁻¹ * Classical.choose hex * σ₀) • e₁ = e₁ := by
              have he₀ : σ₀ • e₁ = e₀ := by simp [e₁]
              calc ((h.1)⁻¹ * Classical.choose hex * σ₀) • e₁
                _ = (h.1)⁻¹ • (Classical.choose hex • (σ₀ • e₁)) := by rw [mul_smul, mul_smul]
                _ = e₁ := by rw [he₀, hτ, inv_smul_smul]
            have hone := ActsFreelyOnDarts.eq_one_of_smul_eq (G := G) hfree
            calc Classical.choose hex * σ₀
              _ = h.1 * ((h.1)⁻¹ * Classical.choose hex * σ₀) := by group
              _ = h.1 := by rw [hone, mul_one] }

@[simp] theorem quotientBranchedCover_ramIdx [Finite G] [ActsFreelyOnDarts G Y] (w : Y.V) :
    (quotientBranchedCover G Y).ramIdx w = Nat.card (MulAction.stabilizer G w) := by
  unfold quotientBranchedCover; rfl

@[simp] theorem quotientBranchedCover_mapV [Finite G] [ActsFreelyOnDarts G Y] (w : Y.V) :
    (quotientBranchedCover G Y).mapV w = Quotient.mk (MulAction.orbitRel G Y.V) w :=
  Y.quotientHom_mapV_def G w

/-- Over a connected finite graph `Y` with a free dart action, the degree `[Y : Y_G]` of
`quotientBranchedCover G Y` equals `|G|`. -/
theorem quotientBranchedCover_degree_eq_card [Finite G] [Finite Y.V] [Finite Y.E]
    [ActsFreelyOnDarts G Y] (hY : Y.Connected) :
    (quotientBranchedCover G Y).degree = Nat.card G := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite Y.V
  obtain ⟨w₀⟩ := (Y.connected_iff.mp hY).1
  have hX : (quotientGraph G Y).Connected := quotientGraph_connected G Y hY
  rw [← (quotientBranchedCover G Y).sum_fiber_ramIdx_eq_degree hX
    (Quotient.mk (MulAction.orbitRel G Y.V) w₀)]
  have hset : (Set.toFinite {w : Y.V | (quotientBranchedCover G Y).mapV w =
        Quotient.mk (MulAction.orbitRel G Y.V) w₀}).toFinset =
      (Set.toFinite (MulAction.orbit G w₀)).toFinset := by
    ext w
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, quotientBranchedCover_mapV,
      MulAction.mem_orbit_iff]
    exact ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩
  rw [hset]
  have hconst : ∀ w ∈ (Set.toFinite (MulAction.orbit G w₀)).toFinset,
      (quotientBranchedCover G Y).ramIdx w = Nat.card (MulAction.stabilizer G w₀) := by
    intro w hw
    obtain ⟨σ, rfl⟩ := MulAction.mem_orbit_iff.mp ((Set.Finite.mem_toFinset _).mp hw)
    rw [quotientBranchedCover_ramIdx]
    exact Nat.card_congr
      { toFun := fun g ↦ ⟨σ⁻¹ * g.1 * σ, by
          change (σ⁻¹ * g.1 * σ) • w₀ = w₀
          have hg : g.1 • (σ • w₀) = σ • w₀ := g.2
          rw [mul_smul, mul_smul, hg, inv_smul_smul]⟩
        invFun := fun g ↦ ⟨σ * g.1 * σ⁻¹, by
          change (σ * g.1 * σ⁻¹) • (σ • w₀) = σ • w₀
          have hg : g.1 • w₀ = w₀ := g.2
          rw [mul_smul, mul_smul, inv_smul_smul, hg]⟩
        left_inv := fun g ↦ Subtype.ext (by dsimp; group)
        right_inv := fun g ↦ Subtype.ext (by dsimp; group) }
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
    Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card,
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G w₀)]
  exact Subgroup.index_mul_card (MulAction.stabilizer G w₀)
end QuotientGraphAPI

/-- Induced action of `G ⧸ H` on `H`-orbits `MulAction.orbitRel.Quotient H T` for any abelian
group `G` acting on `T`. -/
scoped instance instMulActionQuotientOrbit {G : Type*} [CommGroup G] (H : Subgroup G) (T : Type*)
    [MulAction G T] : MulAction (G ⧸ H) (MulAction.orbitRel.Quotient H T) where
  smul := Quotient.map₂' (· • ·) fun σ₁ σ₂ hσ t₁ t₂ ⟨h, hh⟩ ↦ by
    have hmem : σ₁ * σ₂⁻¹ ∈ H := by
      have hinv : (σ₁⁻¹ * σ₂)⁻¹ ∈ H := H.inv_mem (QuotientGroup.leftRel_apply.mp hσ)
      simpa [mul_comm] using hinv
    refine ⟨⟨(σ₁ * σ₂⁻¹) * (h : G), H.mul_mem hmem h.2⟩, ?_⟩
    change ((σ₁ * σ₂⁻¹) * (h : G)) • (σ₂ • t₂) = σ₁ • t₁
    change (h : G) • t₂ = t₁ at hh
    rw [← hh, ← mul_smul, ← mul_smul]
    congr 1
    simp [mul_comm, mul_left_comm]
  one_smul v := by
    induction v using Quotient.inductionOn' with
    | h w => exact congrArg (Quotient.mk _) (one_smul G w)
  mul_smul q₁ q₂ v := by
    induction q₁ using Quotient.inductionOn' with
    | h σ₁ =>
      induction q₂ using Quotient.inductionOn' with
      | h σ₂ =>
        induction v using Quotient.inductionOn' with
        | h w => exact congrArg (Quotient.mk _) (mul_smul σ₁ σ₂ w)

@[scoped simp] theorem quotientOrbit_smul_mk {G : Type*} [CommGroup G] (H : Subgroup G) {T : Type*}
    [MulAction G T] (σ : G) (t : T) :
    (QuotientGroup.mk σ : G ⧸ H) • Quotient.mk (MulAction.orbitRel H T) t =
      Quotient.mk (MulAction.orbitRel H T) (σ • t) := rfl

section SubgroupQuotientAction
variable {G : Type*} [CommGroup G] (H : Subgroup G) (Y : SerreGraph)
  [MulAction G Y.V] [MulAction G Y.E] [IsSerreGraphAction G Y] [ActsWithoutInversion G Y]

/-- Induced action of `G ⧸ H` on the vertices of the quotient graph `H \ Y`. -/
scoped instance instMulActionQuotientGraphV : MulAction (G ⧸ H) (quotientGraph H Y).V :=
  instMulActionQuotientOrbit H Y.V

/-- Induced action of `G ⧸ H` on the darts of the quotient graph `H \ Y`. -/
scoped instance instMulActionQuotientGraphE : MulAction (G ⧸ H) (quotientGraph H Y).E :=
  instMulActionQuotientOrbit H Y.E

scoped instance instIsSerreGraphActionQuotient :
    IsSerreGraphAction (G ⧸ H) (quotientGraph H Y) where
  src_smul q s := by
    induction q using Quotient.inductionOn' with
    | h σ =>
      induction s using Quotient.inductionOn' with
      | h e => exact congrArg (Quotient.mk _) (serre_src_smul σ e)
  rev_smul q s := by
    induction q using Quotient.inductionOn' with
    | h σ =>
      induction s using Quotient.inductionOn' with
      | h e => exact congrArg (Quotient.mk _) (serre_rev_smul σ e)

scoped instance instActsWithoutInversionQuotient :
    ActsWithoutInversion (G ⧸ H) (quotientGraph H Y) where
  no_inversion q s := by
    induction q using Quotient.inductionOn' with
    | h σ =>
      induction s using Quotient.inductionOn' with
      | h e =>
        intro h
        obtain ⟨h₀, hh₀⟩ := Quotient.exact h
        change (h₀ : G) • Y.rev e = σ • e at hh₀
        exact HasNoInversions.no_inversion ((h₀ : G)⁻¹ * σ) e (by
          rw [mul_smul, ← hh₀, inv_smul_smul])

scoped instance instActsFreelyOnDartsQuotient [ActsFreelyOnDarts G Y] :
    ActsFreelyOnDarts (G ⧸ H) (quotientGraph H Y) where
  eq_one_of_smul_eq {q s} he := by
    induction q using Quotient.inductionOn' with
    | h σ =>
      induction s using Quotient.inductionOn' with
      | h e =>
        obtain ⟨h₀, hh₀⟩ := Quotient.exact he
        change (h₀ : G) • e = σ • e at hh₀
        have h1 : ((h₀ : G)⁻¹ * σ) • e = e := by rw [mul_smul, ← hh₀, inv_smul_smul]
        have h2 : (h₀ : G)⁻¹ * σ = 1 := ActsFreelyOnDarts.eq_one_of_smul_eq h1
        have hσ : (h₀ : G) = σ := inv_mul_eq_one.mp h2
        exact (QuotientGroup.eq_one_iff σ).mpr (hσ ▸ h₀.2)
end SubgroupQuotientAction

/-! ### §4.2 Voltage Assignments and Voltage Graphs $X(G, \mathcal{G}, \alpha)$ -/

/-- A voltage assignment on a Serre graph `X` valued in `G`: `α(s̄) = α(s)⁻¹` for every dart
`s ∈ 𝐄_X`, backed by `TauCeti.SerreGraph.IsGainAssignment`. -/
abbrev IsVoltageAssignment (X : SerreGraph) {G : Type*} [Group G] (α : X.E → G) :
    Prop :=
  X.IsGainAssignment α

theorem isVoltageAssignment_iff (X : SerreGraph) {G : Type*} [Group G] (α : X.E → G) :
    IsVoltageAssignment X α ↔ ∀ s : X.E, α (X.rev s) = (α s)⁻¹ :=
  X.isGainAssignment_iff α

/-- Composing a voltage assignment with a group homomorphism yields a voltage assignment. -/
theorem IsVoltageAssignment.comp {X : SerreGraph} {G Γ : Type*} [Group G] [Group Γ]
    {α : X.E → G} (hα : IsVoltageAssignment X α) (π : G →* Γ) :
    IsVoltageAssignment X (π ∘ α) :=
  hα.comp_monoidHom π

/-- Vertex carrier `⨆_{v ∈ V_X} G / G_v` of a voltage graph `X(G, 𝒢, α)`. -/
structure VoltageVertex (X : SerreGraph) {G : Type*} [Group G] (𝒢 : X.V → Subgroup G) where
  /-- Underlying base vertex `v ∈ V_X`. -/
  base : X.V
  /-- Coset `σ G_v ∈ G / G_v`. -/
  coset : G ⧸ 𝒢 base

/-- Canonical equivalence between `VoltageVertex X 𝒢` and `Σ v : X.V, G ⧸ 𝒢 v`. -/
@[expose] def voltageVertexEquivSigma (X : SerreGraph) {G : Type*} [Group G]
    (𝒢 : X.V → Subgroup G) : VoltageVertex X 𝒢 ≃ Σ v : X.V, G ⧸ 𝒢 v where
  toFun w := ⟨w.base, w.coset⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv w := by cases w; rfl
  right_inv p := by cases p; rfl

scoped instance instFiniteVoltageVertex {X : SerreGraph} {G : Type*} [Group G]
    {𝒢 : X.V → Subgroup G} [Finite X.V] [Finite G] : Finite (VoltageVertex X 𝒢) :=
  Finite.of_equiv _ (voltageVertexEquivSigma X 𝒢).symm

/-- `Fintype` instance on `VoltageVertex X 𝒢`. -/
scoped instance instFintypeVoltageVertex {X : SerreGraph} {G : Type*} [Group G]
    {𝒢 : X.V → Subgroup G} [Fintype X.V] [Fintype G] [∀ v, DecidablePred (· ∈ 𝒢 v)] :
    Fintype (VoltageVertex X 𝒢) :=
  Fintype.ofEquiv _ (voltageVertexEquivSigma X 𝒢).symm

/-- Decidable equality on `VoltageVertex X 𝒢`. -/
scoped instance instDecidableEqVoltageVertex {X : SerreGraph} {G : Type*} [Group G]
    {𝒢 : X.V → Subgroup G} [DecidableEq X.V] [∀ v, DecidableEq (G ⧸ 𝒢 v)] :
    DecidableEq (VoltageVertex X 𝒢) :=
  (voltageVertexEquivSigma X 𝒢).decidableEq

/-- Left `G`-action on `VoltageVertex X 𝒢` via `τ • ⟨v, c⟩ = ⟨v, τ • c⟩`. -/
scoped instance instMulActionVoltageVertex {X : SerreGraph} {G : Type*} [Group G]
    {𝒢 : X.V → Subgroup G} : MulAction G (VoltageVertex X 𝒢) where
  smul τ w := ⟨w.base, τ • w.coset⟩
  one_smul := fun ⟨v, c⟩ ↦ congrArg (VoltageVertex.mk v) (one_smul G c)
  mul_smul := fun τ₁ τ₂ ⟨v, c⟩ ↦ congrArg (VoltageVertex.mk v) (mul_smul τ₁ τ₂ c)

@[simp] theorem voltageVertex_smul {X : SerreGraph} {G : Type*} [Group G]
    {𝒢 : X.V → Subgroup G} (τ : G) (v : X.V) (c : G ⧸ 𝒢 v) :
    τ • (⟨v, c⟩ : VoltageVertex X 𝒢) = ⟨v, τ • c⟩ := rfl

/-- Directed edge carrier `𝐄_X × G` of a voltage graph `X(G, 𝒢, α)`. -/
@[ext] structure VoltageDart (X : SerreGraph) (G : Type*) where
  /-- Underlying base directed edge `s ∈ 𝐄_X`. -/
  edge : X.E
  /-- Group label `σ ∈ G`. -/
  label : G

/-- Canonical equivalence between `VoltageDart X G` and `X.E × G`. -/
@[expose] def voltageDartEquivProd (X : SerreGraph) (G : Type*) :
    VoltageDart X G ≃ X.E × G where
  toFun p := (p.edge, p.label)
  invFun p := ⟨p.1, p.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

/-- Decidable equality on `VoltageDart X G`. -/
scoped instance instDecidableEqVoltageDart {X : SerreGraph} {G : Type*} [DecidableEq X.E]
    [DecidableEq G] : DecidableEq (VoltageDart X G) :=
  (voltageDartEquivProd X G).decidableEq

scoped instance instFiniteVoltageDart {X : SerreGraph} {G : Type*} [Finite X.E] [Finite G] :
    Finite (VoltageDart X G) :=
  Finite.of_equiv _ (voltageDartEquivProd X G).symm

/-- `Fintype` instance on `VoltageDart X G`. -/
scoped instance instFintypeVoltageDart {X : SerreGraph} {G : Type*} [Fintype X.E] [Fintype G] :
    Fintype (VoltageDart X G) :=
  Fintype.ofEquiv _ (voltageDartEquivProd X G).symm

/-- Left `G`-action on `VoltageDart X G` via `τ • ⟨s, σ⟩ = ⟨s, τ * σ⟩`. -/
scoped instance instMulActionVoltageDart {X : SerreGraph} {G : Type*} [Group G] :
    MulAction G (VoltageDart X G) where
  smul τ p := ⟨p.edge, τ * p.label⟩
  one_smul p := VoltageDart.ext rfl (one_mul p.label)
  mul_smul τ₁ τ₂ p := VoltageDart.ext rfl (mul_assoc τ₁ τ₂ p.label)

@[simp] theorem voltageDart_smul {X : SerreGraph} {G : Type*} [Group G]
    (τ : G) (s : X.E) (σ : G) :
    τ • (⟨s, σ⟩ : VoltageDart X G) = ⟨s, τ * σ⟩ := rfl

/-- The voltage Serre graph `Y = X(G, 𝒢, α)` associated to a base graph `X`, vertex subgroup
assignment `𝒢 : V_X → Subgroup G`, and voltage assignment `α : 𝐄_X → G`. -/
@[expose] def voltageGraph (X : SerreGraph) {G : Type*} [Group G] (𝒢 : X.V → Subgroup G)
    (α : X.E → G) (hα : IsVoltageAssignment X α) : SerreGraph where
  V := VoltageVertex X 𝒢
  E := VoltageDart X G
  src p := ⟨X.src p.edge, QuotientGroup.mk p.label⟩
  rev p := ⟨X.rev p.edge, p.label * α p.edge⟩
  rev_rev p := VoltageDart.ext (X.rev_rev p.edge) (by
    dsimp; rw [(isVoltageAssignment_iff X α).mp hα p.edge, mul_inv_cancel_right])
  rev_ne p h := X.rev_ne p.edge (congrArg VoltageDart.edge h)

section VoltageGraphAPI
variable (X : SerreGraph) {G : Type*} [Group G] (𝒢 : X.V → Subgroup G)
  (α : X.E → G) (hα : IsVoltageAssignment X α)

@[simp] theorem voltageGraph_src (s : X.E) (σ : G) :
    (voltageGraph X 𝒢 α hα).src ⟨s, σ⟩ = ⟨X.src s, QuotientGroup.mk σ⟩ := rfl

@[simp] theorem voltageGraph_rev (s : X.E) (σ : G) :
    (voltageGraph X 𝒢 α hα).rev ⟨s, σ⟩ = ⟨X.rev s, σ * α s⟩ := rfl

@[simp] theorem voltageGraph_tgt (s : X.E) (σ : G) :
    (voltageGraph X 𝒢 α hα).tgt ⟨s, σ⟩ = ⟨X.tgt s, QuotientGroup.mk (σ * α s)⟩ := rfl

/-- Left `G`-action on vertices of `voltageGraph X 𝒢 α hα`. -/
scoped instance instMulActionVoltageGraphV : MulAction G (voltageGraph X 𝒢 α hα).V :=
  instMulActionVoltageVertex

/-- Left `G`-action on darts of `voltageGraph X 𝒢 α hα`. -/
scoped instance instMulActionVoltageGraphE : MulAction G (voltageGraph X 𝒢 α hα).E :=
  instMulActionVoltageDart

scoped instance instIsSerreGraphActionVoltage :
    IsSerreGraphAction G (voltageGraph X 𝒢 α hα) where
  src_smul _ _ := rfl
  rev_smul τ p := VoltageDart.ext rfl (mul_assoc τ p.label (α p.edge))

scoped instance instActsWithoutInversionVoltage :
    ActsWithoutInversion G (voltageGraph X 𝒢 α hα) where
  no_inversion _ p h := X.rev_ne p.edge (congrArg VoltageDart.edge h).symm

scoped instance instActsFreelyOnDartsVoltage :
    ActsFreelyOnDarts G (voltageGraph X 𝒢 α hα) where
  eq_one_of_smul_eq {_ p} h :=
    mul_right_cancel ((congrArg VoltageDart.label h).trans (one_mul p.label).symm)

/-- When `G` is abelian, the stabilizer of any vertex `⟨v, c⟩` of `X(G, 𝒢, α)` is `𝒢 v`. -/
@[simp] theorem stabilizer_voltageGraph_vertex {G : Type*} [CommGroup G]
    (X : SerreGraph) (𝒢 : X.V → Subgroup G) (v : X.V) (c : G ⧸ 𝒢 v) :
    MulAction.stabilizer G (⟨v, c⟩ : VoltageVertex X 𝒢) = 𝒢 v := by
  induction c using Quotient.inductionOn' with
  | h σ =>
    ext τ
    rw [MulAction.mem_stabilizer_iff]
    change (⟨v, QuotientGroup.mk (τ * σ)⟩ : VoltageVertex X 𝒢) = ⟨v, QuotientGroup.mk σ⟩ ↔
      τ ∈ 𝒢 v
    simp only [VoltageVertex.mk.injEq, heq_eq_eq, true_and, QuotientGroup.eq]
    have hgrp : (τ * σ)⁻¹ * σ = τ⁻¹ := by
      rw [mul_comm τ σ, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    rw [hgrp, Subgroup.inv_mem_iff]

/-- Natural branched cover `X(G, 𝒢, α) → X` for a finite abelian group `G`. -/
def voltageBranchedCover {G : Type*} [CommGroup G] [Finite G]
    (X : SerreGraph) (𝒢 : X.V → Subgroup G) (α : X.E → G) (hα : IsVoltageAssignment X α) :
    BranchedCover (voltageGraph X 𝒢 α hα) X where
  mapV w := w.base
  mapE p := p.edge
  map_src _ := rfl
  map_rev _ := rfl
  ramIdx w := Nat.card (𝒢 w.base)
  ramIdx_pos _ := Nat.card_pos
  card_dart_fiber w s hs := by
    rcases w with ⟨v, c⟩
    dsimp at hs; subst hs
    induction c using Quotient.inductionOn' with
    | h σ₀ =>
      refine Nat.card_congr
        { toFun := fun e ↦ ⟨σ₀⁻¹ * e.1.label, by
            rcases e with ⟨⟨s', σ⟩, ⟨hsrc, hs'⟩⟩
            dsimp at hs'; subst hs'
            have hmk : (QuotientGroup.mk σ : G ⧸ 𝒢 (X.src s')) = QuotientGroup.mk σ₀ :=
              eq_of_heq (VoltageVertex.mk.inj hsrc).2
            exact QuotientGroup.eq.mp hmk.symm⟩
          invFun := fun h ↦ ⟨⟨s, σ₀ * h.1⟩, ⟨by
            dsimp; congr 1
            exact QuotientGroup.eq.mpr (by
              rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, Subgroup.inv_mem_iff]
              exact h.2), rfl⟩⟩
          left_inv := fun e ↦ by
            rcases e with ⟨⟨s', σ⟩, ⟨hsrc, rfl⟩⟩
            apply Subtype.ext
            exact VoltageDart.ext rfl (by dsimp; group)
          right_inv := fun h ↦ Subtype.ext (by dsimp; group) }

@[simp] theorem voltageBranchedCover_mapV {G : Type*} [CommGroup G] [Finite G]
    (X : SerreGraph) (𝒢 : X.V → Subgroup G) (α : X.E → G) (hα : IsVoltageAssignment X α)
    (w : (voltageGraph X 𝒢 α hα).V) :
    (voltageBranchedCover X 𝒢 α hα).mapV w = w.base := by
  unfold voltageBranchedCover; rfl

@[simp] theorem voltageBranchedCover_ramIdx {G : Type*} [CommGroup G] [Finite G]
    (X : SerreGraph) (𝒢 : X.V → Subgroup G) (α : X.E → G) (hα : IsVoltageAssignment X α)
    (w : (voltageGraph X 𝒢 α hα).V) :
    (voltageBranchedCover X 𝒢 α hα).ramIdx w = Nat.card (𝒢 w.base) := by
  unfold voltageBranchedCover; rfl
end VoltageGraphAPI

/-- `Γ`-equivariant isomorphism of Serre graphs equipped with `Γ`-actions. -/
@[ext] structure EquivariantGraphIso (Γ : Type*) [Monoid Γ] (Y Z : SerreGraph)
    [MulAction Γ Y.V] [MulAction Γ Y.E] [MulAction Γ Z.V] [MulAction Γ Z.E]
    extends Y.Iso Z where
  /-- Vertex bijection is `Γ`-equivariant. -/
  smul_V : ∀ (γ : Γ) (v : Y.V), equivV (γ • v) = γ • equivV v
  /-- Dart bijection is `Γ`-equivariant. -/
  smul_E : ∀ (γ : Γ) (e : Y.E), equivE (γ • e) = γ • equivE e

/-- Equation `(4.1)`: for `H ≤ G` and `Γ = G ⧸ H`, the quotient graph
`Y_H` of `Y = X(G, 𝒢, α)` is `Γ`-equivariantly isomorphic to `X(Γ, π_H(𝒢), π_H ∘ α)`. -/
def quotientVoltageGraphIso (X : SerreGraph) {G : Type*} [CommGroup G] (𝒢 : X.V → Subgroup G)
    (α : X.E → G) (hα : IsVoltageAssignment X α) (H : Subgroup G) :
    EquivariantGraphIso (G ⧸ H) (quotientGraph H (voltageGraph X 𝒢 α hα))
      (voltageGraph X (fun v ↦ (𝒢 v).map (QuotientGroup.mk' H))
        (QuotientGroup.mk' H ∘ α) (hα.comp (QuotientGroup.mk' H))) where
  equivV :=
    { toFun := fun x ↦ Quotient.liftOn' x
        (fun w : VoltageVertex X 𝒢 ↦
          (⟨w.base, Quotient.liftOn' w.coset
            (fun σ ↦ (QuotientGroup.mk (QuotientGroup.mk' H σ) :
              (G ⧸ H) ⧸ (𝒢 w.base).map (QuotientGroup.mk' H)))
            fun σ₁ σ₂ h12 ↦ QuotientGroup.eq.mpr
              ⟨σ₁⁻¹ * σ₂, QuotientGroup.leftRel_apply.mp h12, map_mul _ _ _⟩⟩ :
            VoltageVertex X (fun v ↦ (𝒢 v).map (QuotientGroup.mk' H))))
        fun w₁ w₂ ⟨h, hh⟩ ↦ by
          rcases w₁ with ⟨v₁, c₁⟩; rcases w₂ with ⟨v₂, c₂⟩
          change (⟨v₂, (h : G) • c₂⟩ : VoltageVertex X 𝒢) = ⟨v₁, c₁⟩ at hh
          have hv : v₂ = v₁ := (VoltageVertex.mk.inj hh).1
          subst hv
          have hc : (h : G) • c₂ = c₁ := eq_of_heq (VoltageVertex.mk.inj hh).2
          subst hc
          induction c₂ using Quotient.inductionOn' with
          | h σ =>
            dsimp only
            congr 1
            apply QuotientGroup.eq.mpr
            refine ⟨1, (𝒢 v₂).one_mem, ?_⟩
            rw [map_one]
            have hh1 : (QuotientGroup.mk (h : G) : G ⧸ H) = 1 :=
              (QuotientGroup.eq_one_iff (h : G)).mpr h.2
            have hmk : QuotientGroup.mk' H ((h : G) • σ) = QuotientGroup.mk' H σ := by
              change QuotientGroup.mk' H ((h : G) * σ) = QuotientGroup.mk' H σ
              rw [map_mul, QuotientGroup.mk'_apply, hh1, one_mul]
            rw [hmk, inv_mul_cancel]
      invFun := fun z ↦
        Quotient.liftOn' z.coset (fun q : G ⧸ H ↦
          Quotient.liftOn' q (fun σ : G ↦
            (Quotient.mk (MulAction.orbitRel H (voltageGraph X 𝒢 α hα).V)
              (⟨z.base, QuotientGroup.mk σ⟩ : VoltageVertex X 𝒢)))
            fun σ₁ σ₂ h12 ↦ Quotient.sound
              ⟨⟨σ₁ * σ₂⁻¹, by
                have hinv : (σ₁⁻¹ * σ₂)⁻¹ ∈ H :=
                  H.inv_mem (QuotientGroup.leftRel_apply.mp h12)
                simpa [mul_comm] using hinv⟩, by
                change (⟨z.base, QuotientGroup.mk ((σ₁ * σ₂⁻¹) * σ₂)⟩ :
                  VoltageVertex X 𝒢) = ⟨z.base, QuotientGroup.mk σ₁⟩
                congr 1; congr 1; group⟩)
          fun q₁ q₂ hq ↦ by
            induction q₁ using Quotient.inductionOn' with
            | h σ₁ =>
              induction q₂ using Quotient.inductionOn' with
              | h σ₂ =>
                have hmem : (QuotientGroup.mk' H σ₁)⁻¹ * QuotientGroup.mk' H σ₂ ∈
                    (𝒢 z.base).map (QuotientGroup.mk' H) := QuotientGroup.leftRel_apply.mp hq
                obtain ⟨g₀, hg₀, heq⟩ := hmem
                have hrel : QuotientGroup.mk' H (σ₁ * g₀ * σ₂⁻¹) = 1 := by
                  calc QuotientGroup.mk' H (σ₁ * g₀ * σ₂⁻¹)
                    _ = QuotientGroup.mk' H σ₁ * QuotientGroup.mk' H g₀ *
                        (QuotientGroup.mk' H σ₂)⁻¹ := by simp [map_mul]
                    _ = 1 := by rw [heq]; group
                have hh : σ₁ * g₀ * σ₂⁻¹ ∈ H := (QuotientGroup.eq_one_iff _).mp hrel
                exact Quotient.sound ⟨⟨σ₁ * g₀ * σ₂⁻¹, hh⟩, by
                  change (⟨z.base, QuotientGroup.mk ((σ₁ * g₀ * σ₂⁻¹) * σ₂)⟩ :
                    VoltageVertex X 𝒢) = ⟨z.base, QuotientGroup.mk σ₁⟩
                  congr 1; apply QuotientGroup.eq.mpr
                  have : (σ₁ * g₀ * σ₂⁻¹ * σ₂)⁻¹ * σ₁ = g₀⁻¹ := by group
                  rw [this]; exact (𝒢 z.base).inv_mem hg₀⟩
      left_inv := fun x ↦ by
        induction x using Quotient.inductionOn' with
        | h w =>
          rcases w with ⟨v, c⟩
          induction c using Quotient.inductionOn' with
          | h σ => rfl
      right_inv := fun z ↦ by
        rcases z with ⟨v, c⟩
        induction c using Quotient.inductionOn' with
        | h q =>
          induction q using Quotient.inductionOn' with
          | h σ => rfl }
  equivE :=
    { toFun := fun x ↦ Quotient.liftOn' x
        (fun p : VoltageDart X G ↦ (⟨p.edge, QuotientGroup.mk' H p.label⟩ :
          VoltageDart X (G ⧸ H)))
        fun p₁ p₂ ⟨h, hh⟩ ↦ by
          rcases p₁ with ⟨s₁, σ₁⟩; rcases p₂ with ⟨s₂, σ₂⟩
          change (⟨s₂, (h : G) * σ₂⟩ : VoltageDart X G) = ⟨s₁, σ₁⟩ at hh
          have hs : s₂ = s₁ := (VoltageDart.mk.inj hh).1
          have hσ : (h : G) * σ₂ = σ₁ := (VoltageDart.mk.inj hh).2
          subst hs hσ
          refine VoltageDart.ext rfl ?_
          have hh1 : (QuotientGroup.mk (h : G) : G ⧸ H) = 1 :=
            (QuotientGroup.eq_one_iff (h : G)).mpr h.2
          change QuotientGroup.mk' H ((h : G) * σ₂) = QuotientGroup.mk' H σ₂
          rw [map_mul, QuotientGroup.mk'_apply, hh1, one_mul]
      invFun := fun p ↦ Quotient.liftOn' p.label
        (fun σ : G ↦ Quotient.mk (MulAction.orbitRel H (voltageGraph X 𝒢 α hα).E)
          (⟨p.edge, σ⟩ : VoltageDart X G))
        fun σ₁ σ₂ h12 ↦ Quotient.sound
          ⟨⟨σ₁ * σ₂⁻¹, by
            have hinv : (σ₁⁻¹ * σ₂)⁻¹ ∈ H :=
              H.inv_mem (QuotientGroup.leftRel_apply.mp h12)
            simpa [mul_comm] using hinv⟩,
            VoltageDart.ext rfl (by
              change (σ₁ * σ₂⁻¹) * σ₂ = σ₁
              group)⟩
      left_inv := fun x ↦ by
        induction x using Quotient.inductionOn' with
        | h p => rcases p with ⟨_, _⟩; rfl
      right_inv := fun p ↦ by
        rcases p with ⟨s, q⟩
        induction q using Quotient.inductionOn' with
        | h σ => rfl }
  map_src x := by
    induction x using Quotient.inductionOn' with
    | h p => rcases p with ⟨_, _⟩; rfl
  map_rev x := by
    induction x using Quotient.inductionOn' with
    | h p =>
      rcases p with ⟨s, σ⟩
      exact VoltageDart.ext rfl (map_mul (QuotientGroup.mk' H) σ (α s))
  smul_V q x := by
    induction q using Quotient.inductionOn' with
    | h τ =>
      induction x using Quotient.inductionOn' with
      | h w =>
        rcases w with ⟨v, c⟩
        induction c using Quotient.inductionOn' with
        | h σ =>
          dsimp
          congr 1
  smul_E q x := by
    induction q using Quotient.inductionOn' with
    | h τ =>
      induction x using Quotient.inductionOn' with
      | h p =>
        rcases p with ⟨s, σ⟩
        exact VoltageDart.ext rfl (map_mul (QuotientGroup.mk' H) τ σ)

/-- Full quotient identification `Y_G ≃ X` for `Y = X(G, 𝒢, α)`. -/
def quotientTopVoltageGraphIso (X : SerreGraph) {G : Type*} [CommGroup G]
    (𝒢 : X.V → Subgroup G) (α : X.E → G) (hα : IsVoltageAssignment X α) :
    (quotientGraph G (voltageGraph X 𝒢 α hα)).Iso X where
  equivV :=
    { toFun := fun x ↦ Quotient.liftOn' x (fun w : VoltageVertex X 𝒢 ↦ w.base)
        fun _ _ ⟨_, hh⟩ ↦ (VoltageVertex.mk.inj hh).1.symm
      invFun := fun v ↦ Quotient.mk (MulAction.orbitRel G (voltageGraph X 𝒢 α hα).V)
        (VoltageVertex.mk v 1)
      left_inv := fun x ↦ by
        induction x using Quotient.inductionOn' with
        | h w =>
          rcases w with ⟨v, c⟩
          induction c using Quotient.inductionOn' with
          | h σ =>
            exact Quotient.sound ⟨σ⁻¹, by
              change VoltageVertex.mk v (QuotientGroup.mk (σ⁻¹ * σ)) = VoltageVertex.mk v 1
              congr 1
              rw [inv_mul_cancel]; rfl⟩
      right_inv := fun _ ↦ rfl }
  equivE :=
    { toFun := fun x ↦ Quotient.liftOn' x (fun p : VoltageDart X G ↦ p.edge)
        fun _ _ ⟨_, hh⟩ ↦ (VoltageDart.mk.inj hh).1.symm
      invFun := fun s ↦ Quotient.mk (MulAction.orbitRel G (voltageGraph X 𝒢 α hα).E)
        (VoltageDart.mk s 1)
      left_inv := fun x ↦ by
        induction x using Quotient.inductionOn' with
        | h p =>
          rcases p with ⟨s, σ⟩
          exact Quotient.sound ⟨σ⁻¹, VoltageDart.ext rfl (inv_mul_cancel σ)⟩
      right_inv := fun _ ↦ rfl }
  map_src x := by
    induction x using Quotient.inductionOn' with
    | h p => rfl
  map_rev x := by
    induction x using Quotient.inductionOn' with
    | h p => rfl

end
end Papers.arxiv_2508_07373
