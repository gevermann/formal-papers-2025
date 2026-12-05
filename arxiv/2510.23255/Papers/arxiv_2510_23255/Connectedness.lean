module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakajima, Takayuki Watanabe, "On the
   topology of the limit sets of non-autonomous iterated function systems", arXiv:2510.23255,
   https://arxiv.org/abs/2510.23255v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.OrientedCohomology
public import PaperLib.Topology.Connected.HahnMazurkiewicz
public import Papers.arxiv_2510_23255.Basic

/-!
# Simplicial Components, Total Disconnectedness, Hata's Criterion, and Local Connectedness

Section 4 of `arXiv:2510.23255v2`: nerve connected components, simplex and
component surjectivity of $\phi_{j,k} : \mathcal{N}_{j,k+1} \to \mathcal{N}_{j,k}$, the bijection
$\mathrm{Con}(J) \simeq \varprojlim_k \mathrm{Con}(\mathcal{N}_{0,k})$, component diameter decay
and total disconnectedness, the non-autonomous Hata connectedness criterion, star-piece
neighborhood bases, local connectedness from infinitely many connected shifted limit sets, and the
autonomous Hata corollary (`rem:ConnectedButNotPathConnected`), formalized under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2510_23255.NonautonomousIFS.nerveProj_surjective_simplices`,
  `Papers.arxiv_2510_23255.NonautonomousIFS.nerveComponentsProj_surjective`: simplex-lifting
  (`lem:simplicialSurjective`) and component surjectivity (`lem:ComponentsSurjective`).
- `Papers.arxiv_2510_23255.TopologicalComponents`,
  `Papers.arxiv_2510_23255.PathConnectedComponents`: $\mathrm{Con}(Y)$ and $\mathrm{pCon}(Y)$
  (`def:componentTop`).
- `Papers.arxiv_2510_23255.NonautonomousIFS.connectedComponentsEquivNerveInverseLimit`,
  `Papers.arxiv_2510_23255.NonautonomousIFS.component_subset_nerveComponentPiece`: explicit
  bijection $\mathrm{Con}(J) \simeq \varprojlim_k \mathrm{Con}(\mathcal{N}_{0,k})$
  (`th:ConToInverselimit`).
- `Papers.arxiv_2510_23255.NonautonomousIFS.diam_componentCarrier_le`,
  `Papers.arxiv_2510_23255.NonautonomousIFS.diam_component_eq_zero_of_tendsto`: per-component
  stagewise diameter bound and vanishing (`th:D`).
- `Papers.arxiv_2510_23255.NonautonomousIFS.isTotallyDisconnected_limitSet_of_tendsto`: intrinsic
  sufficient condition for total disconnectedness (`cor:totDisc`, `res:totDisc`).
- `Papers.arxiv_2510_23255.NonautonomousIFS.isConnected_limitSet_iff_nerveComplex`,
  `Papers.arxiv_2510_23255.NonautonomousIFS.isConnected_limitSet_iff_overlapChain`:
  non-autonomous Hata theorem (`cor:Hata`, `res:Hata`).
- `Papers.arxiv_2510_23255.hasBasis_nhds_relStarPiece` /
  `locallyConnectedSpace_limitSet_of_infinite_connected` (`loccon1`, `prop:localConn`) and
  `autonomous_attractor_locallyConnected_and_pathConnected_of_isConnected`
  (`rem:ConnectedButNotPathConnected`).

## Source correspondence

- `arXivVer2.tex` (`arXiv:2510.23255v2`):
  - `\label{res:totDisc}` (`L296–304`), `\label{res:Hata}` (`L306–313`),
    `\label{rem:ConnectedButNotPathConnected}` (`L315–317`).
  - `\label{def:component}` (`L829–838`), `\label{lem:compIsMapedToComp}` (`L850–859`, paired with
    `PreAbstractSimplicialComplex.SimplicialMap.map_edgePathRel`).
  - `\label{lem:simplicialSurjective}` (`L863–878`),
    `\label{lem:ComponentsSurjective}` (`L881–892`),
    `\label{def:componentTop}` (`L894–897`), `\label{th:ConToInverselimit}` (`L903–959`),
    `\label{th:D}` (`L964–979`), `\label{cor:totDisc}` (`L981–983`),
    `\label{cor:Hata}` (`L987–995`), `\label{loccon1}` (`L1266–1276`),
    `\label{prop:localConn}` (`L1278–1290`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_23255

open Filter Topology PreAbstractSimplicialComplex
open scoped NNReal

universe u v

/-! ### 1. Topological component types (`def:componentTop`) and nerve component API -/

/-- Set $\mathrm{Con}(Y)$ of connected components of a topological space `Y` (`def:componentTop`).
-/
abbrev TopologicalComponents (Y : Type u) [TopologicalSpace Y] : Type u :=
  ConnectedComponents Y

/-- Set $\mathrm{pCon}(Y)$ of path-connected components of a topological space `Y`
(`def:componentTop`). -/
abbrev PathConnectedComponents (Y : Type u) [TopologicalSpace Y] : Type u :=
  Quot (Joined : Y → Y → Prop)

/-- Quotient map from `Y` to `PathConnectedComponents Y`. -/
abbrev PathConnectedComponents.mk {Y : Type u} [TopologicalSpace Y] (y : Y) :
    PathConnectedComponents Y :=
  Quot.mk Joined y

@[simp] theorem PathConnectedComponents.mk_eq_iff {Y : Type u} [TopologicalSpace Y] {x y : Y} :
    PathConnectedComponents.mk x = PathConnectedComponents.mk y ↔ Joined x y := by
  have heqv : Equivalence (Joined : Y → Y → Prop) :=
    ⟨Joined.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  exact ⟨fun h ↦ heqv.eqvGen_iff.mp (Quot.eqvGen_exact h),
    fun h ↦ Quot.eqvGen_sound (heqv.eqvGen_iff.mpr h)⟩

section NerveComponents

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable {I : ℕ → Type v} (Φ : NonautonomousIFS X I)

/-- Active vertex constructor in $\mathcal{N}_{j, k}$ from `v : StageWord I j k`. -/
def NonautonomousIFS.nerveVertex [∀ r, Nonempty (I r)] (j k : ℕ) (v : StageWord I j k) :
    (Φ.nerveComplex j k).toPreAbstractSimplicialComplex.vertices :=
  ⟨v, (Φ.nerveComplex j k).singleton_mem v⟩

theorem NonautonomousIFS.nerveVertex_def [∀ r, Nonempty (I r)] (j k : ℕ) (v : StageWord I j k) :
    Φ.nerveVertex j k v = ⟨v, (Φ.nerveComplex j k).singleton_mem v⟩ := by
  rfl

/-- Set $\mathrm{Con}(\mathcal{N}_{j, k})$ of edge-path connected components of $\mathcal{N}_{j,k}$
(`def:component`). -/
abbrev NonautonomousIFS.NerveComponents [∀ r, Nonempty (I r)] (j k : ℕ) : Type v :=
  (Φ.nerveComplex j k).toPreAbstractSimplicialComplex.SimplicialComponents

/-- Component class $[v] \in \mathrm{Con}(\mathcal{N}_{j, k})$ of `v : StageWord I j k`. -/
def NonautonomousIFS.nerveComponentOf [∀ r, Nonempty (I r)] (j k : ℕ) (v : StageWord I j k) :
    Φ.NerveComponents j k :=
  Quot.mk _ (Φ.nerveVertex j k v)

theorem NonautonomousIFS.nerveComponentOf_def [∀ r, Nonempty (I r)] (j k : ℕ)
    (v : StageWord I j k) :
    Φ.nerveComponentOf j k v = Quot.mk _ (Φ.nerveVertex j k v) := by
  rfl

@[simp] theorem NonautonomousIFS.quot_mk_eq_nerveComponentOf [∀ r, Nonempty (I r)] (j k : ℕ)
    (u : (Φ.nerveComplex j k).toPreAbstractSimplicialComplex.vertices) :
    (Quot.mk _ u : Φ.NerveComponents j k) = Φ.nerveComponentOf j k u.1 := by
  rfl

/-- Vertex set $V(\mathcal{C}) \subseteq V(\mathcal{N}_{j, k})$ of a component
`c : Φ.NerveComponents j k` (`def:component`). -/
def NonautonomousIFS.nerveComponentVertices [∀ r, Nonempty (I r)] (j k : ℕ)
    (c : Φ.NerveComponents j k) : Set (StageWord I j k) :=
  {v : StageWord I j k | Φ.nerveComponentOf j k v = c}

@[simp] theorem NonautonomousIFS.mem_nerveComponentVertices_iff [∀ r, Nonempty (I r)] {j k : ℕ}
    {c : Φ.NerveComponents j k} {v : StageWord I j k} :
    v ∈ Φ.nerveComponentVertices j k c ↔ Φ.nerveComponentOf j k v = c :=
  Iff.rfl

theorem NonautonomousIFS.nerveComponentVertices_eq_componentSubcomplex [∀ r, Nonempty (I r)]
    (j k : ℕ) (c : Φ.NerveComponents j k) :
    Φ.nerveComponentVertices j k c =
      ((Φ.nerveComplex j k).toPreAbstractSimplicialComplex.componentSubcomplex c).vertices := by
  ext v
  rw [mem_vertices_componentSubcomplex]
  exact ⟨fun h ↦ ⟨(Φ.nerveComplex j k).singleton_mem v, h⟩, fun ⟨_, h⟩ ↦ h⟩

theorem NonautonomousIFS.nerveComponentVertices_nonempty [∀ r, Nonempty (I r)] (j k : ℕ)
    (c : Φ.NerveComponents j k) : (Φ.nerveComponentVertices j k c).Nonempty := by
  rcases Quot.exists_rep c with ⟨u, rfl⟩
  exact ⟨u.1, rfl⟩

/-- Union $\bigcup_{v \in V(\mathcal{C})} f_v(J_k) \subseteq X$ of pieces in component `c`. -/
def NonautonomousIFS.nerveComponentPiece [∀ r, Nonempty (I r)] (j k : ℕ)
    (c : Φ.NerveComponents j k) : Set X :=
  ⋃ v ∈ Φ.nerveComponentVertices j k c, Φ.stagePiece j k v

theorem NonautonomousIFS.nerveComponentPiece_nonempty [∀ r, Nonempty (I r)] (j k : ℕ)
    (c : Φ.NerveComponents j k) : (Φ.nerveComponentPiece j k c).Nonempty := by
  obtain ⟨v, hv⟩ := Φ.nerveComponentVertices_nonempty j k c
  obtain ⟨x, hx⟩ := Φ.stagePiece_nonempty j k v
  exact ⟨x, Set.mem_biUnion hv hx⟩

theorem NonautonomousIFS.isClosed_nerveComponentPiece [∀ r, Finite (I r)] [∀ r, Nonempty (I r)]
    (j k : ℕ) (c : Φ.NerveComponents j k) : IsClosed (Φ.nerveComponentPiece j k c) := by
  have hfin : (Φ.nerveComponentVertices j k c).Finite :=
    (Set.toFinite (Set.univ : Set (StageWord I j k))).subset (Set.subset_univ _)
  exact hfin.isClosed_biUnion fun v _ ↦ Φ.isClosed_stagePiece j k v

theorem NonautonomousIFS.disjoint_nerveComponentPiece [∀ r, Nonempty (I r)] {j k : ℕ}
    {c₁ c₂ : Φ.NerveComponents j k} (hne : c₁ ≠ c₂) :
    Disjoint (Φ.nerveComponentPiece j k c₁) (Φ.nerveComponentPiece j k c₂) := by
  classical
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨v₁, hv₁, hxv₁⟩ := Set.mem_iUnion₂.mp hx₁
  obtain ⟨v₂, hv₂, hxv₂⟩ := Set.mem_iUnion₂.mp hx₂
  have hpair : ({v₁, v₂} : Finset _) ∈ Φ.nerveComplex j k :=
    (Φ.pair_mem_nerveComplex_iff).mpr ⟨x, hxv₁, hxv₂⟩
  have hsame : Φ.nerveComponentOf j k v₁ = Φ.nerveComponentOf j k v₂ :=
    component_eq_of_mem_face hpair (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact hne (hv₁.symm.trans (hsame.trans hv₂))

/-! ### 2. Simplex lifting (`lem:simplicialSurjective`) and component surjectivity -/

/-- **Lemma 4.3 (`lem:simplicialSurjective`)**: for every $j \le k$ and every simplex
$\sigma \in \mathcal{N}_{j,k}$, there exists a simplex $\sigma' \in \mathcal{N}_{j,k+1}$ of the
same cardinality (`dim σ' = dim σ`) with $\phi_{j,k}(\sigma') = \sigma$. -/
theorem NonautonomousIFS.nerveProj_surjective_simplices [∀ r, Nonempty (I r)]
    [∀ r, DecidableEq (I r)] {j k : ℕ} (hjk : j ≤ k)
    {σ : Finset (StageWord I j k)} (hσ : σ ∈ Φ.nerveComplex j k) :
    ∃ σ' ∈ Φ.nerveComplex j (k + 1),
      σ'.card = σ.card ∧ σ'.image (Φ.nerveProj hjk) = σ := by
  rcases Φ.mem_nerveComplex_iff.mp hσ with ⟨hσ_ne, x, hx⟩
  have hex_i : ∀ v : StageWord I j k, v ∈ σ →
      ∃ i : I k, x ∈ Φ.stagePiece j (k + 1) (stageWordSnoc hjk v i) := fun v hv ↦ by
    have hmem : x ∈ Φ.stagePiece j k v := Set.mem_iInter₂.mp hx v hv
    rw [Φ.stagePiece_eq_iUnion_stageWordSnoc hjk v] at hmem
    exact Set.mem_iUnion.mp hmem
  let i₀ : I k := Classical.arbitrary (I k)
  let liftFn (v : StageWord I j k) : StageWord I j (k + 1) :=
    if hv : v ∈ σ then stageWordSnoc hjk v (Classical.choose (hex_i v hv))
    else stageWordSnoc hjk v i₀
  have hphi_lift : ∀ v, phiVertex hjk (liftFn v) = v := fun v ↦ by
    dsimp only [liftFn]; split_ifs <;> exact phiVertex_stageWordSnoc hjk v _
  have hlift_inj : Function.Injective liftFn := fun v₁ v₂ h ↦ by
    rw [← hphi_lift v₁, ← hphi_lift v₂, h]
  refine ⟨σ.image liftFn, ?_, Finset.card_image_of_injective σ hlift_inj, ?_⟩
  · rw [Φ.mem_nerveComplex_iff]
    refine ⟨hσ_ne.image liftFn, x, Set.mem_iInter₂.mpr fun w hw ↦ ?_⟩
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    have hlift_v : liftFn v = stageWordSnoc hjk v (Classical.choose (hex_i v hv)) := by
      dsimp only [liftFn]
      split_ifs
      rfl
    rw [hlift_v]
    exact Classical.choose_spec (hex_i v hv)
  · rw [Finset.image_image]
    have hcomp : (⇑(Φ.nerveProj hjk) ∘ liftFn) = id := funext fun v ↦ by
      simp only [Function.comp_apply, Φ.nerveProj_apply, hphi_lift, id_eq]
    rw [hcomp, Finset.image_id]

/-- Vertex-level surjectivity of $\phi_{j,k} : \mathcal{N}_{j,k+1} \to \mathcal{N}_{j,k}$
(`lem:simplicialSurjective`). -/
theorem NonautonomousIFS.nerveProj_surjective [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)]
    {j k : ℕ} (hjk : j ≤ k) : Function.Surjective (Φ.nerveProj hjk) := fun v ↦
  ⟨stageWordSnoc hjk v (Classical.arbitrary (I k)), by
    rw [Φ.nerveProj_apply, phiVertex_stageWordSnoc]⟩

/-- Induced component map $\phi_* : \mathrm{Con}(\mathcal{N}_{j,k+1}) \to
\mathrm{Con}(\mathcal{N}_{j,k})$ (`lem:ComponentsSurjective`). -/
def NonautonomousIFS.nerveComponentsProj [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)]
    {j k : ℕ} (hjk : j ≤ k) : Φ.NerveComponents j (k + 1) → Φ.NerveComponents j k :=
  (Φ.nerveProj hjk).componentsMap

@[simp] theorem NonautonomousIFS.nerveComponentsProj_of [∀ r, Nonempty (I r)]
    [∀ r, DecidableEq (I r)] {j k : ℕ} (hjk : j ≤ k) (v : StageWord I j (k + 1)) :
    Φ.nerveComponentsProj hjk (Φ.nerveComponentOf j (k + 1) v) =
      Φ.nerveComponentOf j k (phiVertex hjk v) := by
  dsimp only [nerveComponentsProj, nerveComponentOf, nerveVertex]
  rw [SimplicialMap.componentsMap_mk]
  congr 1; apply Subtype.ext; exact Φ.nerveProj_apply hjk v

/-- **Lemma 4.4 (`lem:ComponentsSurjective`)**: $\phi_* : \mathrm{Con}(\mathcal{N}_{j,k+1}) \to
\mathrm{Con}(\mathcal{N}_{j,k})$ is surjective. -/
theorem NonautonomousIFS.nerveComponentsProj_surjective [∀ r, Nonempty (I r)]
    [∀ r, DecidableEq (I r)] {j k : ℕ} (hjk : j ≤ k) :
    Function.Surjective (Φ.nerveComponentsProj hjk) := by
  intro c
  rcases Quot.exists_rep c with ⟨u, rfl⟩
  obtain ⟨w, hw⟩ := Φ.nerveProj_surjective hjk u.1
  refine ⟨Φ.nerveComponentOf j (k + 1) w, ?_⟩
  rw [Φ.nerveComponentsProj_of]
  dsimp only [NonautonomousIFS.nerveComponentOf, NonautonomousIFS.nerveVertex]
  congr 1; apply Subtype.ext; rw [← Φ.nerveProj_apply]; exact hw

end NerveComponents

/-! ### 3. Bijection $\mathrm{Con}(J) \simeq \varprojlim_k \mathrm{Con}(\mathcal{N}_{0,k})$
(`th:ConToInverselimit`) -/

section ComponentInverseLimit

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable {I : ℕ → Type v} (Φ : NonautonomousIFS X I)
variable [∀ r, Finite (I r)] [∀ r, Nonempty (I r)]

private instance instFiniteStageWordConn (j k : ℕ) : Finite (StageWord I j k) :=
  inferInstanceAs (Finite (∀ r : Fin (k - j), I (j + r.1)))

private instance instFiniteNerveComponents (j k : ℕ) : Finite (Φ.NerveComponents j k) := by
  have _ : Finite (Φ.nerveComplex j k).toPreAbstractSimplicialComplex.vertices :=
    Set.toFinite _
  infer_instance

/-- Inverse limit $\varprojlim_{k \ge 1} \mathrm{Con}(\mathcal{N}_{0,k})$ of nerve component sets
(`m : ℕ` indexes $k = m + 1 \ge 1$). -/
abbrev NonautonomousIFS.NerveComponentInverseLimit [∀ r, DecidableEq (I r)] : Type v :=
  {c : ∀ m : ℕ, Φ.NerveComponents 0 (m + 1) //
    ∀ m : ℕ, Φ.nerveComponentsProj (Nat.zero_le (m + 1)) (c (m + 1)) = c m}

omit [∀ (r : ℕ), Finite (I r)] [∀ (r : ℕ), Nonempty (I r)] in
private lemma exists_stagePiece_of_mem_limitSet (k : ℕ) (x : ↥Φ.limitSet) :
    ∃ v : StageWord I 0 k, x.1 ∈ Φ.stagePiece 0 k v := by
  have hx0 : x.1 ∈ Φ.shiftedLimitSet 0 := by rw [Φ.shiftedLimitSet_zero]; exact x.2
  rw [Φ.shiftedLimitSet_eq_iUnion_stagePiece (Nat.zero_le k)] at hx0
  exact Set.mem_iUnion.mp hx0

private def pointToNerveComp (k : ℕ) (x : ↥Φ.limitSet) : Φ.NerveComponents 0 k :=
  Φ.nerveComponentOf 0 k (Classical.choose (exists_stagePiece_of_mem_limitSet Φ k x))

omit [∀ (r : ℕ), Finite (I r)] in
private lemma pointToNerveComp_eq_iff (k : ℕ) (x : ↥Φ.limitSet) (c : Φ.NerveComponents 0 k) :
    pointToNerveComp Φ k x = c ↔ x.1 ∈ Φ.nerveComponentPiece 0 k c := by
  classical
  let v₀ := Classical.choose (exists_stagePiece_of_mem_limitSet Φ k x)
  have hv₀ : x.1 ∈ Φ.stagePiece 0 k v₀ :=
    Classical.choose_spec (exists_stagePiece_of_mem_limitSet Φ k x)
  constructor
  · rintro rfl
    exact Set.mem_biUnion rfl hv₀
  · intro hx
    obtain ⟨v, hv_eq, hxv⟩ := Set.mem_iUnion₂.mp hx
    have hpair : ({v₀, v} : Finset _) ∈ Φ.nerveComplex 0 k :=
      (Φ.pair_mem_nerveComplex_iff).mpr ⟨x.1, hv₀, hxv⟩
    have hsame : Φ.nerveComponentOf 0 k v₀ = Φ.nerveComponentOf 0 k v :=
      component_eq_of_mem_face hpair (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact hsame.trans hv_eq

private lemma continuous_pointToNerveComp (k : ℕ) :
    @Continuous _ _ _ ⊥ (pointToNerveComp Φ k) := by
  let _ : TopologicalSpace (Φ.NerveComponents 0 k) := ⊥
  have _ : DiscreteTopology (Φ.NerveComponents 0 k) := ⟨rfl⟩
  rw [continuous_iff_isClosed]
  intro S _
  have hS_fin : S.Finite := Set.toFinite S
  have hpre : pointToNerveComp Φ k ⁻¹' S =
      ⋃ c ∈ S, Subtype.val ⁻¹' Φ.nerveComponentPiece 0 k c := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
    exact ⟨fun hx ↦ ⟨pointToNerveComp Φ k x, hx, (pointToNerveComp_eq_iff Φ k x _).mp rfl⟩,
      fun ⟨c, hcS, hxc⟩ ↦ (pointToNerveComp_eq_iff Φ k x c).mpr hxc ▸ hcS⟩
  rw [hpre]
  exact hS_fin.isClosed_biUnion fun c _ ↦
    (Φ.isClosed_nerveComponentPiece 0 k c).preimage continuous_subtype_val

/-- Level-$k$ component map $\mathrm{Con}(J) \to \mathrm{Con}(\mathcal{N}_{0, k})$ sending each
connected component $C \in \mathrm{Con}(J)$ to the nerve component containing $C$. -/
def NonautonomousIFS.componentToNerveLevel (k : ℕ) :
    ConnectedComponents ↥Φ.limitSet → Φ.NerveComponents 0 k := by
  let _ : TopologicalSpace (Φ.NerveComponents 0 k) := ⊥
  have _ : DiscreteTopology (Φ.NerveComponents 0 k) := ⟨rfl⟩
  exact (continuous_pointToNerveComp Φ k).connectedComponentsLift

private lemma componentToNerveLevel_mk (k : ℕ) (x : ↥Φ.limitSet) :
    Φ.componentToNerveLevel k (ConnectedComponents.mk x) = pointToNerveComp Φ k x := by
  let _ : TopologicalSpace (Φ.NerveComponents 0 k) := ⊥
  have _ : DiscreteTopology (Φ.NerveComponents 0 k) := ⟨rfl⟩
  exact (continuous_pointToNerveComp Φ k).connectedComponentsLift_apply_coe x

omit [∀ (r : ℕ), Finite (I r)] [∀ (r : ℕ), Nonempty (I r)] in
/-- Ambient subset of `X` corresponding to `C : ConnectedComponents ↥Φ.limitSet`. -/
def NonautonomousIFS.componentCarrier (C : ConnectedComponents ↥Φ.limitSet) : Set X :=
  Subtype.val '' (ConnectedComponents.mk ⁻¹' {C})

omit [∀ (r : ℕ), Finite (I r)] [∀ (r : ℕ), Nonempty (I r)] in
theorem NonautonomousIFS.componentCarrier_def (C : ConnectedComponents ↥Φ.limitSet) :
    Φ.componentCarrier C = Subtype.val '' (ConnectedComponents.mk ⁻¹' {C}) := by
  rfl

omit [∀ (r : ℕ), Finite (I r)] [∀ (r : ℕ), Nonempty (I r)] in
theorem NonautonomousIFS.componentCarrier_mk (x : ↥Φ.limitSet) :
    Φ.componentCarrier (ConnectedComponents.mk x) = Subtype.val '' connectedComponent x := by
  ext y
  refine ⟨fun ⟨z, hz, hzy⟩ ↦ ⟨z, ConnectedComponents.coe_eq_coe'.mp hz, hzy⟩,
    fun ⟨z, hz, hzy⟩ ↦ ⟨z, ConnectedComponents.coe_eq_coe'.mpr hz, hzy⟩⟩

omit [∀ (r : ℕ), Finite (I r)] [∀ (r : ℕ), Nonempty (I r)] in
theorem NonautonomousIFS.componentCarrier_subset_limitSet
    (C : ConnectedComponents ↥Φ.limitSet) :
    Φ.componentCarrier C ⊆ Φ.limitSet := by
  rintro _ ⟨y, _, rfl⟩
  exact y.2

omit [∀ (r : ℕ), Finite (I r)] [∀ (r : ℕ), Nonempty (I r)] in
theorem NonautonomousIFS.isConnected_componentCarrier
    (C : ConnectedComponents ↥Φ.limitSet) :
    _root_.IsConnected (Φ.componentCarrier C) := by
  rcases ConnectedComponents.surjective_coe C with ⟨x, rfl⟩
  rw [Φ.componentCarrier_mk]
  exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

omit [∀ (r : ℕ), Nonempty (I r)] in
theorem NonautonomousIFS.isClosed_componentCarrier
    (C : ConnectedComponents ↥Φ.limitSet) :
    IsClosed (Φ.componentCarrier C) := by
  have _ : CompactSpace ↥Φ.limitSet := isCompact_iff_compactSpace.mp Φ.isCompact_limitSet
  rcases ConnectedComponents.surjective_coe C with ⟨x, rfl⟩
  rw [Φ.componentCarrier_mk]
  exact ((isClosed_connectedComponent (x := x)).isCompact.image continuous_subtype_val).isClosed

omit [∀ (r : ℕ), Finite (I r)] [∀ (r : ℕ), Nonempty (I r)] in
theorem NonautonomousIFS.subset_componentCarrier_of_isPreconnected {S : Set X}
    (hS_sub : S ⊆ Φ.limitSet) (hS_conn : IsPreconnected S) {x : ↥Φ.limitSet} (hx : x.1 ∈ S) :
    S ⊆ Φ.componentCarrier (ConnectedComponents.mk x) := by
  let f : ↥S → ↥Φ.limitSet := fun z ↦ ⟨z.1, hS_sub z.2⟩
  have hf_cont : Continuous f := Continuous.subtype_mk continuous_subtype_val _
  have _ : PreconnectedSpace ↥S := isPreconnected_iff_preconnectedSpace.mp hS_conn
  have hS'_conn : IsPreconnected (Set.range f) := isPreconnected_range hf_cont
  have hx_range : x ∈ Set.range f := ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
  have hsub := hS'_conn.subset_connectedComponent hx_range
  intro y hy
  rw [Φ.componentCarrier_mk]
  exact ⟨⟨y, hS_sub hy⟩, hsub ⟨⟨y, hy⟩, rfl⟩, rfl⟩

/-- Explicit subset property of Theorem 4.6 (`th:ConToInverselimit`, `L906–907`): every
$C \in \mathrm{Con}(J)$ satisfies
$C \subseteq \bigcup_{v \in V(\mathcal{C}_k)} f_v(J_k)$. -/
theorem NonautonomousIFS.component_subset_nerveComponentPiece
    (C : ConnectedComponents ↥Φ.limitSet) (k : ℕ) :
    Φ.componentCarrier C ⊆ Φ.nerveComponentPiece 0 k (Φ.componentToNerveLevel k C) := by
  rintro _ ⟨x, hxC, rfl⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hxC
  subst hxC
  rw [componentToNerveLevel_mk]
  exact (pointToNerveComp_eq_iff Φ k x _).mp rfl

/-- Every stage piece $f_v(J_k)$ meeting $C \in \mathrm{Con}(J)$ has vertex $v$ in
$V(\mathcal{C}_k)$ (`th:ConToInverselimit`). -/
theorem NonautonomousIFS.mem_nerveComponentVertices_of_inter_nonempty
    (C : ConnectedComponents ↥Φ.limitSet) (k : ℕ) {v : StageWord I 0 k}
    (hinter : (Φ.componentCarrier C ∩ Φ.stagePiece 0 k v).Nonempty) :
    v ∈ Φ.nerveComponentVertices 0 k (Φ.componentToNerveLevel k C) := by
  rcases hinter with ⟨_, ⟨⟨x, hxC, rfl⟩, hxv⟩⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hxC
  subst hxC
  rw [Φ.mem_nerveComponentVertices_iff, componentToNerveLevel_mk]
  symm
  exact (pointToNerveComp_eq_iff Φ k x (Φ.nerveComponentOf 0 k v)).mpr
    (Set.mem_biUnion rfl hxv)

/-- Compatibility $\phi_*(\mathcal{C}_{k+1}) = \mathcal{C}_k$ of `componentToNerveLevel` with
`nerveComponentsProj` (`th:ConToInverselimit`, `L925–926`). -/
@[simp] theorem NonautonomousIFS.nerveComponentsProj_componentToNerveLevel
    [∀ r, DecidableEq (I r)] (C : ConnectedComponents ↥Φ.limitSet) (k : ℕ) :
    Φ.nerveComponentsProj (Nat.zero_le k) (Φ.componentToNerveLevel (k + 1) C) =
      Φ.componentToNerveLevel k C := by
  rcases ConnectedComponents.surjective_coe C with ⟨x, rfl⟩
  rw [componentToNerveLevel_mk, componentToNerveLevel_mk]
  obtain ⟨w, hxw⟩ := exists_stagePiece_of_mem_limitSet Φ (k + 1) x
  have hw_eq : pointToNerveComp Φ (k + 1) x = Φ.nerveComponentOf 0 (k + 1) w :=
    (pointToNerveComp_eq_iff Φ (k + 1) x _).mpr (Set.mem_biUnion rfl hxw)
  have hk_eq : pointToNerveComp Φ k x =
      Φ.nerveComponentOf 0 k (phiVertex (Nat.zero_le k) w) :=
    (pointToNerveComp_eq_iff Φ k x _).mpr
      (Set.mem_biUnion rfl (Φ.stagePiece_subset_phiVertex (Nat.zero_le k) w hxw))
  rw [hw_eq, hk_eq, Φ.nerveComponentsProj_of]

/-- Forward map $\mathrm{Con}(J) \to \varprojlim_{k \ge 1} \mathrm{Con}(\mathcal{N}_{0,k})$
in Theorem 4.6 (`th:ConToInverselimit`). -/
def NonautonomousIFS.componentToNerveInverseLimit [∀ r, DecidableEq (I r)]
    (C : ConnectedComponents ↥Φ.limitSet) : Φ.NerveComponentInverseLimit :=
  ⟨fun m ↦ Φ.componentToNerveLevel (m + 1) C,
    fun m ↦ Φ.nerveComponentsProj_componentToNerveLevel C (m + 1)⟩

private lemma isClopen_relNerveComponentPiece (k : ℕ) (c₀ : Φ.NerveComponents 0 k) :
    IsClopen (Subtype.val ⁻¹' Φ.nerveComponentPiece 0 k c₀ : Set ↥Φ.limitSet) := by
  let _ : TopologicalSpace (Φ.NerveComponents 0 k) := ⊥
  have _ : DiscreteTopology (Φ.NerveComponents 0 k) := ⟨rfl⟩
  have hpre : (Subtype.val ⁻¹' Φ.nerveComponentPiece 0 k c₀ : Set ↥Φ.limitSet) =
      pointToNerveComp Φ k ⁻¹' ({c₀} : Set (Φ.NerveComponents 0 k)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact (pointToNerveComp_eq_iff Φ k x c₀).symm
  rw [hpre]
  exact ⟨(isClosed_discrete _).preimage (continuous_pointToNerveComp Φ k),
    (isOpen_discrete _).preimage (continuous_pointToNerveComp Φ k)⟩

omit [∀ (r : ℕ), Finite (I r)] in
private def relThreadPiece [∀ r, DecidableEq (I r)]
    (c : Φ.NerveComponentInverseLimit) (m : ℕ) : Set ↥Φ.limitSet :=
  Subtype.val ⁻¹' Φ.nerveComponentPiece 0 (m + 1) (c.1 m)

omit [∀ (r : ℕ), Finite (I r)] in
private lemma relThreadPiece_antitone [∀ r, DecidableEq (I r)]
    (c : Φ.NerveComponentInverseLimit) :
    Antitone (relThreadPiece Φ c) :=
  antitone_nat_of_succ_le fun m x hx ↦ by
    obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp hx
    have hproj : Φ.nerveComponentOf 0 (m + 1) (phiVertex (Nat.zero_le (m + 1)) w) = c.1 m := by
      rw [← Φ.nerveComponentsProj_of, Φ.mem_nerveComponentVertices_iff.mp hw, c.2 m]
    exact Set.mem_biUnion hproj (Φ.stagePiece_subset_phiVertex (Nat.zero_le (m + 1)) w hxw)

omit [∀ (r : ℕ), Finite (I r)] in
private lemma relThreadPiece_nonempty [∀ r, DecidableEq (I r)]
    (c : Φ.NerveComponentInverseLimit) (m : ℕ) :
    (relThreadPiece Φ c m).Nonempty := by
  obtain ⟨v, hv⟩ := Φ.nerveComponentVertices_nonempty 0 (m + 1) (c.1 m)
  obtain ⟨x, hx⟩ := Φ.stagePiece_nonempty 0 (m + 1) v
  have hxlim : x ∈ Φ.limitSet := by
    rw [← Φ.shiftedLimitSet_zero]
    exact Φ.stagePiece_subset_shiftedLimitSet (Nat.zero_le (m + 1)) v hx
  exact ⟨⟨x, hxlim⟩, Set.mem_biUnion hv hx⟩

private lemma iInter_relThreadPiece_nonempty [∀ r, DecidableEq (I r)]
    (c : Φ.NerveComponentInverseLimit) :
    (⋂ m : ℕ, relThreadPiece Φ c m).Nonempty := by
  have _ : CompactSpace ↥Φ.limitSet := isCompact_iff_compactSpace.mp Φ.isCompact_limitSet
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (relThreadPiece Φ c)
    (fun m ↦ relThreadPiece_antitone Φ c (Nat.le_succ m))
    (relThreadPiece_nonempty Φ c)
    (isClopen_relNerveComponentPiece Φ 1 (c.1 0)).1.isCompact
    (fun m ↦ (isClopen_relNerveComponentPiece Φ (m + 1) (c.1 m)).1)

private lemma isConnected_iInter_relThreadPiece [∀ r, DecidableEq (I r)]
    (c : Φ.NerveComponentInverseLimit) :
    _root_.IsConnected (⋂ m : ℕ, relThreadPiece Φ c m) := by
  have _ : CompactSpace ↥Φ.limitSet := isCompact_iff_compactSpace.mp Φ.isCompact_limitSet
  let B : Set ↥Φ.limitSet := ⋂ m : ℕ, relThreadPiece Φ c m
  have hB_closed : IsClosed B :=
    isClosed_iInter fun m ↦ (isClopen_relNerveComponentPiece Φ (m + 1) (c.1 m)).1
  refine ⟨iInter_relThreadPiece_nonempty Φ c, ?_⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hB_closed]
  intro U V hU hV hBUV hUV_disj
  obtain ⟨G, H, hGo, hHo, hUG, hVH, hGH_disj⟩ := normal_separation hU hV hUV_disj
  have hex_m0 : ∃ m₀ : ℕ, relThreadPiece Φ c m₀ ⊆ G ∪ H := by
    by_contra hnot
    push Not at hnot
    let W : ℕ → Set ↥Φ.limitSet := fun m ↦ relThreadPiece Φ c m \ (G ∪ H)
    have hW_ne : ∀ m, (W m).Nonempty := fun m ↦ Set.sdiff_nonempty.mpr (hnot m)
    have hW_closed : ∀ m, IsClosed (W m) := fun m ↦
      (isClopen_relNerveComponentPiece Φ (m + 1) (c.1 m)).1.sdiff (hGo.union hHo)
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed W
      (fun m z hz ↦ ⟨relThreadPiece_antitone Φ c (Nat.le_succ m) hz.1, hz.2⟩)
      hW_ne (hW_closed 0).isCompact hW_closed
    have hzB : z ∈ B := Set.mem_iInter.mpr fun m ↦ (Set.mem_iInter.mp hz m).1
    have hzGH : z ∈ G ∪ H := (hBUV hzB).imp (fun h ↦ hUG h) (fun h ↦ hVH h)
    exact (Set.mem_iInter.mp hz 0).2 hzGH
  obtain ⟨m₀, hm₀⟩ := hex_m0
  obtain ⟨η, hη_pos, hleb⟩ := lebesgue_number_lemma_of_metric
    (isClopen_relNerveComponentPiece Φ (m₀ + 1) (c.1 m₀)).1.isCompact
    (c := fun b : Bool ↦ cond b G H)
    (fun b ↦ by cases b <;> assumption)
    (fun z hz ↦ by
      rcases hm₀ hz with hG | hH
      · exact Set.mem_iUnion.mpr ⟨true, hG⟩
      · exact Set.mem_iUnion.mpr ⟨false, hH⟩)
  have htend : Tendsto (fun n : ℕ ↦
      (Φ.contractionFactor : ℝ) ^ (n + 1) * Metric.diam (Set.univ : Set X)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg _)
      (NNReal.coe_lt_one.mpr Φ.contractionFactor_lt_one)).comp
      (tendsto_add_atTop_nat 1)).mul_const _
  obtain ⟨m₁, hm₁⟩ := (htend.eventually (gt_mem_nhds hη_pos)).exists
  let m := max m₀ m₁
  have hdiam_lt : (Φ.contractionFactor : ℝ) ^ (m + 1) * Metric.diam (Set.univ : Set X) < η := by
    refine lt_of_le_of_lt ?_ hm₁
    refine mul_le_mul_of_nonneg_right ?_ Metric.diam_nonneg
    exact pow_le_pow_of_le_one (NNReal.coe_nonneg _)
      (NNReal.coe_lt_one.mpr Φ.contractionFactor_lt_one).le
      (Nat.succ_le_succ (le_max_right m₀ m₁))
  let P : StageWord I 0 (m + 1) → Set ↥Φ.limitSet :=
    fun v ↦ Subtype.val ⁻¹' Φ.stagePiece 0 (m + 1) v
  have hP_ne : ∀ v, (P v).Nonempty := fun v ↦ by
    obtain ⟨x, hx⟩ := Φ.stagePiece_nonempty 0 (m + 1) v
    refine ⟨⟨x, ?_⟩, hx⟩
    rw [← Φ.shiftedLimitSet_zero]
    exact Φ.stagePiece_subset_shiftedLimitSet (Nat.zero_le (m + 1)) v hx
  have hP_side : ∀ v ∈ Φ.nerveComponentVertices 0 (m + 1) (c.1 m), P v ⊆ G ∨ P v ⊆ H :=
    fun v hv ↦ by
      obtain ⟨x₀, hx₀⟩ := hP_ne v
      have hx₀_m0 : x₀ ∈ relThreadPiece Φ c m₀ :=
        relThreadPiece_antitone Φ c (le_max_left m₀ m₁) (Set.mem_biUnion hv hx₀)
      obtain ⟨b, hb⟩ := hleb x₀ hx₀_m0
      have hsub_ball : P v ⊆ Metric.ball x₀ η := fun y hy ↦ by
        rw [Metric.mem_ball, Subtype.dist_eq]
        have hy' : y.1 ∈ Φ.stagePiece 0 (m + 1) v := hy
        have hx₀' : x₀.1 ∈ Φ.stagePiece 0 (m + 1) v := hx₀
        exact ((Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) hy' hx₀').trans
          (by simpa using Φ.diam_stagePiece_le_univ 0 (m + 1) v)).trans_lt hdiam_lt
      cases b
      · exact Or.inr (hsub_ball.trans hb)
      · exact Or.inl (hsub_ball.trans hb)
  rcases Quot.exists_rep (c.1 m) with ⟨u₀, hu₀_eq⟩
  have hu₀_mem : u₀.1 ∈ Φ.nerveComponentVertices 0 (m + 1) (c.1 m) := hu₀_eq
  have hadj_same : ∀ {a b : (Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.vertices},
      (Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.Adj a b →
      a.1 ∈ Φ.nerveComponentVertices 0 (m + 1) (c.1 m) →
      (P a.1 ⊆ G → P b.1 ⊆ G) ∧ (P a.1 ⊆ H → P b.1 ⊆ H) := by
    intro a b hab ha_mem
    have hb_mem : b.1 ∈ Φ.nerveComponentVertices 0 (m + 1) (c.1 m) := by
      have hsame : Φ.nerveComponentOf 0 (m + 1) a.1 = Φ.nerveComponentOf 0 (m + 1) b.1 :=
        component_eq_of_mem_face hab (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact hsame.symm.trans ha_mem
    obtain ⟨z, hza, hzb⟩ := (Φ.pair_mem_nerveComplex_iff).mp hab
    have hzlim : z ∈ Φ.limitSet := by
      rw [← Φ.shiftedLimitSet_zero]
      exact Φ.stagePiece_subset_shiftedLimitSet (Nat.zero_le (m + 1)) a.1 hza
    let zpt : ↥Φ.limitSet := ⟨z, hzlim⟩
    have hza' : zpt ∈ P a.1 := hza
    have hzb' : zpt ∈ P b.1 := hzb
    constructor
    · intro hPaG
      rcases hP_side b.1 hb_mem with hPbG | hPbH
      · exact hPbG
      · exact False.elim (Set.disjoint_left.mp hGH_disj (hPaG hza') (hPbH hzb'))
    · intro hPaH
      rcases hP_side b.1 hb_mem with hPbG | hPbH
      · exact False.elim (Set.disjoint_left.mp hGH_disj (hPbG hzb') (hPaH hza'))
      · exact hPbH
  rcases hP_side u₀.1 hu₀_mem with hG0 | hH0
  · left
    have hallG : ∀ w : (Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.vertices,
        (Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.EdgePathRel u₀ w →
        w.1 ∈ Φ.nerveComponentVertices 0 (m + 1) (c.1 m) ∧ P w.1 ⊆ G := by
      intro w hrel
      rw [edgePathRel_def] at hrel
      induction hrel with
      | refl => exact ⟨hu₀_mem, hG0⟩
      | @tail d e _ hde ih =>
        have hsame : Φ.nerveComponentOf 0 (m + 1) d.1 = Φ.nerveComponentOf 0 (m + 1) e.1 :=
          component_eq_of_mem_face hde (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        exact ⟨hsame.symm.trans ih.1, (hadj_same hde ih.1).1 ih.2⟩
    intro z hzB
    have hz_m : z ∈ relThreadPiece Φ c m := Set.mem_iInter.mp hzB m
    obtain ⟨v, hv, hzv⟩ := Set.mem_iUnion₂.mp hz_m
    have hpath : (Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.EdgePathRel
        u₀ (Φ.nerveVertex 0 (m + 1) v) :=
      simplicialComponents_mk_eq_iff.mp (hu₀_eq.trans hv.symm)
    have hzG : z ∈ G := (hallG _ hpath).2 hzv
    exact (hBUV hzB).resolve_right fun hzV ↦ Set.disjoint_left.mp hGH_disj hzG (hVH hzV)
  · right
    have hallH : ∀ w : (Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.vertices,
        (Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.EdgePathRel u₀ w →
        w.1 ∈ Φ.nerveComponentVertices 0 (m + 1) (c.1 m) ∧ P w.1 ⊆ H := by
      intro w hrel
      rw [edgePathRel_def] at hrel
      induction hrel with
      | refl => exact ⟨hu₀_mem, hH0⟩
      | @tail d e _ hde ih =>
        have hsame : Φ.nerveComponentOf 0 (m + 1) d.1 = Φ.nerveComponentOf 0 (m + 1) e.1 :=
          component_eq_of_mem_face hde (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        exact ⟨hsame.symm.trans ih.1, (hadj_same hde ih.1).2 ih.2⟩
    intro z hzB
    have hz_m : z ∈ relThreadPiece Φ c m := Set.mem_iInter.mp hzB m
    obtain ⟨v, hv, hzv⟩ := Set.mem_iUnion₂.mp hz_m
    have hpath : (Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.EdgePathRel
        u₀ (Φ.nerveVertex 0 (m + 1) v) :=
      simplicialComponents_mk_eq_iff.mp (hu₀_eq.trans hv.symm)
    have hzH : z ∈ H := (hallH _ hpath).2 hzv
    exact (hBUV hzB).resolve_left fun hzU ↦ Set.disjoint_left.mp hGH_disj (hUG hzU) hzH

private lemma connectedComponent_eq_iInter_relThreadPiece [∀ r, DecidableEq (I r)]
    (c : Φ.NerveComponentInverseLimit)
    {x₀ : ↥Φ.limitSet} (hx₀ : x₀ ∈ ⋂ m : ℕ, relThreadPiece Φ c m) :
    connectedComponent x₀ = ⋂ m : ℕ, relThreadPiece Φ c m :=
  Set.Subset.antisymm
    (Set.subset_iInter fun m ↦
      (isClopen_relNerveComponentPiece Φ (m + 1) (c.1 m)).connectedComponent_subset
        (Set.mem_iInter.mp hx₀ m))
    ((isConnected_iInter_relThreadPiece Φ c).isPreconnected.subset_connectedComponent hx₀)

/-- **Theorem 4.6 (`th:ConToInverselimit`)**: explicit bijection
$\mathrm{Con}(J) \simeq \varprojlim_{k \ge 1} \mathrm{Con}(\mathcal{N}_{0,k})$ sending every
connected component $C \in \mathrm{Con}(J)$ to the thread $(\mathcal{C}_k)_{k \ge 1}$ satisfying
$C \subseteq \bigcup_{v \in V(\mathcal{C}_k)} f_v(J_k)$. -/
def NonautonomousIFS.connectedComponentsEquivNerveInverseLimit [∀ r, DecidableEq (I r)] :
    ConnectedComponents ↥Φ.limitSet ≃ Φ.NerveComponentInverseLimit where
  toFun := Φ.componentToNerveInverseLimit
  invFun c := ConnectedComponents.mk (Classical.choose (iInter_relThreadPiece_nonempty Φ c))
  left_inv C := by
    rcases ConnectedComponents.surjective_coe C with ⟨x, rfl⟩
    let c := Φ.componentToNerveInverseLimit (ConnectedComponents.mk x)
    let x₀ := Classical.choose (iInter_relThreadPiece_nonempty Φ c)
    have hx₀ : x₀ ∈ ⋂ m : ℕ, relThreadPiece Φ c m :=
      Classical.choose_spec (iInter_relThreadPiece_nonempty Φ c)
    have hx_mem : x ∈ ⋂ m : ℕ, relThreadPiece Φ c m := Set.mem_iInter.mpr fun m ↦ by
      dsimp only [relThreadPiece, c, componentToNerveInverseLimit]
      rw [componentToNerveLevel_mk]
      exact (pointToNerveComp_eq_iff Φ (m + 1) x _).mp rfl
    change ConnectedComponents.mk x₀ = ConnectedComponents.mk x
    rw [← connectedComponent_eq_iInter_relThreadPiece Φ c hx₀] at hx_mem
    exact (ConnectedComponents.coe_eq_coe'.mpr hx_mem).symm
  right_inv c := by
    apply Subtype.ext; funext m
    let x₀ := Classical.choose (iInter_relThreadPiece_nonempty Φ c)
    have hx₀ : x₀ ∈ relThreadPiece Φ c m :=
      Set.mem_iInter.mp (Classical.choose_spec (iInter_relThreadPiece_nonempty Φ c)) m
    change Φ.componentToNerveLevel (m + 1) (ConnectedComponents.mk x₀) = c.1 m
    rw [componentToNerveLevel_mk]
    exact (pointToNerveComp_eq_iff Φ (m + 1) x₀ (c.1 m)).mpr hx₀

/-- Exact nested intersection formula $C = \bigcap_{m \ge 0} \bigcup_{v \in V(\mathcal{C}_{m+1})}
f_v(J_{m+1})$ (`th:ConToInverselimit`, `L957`). -/
theorem NonautonomousIFS.componentCarrier_eq_iInter_nerveComponentPiece
    (C : ConnectedComponents ↥Φ.limitSet) :
    Φ.componentCarrier C =
      ⋂ m : ℕ, Φ.nerveComponentPiece 0 (m + 1) (Φ.componentToNerveLevel (m + 1) C) := by
  classical
  refine Set.Subset.antisymm
    (Set.subset_iInter fun m ↦ Φ.component_subset_nerveComponentPiece C (m + 1)) ?_
  intro y hy
  have hy_lim : y ∈ Φ.limitSet := by
    obtain ⟨v, _, hyv⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hy 0)
    rw [← Φ.shiftedLimitSet_zero]
    exact Φ.stagePiece_subset_shiftedLimitSet (Nat.zero_le 1) v hyv
  rcases ConnectedComponents.surjective_coe C with ⟨x, rfl⟩
  let c := Φ.componentToNerveInverseLimit (ConnectedComponents.mk x)
  have hx_mem : x ∈ ⋂ m : ℕ, relThreadPiece Φ c m := Set.mem_iInter.mpr fun m ↦ by
    dsimp only [relThreadPiece, c, componentToNerveInverseLimit]
    rw [componentToNerveLevel_mk]
    exact (pointToNerveComp_eq_iff Φ (m + 1) x _).mp rfl
  have hy_mem : (⟨y, hy_lim⟩ : ↥Φ.limitSet) ∈ ⋂ m : ℕ, relThreadPiece Φ c m :=
    Set.mem_iInter.mpr fun m ↦ Set.mem_iInter.mp hy m
  rw [← connectedComponent_eq_iInter_relThreadPiece Φ c hx_mem] at hy_mem
  refine ⟨⟨y, hy_lim⟩, ?_, rfl⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff]
  change ConnectedComponents.mk ⟨y, hy_lim⟩ = ConnectedComponents.mk x
  exact ConnectedComponents.coe_eq_coe'.mpr hy_mem

end ComponentInverseLimit

/-! ### 4. Component diameter bound (`th:D`) and total disconnectedness (`cor:totDisc`,
`res:totDisc`) -/

section DiameterAndTotalDisconnectedness

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable {I : ℕ → Type v} (Φ : NonautonomousIFS X I)
variable [∀ r, Finite (I r)] [∀ r, Nonempty (I r)]

private instance instFintypeStageWordConn (j k : ℕ) : Fintype (StageWord I j k) := by
  have _ : Finite (StageWord I j k) :=
    inferInstanceAs (Finite (∀ r : Fin (k - j), I (j + r.1)))
  exact Fintype.ofFinite _

private instance instFintypeNerveComponentsConn (j k : ℕ) : Fintype (Φ.NerveComponents j k) := by
  have _ : Finite (Φ.nerveComplex j k).toPreAbstractSimplicialComplex.vertices := Set.toFinite _
  have _ : Finite (Φ.NerveComponents j k) := inferInstance
  exact Fintype.ofFinite _

omit [∀ (r : ℕ), Finite (I r)] in
/-- Cardinality $\# V(\mathcal{C})$ of a nerve component `c : Φ.NerveComponents j k`. -/
def NonautonomousIFS.nerveComponentCard (j k : ℕ) (c : Φ.NerveComponents j k) : ℕ :=
  Nat.card (Φ.nerveComponentVertices j k c)

/-- Maximum component vertex count $\max_{\mathcal{C} \in \mathrm{Con}(\mathcal{N}_{0,k})}
\# V(\mathcal{C})$ (`th:D`, `res:totDisc`). -/
def NonautonomousIFS.maxNerveComponentCard (k : ℕ) : ℕ :=
  (Finset.univ : Finset (Φ.NerveComponents 0 k)).sup (Φ.nerveComponentCard 0 k)

theorem NonautonomousIFS.nerveComponentCard_le_maxNerveComponentCard (k : ℕ)
    (c : Φ.NerveComponents 0 k) :
    Φ.nerveComponentCard 0 k c ≤ Φ.maxNerveComponentCard k :=
  Finset.le_sup (Finset.mem_univ c)

private lemma dist_le_nerveComponentCard_mul_diam (k : ℕ) (c : Φ.NerveComponents 0 k)
    {x y : X} (hx : x ∈ Φ.nerveComponentPiece 0 k c) (hy : y ∈ Φ.nerveComponentPiece 0 k c) :
    dist x y ≤ (Φ.nerveComponentCard 0 k c : ℝ) *
      ((Φ.contractionFactor : ℝ) ^ k * Metric.diam (Set.univ : Set X)) := by
  classical
  obtain ⟨u, hu_mem, hxu⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨w, hw_mem, hyw⟩ := Set.mem_iUnion₂.mp hy
  let S : Finset (StageWord I 0 k) :=
    Finset.univ.filter fun v ↦ v ∈ Φ.nerveComponentVertices 0 k c
  have hS_card : S.card = Φ.nerveComponentCard 0 k c := by
    dsimp only [NonautonomousIFS.nerveComponentCard]
    rw [Nat.card_eq_fintype_card, Fintype.card_ofFinset S (fun v ↦ by simp [S])]
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_mem⟩
  let stepSet (B : Finset (StageWord I 0 k)) : Finset (StageWord I 0 k) :=
    B ∪ S.filter fun z ↦ ∃ b ∈ B, ({b, z} : Finset _) ∈ Φ.nerveComplex 0 k
  let ball : ℕ → Finset (StageWord I 0 k) := fun t ↦ stepSet^[t] {u}
  have hball_sub_S : ∀ t, ball t ⊆ S := by
    intro t; induction t with
    | zero => exact Finset.singleton_subset_iff.mpr huS
    | succ t ih =>
      rw [show ball (t + 1) = stepSet (ball t) from Function.iterate_succ_apply' stepSet t {u}]
      exact Finset.union_subset ih (Finset.filter_subset _ S)
  have hball_mono : ∀ t, ball t ⊆ ball (t + 1) := fun t ↦ by
    rw [show ball (t + 1) = stepSet (ball t) from Function.iterate_succ_apply' stepSet t {u}]
    exact Finset.subset_union_left
  have hstab : ∀ t, ball (t + 1) = ball t → S ⊆ ball t := by
    intro t heq v hvS
    have hv_mem : v ∈ Φ.nerveComponentVertices 0 k c := (Finset.mem_filter.mp hvS).2
    have hpath : (Φ.nerveComplex 0 k).toPreAbstractSimplicialComplex.EdgePathRel
        (Φ.nerveVertex 0 k u) (Φ.nerveVertex 0 k v) :=
      (edgePathRel_equivalence _).eqvGen_iff.mp (Quot.eqvGen_exact (hu_mem.trans hv_mem.symm))
    suffices hreach : ∀ q : (Φ.nerveComplex 0 k).toPreAbstractSimplicialComplex.vertices,
        (Φ.nerveComplex 0 k).toPreAbstractSimplicialComplex.EdgePathRel
          (Φ.nerveVertex 0 k u) q → q.1 ∈ ball t from
      hreach (Φ.nerveVertex 0 k v) hpath
    intro q hrel
    rw [edgePathRel_def] at hrel
    induction hrel with
    | refl =>
      have h0 : u ∈ ball 0 := Finset.mem_singleton_self u
      have hm : Monotone ball := monotone_nat_of_le_succ hball_mono
      exact hm (Nat.zero_le t) h0
    | @tail a b hab_path hab_adj ih =>
      have hsame : Φ.nerveComponentOf 0 k a.1 = Φ.nerveComponentOf 0 k b.1 :=
        component_eq_of_mem_face hab_adj (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have ha_mem : a.1 ∈ Φ.nerveComponentVertices 0 k c :=
        (Finset.mem_filter.mp (hball_sub_S t ih)).2
      have hbS : b.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame.symm.trans ha_mem⟩
      have hb_next : b.1 ∈ stepSet (ball t) :=
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbS, a.1, ih, hab_adj⟩)
      rwa [← show ball (t + 1) = stepSet (ball t) from Function.iterate_succ_apply' stepSet t {u},
        heq] at hb_next
  have hw_in : w ∈ ball (S.card - 1) := by
    have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_mem⟩
    by_cases hall_strict : ∀ t < S.card - 1, (ball t).card < (ball (t + 1)).card
    · have hcard_ge : ∀ t ≤ S.card - 1, t + 1 ≤ (ball t).card := by
        intro t ht; induction t with
        | zero => simp [ball]
        | succ t ih =>
          have ih' := ih (by omega)
          have hst := hall_strict t (by omega)
          omega
      have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, huS⟩
      have heqS : ball (S.card - 1) = S :=
        Finset.eq_of_subset_of_card_le (hball_sub_S _)
          (by have := hcard_ge (S.card - 1) le_rfl; omega)
      rwa [heqS]
    · push Not at hall_strict
      obtain ⟨t, ht_lt, hle_card⟩ := hall_strict
      have heq_t : ball (t + 1) = ball t :=
        (Finset.eq_of_subset_of_card_le (hball_mono t) hle_card).symm
      exact (monotone_nat_of_le_succ hball_mono (by omega : t ≤ S.card - 1)) (hstab t heq_t hwS)
  let D : ℝ := (Φ.contractionFactor : ℝ) ^ k * Metric.diam (Set.univ : Set X)
  have hpiece_diam : ∀ v (p q : X), p ∈ Φ.stagePiece 0 k v → q ∈ Φ.stagePiece 0 k v →
      dist p q ≤ D := fun v p q hp hq ↦
    (Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) hp hq).trans
      (by simpa [D] using Φ.diam_stagePiece_le_univ 0 k v)
  have hdist_ball : ∀ t, ∀ v ∈ ball t, ∀ z ∈ Φ.stagePiece 0 k v,
      dist x z ≤ ((t : ℝ) + 1) * D := by
    intro t; induction t with
    | zero =>
      intro v hv z hz
      rw [Finset.mem_singleton.mp hv] at hz
      simpa using hpiece_diam u x z hxu hz
    | succ t ih =>
      intro v hv z hz
      rw [show ball (t + 1) = stepSet (ball t) from
        Function.iterate_succ_apply' stepSet t {u}] at hv
      rcases Finset.mem_union.mp hv with hvt | hv_new
      · have hD_nn : 0 ≤ D := mul_nonneg (pow_nonneg (NNReal.coe_nonneg _) _) Metric.diam_nonneg
        calc dist x z ≤ ((t : ℝ) + 1) * D := ih v hvt z hz
          _ ≤ (((t + 1 : ℕ) : ℝ) + 1) * D := by push_cast; nlinarith
      · obtain ⟨_, b, hb_t, hbv_edge⟩ := Finset.mem_filter.mp hv_new
        obtain ⟨p, hpb, hpv⟩ := (Φ.pair_mem_nerveComplex_iff).mp hbv_edge
        calc dist x z ≤ dist x p + dist p z := dist_triangle x p z
          _ ≤ ((t : ℝ) + 1) * D + D := add_le_add (ih b hb_t p hpb) (hpiece_diam v p z hpv hz)
          _ = (((t + 1 : ℕ) : ℝ) + 1) * D := by push_cast; ring
  have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, huS⟩
  have hbound := hdist_ball (S.card - 1) w hw_in y hyw
  have hcard_cast : (((S.card - 1 : ℕ) : ℝ) + 1) = (Φ.nerveComponentCard 0 k c : ℝ) := by
    rw [← hS_card]; exact_mod_cast Nat.sub_add_cancel h1
  rwa [hcard_cast] at hbound

/-- Explicit stagewise diameter bound for any connected component $C \in \mathrm{Con}(J)$
(`th:D`, `L973–978`): $\mathrm{diam}(C) \le c^k \mathrm{diam}(X) \cdot \# V(\mathcal{C}_k)$
where $\mathcal{C}_k = \text{componentToNerveLevel } k\, C$. -/
theorem NonautonomousIFS.diam_componentCarrier_le (C : ConnectedComponents ↥Φ.limitSet) (k : ℕ) :
    Metric.diam (Φ.componentCarrier C) ≤
      (Φ.nerveComponentCard 0 k (Φ.componentToNerveLevel k C) : ℝ) *
        ((Φ.contractionFactor : ℝ) ^ k * Metric.diam (Set.univ : Set X)) := by
  have hD_nn : 0 ≤ (Φ.contractionFactor : ℝ) ^ k * Metric.diam (Set.univ : Set X) :=
    mul_nonneg (pow_nonneg (NNReal.coe_nonneg _) _) Metric.diam_nonneg
  refine Metric.diam_le_of_forall_dist_le (mul_nonneg (Nat.cast_nonneg _) hD_nn)
    fun x hx y hy ↦ ?_
  have hsub := Φ.component_subset_nerveComponentPiece C k
  exact dist_le_nerveComponentCard_mul_diam Φ k _ (hsub hx) (hsub hy)

/-- **Theorem 4.7 (`th:D`)**: for $C \in \mathrm{Con}(J)$ and
$\mathcal{C}_k = \text{componentToNerveLevel } k\, C \in \mathrm{Con}(\mathcal{N}_{0,k})$, if
$\lim_{k \to \infty} c^k \# V(\mathcal{C}_k) = 0$, then $\mathrm{diam}(C) = 0$. -/
theorem NonautonomousIFS.diam_component_eq_zero_of_tendsto
    (C : ConnectedComponents ↥Φ.limitSet)
    (htend : Tendsto (fun k : ℕ ↦
      (Φ.contractionFactor : ℝ) ^ k *
        (Φ.nerveComponentCard 0 k (Φ.componentToNerveLevel k C) : ℝ)) atTop (𝓝 0)) :
    Metric.diam (Φ.componentCarrier C) = 0 := by
  refine le_antisymm ?_ Metric.diam_nonneg
  have htend' : Tendsto (fun k : ℕ ↦
      (Φ.nerveComponentCard 0 k (Φ.componentToNerveLevel k C) : ℝ) *
        ((Φ.contractionFactor : ℝ) ^ k * Metric.diam (Set.univ : Set X))) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦
        (Φ.nerveComponentCard 0 k (Φ.componentToNerveLevel k C) : ℝ) *
          ((Φ.contractionFactor : ℝ) ^ k * Metric.diam (Set.univ : Set X))) =
        fun k : ℕ ↦
          ((Φ.contractionFactor : ℝ) ^ k *
            (Φ.nerveComponentCard 0 k (Φ.componentToNerveLevel k C) : ℝ)) *
            Metric.diam (Set.univ : Set X) := funext fun _ ↦ by ring
    rw [heq]
    simpa using htend.mul_const (Metric.diam (Set.univ : Set X))
  exact ge_of_tendsto' htend' fun k ↦ Φ.diam_componentCarrier_le C k

/-- **Corollary 4.8 & Main Result C (`cor:totDisc`, `res:totDisc`)**: if
$\lim_{k \to \infty} c^k \max_{\mathcal{C} \in \mathrm{Con}(\mathcal{N}_{0,k})} \# V(\mathcal{C})
= 0$, then the limit set `Φ.limitSet` is totally disconnected. -/
theorem NonautonomousIFS.isTotallyDisconnected_limitSet_of_tendsto
    (htend : Tendsto (fun k : ℕ ↦
      (Φ.contractionFactor : ℝ) ^ k * (Φ.maxNerveComponentCard k : ℝ)) atTop (𝓝 0)) :
    IsTotallyDisconnected Φ.limitSet := by
  rw [← totallyDisconnectedSpace_subtype_iff,
    totallyDisconnectedSpace_iff_connectedComponent_singleton]
  intro x
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨mem_connectedComponent, fun y hy ↦ ?_⟩
  let C := ConnectedComponents.mk x
  have hxC : x.1 ∈ Φ.componentCarrier C := ⟨x, rfl, rfl⟩
  have hyC : y.1 ∈ Φ.componentCarrier C :=
    ⟨y, ConnectedComponents.coe_eq_coe'.mpr hy, rfl⟩
  have htend_C : Tendsto (fun k : ℕ ↦
      (Φ.contractionFactor : ℝ) ^ k *
        (Φ.nerveComponentCard 0 k (Φ.componentToNerveLevel k C) : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun k ↦ mul_nonneg (pow_nonneg (NNReal.coe_nonneg _) _) (Nat.cast_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Φ.nerveComponentCard_le_maxNerveComponentCard k _))
        (pow_nonneg (NNReal.coe_nonneg _) _))
  have hd0 := Φ.diam_component_eq_zero_of_tendsto C htend_C
  have hdist : dist y.1 x.1 ≤ 0 :=
    (Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) hyC hxC).trans_eq hd0
  exact Subtype.ext (dist_le_zero.mp hdist)

end DiameterAndTotalDisconnectedness

/-! ### 5. Non-autonomous Hata connectedness criterion (`cor:Hata`, `res:Hata`) -/

section NonautonomousHata

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable {I : ℕ → Type v} (Φ : NonautonomousIFS X I)
variable [∀ r, Finite (I r)] [∀ r, Nonempty (I r)]

private lemma exists_thread_through_level [∀ r, DecidableEq (I r)]
    (m₀ : ℕ) (c₀ : Φ.NerveComponents 0 (m₀ + 1)) :
    ∃ c : Φ.NerveComponentInverseLimit, c.1 m₀ = c₀ := by
  obtain ⟨v₀, hv₀⟩ := Φ.nerveComponentVertices_nonempty 0 (m₀ + 1) c₀
  obtain ⟨x, hx⟩ := Φ.stagePiece_nonempty 0 (m₀ + 1) v₀
  have hxlim : x ∈ Φ.limitSet := by
    rw [← Φ.shiftedLimitSet_zero]
    exact Φ.stagePiece_subset_shiftedLimitSet (Nat.zero_le (m₀ + 1)) v₀ hx
  refine ⟨Φ.componentToNerveInverseLimit (ConnectedComponents.mk ⟨x, hxlim⟩), ?_⟩
  dsimp only [NonautonomousIFS.componentToNerveInverseLimit]
  rw [componentToNerveLevel_mk]
  exact (pointToNerveComp_eq_iff Φ (m₀ + 1) ⟨x, hxlim⟩ c₀).mpr (Set.mem_biUnion hv₀ hx)

/-- **Corollary 4.9 (`cor:Hata`)**: `Φ.limitSet` is connected if and only if for every $k \ge 1$
(`k = m + 1`), the nerve $\mathcal{N}_{0, k}$ is connected. -/
theorem NonautonomousIFS.isConnected_limitSet_iff_nerveComplex :
    _root_.IsConnected Φ.limitSet ↔
      ∀ m : ℕ, (Φ.nerveComplex 0 (m + 1)).toPreAbstractSimplicialComplex.IsConnectedComplex := by
  classical
  have _ : Nonempty ↥Φ.limitSet := Φ.limitSet_nonempty.to_subtype
  rw [isConnected_iff_connectedSpace]
  constructor
  · intro hconn m
    have _ : ConnectedSpace ↥Φ.limitSet := hconn
    have hsub : Subsingleton Φ.NerveComponentInverseLimit :=
      Φ.connectedComponentsEquivNerveInverseLimit.symm.subsingleton
    rw [isConnectedComplex_iff]
    refine ⟨⟨Φ.nerveVertex 0 (m + 1) (Classical.arbitrary _)⟩, ⟨fun c₁ c₂ ↦ ?_⟩⟩
    obtain ⟨t₁, ht₁⟩ := exists_thread_through_level Φ m c₁
    obtain ⟨t₂, ht₂⟩ := exists_thread_through_level Φ m c₂
    rw [← ht₁, ← ht₂, Subsingleton.elim t₁ t₂]
  · intro hall
    have hsub_lim : Subsingleton Φ.NerveComponentInverseLimit :=
      ⟨fun t₁ t₂ ↦ Subtype.ext <| funext fun m ↦
        @Subsingleton.elim _ ((isConnectedComplex_iff _).mp (hall m)).2 (t₁.1 m) (t₂.1 m)⟩
    have hsub_cc : Subsingleton (ConnectedComponents ↥Φ.limitSet) :=
      Φ.connectedComponentsEquivNerveInverseLimit.subsingleton
    refine connectedSpace_iff_univ.mpr ⟨Set.univ_nonempty, ?_⟩
    rw [isPreconnected_iff_subset_of_disjoint_closed]
    intro U V hU hV hUV hdisj
    have hdisj' : Disjoint U V := Set.disjoint_iff_inter_eq_empty.mpr
      (by simpa [Set.univ_inter] using hdisj)
    have hclopenU : IsClopen U :=
      ⟨hU, isClosed_compl_iff.mp (by
        have hc : Uᶜ = V := Set.Subset.antisymm
          (fun x hx ↦ (hUV (Set.mem_univ x)).resolve_left hx)
          (Set.disjoint_left.mp hdisj'.symm)
        rwa [hc])⟩
    obtain ⟨x₀⟩ := ‹Nonempty ↥Φ.limitSet›
    by_cases hx₀U : x₀ ∈ U
    · refine Or.inl fun y _ ↦ ?_
      have hcc : ConnectedComponents.mk y = ConnectedComponents.mk x₀ :=
        Subsingleton.elim _ _
      exact hclopenU.connectedComponent_subset hx₀U
        (ConnectedComponents.coe_eq_coe'.mp hcc)
    · refine Or.inr fun y _ ↦ ?_
      have hx₀V : x₀ ∈ V := (hUV (Set.mem_univ x₀)).resolve_left hx₀U
      have hclopenV : IsClopen V :=
        ⟨hV, isClosed_compl_iff.mp (by
          have hc : Vᶜ = U := Set.Subset.antisymm
            (fun x hx ↦ (hUV (Set.mem_univ x)).resolve_right hx)
            (Set.disjoint_left.mp hdisj')
          rwa [hc])⟩
      have hcc : ConnectedComponents.mk y = ConnectedComponents.mk x₀ :=
        Subsingleton.elim _ _
      exact hclopenV.connectedComponent_subset hx₀V
        (ConnectedComponents.coe_eq_coe'.mp hcc)

/-- **Main Result D (`res:Hata`, `L306–313`)**: non-autonomous Hata criterion in explicit
overlap-chain form: `Φ.limitSet` is connected iff for every $k \ge 1$ (`k = m + 1`) and every pair
$u, v \in V(\mathcal{N}_{0, k})$, there is a finite chain $v_0 = u, \dots, v_n = v$ with
$f_{v_p}(J_k) \cap f_{v_{p+1}}(J_k) \ne \emptyset$. -/
theorem NonautonomousIFS.isConnected_limitSet_iff_overlapChain :
    _root_.IsConnected Φ.limitSet ↔
      ∀ (m : ℕ) (u v : StageWord I 0 (m + 1)),
        Relation.ReflTransGen
          (fun a b ↦ (Φ.stagePiece 0 (m + 1) a ∩ Φ.stagePiece 0 (m + 1) b).Nonempty) u v := by
  classical
  rw [Φ.isConnected_limitSet_iff_nerveComplex]
  refine forall_congr' fun m ↦ ?_
  rw [isConnectedComplex_iff_isConnected]
  constructor
  · intro h u v
    have hrel := h.2 u ((Φ.nerveComplex 0 (m + 1)).singleton_mem u)
      v ((Φ.nerveComplex 0 (m + 1)).singleton_mem v)
    induction hrel with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      exact ih.tail ((Φ.pair_mem_nerveComplex_iff).mp hab)
  · intro hall
    refine ⟨⟨Classical.arbitrary _, (Φ.nerveComplex 0 (m + 1)).singleton_mem _⟩,
      fun u _ v hv ↦ ?_⟩
    clear hv
    have hrel := hall u v
    induction hrel with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      exact ih.tail ((Φ.pair_mem_nerveComplex_iff).mpr hab)

end NonautonomousHata

/-! ### 6. Star neighborhood basis (`loccon1`), local connectedness (`prop:localConn`), and
autonomous Hata (`rem:ConnectedButNotPathConnected`) -/

section LocalConnectedness

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable {I : ℕ → Type v} (Φ : NonautonomousIFS X I)
variable [∀ r, Finite (I r)] [∀ r, Nonempty (I r)]

/-- Ambient star set $J_{k, x} = \bigcup_{v \in V(\mathcal{N}_{0,k}),\, x \in f_v(J_k)} f_v(J_k)$
of Lemma 4.11 (`loccon1`). -/
def NonautonomousIFS.starPiece (k : ℕ) (x : X) : Set X :=
  ⋃ (v : StageWord I 0 k) (_ : x ∈ Φ.stagePiece 0 k v), Φ.stagePiece 0 k v

/-- Relative star set $J_{k, x} \subseteq J$ in `↥Φ.limitSet` (`loccon1`). -/
def NonautonomousIFS.relStarPiece (k : ℕ) (x : ↥Φ.limitSet) : Set ↥Φ.limitSet :=
  Subtype.val ⁻¹' Φ.starPiece k x.1

omit [∀ (r : ℕ), Finite (I r)] [∀ (r : ℕ), Nonempty (I r)] in
/-- Since every $f_v(J_k) \subseteq J$, the ambient image of `relStarPiece k x` equals
`starPiece k x.1` (`loccon1`). -/
theorem NonautonomousIFS.image_val_relStarPiece (k : ℕ) (x : ↥Φ.limitSet) :
    Subtype.val '' Φ.relStarPiece k x = Φ.starPiece k x.1 := by
  ext y
  simp only [Set.mem_image, relStarPiece, Set.mem_preimage]
  refine ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hz, fun hy ↦ ?_⟩
  obtain ⟨v, hv_rest⟩ := Set.mem_iUnion.mp hy
  obtain ⟨_, hyv⟩ := Set.mem_iUnion.mp hv_rest
  have hylim : y ∈ Φ.limitSet := by
    rw [← Φ.shiftedLimitSet_zero]
    exact Φ.stagePiece_subset_shiftedLimitSet (Nat.zero_le k) v hyv
  exact ⟨⟨y, hylim⟩, hy, rfl⟩

omit [∀ (r : ℕ), Finite (I r)] [∀ (r : ℕ), Nonempty (I r)] in
private lemma stagePiece_subset_splitFst {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (w : StageWord I j ℓ) :
    Φ.stagePiece j ℓ w ⊆ Φ.stagePiece j k (splitFst hjk hkℓ w) := by
  conv_lhs => rw [← xiVertex_splitFst_splitSnd hjk hkℓ w]
  rw [Φ.stagePiece_xiVertex hjk hkℓ, Φ.stagePiece_def j k]
  exact Set.image_mono (Φ.stagePiece_subset_shiftedLimitSet hkℓ _)

omit [∀ (r : ℕ), Nonempty (I r)] in
/-- **Lemma 4.11 (`loccon1`)**: for every $x \in J$, $\{J_{k, x}\}_{k=1}^{\infty}$ (`k = m + 1`)
is a neighborhood basis at $x$ in the relative topology of `↥Φ.limitSet`. -/
theorem NonautonomousIFS.hasBasis_nhds_relStarPiece (x : ↥Φ.limitSet) :
    (𝓝 x).HasBasis (fun _ : ℕ ↦ True) (fun m ↦ Φ.relStarPiece (m + 1) x) := by
  have _ : ∀ k, Finite (StageWord I 0 k) := fun k ↦
    inferInstanceAs (Finite (∀ r : Fin (k - 0), I (0 + r.1)))
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨m, _, hsub⟩ ↦ ?_⟩⟩
  · obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hU
    have htend : Tendsto (fun m : ℕ ↦
        (Φ.contractionFactor : ℝ) ^ (m + 1) * Metric.diam (Set.univ : Set X)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg _)
        (NNReal.coe_lt_one.mpr Φ.contractionFactor_lt_one)).comp
        (tendsto_add_atTop_nat 1)).mul_const _
    obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hε_pos)).exists
    refine ⟨m, trivial, fun y hy ↦ hball ?_⟩
    obtain ⟨v, hv_rest⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hxv, hyv⟩ := Set.mem_iUnion.mp hv_rest
    rw [Metric.mem_ball, Subtype.dist_eq]
    exact ((Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) hyv hxv).trans
      (by simpa using Φ.diam_stagePiece_le_univ 0 (m + 1) v)).trans_lt hm
  · refine Filter.mem_of_superset ?_ hsub
    let S_miss : Set (StageWord I 0 (m + 1)) :=
      {v : StageWord I 0 (m + 1) | x.1 ∉ Φ.stagePiece 0 (m + 1) v}
    let F : Set ↥Φ.limitSet :=
      ⋃ v ∈ S_miss, (Subtype.val ⁻¹' Φ.stagePiece 0 (m + 1) v : Set ↥Φ.limitSet)
    have hF_closed : IsClosed F :=
      (Set.toFinite S_miss).isClosed_biUnion fun v _ ↦
        (Φ.isClosed_stagePiece 0 (m + 1) v).preimage continuous_subtype_val
    have hx_compl : x ∈ Fᶜ := fun hxF ↦ by
      obtain ⟨v, hv_miss, hxv⟩ := Set.mem_iUnion₂.mp hxF
      exact hv_miss hxv
    have hcompl_sub : Fᶜ ⊆ Φ.relStarPiece (m + 1) x := fun y hy ↦ by
      have hy0 : y.1 ∈ Φ.shiftedLimitSet 0 := by rw [Φ.shiftedLimitSet_zero]; exact y.2
      rw [Φ.shiftedLimitSet_eq_iUnion_stagePiece (Nat.zero_le (m + 1))] at hy0
      obtain ⟨v, hyv⟩ := Set.mem_iUnion.mp hy0
      by_cases hxv : x.1 ∈ Φ.stagePiece 0 (m + 1) v
      · exact Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hxv, hyv⟩⟩
      · exact False.elim (hy (Set.mem_biUnion hxv hyv))
    exact Filter.mem_of_superset (hF_closed.isOpen_compl.mem_nhds hx_compl) hcompl_sub

omit [∀ (r : ℕ), Finite (I r)] [∀ (r : ℕ), Nonempty (I r)] in
/-- Diameter bound $\mathrm{diam}(J_{k,x}) \le 2 c^k \mathrm{diam}(X)$ of Lemma 4.11 (`loccon1`,
`L1274`). -/
theorem NonautonomousIFS.diam_starPiece_le (k : ℕ) (x : X) :
    Metric.diam (Φ.starPiece k x) ≤
      2 * ((Φ.contractionFactor : ℝ) ^ k * Metric.diam (Set.univ : Set X)) := by
  have hD_nn : 0 ≤ (Φ.contractionFactor : ℝ) ^ k * Metric.diam (Set.univ : Set X) :=
    mul_nonneg (pow_nonneg (NNReal.coe_nonneg _) _) Metric.diam_nonneg
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun a ha b hb ↦ ?_
  obtain ⟨v₁, hv₁_rest⟩ := Set.mem_iUnion.mp ha
  obtain ⟨hxv₁, hav₁⟩ := Set.mem_iUnion.mp hv₁_rest
  obtain ⟨v₂, hv₂_rest⟩ := Set.mem_iUnion.mp hb
  obtain ⟨hxv₂, hbv₂⟩ := Set.mem_iUnion.mp hv₂_rest
  have hd₁ : dist a x ≤ (Φ.contractionFactor : ℝ) ^ k * Metric.diam (Set.univ : Set X) :=
    (Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) hav₁ hxv₁).trans
      (by simpa using Φ.diam_stagePiece_le_univ 0 k v₁)
  have hd₂ : dist x b ≤ (Φ.contractionFactor : ℝ) ^ k * Metric.diam (Set.univ : Set X) :=
    (Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) hxv₂ hbv₂).trans
      (by simpa using Φ.diam_stagePiece_le_univ 0 k v₂)
  linarith [dist_triangle a x b]

omit [∀ (r : ℕ), Finite (I r)] [∀ (r : ℕ), Nonempty (I r)] in
private lemma isConnected_relStarPiece_of_shiftedLimitSet {k : ℕ}
    (hconn : _root_.IsConnected (Φ.shiftedLimitSet k)) (x : ↥Φ.limitSet) :
    _root_.IsConnected (Φ.relStarPiece k x) := by
  have hx0 : x.1 ∈ Φ.shiftedLimitSet 0 := by rw [Φ.shiftedLimitSet_zero]; exact x.2
  rw [Φ.shiftedLimitSet_eq_iUnion_stagePiece (Nat.zero_le k)] at hx0
  obtain ⟨v₀, hxv₀⟩ := Set.mem_iUnion.mp hx0
  have hx_mem : x ∈ Φ.relStarPiece k x := Set.mem_iUnion.mpr ⟨v₀, Set.mem_iUnion.mpr ⟨hxv₀, hxv₀⟩⟩
  refine ⟨⟨x, hx_mem⟩, ?_⟩
  have hpiece_conn : ∀ v : StageWord I 0 k, _root_.IsConnected (Φ.stagePiece 0 k v) := fun v ↦ by
    rw [Φ.stagePiece_def]
    exact hconn.image _ (Φ.continuous_stageMap v).continuousOn
  have hrel_piece : ∀ v : StageWord I 0 k,
      IsPreconnected (Subtype.val ⁻¹' Φ.stagePiece 0 k v : Set ↥Φ.limitSet) := fun v ↦ by
    have himg : (Subtype.val ⁻¹' Φ.stagePiece 0 k v : Set ↥Φ.limitSet) =
        (fun z : ↥(Φ.stagePiece 0 k v) ↦
          (⟨z.1, Φ.shiftedLimitSet_zero ▸
            Φ.stagePiece_subset_shiftedLimitSet (Nat.zero_le k) v z.2⟩ : ↥Φ.limitSet)) ''
          Set.univ := by
      ext y; simp only [Set.mem_preimage, Set.mem_image, Set.mem_univ, true_and]
      exact ⟨fun hy ↦ ⟨⟨y.1, hy⟩, rfl⟩, fun ⟨z, hzy⟩ ↦ hzy ▸ z.2⟩
    rw [himg]
    have _ : PreconnectedSpace ↥(Φ.stagePiece 0 k v) :=
      (isConnected_iff_connectedSpace.mp (hpiece_conn v)).toPreconnectedSpace
    exact isPreconnected_univ.image _
      (Continuous.subtype_mk continuous_subtype_val _).continuousOn
  have hEq : Φ.relStarPiece k x =
      ⋃ v ∈ {w : StageWord I 0 k | x.1 ∈ Φ.stagePiece 0 k w},
        (Subtype.val ⁻¹' Φ.stagePiece 0 k v : Set ↥Φ.limitSet) := by
    ext y; simp [NonautonomousIFS.relStarPiece, NonautonomousIFS.starPiece]
  rw [hEq]
  exact IsPreconnected.biUnion_of_reflTransGen (fun v _ ↦ hrel_piece v)
    (fun _ hv₁ _ hv₂ ↦ Relation.ReflTransGen.single ⟨⟨x, hv₁, hv₂⟩, hv₁⟩)

omit [∀ (r : ℕ), Nonempty (I r)] in
/-- **Proposition 4.12 (`prop:localConn`)**: if $J_k$ is connected for infinitely many $k > 0$,
then `Φ.limitSet` is locally connected. -/
theorem NonautonomousIFS.locallyConnectedSpace_limitSet_of_frequently_connected
    (hfreq : ∃ᶠ m : ℕ in atTop, _root_.IsConnected (Φ.shiftedLimitSet (m + 1))) :
    LocallyConnectedSpace ↥Φ.limitSet := by
  refine locallyConnectedSpace_of_connected_bases
    (fun x (m : ℕ) ↦ Φ.relStarPiece (m + 1) x)
    (fun _ (m : ℕ) ↦ _root_.IsConnected (Φ.shiftedLimitSet (m + 1)))
    (fun x ↦ ?_)
    (fun x m hm ↦ (isConnected_relStarPiece_of_shiftedLimitSet Φ hm x).isPreconnected)
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨m, _, hsub⟩ ↦
      Filter.mem_of_superset ((Φ.hasBasis_nhds_relStarPiece x).mem_of_mem (i := m) trivial) hsub⟩⟩
  obtain ⟨M, -, hM_sub⟩ := (Φ.hasBasis_nhds_relStarPiece x).mem_iff.mp hU
  rcases (Filter.frequently_atTop.mp hfreq) M with ⟨m, hmM, hm_conn⟩
  refine ⟨m, hm_conn, (fun y hy ↦ ?_)⟩
  have hmono : Φ.relStarPiece (m + 1) x ⊆ Φ.relStarPiece (M + 1) x := fun z hz ↦ by
    obtain ⟨w, hw_rest⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hxw, hzw⟩ := Set.mem_iUnion.mp hw_rest
    exact Set.mem_iUnion.mpr ⟨splitFst (Nat.zero_le _) (Nat.succ_le_succ hmM) w,
      Set.mem_iUnion.mpr
        ⟨stagePiece_subset_splitFst Φ (Nat.zero_le _) (Nat.succ_le_succ hmM) w hxw,
         stagePiece_subset_splitFst Φ (Nat.zero_le _) (Nat.succ_le_succ hmM) w hzw⟩⟩
  exact hM_sub (hmono hy)

omit [∀ (r : ℕ), Nonempty (I r)] in
/-- Set-infinitude phrasing of Proposition 4.12 (`prop:localConn`, `L1280`): if
$\{k : \mathbb{N} \mid 0 < k \wedge \text{connected}(J_k)\}$ is infinite, then `Φ.limitSet` is
locally connected. -/
theorem NonautonomousIFS.locallyConnectedSpace_limitSet_of_infinite_connected
    (hinf : {k : ℕ | 0 < k ∧ _root_.IsConnected (Φ.shiftedLimitSet k)}.Infinite) :
    LocallyConnectedSpace ↥Φ.limitSet := by
  refine Φ.locallyConnectedSpace_limitSet_of_frequently_connected (Filter.frequently_atTop.mpr ?_)
  intro M
  obtain ⟨k, hk_mem, hk_gt⟩ := hinf.exists_gt M
  exact ⟨k - 1, by omega, by rw [Nat.sub_add_cancel hk_mem.1]; exact hk_mem.2⟩

omit [∀ (r : ℕ), Finite (I r)] [∀ (r : ℕ), Nonempty (I r)] in
/-- **Autonomous Hata consequence (`rem:ConnectedButNotPathConnected`, `L315–317`)**: for any
autonomous hyperbolic IFS on a compact nonempty metric space with finite nonempty alphabet, if the
attractor $J$ is connected, then $J$ is locally connected, path-connected, and a continuous image
of `[0, 1]`. -/
theorem autonomous_attractor_locallyConnected_and_pathConnected_of_isConnected
    {Sigma : Type v} [Finite Sigma] [Nonempty Sigma] {r : ℝ≥0} {F : Sigma → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) (hconn : _root_.IsConnected (hr.attractor : Set X)) :
    LocallyConnectedSpace ↥(hr.attractor : Set X) ∧
      PathConnectedSpace ↥(hr.attractor : Set X) ∧
      ∃ g : unitInterval → ↥(hr.attractor : Set X), Continuous g ∧ Function.Surjective g := by
  let Φ' := NonautonomousIFS.ofAutonomous hr
  have hlim : Φ'.limitSet = (hr.attractor : Set X) := NonautonomousIFS.limitSet_ofAutonomous hr
  have hlocΦ : LocallyConnectedSpace ↥Φ'.limitSet :=
    Φ'.locallyConnectedSpace_limitSet_of_frequently_connected
      (Filter.Frequently.of_forall fun m ↦ by
        rw [NonautonomousIFS.shiftedLimitSet_ofAutonomous, hlim]; exact hconn)
  let e : ↥Φ'.limitSet ≃ₜ ↥(hr.attractor : Set X) := Homeomorph.setCongr hlim
  have hloc : LocallyConnectedSpace ↥(hr.attractor : Set X) :=
    e.isClosedMap.isQuotientMap e.continuous e.surjective |>.isCoinducing.locallyConnectedSpace
  have _ : CompactSpace ↥(hr.attractor : Set X) :=
    isCompact_iff_compactSpace.mp (hlim ▸ Φ'.isCompact_limitSet)
  have _ : ConnectedSpace ↥(hr.attractor : Set X) := isConnected_iff_connectedSpace.mp hconn
  have hpath : PathConnectedSpace ↥(hr.attractor : Set X) :=
    TopologicalSpace.pathConnectedSpace_of_compact_locallyConnected ↥(hr.attractor : Set X)
  exact ⟨hloc, hpath,
    TopologicalSpace.exists_continuous_surjective_unitInterval ↥(hr.attractor : Set X)⟩

end LocalConnectedness

end Papers.arxiv_2510_23255
