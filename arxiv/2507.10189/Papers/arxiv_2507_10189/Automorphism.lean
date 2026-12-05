module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, "A new look at twin
   reduction", arXiv:2507.10189, https://arxiv.org/abs/2507.10189. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.QuotientGroup.Butterfly
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.arxiv_2507_10189.MainTheorem

/-!
# Automorphism Group Decomposition via Twin Reduction

This module formalizes Section 4 ("Application") of Peter J. Cameron, *"A new look at twin
reduction"* (`arXiv:2507.10189`), under standard Lean axioms:

1. **Induced quotient automorphism actions and `siblingFixSubgroup`**:
   `quotientActionHom G P hP` maps `G ≃g G` into `quotientGraph G P ≃g quotientGraph G P`,
   with kernel `partFixSubgroup G P hP`. Specializing to `maxSiblingPartition G` gives
   `maxSiblingPartitionAutHom G`, its normal kernel `siblingFixSubgroup G`, equivariance under
   isomorphisms and complements, and the embedding `quotientMaxSiblingActionHom G` of
   `(G ≃g G) ⧸ siblingFixSubgroup G` into `quotientGraph G (maxSiblingPartition G) ≃g _`.
2. **Open-twin / closed-twin partitions and alternating reduction stages**:
   `openTwinEquiv G` and `closedTwinEquiv G` are `Aut(G)`-invariant sibling partitions; lifting
   quotient setoids (`liftSetoid P Q`) produces the monotone sequence `stageSetoid G n`, which
   stabilizes at `maxSiblingPartition G` on finite graphs by stage `2 * Nat.card V`.
3. **Direct-product-of-symmetric-groups factors and normal series**:
   Stage `0` gives `seriesSubgroup G 0 ≃* ∀ c, Equiv.Perm {v // ⟦v⟧ = c}`, and each step
   `n → n + 1` gives `seriesSubgroup G (n + 1) / seriesSubgroup G n` (and its image in
   `(G ≃g G) ⧸ seriesSubgroup G n`) isomorphic to a direct product of symmetric groups over
   classes of `stageFiberEquiv G n`. Packaging these gives `siblingNormalSeries G` and
   `siblingFixSubgroup_normal_series_and_quotient_embedding`.
4. **Extremal cases and witnesses**:
   `siblingFixSubgroup G = ⊥ ↔ ¬ G.HasTwinPair` on finite graphs, `G.IsCograph →
   siblingFixSubgroup G = ⊤`, and concrete witnesses on `pawGraph`, `pathGraph 4`,
   `cycleGraph 5`, and `pathGraph 4 ⊕g (⊤ : SimpleGraph (Fin 2))`.

## Main declarations

* `Papers.arxiv_2507_10189.quotientActionHom`, `Papers.arxiv_2507_10189.partFixSubgroup`,
  `Papers.arxiv_2507_10189.maxSiblingPartitionAutHom`,
  `Papers.arxiv_2507_10189.siblingFixSubgroup`,
  `Papers.arxiv_2507_10189.quotientMaxSiblingActionHom`,
  `Papers.arxiv_2507_10189.quotientMaxSiblingActionHom_injective`
* `Papers.arxiv_2507_10189.openTwinEquiv`, `Papers.arxiv_2507_10189.closedTwinEquiv`,
  `Papers.arxiv_2507_10189.liftSetoid`, `Papers.arxiv_2507_10189.stageSetoid`,
  `Papers.arxiv_2507_10189.stageSetoid_two_mul_card_eq_maxSiblingPartition`
* `Papers.arxiv_2507_10189.partFixSubgroupMulEquivOfLe`,
  `Papers.arxiv_2507_10189.fiberIsoRefinement`,
  `Papers.arxiv_2507_10189.liftStepFactorMulEquiv`,
  `Papers.arxiv_2507_10189.seriesSubgroup`,
  `Papers.arxiv_2507_10189.seriesSubgroupZeroMulEquiv`,
  `Papers.arxiv_2507_10189.seriesSubgroupSuccFactorMulEquiv`,
  `Papers.arxiv_2507_10189.siblingNormalSeries`,
  `Papers.arxiv_2507_10189.siblingFixSubgroup_normal_series_and_quotient_embedding`
* `Papers.arxiv_2507_10189.siblingFixSubgroup_eq_bot_iff`,
  `Papers.arxiv_2507_10189.IsCograph.siblingFixSubgroup_eq_top`

## Source correspondence

Corresponds to `twins.tex`, Section 4 ("Application",
lines 226–254):
* Lines 228–236 and 248–250 (Theorem 4.1): `siblingFixSubgroup`, `quotientMaxSiblingActionHom`,
  `quotientMaxSiblingActionHom_injective`, `exists_injective_hom_aut_twinFree`,
  `siblingNormalSeries`, `siblingFixSubgroup_normal_series_and_quotient_embedding`.
* Lines 239–245 (alternating stages `Π₀, Π₁, …` and subgroups `N₀, N₁, …`): `openTwinEquiv`,
  `closedTwinEquiv`, `liftSetoid`, `stageSetoid`, `seriesSubgroup`,
  `seriesSubgroupZeroMulEquiv`, `seriesSubgroupSuccFactorMulEquiv`,
  `seriesSubgroupMapQuotientMulEquiv`.
* Lines 252–253 (extremal cases): `siblingFixSubgroup_eq_bot_iff`,
  `IsCograph.siblingFixSubgroup_eq_top`, and concrete witnesses.
* Lines 257–270 (informal remarks and open questions on group-theoretic graphs): motivational
  commentary and open questions rather than theorem statements.

## Formalization Notes

None.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2507_10189

/-! ### Induced quotient automorphism action and canonical normal subgroup -/

section QuotientActionAndFixator

variable {V W : Type*}

/-- Homomorphism from `G ≃g G` to `quotientGraph G P ≃g quotientGraph G P` induced by an
`Aut(G)`-invariant setoid `P : Setoid V`. -/
def quotientActionHom (G : SimpleGraph V) (P : Setoid V)
    (hP : ∀ g : G ≃g G, P.comap g = P) :
    (G ≃g G) →* (quotientGraph G P ≃g quotientGraph G P) where
  toFun g := Iso.quotientGraphOfComap g (hP g).symm
  map_one' := by ext q; induction q using Quotient.inductionOn' with | _ v => rfl
  map_mul' g₁ g₂ := by ext q; induction q using Quotient.inductionOn' with | _ v => rfl

/-- Definitional expansion of `quotientActionHom`. -/
theorem quotientActionHom_def (G : SimpleGraph V) (P : Setoid V)
    (hP : ∀ g : G ≃g G, P.comap g = P) (g : G ≃g G) :
    quotientActionHom G P hP g = Iso.quotientGraphOfComap g (hP g).symm := rfl

/-- Evaluating `quotientActionHom G P hP g` on a quotient equivalence class `⟦v⟧`. -/
@[simp]
theorem quotientActionHom_apply_mk (G : SimpleGraph V) (P : Setoid V)
    (hP : ∀ g : G ≃g G, P.comap g = P) (g : G ≃g G) (v : V) :
    quotientActionHom G P hP g ⟦v⟧ = ⟦g v⟧ := rfl

/-- Evaluating `(quotientActionHom G P hP g).symm` on a quotient equivalence class `⟦v⟧`. -/
@[simp]
theorem quotientActionHom_symm_apply_mk (G : SimpleGraph V) (P : Setoid V)
    (hP : ∀ g : G ≃g G, P.comap g = P) (g : G ≃g G) (v : V) :
    (quotientActionHom G P hP g).symm ⟦v⟧ = ⟦g.symm v⟧ := rfl

/-- The normal subgroup of `G ≃g G` fixing every part of an `Aut(G)`-invariant setoid `P`. -/
def partFixSubgroup (G : SimpleGraph V) (P : Setoid V)
    (hP : ∀ g : G ≃g G, P.comap g = P) : Subgroup (G ≃g G) :=
  (quotientActionHom G P hP).ker

/-- Definitional expansion of `partFixSubgroup`. -/
theorem partFixSubgroup_def (G : SimpleGraph V) (P : Setoid V)
    (hP : ∀ g : G ≃g G, P.comap g = P) :
    partFixSubgroup G P hP = (quotientActionHom G P hP).ker := rfl

/-- An automorphism `g : G ≃g G` belongs to `partFixSubgroup G P hP` if and only if `P (g v) v`
holds for every vertex `v : V`. -/
@[simp, grind =]
theorem mem_partFixSubgroup_iff {G : SimpleGraph V} {P : Setoid V}
    {hP : ∀ g : G ≃g G, P.comap g = P} {g : G ≃g G} :
    g ∈ partFixSubgroup G P hP ↔ ∀ v : V, P (g v) v := by
  rw [partFixSubgroup_def, MonoidHom.mem_ker, RelIso.ext_iff]
  refine ⟨fun h v ↦ Quotient.exact (h ⟦v⟧), fun h q ↦ ?_⟩
  induction q using Quotient.inductionOn' with | _ v =>
  exact Quotient.sound (h v)

/-- Membership in `partFixSubgroup G P hP` expressed via quotient classes `⟦g v⟧ = ⟦v⟧`. -/
theorem mem_partFixSubgroup_iff_mk {G : SimpleGraph V} {P : Setoid V}
    {hP : ∀ g : G ≃g G, P.comap g = P} {g : G ≃g G} :
    g ∈ partFixSubgroup G P hP ↔ ∀ v : V, (⟦g v⟧ : Quotient P) = ⟦v⟧ := by
  simp only [mem_partFixSubgroup_iff, Quotient.eq]

/-- `partFixSubgroup G P hP` is a normal subgroup of `G ≃g G`. -/
instance instNormalPartFixSubgroup (G : SimpleGraph V) (P : Setoid V)
    (hP : ∀ g : G ≃g G, P.comap g = P) : (partFixSubgroup G P hP).Normal :=
  MonoidHom.normal_ker _

/-- `partFixSubgroup G P hP` is monotone in `P`. -/
theorem partFixSubgroup_mono (G : SimpleGraph V) {P Q : Setoid V}
    (hP : ∀ g : G ≃g G, P.comap g = P) (hQ : ∀ g : G ≃g G, Q.comap g = Q) (hPQ : P ≤ Q) :
    partFixSubgroup G P hP ≤ partFixSubgroup G Q hQ := fun _ hg ↦
  mem_partFixSubgroup_iff.mpr fun v ↦ hPQ (mem_partFixSubgroup_iff.mp hg v)

/-- The fixator subgroup of the discrete partition `⊥` is `⊥`. -/
@[simp]
theorem partFixSubgroup_bot (G : SimpleGraph V)
    (hbot : ∀ g : G ≃g G, (⊥ : Setoid V).comap g = ⊥) :
    partFixSubgroup G ⊥ hbot = ⊥ := by
  ext g; simp [mem_partFixSubgroup_iff, RelIso.ext_iff]

/-- The fixator subgroup of the single-part partition `⊤` is `⊤`. -/
@[simp]
theorem partFixSubgroup_top (G : SimpleGraph V)
    (htop : ∀ g : G ≃g G, (⊤ : Setoid V).comap g = ⊤) :
    partFixSubgroup G ⊤ htop = ⊤ := by
  ext g; simp [mem_partFixSubgroup_iff]

/-- `maxSiblingPartition G` is invariant under every automorphism `g : G ≃g G`. -/
theorem maxSiblingPartition_comap_aut (G : SimpleGraph V) (g : G ≃g G) :
    (maxSiblingPartition G).comap g = maxSiblingPartition G :=
  Iso.maxSiblingPartition_comap g

/-- Induced group homomorphism from `G ≃g G` to the automorphism group of the twin-free quotient
`quotientGraph G (maxSiblingPartition G)`. -/
def maxSiblingPartitionAutHom (G : SimpleGraph V) :
    (G ≃g G) →*
      (quotientGraph G (maxSiblingPartition G) ≃g quotientGraph G (maxSiblingPartition G)) :=
  quotientActionHom G (maxSiblingPartition G) (maxSiblingPartition_comap_aut G)

/-- Definitional expansion of `maxSiblingPartitionAutHom`. -/
theorem maxSiblingPartitionAutHom_def (G : SimpleGraph V) (g : G ≃g G) :
    maxSiblingPartitionAutHom G g = Iso.quotientGraphMaxSiblingPartition g := rfl

/-- Evaluating `maxSiblingPartitionAutHom G g` on a quotient class `⟦v⟧`. -/
@[simp]
theorem maxSiblingPartitionAutHom_apply_mk (G : SimpleGraph V) (g : G ≃g G) (v : V) :
    maxSiblingPartitionAutHom G g ⟦v⟧ = ⟦g v⟧ := rfl

/-- The canonical normal subgroup `N` of `G ≃g G` fixing every part of `maxSiblingPartition G`. -/
def siblingFixSubgroup (G : SimpleGraph V) : Subgroup (G ≃g G) :=
  partFixSubgroup G (maxSiblingPartition G) (maxSiblingPartition_comap_aut G)

/-- Definitional expansion of `siblingFixSubgroup`. -/
theorem siblingFixSubgroup_def (G : SimpleGraph V) :
    siblingFixSubgroup G = (maxSiblingPartitionAutHom G).ker := rfl

/-- `siblingFixSubgroup G` is a normal subgroup of `G ≃g G`. -/
instance instNormalSiblingFixSubgroup (G : SimpleGraph V) : (siblingFixSubgroup G).Normal :=
  instNormalPartFixSubgroup G (maxSiblingPartition G) (maxSiblingPartition_comap_aut G)

/-- Explicit normality theorem for `siblingFixSubgroup G`. -/
theorem siblingFixSubgroup_normal (G : SimpleGraph V) : (siblingFixSubgroup G).Normal :=
  inferInstance

/-- An automorphism `g : G ≃g G` belongs to `siblingFixSubgroup G` iff it maps every vertex into
its own `maxSiblingPartition G` class. -/
@[simp, grind =]
theorem mem_siblingFixSubgroup_iff {G : SimpleGraph V} {g : G ≃g G} :
    g ∈ siblingFixSubgroup G ↔ ∀ v : V, maxSiblingPartition G (g v) v :=
  mem_partFixSubgroup_iff

/-- Membership in `siblingFixSubgroup G` expressed via quotient classes `⟦g v⟧ = ⟦v⟧`. -/
theorem mem_siblingFixSubgroup_iff_mk {G : SimpleGraph V} {g : G ≃g G} :
    g ∈ siblingFixSubgroup G ↔ ∀ v : V, (⟦g v⟧ : Quotient (maxSiblingPartition G)) = ⟦v⟧ :=
  mem_partFixSubgroup_iff_mk

/-- For any `Aut(G)`-invariant sibling partition `P`, `partFixSubgroup G P hP` is contained in
`siblingFixSubgroup G`. -/
theorem partFixSubgroup_le_siblingFixSubgroup (G : SimpleGraph V) {P : Setoid V}
    (hPsib : IsSiblingPartition G P) (hP : ∀ g : G ≃g G, P.comap g = P) :
    partFixSubgroup G P hP ≤ siblingFixSubgroup G :=
  partFixSubgroup_mono G hP (maxSiblingPartition_comap_aut G) (le_maxSiblingPartition hPsib)

/-- Canonical homomorphism from `(G ≃g G) ⧸ siblingFixSubgroup G` into the automorphism group of
`quotientGraph G (maxSiblingPartition G)`. -/
def quotientMaxSiblingActionHom (G : SimpleGraph V) :
    (G ≃g G) ⧸ siblingFixSubgroup G →*
      (quotientGraph G (maxSiblingPartition G) ≃g quotientGraph G (maxSiblingPartition G)) :=
  QuotientGroup.kerLift (maxSiblingPartitionAutHom G)

/-- Definitional expansion of `quotientMaxSiblingActionHom`. -/
theorem quotientMaxSiblingActionHom_def (G : SimpleGraph V) :
    quotientMaxSiblingActionHom G = QuotientGroup.kerLift (maxSiblingPartitionAutHom G) := rfl

/-- Evaluating `quotientMaxSiblingActionHom G` on a coset representative `g : G ≃g G`. -/
@[simp]
theorem quotientMaxSiblingActionHom_mk (G : SimpleGraph V) (g : G ≃g G) :
    quotientMaxSiblingActionHom G (g : (G ≃g G) ⧸ siblingFixSubgroup G) =
      maxSiblingPartitionAutHom G g := rfl

/-- `(G ≃g G) ⧸ siblingFixSubgroup G` embeds injectively into the automorphism group of the
twin-free quotient graph `quotientGraph G (maxSiblingPartition G)`. -/
theorem quotientMaxSiblingActionHom_injective (G : SimpleGraph V) :
    Function.Injective (quotientMaxSiblingActionHom G) :=
  QuotientGroup.kerLift_injective (maxSiblingPartitionAutHom G)

/-- Isomorphism between `(G ≃g G) ⧸ siblingFixSubgroup G` and the range of
`maxSiblingPartitionAutHom G`. -/
noncomputable def quotientMaxSiblingEquivRange (G : SimpleGraph V) :
    (G ≃g G) ⧸ siblingFixSubgroup G ≃* (maxSiblingPartitionAutHom G).range :=
  QuotientGroup.quotientKerEquivRange (maxSiblingPartitionAutHom G)

/-- `(G ≃g G) ⧸ siblingFixSubgroup G` embeds as a subgroup into the automorphism group of a finite
twin-free graph. -/
theorem exists_injective_hom_aut_twinFree {V : Type u} [Finite V] (G : SimpleGraph V) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W),
      ¬ H.HasTwinPair ∧
        ∃ φ : (G ≃g G) ⧸ siblingFixSubgroup G →* (H ≃g H), Function.Injective φ :=
  ⟨Quotient (maxSiblingPartition G), inferInstance, quotientGraph G (maxSiblingPartition G),
    not_hasTwinPair_quotientGraph_maxSiblingPartition G,
    quotientMaxSiblingActionHom G, quotientMaxSiblingActionHom_injective G⟩

/-- Conjugation isomorphism `(G ≃g G) ≃* (H ≃g H)` induced by a graph isomorphism `e : G ≃g H`. -/
def autConjIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (G ≃g G) ≃* (H ≃g H) where
  toFun g := (e.symm.trans g).trans e
  invFun h := (e.trans h).trans e.symm
  left_inv g := by ext v; simp
  right_inv h := by ext w; simp
  map_mul' g₁ g₂ := by ext w; simp

/-- Applying `autConjIso e g` to a vertex `w : W` yields `e (g (e.symm w))`. -/
@[simp]
theorem autConjIso_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (g : G ≃g G) (w : W) : autConjIso e g w = e (g (e.symm w)) := rfl

/-- Applying `(autConjIso e).symm h` to a vertex `v : V` yields `e.symm (h (e v))`. -/
@[simp]
theorem autConjIso_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (h : H ≃g H) (v : V) : (autConjIso e).symm h v = e.symm (h (e v)) := rfl

/-- Graph isomorphisms transport `siblingFixSubgroup G` to `siblingFixSubgroup H`. -/
theorem map_siblingFixSubgroup {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (siblingFixSubgroup G).map (autConjIso e) = siblingFixSubgroup H := by
  ext h
  simp only [Subgroup.mem_map, mem_siblingFixSubgroup_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩ w
    change maxSiblingPartition H (e (g (e.symm w))) w
    rw [← e.apply_symm_apply w, Iso.maxSiblingPartition_rel_iff e]
    simpa only [e.symm_apply_apply] using hg (e.symm w)
  · intro hh
    refine ⟨(autConjIso e).symm h, fun v ↦ ?_, (autConjIso e).apply_symm_apply h⟩
    have hv := hh (e v)
    rw [autConjIso_symm_apply, ← Iso.maxSiblingPartition_rel_iff e, e.apply_symm_apply]
    exact hv

/-- Canonical group isomorphism `(G ≃g G) ≃* (Gᶜ ≃g Gᶜ)` preserving underlying permutations. -/
def autComplIso (G : SimpleGraph V) : (G ≃g G) ≃* (Gᶜ ≃g Gᶜ) where
  toFun g := g.compl
  invFun h :=
    { toEquiv := h.toEquiv
      map_rel_iff' := fun {x y} ↦ by
        rcases eq_or_ne x y with rfl | hne
        · simp
        · have hadj : Gᶜ.Adj (h x) (h y) ↔ Gᶜ.Adj x y := h.map_adj_iff
          simp only [SimpleGraph.compl_adj, h.injective.ne_iff] at hadj
          exact not_iff_not.mp
            ⟨fun hx ↦ (hadj.mp ⟨hne, hx⟩).2, fun hx ↦ (hadj.mpr ⟨hne, hx⟩).2⟩ }
  left_inv g := by ext v; rfl
  right_inv h := by ext v; rfl
  map_mul' _ _ := by ext v; rfl

/-- Definitional expansion of `autComplIso`. -/
theorem autComplIso_def (G : SimpleGraph V) (g : G ≃g G) :
    autComplIso G g = g.compl := rfl

/-- Evaluating `autComplIso G g` on a vertex `v : V`. -/
@[simp]
theorem autComplIso_apply (G : SimpleGraph V) (g : G ≃g G) (v : V) :
    autComplIso G g v = g v := rfl

/-- Evaluating `(autComplIso G).symm h` on a vertex `v : V`. -/
@[simp]
theorem autComplIso_symm_apply (G : SimpleGraph V) (h : Gᶜ ≃g Gᶜ) (v : V) :
    (autComplIso G).symm h v = h v := rfl

/-- `siblingFixSubgroup Gᶜ` is the image of `siblingFixSubgroup G` under `autComplIso G`. -/
theorem map_siblingFixSubgroup_compl (G : SimpleGraph V) :
    (siblingFixSubgroup G).map (autComplIso G) = siblingFixSubgroup Gᶜ := by
  ext h
  simp only [Subgroup.mem_map, mem_siblingFixSubgroup_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩ v
    rw [maxSiblingPartition_compl]; exact hg v
  · intro hh
    refine ⟨(autComplIso G).symm h, fun v ↦ ?_, (autComplIso G).apply_symm_apply h⟩
    rw [← maxSiblingPartition_compl]; exact hh v

end QuotientActionAndFixator

/-! ### Open/closed twin partitions, quotient lifting, and alternating stages -/

section OpenClosedTwinAndStages

variable {V W : Type*}

/-- The open-twin equivalence relation on `V`: two vertices are related if and only if they are
equal or open (false) twins in `G`. -/
def openTwinEquiv (G : SimpleGraph V) : Setoid V where
  r u v := u = v ∨ G.IsFalseTwin u v
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ h.elim (fun heq ↦ Or.inl heq.symm) (fun ht ↦ Or.inr ht.symm)
      trans := fun {u v w} huv hvw ↦ by
        rcases eq_or_ne u w with rfl | huw
        · exact Or.inl rfl
        · rcases huv with rfl | huv'
          · exact hvw
          · rcases hvw with rfl | hvw'
            · exact Or.inr huv'
            · exact Or.inr (isFalseTwin_trans_of_ne huv' hvw' huw) }

/-- Two vertices are related by `openTwinEquiv G` iff they are equal or false twins in `G`. -/
@[simp]
theorem openTwinEquiv_iff {G : SimpleGraph V} {u v : V} :
    openTwinEquiv G u v ↔ u = v ∨ G.IsFalseTwin u v := Iff.rfl

/-- `openTwinEquiv G` refines `twinEquiv G`. -/
theorem openTwinEquiv_le_twinEquiv (G : SimpleGraph V) : openTwinEquiv G ≤ twinEquiv G :=
  fun _ _ h ↦ h.elim Or.inl (fun hf ↦ Or.inr hf.areTwins)

/-- Every open-twin class induces an edgeless subgraph (`⊥`) of `G`. -/
theorem induce_eq_bot_of_openTwinEquiv (G : SimpleGraph V) (q : Quotient (openTwinEquiv G)) :
    G.induce {v : V | ⟦v⟧ = q} = ⊥ := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
  intro hadj
  rcases Quotient.exact (hu.trans hv.symm) with rfl | hft
  · exact G.loopless.irrefl _ hadj
  · exact hft.not_adj hadj

/-- `openTwinEquiv G` is a modular setoid of `G`. -/
theorem isModularSetoid_openTwinEquiv (G : SimpleGraph V) :
    IsModularSetoid G (openTwinEquiv G) := by
  intro q x hx u v hu hv
  rcases Quotient.exact (hu.trans hv.symm) with rfl | hft
  · rfl
  · have hxu : x ≠ u := fun h ↦ hx (h ▸ hu)
    have hxv : x ≠ v := fun h ↦ hx (h ▸ hv)
    rw [G.adj_comm x u, G.adj_comm x v]
    exact hft.adj_iff hxu hxv

/-- `openTwinEquiv G` is a sibling partition of `G`. -/
theorem isSiblingPartition_openTwinEquiv (G : SimpleGraph V) :
    IsSiblingPartition G (openTwinEquiv G) := by
  refine ⟨fun q ↦ ?_, isModularSetoid_openTwinEquiv G⟩
  rw [induce_eq_bot_of_openTwinEquiv]
  exact SimpleGraph.isCograph_bot

/-- Graph isomorphisms pull back `openTwinEquiv H` to `openTwinEquiv G`. -/
theorem Iso.openTwinEquiv_comap {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (openTwinEquiv H).comap e = openTwinEquiv G := by
  ext u v; simp [Setoid.comap_rel, e.injective.eq_iff, e.isFalseTwin_iff]

/-- `openTwinEquiv G` is invariant under every automorphism of `G`. -/
theorem openTwinEquiv_comap_aut (G : SimpleGraph V) (g : G ≃g G) :
    (openTwinEquiv G).comap g = openTwinEquiv G :=
  Iso.openTwinEquiv_comap g

/-- `openTwinEquiv G = ⊥` if and only if `G` has no false-twin pair. -/
theorem openTwinEquiv_eq_bot_iff (G : SimpleGraph V) :
    openTwinEquiv G = ⊥ ↔ ∀ u v : V, ¬ G.IsFalseTwin u v := by
  refine ⟨fun h u v hft ↦ hft.ne ((Setoid.ext_iff.mp h u v).mp (Or.inr hft)), fun h ↦ ?_⟩
  refine le_antisymm ?_ bot_le
  rintro u v (rfl | hft)
  · rfl
  · exact (h u v hft).elim

/-- The closed-twin equivalence relation on `V`: two vertices are related if and only if they are
equal or closed (true) twins in `G`. -/
def closedTwinEquiv (G : SimpleGraph V) : Setoid V where
  r u v := u = v ∨ G.IsTrueTwin u v
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ h.elim (fun heq ↦ Or.inl heq.symm) (fun ht ↦ Or.inr ht.symm)
      trans := fun {u v w} huv hvw ↦ by
        rcases eq_or_ne u w with rfl | huw
        · exact Or.inl rfl
        · rcases huv with rfl | huv'
          · exact hvw
          · rcases hvw with rfl | hvw'
            · exact Or.inr huv'
            · exact Or.inr (isTrueTwin_trans_of_ne huv' hvw' huw) }

/-- Two vertices are related by `closedTwinEquiv G` iff they are equal or true twins in `G`. -/
@[simp]
theorem closedTwinEquiv_iff {G : SimpleGraph V} {u v : V} :
    closedTwinEquiv G u v ↔ u = v ∨ G.IsTrueTwin u v := Iff.rfl

/-- `closedTwinEquiv G` coincides with `openTwinEquiv Gᶜ`. -/
theorem closedTwinEquiv_eq_openTwinEquiv_compl (G : SimpleGraph V) :
    closedTwinEquiv G = openTwinEquiv Gᶜ := by
  ext u v; simp [SimpleGraph.isFalseTwin_compl]

/-- `closedTwinEquiv G` refines `twinEquiv G`. -/
theorem closedTwinEquiv_le_twinEquiv (G : SimpleGraph V) : closedTwinEquiv G ≤ twinEquiv G :=
  fun _ _ h ↦ h.elim Or.inl (fun ht ↦ Or.inr ht.areTwins)

/-- Every closed-twin class induces a complete subgraph (`⊤`) of `G`. -/
theorem induce_eq_top_of_closedTwinEquiv (G : SimpleGraph V) (q : Quotient (closedTwinEquiv G)) :
    G.induce {v : V | ⟦v⟧ = q} = ⊤ := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
  refine ⟨fun hadj ↦ hadj.ne, fun huv ↦ ?_⟩
  rcases Quotient.exact (hu.trans hv.symm) with rfl | htt
  · exact (huv rfl).elim
  · exact htt.adj

/-- `closedTwinEquiv G` is a modular setoid of `G`. -/
theorem isModularSetoid_closedTwinEquiv (G : SimpleGraph V) :
    IsModularSetoid G (closedTwinEquiv G) := by
  rw [closedTwinEquiv_eq_openTwinEquiv_compl, ← isModularSetoid_compl]
  exact isModularSetoid_openTwinEquiv Gᶜ

/-- `closedTwinEquiv G` is a sibling partition of `G`. -/
theorem isSiblingPartition_closedTwinEquiv (G : SimpleGraph V) :
    IsSiblingPartition G (closedTwinEquiv G) := by
  rw [closedTwinEquiv_eq_openTwinEquiv_compl, ← isSiblingPartition_compl]
  exact isSiblingPartition_openTwinEquiv Gᶜ

/-- Graph isomorphisms pull back `closedTwinEquiv H` to `closedTwinEquiv G`. -/
theorem Iso.closedTwinEquiv_comap {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (closedTwinEquiv H).comap e = closedTwinEquiv G := by
  ext u v; simp [Setoid.comap_rel, e.injective.eq_iff, e.isTrueTwin_iff]

/-- `closedTwinEquiv G` is invariant under every automorphism of `G`. -/
theorem closedTwinEquiv_comap_aut (G : SimpleGraph V) (g : G ≃g G) :
    (closedTwinEquiv G).comap g = closedTwinEquiv G :=
  Iso.closedTwinEquiv_comap g

/-- `closedTwinEquiv G = ⊥` if and only if `G` has no true-twin pair. -/
theorem closedTwinEquiv_eq_bot_iff (G : SimpleGraph V) :
    closedTwinEquiv G = ⊥ ↔ ∀ u v : V, ¬ G.IsTrueTwin u v := by
  rw [closedTwinEquiv_eq_openTwinEquiv_compl, openTwinEquiv_eq_bot_iff]
  simp only [SimpleGraph.isFalseTwin_compl]

/-- `twinEquiv G` is always a sibling partition of `G`. -/
theorem isSiblingPartition_twinEquiv (G : SimpleGraph V) :
    IsSiblingPartition G (twinEquiv G) := by
  refine ⟨fun q ↦ ?_, isModularSetoid_twinEquiv G⟩
  rw [SimpleGraph.isCograph_iff_forall_four]
  rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨hab, hbc, hcd, hnac, hnad, -⟩
  have hab' : G.Adj a b := hab; have hbc' : G.Adj b c := hbc; have hcd' : G.Adj c d := hcd
  have hnac' : ¬ G.Adj a c := hnac; have hnad' : ¬ G.Adj a d := hnad
  have htab : G.AreTwins a b := (Quotient.exact (ha.trans hb.symm)).resolve_left hab'.ne
  have htbc : G.AreTwins b c := (Quotient.exact (hb.trans hc.symm)).resolve_left hbc'.ne
  exact hnac' (isTrueTwin_trans_of_ne ⟨hab', htab.2⟩ ⟨hbc', htbc.2⟩
    (by rintro rfl; exact hnad' hcd')).adj

/-- `twinEquiv G` refines `maxSiblingPartition G`. -/
theorem twinEquiv_le_maxSiblingPartition (G : SimpleGraph V) :
    twinEquiv G ≤ maxSiblingPartition G :=
  le_maxSiblingPartition (isSiblingPartition_twinEquiv G)

/-- If both `openTwinEquiv G` and `closedTwinEquiv G` equal `⊥`, then `G` is twin-free. -/
theorem not_hasTwinPair_of_openTwinEquiv_eq_bot_of_closedTwinEquiv_eq_bot {G : SimpleGraph V}
    (ho : openTwinEquiv G = ⊥) (hc : closedTwinEquiv G = ⊥) : ¬ G.HasTwinPair := by
  rw [SimpleGraph.hasTwinPair_iff_exists_isFalseTwin_or_isTrueTwin]
  rintro (⟨u, v, hft⟩ | ⟨u, v, htt⟩)
  · exact (openTwinEquiv_eq_bot_iff G).mp ho u v hft
  · exact (closedTwinEquiv_eq_bot_iff G).mp hc u v htt

/-- Pullback of a setoid `Q` on `Quotient P` along `Quotient.mk P` to a coarsening of `P`. -/
def liftSetoid (P : Setoid V) (Q : Setoid (Quotient P)) : Setoid V :=
  Q.comap (Quotient.mk P)

/-- Two vertices are related by `liftSetoid P Q` iff their `P`-classes are related by `Q`. -/
@[simp]
theorem liftSetoid_iff {P : Setoid V} {Q : Setoid (Quotient P)} {u v : V} :
    liftSetoid P Q u v ↔ Q ⟦u⟧ ⟦v⟧ := Iff.rfl

/-- `P` refines `liftSetoid P Q`. -/
theorem le_liftSetoid (P : Setoid V) (Q : Setoid (Quotient P)) : P ≤ liftSetoid P Q :=
  fun u v h ↦ by change Q ⟦u⟧ ⟦v⟧; rw [Quotient.sound h]

/-- Lifting the discrete setoid `⊥` on `Quotient P` returns `P`. -/
@[simp]
theorem liftSetoid_bot (P : Setoid V) : liftSetoid P ⊥ = P := by
  ext u v; simp [liftSetoid_iff, Quotient.eq]

/-- `liftSetoid P Q = P` if and only if `Q = ⊥`. -/
theorem liftSetoid_eq_iff (P : Setoid V) (Q : Setoid (Quotient P)) :
    liftSetoid P Q = P ↔ Q = ⊥ := by
  refine ⟨fun h ↦ le_antisymm (fun a b hab ↦ ?_) bot_le, fun h ↦ h ▸ liftSetoid_bot P⟩
  obtain ⟨u, rfl⟩ := Quotient.exists_rep a
  obtain ⟨v, rfl⟩ := Quotient.exists_rep b
  exact Quotient.sound ((Setoid.ext_iff.mp h u v).mp hab)

/-- Lifting `Q` along `P` strictly coarsens `P` (`P < liftSetoid P Q`) iff `Q ≠ ⊥`. -/
theorem lt_liftSetoid_iff (P : Setoid V) (Q : Setoid (Quotient P)) :
    P < liftSetoid P Q ↔ Q ≠ ⊥ := by
  rw [lt_iff_le_and_ne, and_iff_right (le_liftSetoid P Q), ne_eq, eq_comm, liftSetoid_eq_iff]

/-- Lifting a modular setoid `Q` of `quotientGraph G P` along a modular setoid `P` of `G` yields
a modular setoid of `G`. -/
theorem isModularSetoid_liftSetoid {G : SimpleGraph V} {P : Setoid V}
    (hP : IsModularSetoid G P) {Q : Setoid (Quotient P)}
    (hQ : IsModularSetoid (quotientGraph G P) Q) :
    IsModularSetoid G (liftSetoid P Q) := by
  intro c x hx u v hu hv
  induction c using Quotient.inductionOn' with | _ w₀ =>
  have hxw : (⟦x⟧ : Quotient (liftSetoid P Q)) ≠ ⟦w₀⟧ := hx
  have huw : (⟦u⟧ : Quotient (liftSetoid P Q)) = ⟦w₀⟧ := hu
  have hvw : (⟦v⟧ : Quotient (liftSetoid P Q)) = ⟦w₀⟧ := hv
  have hPxu : ¬ P x u := fun hrel ↦ hxw ((Quotient.sound (le_liftSetoid P Q hrel)).trans huw)
  have hPxv : ¬ P x v := fun hrel ↦ hxw ((Quotient.sound (le_liftSetoid P Q hrel)).trans hvw)
  have hQx : (⟦(⟦x⟧ : Quotient P)⟧ : Quotient Q) ≠ ⟦(⟦w₀⟧ : Quotient P)⟧ := fun heq ↦
    hxw (@Quotient.sound _ (liftSetoid P Q) _ _ (@Quotient.exact _ Q _ _ heq))
  have hQu : (⟦(⟦u⟧ : Quotient P)⟧ : Quotient Q) = ⟦(⟦w₀⟧ : Quotient P)⟧ :=
    @Quotient.sound _ Q _ _ (@Quotient.exact _ (liftSetoid P Q) _ _ huw)
  have hQv : (⟦(⟦v⟧ : Quotient P)⟧ : Quotient Q) = ⟦(⟦w₀⟧ : Quotient P)⟧ :=
    @Quotient.sound _ Q _ _ (@Quotient.exact _ (liftSetoid P Q) _ _ hvw)
  have hadj := hQ ⟦(⟦w₀⟧ : Quotient P)⟧ hQx hQu hQv
  rwa [hP.quotientGraph_adj_mk, hP.quotientGraph_adj_mk, and_iff_right hPxu,
    and_iff_right hPxv] at hadj

/-- Lifting a sibling partition `Q` of `quotientGraph G P` along a sibling partition `P` of `G`
yields a sibling partition of `G`. -/
theorem isSiblingPartition_liftSetoid {G : SimpleGraph V} {P : Setoid V}
    (hP : IsSiblingPartition G P) {Q : Setoid (Quotient P)}
    (hQ : IsSiblingPartition (quotientGraph G P) Q) :
    IsSiblingPartition G (liftSetoid P Q) := by
  refine ⟨fun c ↦ ?_, isModularSetoid_liftSetoid hP.isModularSetoid hQ.isModularSetoid⟩
  induction c using Quotient.inductionOn' with | _ w₀ =>
  rw [SimpleGraph.isCograph_iff_forall_four]
  rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
  obtain ⟨hPab, _, _, hPbc, _, hPcd⟩ :=
    hP.not_rel_of_p4 ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
  have hcog := SimpleGraph.isCograph_iff_forall_four.mp
    (hQ.induce_isCograph (⟦(⟦w₀⟧ : Quotient P)⟧ : Quotient Q))
  have hQmk : ∀ x : V, x ∈ {v : V | (⟦v⟧ : Quotient (liftSetoid P Q)) = ⟦w₀⟧} →
      (⟦(⟦x⟧ : Quotient P)⟧ : Quotient Q) = ⟦⟦w₀⟧⟧ := fun x hx ↦
    @Quotient.sound _ Q _ _ (liftSetoid_iff.mp (@Quotient.exact _ (liftSetoid P Q) _ _ hx))
  refine hcog ⟨⟦a⟧, hQmk a ha⟩ ⟨⟦b⟧, hQmk b hb⟩ ⟨⟦c⟧, hQmk c hc⟩ ⟨⟦d⟧, hQmk d hd⟩ ?_
  simp only [SimpleGraph.induce_adj, hP.isModularSetoid.quotientGraph_adj_mk]
  exact ⟨⟨hPab, hab⟩, ⟨hPbc, hbc⟩, ⟨hPcd, hcd⟩, fun h ↦ hnac h.2, fun h ↦ hnad h.2,
    fun h ↦ hnbd h.2⟩

/-- Lifting an automorphism-invariant quotient setoid `Q` along an automorphism-invariant setoid
`P` produces an automorphism-invariant setoid on `V`. -/
theorem liftSetoid_comap_aut (G : SimpleGraph V) (P : Setoid V) (Q : Setoid (Quotient P))
    (hP : ∀ g : G ≃g G, P.comap g = P)
    (hQ : ∀ ψ : quotientGraph G P ≃g quotientGraph G P, Q.comap ψ = Q) (g : G ≃g G) :
    (liftSetoid P Q).comap g = liftSetoid P Q := by
  ext u v
  let ψ : quotientGraph G P ≃g quotientGraph G P := quotientActionHom G P hP g
  change Q (ψ ⟦u⟧) (ψ ⟦v⟧) ↔ Q ⟦u⟧ ⟦v⟧
  exact Setoid.ext_iff.mp (hQ ψ) ⟦u⟧ ⟦v⟧

/-- Alternating open-twin / closed-twin partition sequence `Π₀, Π₁, …` on `V`. -/
def stageSetoid (G : SimpleGraph V) : ℕ → Setoid V
  | 0 => openTwinEquiv G
  | n + 1 =>
      let P := stageSetoid G n
      let Q := if Even n then closedTwinEquiv (quotientGraph G P)
               else openTwinEquiv (quotientGraph G P)
      liftSetoid P Q

/-- The quotient-level twin partition (`closedTwinEquiv` for even `n`, `openTwinEquiv` for odd `n`)
applied at step `n` of `stageSetoid G`. -/
def stageQuotientEquiv (G : SimpleGraph V) (n : ℕ) :
    Setoid (Quotient (stageSetoid G n)) :=
  if Even n then closedTwinEquiv (quotientGraph G (stageSetoid G n))
  else openTwinEquiv (quotientGraph G (stageSetoid G n))

/-- Definitional expansion of `stageQuotientEquiv`. -/
theorem stageQuotientEquiv_def (G : SimpleGraph V) (n : ℕ) :
    stageQuotientEquiv G n =
      if Even n then closedTwinEquiv (quotientGraph G (stageSetoid G n))
      else openTwinEquiv (quotientGraph G (stageSetoid G n)) := rfl

/-- At even stages, `stageQuotientEquiv G n` is `closedTwinEquiv`. -/
@[simp]
theorem stageQuotientEquiv_of_even (G : SimpleGraph V) {n : ℕ} (hn : Even n) :
    stageQuotientEquiv G n = closedTwinEquiv (quotientGraph G (stageSetoid G n)) :=
  ite_eq_left_iff.mpr fun h ↦ (h hn).elim

/-- At odd stages, `stageQuotientEquiv G n` is `openTwinEquiv`. -/
@[simp]
theorem stageQuotientEquiv_of_odd (G : SimpleGraph V) {n : ℕ} (hn : ¬ Even n) :
    stageQuotientEquiv G n = openTwinEquiv (quotientGraph G (stageSetoid G n)) :=
  ite_eq_right_iff.mpr fun h ↦ (hn h).elim

/-- At stage `0`, `stageSetoid G 0` is `openTwinEquiv G`. -/
@[simp]
theorem stageSetoid_zero (G : SimpleGraph V) : stageSetoid G 0 = openTwinEquiv G := rfl

/-- At stage `n + 1`, `stageSetoid G (n + 1)` lifts `stageQuotientEquiv G n`. -/
theorem stageSetoid_succ (G : SimpleGraph V) (n : ℕ) :
    stageSetoid G (n + 1) = liftSetoid (stageSetoid G n) (stageQuotientEquiv G n) := rfl

/-- Each stage refines the next: `stageSetoid G n ≤ stageSetoid G (n + 1)`. -/
theorem stageSetoid_le_succ (G : SimpleGraph V) (n : ℕ) :
    stageSetoid G n ≤ stageSetoid G (n + 1) :=
  le_liftSetoid _ _

/-- `stageSetoid G` is monotone in the stage index `n : ℕ`. -/
theorem stageSetoid_mono (G : SimpleGraph V) : Monotone (stageSetoid G) :=
  monotone_nat_of_le_succ (stageSetoid_le_succ G)

/-- Every `stageQuotientEquiv G n` refines `twinEquiv (quotientGraph G (stageSetoid G n))`. -/
theorem stageQuotientEquiv_le_twinEquiv (G : SimpleGraph V) (n : ℕ) :
    stageQuotientEquiv G n ≤ twinEquiv (quotientGraph G (stageSetoid G n)) := by
  by_cases hn : Even n
  · rw [stageQuotientEquiv_of_even G hn]; exact closedTwinEquiv_le_twinEquiv _
  · rw [stageQuotientEquiv_of_odd G hn]; exact openTwinEquiv_le_twinEquiv _

/-- Every `stageQuotientEquiv G n` is a sibling partition of `quotientGraph G (stageSetoid G n)`. -/
theorem isSiblingPartition_stageQuotientEquiv (G : SimpleGraph V) (n : ℕ) :
    IsSiblingPartition (quotientGraph G (stageSetoid G n)) (stageQuotientEquiv G n) := by
  by_cases hn : Even n
  · rw [stageQuotientEquiv_of_even G hn]; exact isSiblingPartition_closedTwinEquiv _
  · rw [stageQuotientEquiv_of_odd G hn]; exact isSiblingPartition_openTwinEquiv _

/-- Every `stageQuotientEquiv G n` is invariant under automorphisms of
`quotientGraph G (stageSetoid G n)`. -/
theorem stageQuotientEquiv_comap_aut (G : SimpleGraph V) (n : ℕ)
    (ψ : quotientGraph G (stageSetoid G n) ≃g quotientGraph G (stageSetoid G n)) :
    (stageQuotientEquiv G n).comap ψ = stageQuotientEquiv G n := by
  by_cases hn : Even n
  · rw [stageQuotientEquiv_of_even G hn]; exact closedTwinEquiv_comap_aut _ ψ
  · rw [stageQuotientEquiv_of_odd G hn]; exact openTwinEquiv_comap_aut _ ψ

/-- Every partition `stageSetoid G n` is a sibling partition of `G`. -/
theorem isSiblingPartition_stageSetoid (G : SimpleGraph V) (n : ℕ) :
    IsSiblingPartition G (stageSetoid G n) := by
  induction n with
  | zero => exact isSiblingPartition_openTwinEquiv G
  | succ n ih =>
    rw [stageSetoid_succ]
    exact isSiblingPartition_liftSetoid ih (isSiblingPartition_stageQuotientEquiv G n)

/-- Every partition `stageSetoid G n` refines `maxSiblingPartition G`. -/
theorem stageSetoid_le_maxSiblingPartition (G : SimpleGraph V) (n : ℕ) :
    stageSetoid G n ≤ maxSiblingPartition G :=
  le_maxSiblingPartition (isSiblingPartition_stageSetoid G n)

/-- Every partition `stageSetoid G n` is invariant under all automorphisms of `G`. -/
theorem stageSetoid_comap_aut (G : SimpleGraph V) (n : ℕ) (g : G ≃g G) :
    (stageSetoid G n).comap g = stageSetoid G n := by
  induction n generalizing g with
  | zero => exact openTwinEquiv_comap_aut G g
  | succ n ih =>
    rw [stageSetoid_succ]
    exact liftSetoid_comap_aut G (stageSetoid G n) (stageQuotientEquiv G n) ih
      (stageQuotientEquiv_comap_aut G n) g

private lemma comap_eq_bot_iff {α β : Type*} (e : α ≃ β) {S : Setoid β} :
    S.comap e = ⊥ ↔ S = ⊥ := by
  refine ⟨fun h ↦ le_antisymm (fun x y hxy ↦ ?_) bot_le, fun h ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    exact congrArg e ((Setoid.ext_iff.mp h a b).mp hxy)
  · rw [h]; ext a b; exact e.injective.eq_iff

private lemma stageSetoid_eq_maxSiblingPartition_of_eq_add_two [Finite V]
    (G : SimpleGraph V) (n : ℕ) (hstab : stageSetoid G (n + 2) = stageSetoid G n) :
    stageSetoid G n = maxSiblingPartition G := by
  have h1 : stageSetoid G (n + 1) = stageSetoid G n :=
    le_antisymm (hstab ▸ stageSetoid_le_succ G (n + 1)) (stageSetoid_le_succ G n)
  have h2 : stageSetoid G (n + 2) = stageSetoid G (n + 1) := hstab.trans h1.symm
  have hq1 : stageQuotientEquiv G n = ⊥ :=
    (liftSetoid_eq_iff (stageSetoid G n) (stageQuotientEquiv G n)).mp h1
  have hq2 : stageQuotientEquiv G (n + 1) = ⊥ :=
    (liftSetoid_eq_iff (stageSetoid G (n + 1)) (stageQuotientEquiv G (n + 1))).mp h2
  let e : quotientGraph G (stageSetoid G (n + 1)) ≃g quotientGraph G (stageSetoid G n) :=
    Iso.quotientGraphOfComap (RelIso.refl G.Adj : G ≃g G) (by ext u v; rw [h1]; rfl)
  have htf : ¬ (quotientGraph G (stageSetoid G n)).HasTwinPair := by
    apply not_hasTwinPair_of_openTwinEquiv_eq_bot_of_closedTwinEquiv_eq_bot
    · by_cases hev : Even n
      · have hodd : ¬ Even (n + 1) := Nat.even_add_one.not.mpr (not_not.mpr hev)
        rw [stageQuotientEquiv_of_odd G hodd] at hq2
        rw [← Iso.openTwinEquiv_comap e] at hq2
        exact (comap_eq_bot_iff e.toEquiv).mp hq2
      · rw [stageQuotientEquiv_of_odd G hev] at hq1; exact hq1
    · by_cases hev : Even n
      · rw [stageQuotientEquiv_of_even G hev] at hq1; exact hq1
      · have hev1 : Even (n + 1) := Nat.even_add_one.mpr hev
        rw [stageQuotientEquiv_of_even G hev1] at hq2
        rw [← Iso.closedTwinEquiv_comap e] at hq2
        exact (comap_eq_bot_iff e.toEquiv).mp hq2
  exact eq_maxSiblingPartition_of_isSiblingPartition_not_hasTwinPair
    (isSiblingPartition_stageSetoid G n) htf

private lemma stageSetoid_eq_maxSiblingPartition_of_le (G : SimpleGraph V)
    {k m : ℕ} (hk : stageSetoid G k = maxSiblingPartition G) (hkm : k ≤ m) :
    stageSetoid G m = maxSiblingPartition G :=
  le_antisymm (stageSetoid_le_maxSiblingPartition G m) (hk ▸ stageSetoid_mono G hkm)

/-- On any finite simple graph `G`, the alternating open/closed twin-reduction sequence
stabilizes at `maxSiblingPartition G` by stage `2 * Nat.card V`. -/
theorem stageSetoid_two_mul_card_eq_maxSiblingPartition [Finite V] (G : SimpleGraph V) :
    stageSetoid G (2 * Nat.card V) = maxSiblingPartition G := by
  by_cases hem : IsEmpty V
  · ext u _; exact (hem.false u).elim
  · have hne : Nonempty V := not_isEmpty_iff.mp hem
    suffices ∀ k : ℕ, stageSetoid G (2 * k) = maxSiblingPartition G ∨
        Nat.card (Quotient (stageSetoid G (2 * k))) + k ≤ Nat.card V by
      refine (this (Nat.card V)).resolve_right fun hcard ↦ ?_
      have : Nonempty (Quotient (stageSetoid G (2 * Nat.card V))) := ⟨⟦Classical.arbitrary V⟧⟩
      let _ : Fintype (Quotient (stageSetoid G (2 * Nat.card V))) := Fintype.ofFinite _
      have hpos : 0 < Nat.card (Quotient (stageSetoid G (2 * Nat.card V))) := by
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
      omega
    intro k
    induction k with
    | zero =>
      right; simp only [mul_zero, add_zero]
      let _ : Fintype V := Fintype.ofFinite V
      let _ : Fintype (Quotient (stageSetoid G 0)) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_surjective (Quotient.mk (stageSetoid G 0)) Quotient.mk_surjective
    | @succ k ih =>
      rcases ih with hk | hk
      · exact Or.inl (stageSetoid_eq_maxSiblingPartition_of_le G hk (by omega))
      · by_cases hstab : stageSetoid G (2 * (k + 1)) = stageSetoid G (2 * k)
        · exact Or.inl (stageSetoid_eq_maxSiblingPartition_of_le G
            (stageSetoid_eq_maxSiblingPartition_of_eq_add_two G (2 * k)
              (by simpa [mul_add] using hstab)) (by omega))
        · have hlt := card_quotient_lt_of_lt (lt_of_le_of_ne
            (stageSetoid_mono G (by omega : 2 * k ≤ 2 * (k + 1))) (fun heq ↦ hstab heq.symm))
          right; omega

end OpenClosedTwinAndStages

/-! ### Direct-product-of-symmetric-groups factors and normal series -/

section DirectProductSymmFactorsAndNormalSeries

variable {V : Type*}

/-- Embedding of the direct product of symmetric groups on the classes of any `Q ≤ twinEquiv G`
into `G ≃g G`. -/
def classPermToAutOfLe (G : SimpleGraph V) (Q : Setoid V) (hQ : Q ≤ twinEquiv G) :
    (∀ c : Quotient Q, Equiv.Perm {v : V // ⟦v⟧ = c}) →* (G ≃g G) where
  toFun σ :=
    { toEquiv := (Equiv.sigmaFiberEquiv (Quotient.mk Q)).permCongr (Equiv.sigmaCongrRight σ)
      map_rel_iff' := by
        exact map_rel_iff_of_perm_twinEquiv _ fun v ↦
          hQ (Q.symm (Quotient.exact (σ ⟦v⟧ ⟨v, rfl⟩).2)) }
  map_one' := by ext v; rfl
  map_mul' σ τ := by
    let fib := Equiv.sigmaFiberEquiv (Quotient.mk Q)
    apply RelIso.toEquiv_injective
    change fib.permCongrHom (Equiv.Perm.sigmaCongrRightHom _ (σ * τ)) =
      fib.permCongrHom (Equiv.Perm.sigmaCongrRightHom _ σ) *
        fib.permCongrHom (Equiv.Perm.sigmaCongrRightHom _ τ)
    rw [map_mul, map_mul]

/-- Evaluating `classPermToAutOfLe G Q hQ σ` on a vertex `v : V`. -/
@[simp]
theorem classPermToAutOfLe_apply (G : SimpleGraph V) (Q : Setoid V) (hQ : Q ≤ twinEquiv G)
    (σ : ∀ c : Quotient Q, Equiv.Perm {v : V // ⟦v⟧ = c}) (v : V) :
    classPermToAutOfLe G Q hQ σ v = (σ ⟦v⟧ ⟨v, rfl⟩).1 := rfl

/-- `classPermToAutOfLe G Q hQ` is injective. -/
theorem classPermToAutOfLe_injective (G : SimpleGraph V) (Q : Setoid V) (hQ : Q ≤ twinEquiv G) :
    Function.Injective (classPermToAutOfLe G Q hQ) := by
  intro σ τ h; ext c ⟨v, hv⟩; subst hv; exact congrArg (fun f : G ≃g G ↦ (f v : V)) h

/-- Every automorphism in the image of `classPermToAutOfLe G Q hQ` lies in
`partFixSubgroup G Q hQ_inv`. -/
theorem classPermToAutOfLe_mem_partFixSubgroup (G : SimpleGraph V) (Q : Setoid V)
    (hQ : Q ≤ twinEquiv G) (hQ_inv : ∀ g : G ≃g G, Q.comap g = Q)
    (σ : ∀ c : Quotient Q, Equiv.Perm {v : V // ⟦v⟧ = c}) :
    classPermToAutOfLe G Q hQ σ ∈ partFixSubgroup G Q hQ_inv :=
  mem_partFixSubgroup_iff_mk.mpr fun v ↦ (σ ⟦v⟧ ⟨v, rfl⟩).2

/-- An automorphism `g : G ≃g G` belongs to the range of `classPermToAutOfLe G Q hQ` iff `g`
preserves every `Q`-equivalence class. -/
theorem mem_range_classPermToAutOfLe_iff (G : SimpleGraph V) (Q : Setoid V) (hQ : Q ≤ twinEquiv G)
    {g : G ≃g G} :
    g ∈ (classPermToAutOfLe G Q hQ).range ↔ ∀ v : V, (⟦g v⟧ : Quotient Q) = ⟦v⟧ := by
  refine ⟨fun ⟨σ, hσ⟩ v ↦ hσ ▸ (σ ⟦v⟧ ⟨v, rfl⟩).2, fun hg ↦ ?_⟩
  have hg_symm : ∀ v : V, (⟦g.symm v⟧ : Quotient Q) = ⟦v⟧ := fun v ↦ by
    simpa only [RelIso.apply_symm_apply] using (hg (g.symm v)).symm
  refine ⟨fun c ↦
    { toFun := fun ⟨v, hv⟩ ↦ ⟨g v, (hg v).trans hv⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨g.symm v, (hg_symm v).trans hv⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (g.symm_apply_apply v)
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (g.apply_symm_apply v) }, ?_⟩
  ext v; rfl

/-- Canonical group isomorphism between `partFixSubgroup G Q hQ_inv` and the direct product of
symmetric groups on the `Q`-classes whenever `Q ≤ twinEquiv G`. -/
noncomputable def partFixSubgroupMulEquivOfLe (G : SimpleGraph V) (Q : Setoid V)
    (hQ : Q ≤ twinEquiv G) (hQ_inv : ∀ g : G ≃g G, Q.comap g = Q) :
    ↥(partFixSubgroup G Q hQ_inv) ≃*
      (∀ c : Quotient Q, Equiv.Perm {v : V // ⟦v⟧ = c}) :=
  let φ : (∀ c : Quotient Q, Equiv.Perm {v : V // ⟦v⟧ = c}) →* ↥(partFixSubgroup G Q hQ_inv) :=
    (classPermToAutOfLe G Q hQ).codRestrict (partFixSubgroup G Q hQ_inv)
      (classPermToAutOfLe_mem_partFixSubgroup G Q hQ hQ_inv)
  have hbij : Function.Bijective φ := by
    refine ⟨fun σ τ h ↦ classPermToAutOfLe_injective G Q hQ (congrArg Subtype.val h), ?_⟩
    rintro ⟨g, hg⟩
    obtain ⟨σ, hσ⟩ := (mem_range_classPermToAutOfLe_iff G Q hQ).mpr
      (mem_partFixSubgroup_iff_mk.mp hg)
    exact ⟨σ, Subtype.ext hσ⟩
  (MulEquiv.ofBijective φ hbij).symm

/-- For an `Aut(G)`-invariant setoid `P` and a quotient setoid `Q` on `Quotient P`,
`fiberIsoRefinement G P Q` relates two `P`-classes `p, q` iff `Q p q` and their induced subgraphs
in `G` are isomorphic. -/
def fiberIsoRefinement (G : SimpleGraph V) (P : Setoid V) (Q : Setoid (Quotient P)) :
    Setoid (Quotient P) where
  r p q := Q p q ∧ Nonempty (G.induce {v : V | ⟦v⟧ = p} ≃g G.induce {v : V | ⟦v⟧ = q})
  iseqv :=
    { refl := fun p ↦ ⟨Q.refl p, ⟨RelIso.refl _⟩⟩
      symm := fun ⟨hpq, ⟨e⟩⟩ ↦ ⟨Q.symm hpq, ⟨e.symm⟩⟩
      trans := fun ⟨hpq, ⟨e₁⟩⟩ ⟨hqr, ⟨e₂⟩⟩ ↦ ⟨Q.trans hpq hqr, ⟨e₁.trans e₂⟩⟩ }

/-- Equivalence unfolding `fiberIsoRefinement`. -/
@[simp]
theorem fiberIsoRefinement_iff {G : SimpleGraph V} {P : Setoid V} {Q : Setoid (Quotient P)}
    {p q : Quotient P} :
    fiberIsoRefinement G P Q p q ↔
      Q p q ∧ Nonempty (G.induce {v : V | ⟦v⟧ = p} ≃g G.induce {v : V | ⟦v⟧ = q}) := Iff.rfl

/-- `fiberIsoRefinement G P Q` refines `Q`. -/
theorem fiberIsoRefinement_le (G : SimpleGraph V) (P : Setoid V) (Q : Setoid (Quotient P)) :
    fiberIsoRefinement G P Q ≤ Q := fun _ _ h ↦ h.1

private def inducedFiberIsoOfAut {G : SimpleGraph V} {P : Setoid V}
    (hP_inv : ∀ g : G ≃g G, P.comap g = P) (g : G ≃g G) (q : Quotient P) :
    G.induce {v : V | ⟦v⟧ = q} ≃g
      G.induce {v : V | ⟦v⟧ = quotientActionHom G P hP_inv g q} where
  toFun := fun ⟨v, hv⟩ ↦ ⟨g v, by rw [← hv]; rfl⟩
  invFun := fun ⟨w, hw⟩ ↦ ⟨g.symm w, by
    change (⟦w⟧ : Quotient P) = quotientActionHom G P hP_inv g q at hw
    have hw' : quotientActionHom G P hP_inv g ⟦g.symm w⟧ =
        quotientActionHom G P hP_inv g q := by
      simpa only [quotientActionHom_apply_mk, RelIso.apply_symm_apply] using hw
    exact (quotientActionHom G P hP_inv g).injective hw'⟩
  left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (g.symm_apply_apply v)
  right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (g.apply_symm_apply w)
  map_rel_iff' := fun {_ _} ↦ g.map_adj_iff

private lemma quotientActionHom_mem_fiberIsoRefinement {G : SimpleGraph V} {P : Setoid V}
    (hP_inv : ∀ g : G ≃g G, P.comap g = P) {Q : Setoid (Quotient P)}
    (hQ_inv : ∀ ψ : quotientGraph G P ≃g quotientGraph G P, Q.comap ψ = Q)
    {g : G ≃g G} (hg : g ∈ partFixSubgroup G (liftSetoid P Q)
      (liftSetoid_comap_aut G P Q hP_inv hQ_inv)) (q : Quotient P) :
    fiberIsoRefinement G P Q (quotientActionHom G P hP_inv g q) q := by
  obtain ⟨v, rfl⟩ := Quotient.exists_rep q
  exact ⟨mem_partFixSubgroup_iff.mp hg v, ⟨(inducedFiberIsoOfAut hP_inv g ⟦v⟧).symm⟩⟩

/-- Forward homomorphism from `partFixSubgroup G (liftSetoid P Q) _` onto the direct product of
symmetric groups over classes of `fiberIsoRefinement G P Q`. -/
def liftStepQuotientHom (G : SimpleGraph V) (P : Setoid V) (Q : Setoid (Quotient P))
    (hP_inv : ∀ g : G ≃g G, P.comap g = P)
    (hQ_inv : ∀ ψ : quotientGraph G P ≃g quotientGraph G P, Q.comap ψ = Q) :
    ↥(partFixSubgroup G (liftSetoid P Q) (liftSetoid_comap_aut G P Q hP_inv hQ_inv)) →*
      (∀ c : Quotient (fiberIsoRefinement G P Q),
        Equiv.Perm {q : Quotient P // ⟦q⟧ = c}) where
  toFun g c :=
    let ψ := quotientActionHom G P hP_inv g.1
    { toFun := fun ⟨q, hq⟩ ↦ ⟨ψ q, by
        exact (Quotient.sound
          (quotientActionHom_mem_fiberIsoRefinement hP_inv hQ_inv g.2 q)).trans hq⟩
      invFun := fun ⟨q, hq⟩ ↦ ⟨ψ.symm q, by
        have hrel := quotientActionHom_mem_fiberIsoRefinement hP_inv hQ_inv g.2 (ψ.symm q)
        rw [ψ.apply_symm_apply q] at hrel
        exact (Quotient.sound ((fiberIsoRefinement G P Q).symm hrel)).trans hq⟩
      left_inv := fun ⟨q, _⟩ ↦ Subtype.ext (ψ.symm_apply_apply q)
      right_inv := fun ⟨q, _⟩ ↦ Subtype.ext (ψ.apply_symm_apply q) }
  map_one' := by ext c ⟨q, _⟩; simp
  map_mul' g₁ g₂ := by ext c ⟨q, _⟩; simp

/-- Evaluating `liftStepQuotientHom` yields `quotientActionHom G P hP_inv g.1 q.1`. -/
@[simp]
theorem liftStepQuotientHom_apply_val (G : SimpleGraph V) (P : Setoid V) (Q : Setoid (Quotient P))
    (hP_inv : ∀ g : G ≃g G, P.comap g = P)
    (hQ_inv : ∀ ψ : quotientGraph G P ≃g quotientGraph G P, Q.comap ψ = Q)
    (g : ↥(partFixSubgroup G (liftSetoid P Q) (liftSetoid_comap_aut G P Q hP_inv hQ_inv)))
    (c : Quotient (fiberIsoRefinement G P Q)) (q : {q : Quotient P // ⟦q⟧ = c}) :
    (liftStepQuotientHom G P Q hP_inv hQ_inv g c q).1 = quotientActionHom G P hP_inv g.1 q.1 :=
  rfl

/-- Kernel of `liftStepQuotientHom G P Q hP_inv hQ_inv`: precisely `N.subgroupOf N'`. -/
theorem ker_liftStepQuotientHom (G : SimpleGraph V) (P : Setoid V) (Q : Setoid (Quotient P))
    (hP_inv : ∀ g : G ≃g G, P.comap g = P)
    (hQ_inv : ∀ ψ : quotientGraph G P ≃g quotientGraph G P, Q.comap ψ = Q) :
    (liftStepQuotientHom G P Q hP_inv hQ_inv).ker =
      (partFixSubgroup G P hP_inv).subgroupOf
        (partFixSubgroup G (liftSetoid P Q) (liftSetoid_comap_aut G P Q hP_inv hQ_inv)) := by
  ext ⟨g, hg⟩
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_partFixSubgroup_iff_mk]
  constructor
  · intro hker v
    have hpt := congrArg (fun σ ↦ (σ ⟦(⟦v⟧ : Quotient P)⟧ ⟨⟦v⟧, rfl⟩).1) hker
    simpa [liftStepQuotientHom_apply_val] using hpt
  · intro hfix; ext c ⟨q, hq⟩; obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    simp [liftStepQuotientHom_apply_val, hfix v]

private noncomputable def fiberIsoBase {G : SimpleGraph V} {P : Setoid V} {Q : Setoid (Quotient P)}
    (c : Quotient (fiberIsoRefinement G P Q)) (q : {q : Quotient P // ⟦q⟧ = c}) :
    G.induce {v : V | ⟦v⟧ = c.out} ≃g G.induce {v : V | ⟦v⟧ = q.1} :=
  Classical.choice (Quotient.exact ((Quotient.out_eq c).trans q.2.symm)).2

private lemma fiberIsoBase_congr {G : SimpleGraph V} {P : Setoid V} {Q : Setoid (Quotient P)}
    {c₁ c₂ : Quotient (fiberIsoRefinement G P Q)} (hc : c₁ = c₂)
    {q₁ : {q : Quotient P // ⟦q⟧ = c₁}} {q₂ : {q : Quotient P // ⟦q⟧ = c₂}} (hq : q₁.1 = q₂.1)
    {w₁ : {v : V | ⟦v⟧ = q₁.1}} {w₂ : {v : V | ⟦v⟧ = q₂.1}} (hw : w₁.1 = w₂.1)
    (τ : ∀ c : Quotient (fiberIsoRefinement G P Q), Equiv.Perm {q : Quotient P // ⟦q⟧ = c}) :
    (fiberIsoBase c₁ (τ c₁ q₁) ((fiberIsoBase c₁ q₁).symm w₁)).1 =
      (fiberIsoBase c₂ (τ c₂ q₂) ((fiberIsoBase c₂ q₂).symm w₂)).1 := by
  subst hc; cases Subtype.ext hq; cases Subtype.ext hw; rfl

private lemma liftPermViaFibers_inv_aux {G : SimpleGraph V} {P : Setoid V}
    (Q : Setoid (Quotient P))
    (τ₁ τ₂ : ∀ c : Quotient (fiberIsoRefinement G P Q), Equiv.Perm {q : Quotient P // ⟦q⟧ = c})
    (hinv : ∀ c q, τ₂ c (τ₁ c q) = q) (v : V) :
    let step (τ : ∀ c : Quotient (fiberIsoRefinement G P Q),
        Equiv.Perm {q : Quotient P // ⟦q⟧ = c}) (u : V) : V :=
      (fiberIsoBase (⟦(⟦u⟧ : Quotient P)⟧) (τ ⟦(⟦u⟧ : Quotient P)⟧ ⟨⟦u⟧, rfl⟩)
        ((fiberIsoBase (⟦(⟦u⟧ : Quotient P)⟧) ⟨⟦u⟧, rfl⟩).symm ⟨u, rfl⟩)).1
    step τ₂ (step τ₁ v) = v := by
  intro step
  let q : Quotient P := ⟦v⟧
  let c : Quotient (fiberIsoRefinement G P Q) := ⟦q⟧
  let q' : {q : Quotient P // ⟦q⟧ = c} := τ₁ c ⟨q, rfl⟩
  let x := (fiberIsoBase (G := G) (P := P) (Q := Q) c ⟨q, rfl⟩).symm ⟨v, rfl⟩
  let w : V := step τ₁ v
  have hqw : (⟦w⟧ : Quotient P) = q'.1 := (fiberIsoBase c q' x).2
  have hcw : (⟦(⟦w⟧ : Quotient P)⟧ : Quotient (fiberIsoRefinement G P Q)) = c := by
    rw [hqw]; exact q'.2
  have h1 := fiberIsoBase_congr (G := G) (P := P) (Q := Q) hcw
    (q₁ := ⟨⟦w⟧, rfl⟩) (q₂ := q') hqw (w₁ := ⟨w, rfl⟩) (w₂ := fiberIsoBase c q' x) rfl τ₂
  change (fiberIsoBase ⟦(⟦w⟧ : Quotient P)⟧ (τ₂ ⟦(⟦w⟧ : Quotient P)⟧ ⟨⟦w⟧, rfl⟩)
    ((fiberIsoBase ⟦(⟦w⟧ : Quotient P)⟧ ⟨⟦w⟧, rfl⟩).symm ⟨w, rfl⟩)).1 = v
  rw [h1]
  dsimp only [q']
  rw [hinv c ⟨q, rfl⟩]
  have h2 : (fiberIsoBase c (τ₁ c ⟨q, rfl⟩)).symm (fiberIsoBase c (τ₁ c ⟨q, rfl⟩) x) = x :=
    (fiberIsoBase c (τ₁ c ⟨q, rfl⟩)).symm_apply_apply x
  rw [h2]
  exact congrArg Subtype.val ((fiberIsoBase c ⟨q, rfl⟩).apply_symm_apply ⟨v, rfl⟩)

private noncomputable def liftPermViaFibers {G : SimpleGraph V} {P : Setoid V}
    (Q : Setoid (Quotient P))
    (σ : ∀ c : Quotient (fiberIsoRefinement G P Q), Equiv.Perm {q : Quotient P // ⟦q⟧ = c}) :
    Equiv.Perm V where
  toFun v := (fiberIsoBase (⟦(⟦v⟧ : Quotient P)⟧) (σ ⟦(⟦v⟧ : Quotient P)⟧ ⟨⟦v⟧, rfl⟩)
    ((fiberIsoBase (⟦(⟦v⟧ : Quotient P)⟧) ⟨⟦v⟧, rfl⟩).symm ⟨v, rfl⟩)).1
  invFun v := (fiberIsoBase (⟦(⟦v⟧ : Quotient P)⟧) ((σ ⟦(⟦v⟧ : Quotient P)⟧).symm ⟨⟦v⟧, rfl⟩)
    ((fiberIsoBase (⟦(⟦v⟧ : Quotient P)⟧) ⟨⟦v⟧, rfl⟩).symm ⟨v, rfl⟩)).1
  left_inv v := liftPermViaFibers_inv_aux Q σ (fun c ↦ (σ c).symm)
    (fun c q ↦ (σ c).symm_apply_apply q) v
  right_inv v := liftPermViaFibers_inv_aux Q (fun c ↦ (σ c).symm) σ
    (fun c q ↦ (σ c).apply_symm_apply q) v

/-- `liftStepQuotientHom G P Q hP_inv hQ_inv` is surjective whenever `P` is a modular setoid of `G`
and `Q ≤ twinEquiv (quotientGraph G P)`. -/
theorem liftStepQuotientHom_surjective (G : SimpleGraph V) (P : Setoid V) (Q : Setoid (Quotient P))
    (hP_mod : IsModularSetoid G P) (hP_inv : ∀ g : G ≃g G, P.comap g = P)
    (hQ_le : Q ≤ twinEquiv (quotientGraph G P))
    (hQ_inv : ∀ ψ : quotientGraph G P ≃g quotientGraph G P, Q.comap ψ = Q) :
    Function.Surjective (liftStepQuotientHom G P Q hP_inv hQ_inv) := by
  intro σ
  have hR_le : fiberIsoRefinement G P Q ≤ twinEquiv (quotientGraph G P) :=
    (fiberIsoRefinement_le G P Q).trans hQ_le
  let ψ : quotientGraph G P ≃g quotientGraph G P :=
    classPermToAutOfLe (quotientGraph G P) (fiberIsoRefinement G P Q) hR_le σ
  let f : Equiv.Perm V := liftPermViaFibers Q σ
  have hf_mk : ∀ v : V, (⟦f v⟧ : Quotient P) = ψ ⟦v⟧ := fun v ↦
    (fiberIsoBase ⟦(⟦v⟧ : Quotient P)⟧ (σ ⟦(⟦v⟧ : Quotient P)⟧ ⟨⟦v⟧, rfl⟩)
      ((fiberIsoBase ⟦(⟦v⟧ : Quotient P)⟧ ⟨⟦v⟧, rfl⟩).symm ⟨v, rfl⟩)).2
  have hf_adj : ∀ {u v : V}, G.Adj (f u) (f v) ↔ G.Adj u v := by
    intro u v
    by_cases hPuv : P u v
    · have hquv : (⟦v⟧ : Quotient P) = ⟦u⟧ := (Quotient.sound hPuv).symm
      have hcuv : (⟦(⟦v⟧ : Quotient P)⟧ : Quotient (fiberIsoRefinement G P Q)) = ⟦⟦u⟧⟧ :=
        @congrArg _ _ _ _ (Quotient.mk (fiberIsoRefinement G P Q)) hquv
      let c₀ : Quotient (fiberIsoRefinement G P Q) := ⟦⟦u⟧⟧
      let q₀ : {q : Quotient P // ⟦q⟧ = c₀} := ⟨⟦u⟧, rfl⟩
      let iso := (fiberIsoBase (G := G) (P := P) (Q := Q) c₀ q₀).symm.trans
        (fiberIsoBase (G := G) (P := P) (Q := Q) c₀ (σ c₀ q₀))
      have hu' : f u = (iso ⟨u, rfl⟩).1 := rfl
      have hv' : f v = (iso ⟨v, hquv⟩).1 :=
        fiberIsoBase_congr (G := G) (P := P) (Q := Q) hcuv hquv rfl σ
      rw [hu', hv']; exact iso.map_rel_iff
    · have hneP : (⟦u⟧ : Quotient P) ≠ ⟦v⟧ := fun heq ↦ hPuv (Quotient.exact heq)
      have hnePf : (⟦f u⟧ : Quotient P) ≠ ⟦f v⟧ := by
        rw [hf_mk u, hf_mk v]; exact ψ.injective.ne hneP
      have hnP_fuv : ¬ P (f u) (f v) := fun hrel ↦ hnePf (Quotient.sound hrel)
      have hq : (quotientGraph G P).Adj ⟦f u⟧ ⟦f v⟧ ↔ (quotientGraph G P).Adj ⟦u⟧ ⟦v⟧ := by
        rw [hf_mk u, hf_mk v]; exact ψ.map_rel_iff
      rw [hP_mod.quotientGraph_adj_mk, hP_mod.quotientGraph_adj_mk] at hq
      simpa only [hnP_fuv, hPuv, not_false_eq_true, true_and] using hq
  let g : G ≃g G := { toEquiv := f, map_rel_iff' := hf_adj }
  have hg_mem : g ∈ partFixSubgroup G (liftSetoid P Q)
      (liftSetoid_comap_aut G P Q hP_inv hQ_inv) := by
    rw [mem_partFixSubgroup_iff]; intro v; change Q ⟦f v⟧ ⟦v⟧; rw [hf_mk v]
    exact (fiberIsoRefinement_le G P Q) (Quotient.exact (σ ⟦(⟦v⟧ : Quotient P)⟧ ⟨⟦v⟧, rfl⟩).2)
  refine ⟨⟨g, hg_mem⟩, ?_⟩
  ext c ⟨q, hq⟩; obtain ⟨v, rfl⟩ := Quotient.exists_rep q
  change (⟦f v⟧ : Quotient P) = (σ c ⟨⟦v⟧, hq⟩).1; rw [hf_mk v]; subst hq; rfl

/-- Factor group isomorphism for a single lifting step `P → liftSetoid P Q`. -/
noncomputable def liftStepFactorMulEquiv (G : SimpleGraph V) (P : Setoid V)
    (Q : Setoid (Quotient P)) (hP_mod : IsModularSetoid G P)
    (hP_inv : ∀ g : G ≃g G, P.comap g = P) (hQ_le : Q ≤ twinEquiv (quotientGraph G P))
    (hQ_inv : ∀ ψ : quotientGraph G P ≃g quotientGraph G P, Q.comap ψ = Q) :
    have : ((partFixSubgroup G P hP_inv).subgroupOf
        (partFixSubgroup G (liftSetoid P Q) (liftSetoid_comap_aut G P Q hP_inv hQ_inv))).Normal :=
      Subgroup.normal_subgroupOf
    ↥(partFixSubgroup G (liftSetoid P Q) (liftSetoid_comap_aut G P Q hP_inv hQ_inv)) ⧸
      (partFixSubgroup G P hP_inv).subgroupOf
        (partFixSubgroup G (liftSetoid P Q) (liftSetoid_comap_aut G P Q hP_inv hQ_inv)) ≃*
      (∀ c : Quotient (fiberIsoRefinement G P Q),
        Equiv.Perm {q : Quotient P // ⟦q⟧ = c}) :=
  QuotientGroup.liftEquiv _
    (liftStepQuotientHom_surjective G P Q hP_mod hP_inv hQ_le hQ_inv)
    (ker_liftStepQuotientHom G P Q hP_inv hQ_inv).symm

/-- Normal subgroup `N_n` of `G ≃g G` fixing all parts of `stageSetoid G n`. -/
def seriesSubgroup (G : SimpleGraph V) (n : ℕ) : Subgroup (G ≃g G) :=
  partFixSubgroup G (stageSetoid G n) (stageSetoid_comap_aut G n)

/-- Definitional expansion of `seriesSubgroup`. -/
theorem seriesSubgroup_def (G : SimpleGraph V) (n : ℕ) :
    seriesSubgroup G n = partFixSubgroup G (stageSetoid G n) (stageSetoid_comap_aut G n) := rfl

/-- Each stage subgroup `seriesSubgroup G n` is normal in `G ≃g G`. -/
instance instNormalSeriesSubgroup (G : SimpleGraph V) (n : ℕ) : (seriesSubgroup G n).Normal :=
  instNormalPartFixSubgroup G (stageSetoid G n) (stageSetoid_comap_aut G n)

/-- The chain `seriesSubgroup G` is monotone in `n : ℕ`. -/
theorem seriesSubgroup_mono (G : SimpleGraph V) : Monotone (seriesSubgroup G) :=
  fun _ _ hmn ↦ partFixSubgroup_mono G _ _ (stageSetoid_mono G hmn)

/-- Every stage subgroup `seriesSubgroup G n` is contained in `siblingFixSubgroup G`. -/
theorem seriesSubgroup_le_siblingFixSubgroup (G : SimpleGraph V) (n : ℕ) :
    seriesSubgroup G n ≤ siblingFixSubgroup G :=
  partFixSubgroup_le_siblingFixSubgroup G (isSiblingPartition_stageSetoid G n)
    (stageSetoid_comap_aut G n)

/-- On any finite graph `G`, `seriesSubgroup G (2 * Nat.card V)` equals `siblingFixSubgroup G`. -/
theorem seriesSubgroup_two_mul_card_eq [Finite V] (G : SimpleGraph V) :
    seriesSubgroup G (2 * Nat.card V) = siblingFixSubgroup G := by
  ext g
  simp only [seriesSubgroup_def, mem_partFixSubgroup_iff, mem_siblingFixSubgroup_iff,
    stageSetoid_two_mul_card_eq_maxSiblingPartition]

/-- At stage `0`, `seriesSubgroup G 0` is isomorphic to the direct product of symmetric groups on
the open-twin classes of `G`. -/
noncomputable def seriesSubgroupZeroMulEquiv (G : SimpleGraph V) :
    ↥(seriesSubgroup G 0) ≃*
      (∀ c : Quotient (openTwinEquiv G), Equiv.Perm {v : V // ⟦v⟧ = c}) :=
  partFixSubgroupMulEquivOfLe G (openTwinEquiv G) (openTwinEquiv_le_twinEquiv G)
    (openTwinEquiv_comap_aut G)

/-- Fiber-isomorphism refinement of `stageQuotientEquiv G n` on `Quotient (stageSetoid G n)`. -/
def stageFiberEquiv (G : SimpleGraph V) (n : ℕ) : Setoid (Quotient (stageSetoid G n)) :=
  fiberIsoRefinement G (stageSetoid G n) (stageQuotientEquiv G n)

/-- Definitional expansion of `stageFiberEquiv`. -/
theorem stageFiberEquiv_def (G : SimpleGraph V) (n : ℕ) :
    stageFiberEquiv G n = fiberIsoRefinement G (stageSetoid G n) (stageQuotientEquiv G n) := rfl

/-- Two `stageSetoid G n`-classes are `stageFiberEquiv G n`-equivalent iff they are related by
`stageQuotientEquiv G n` and their induced subgraphs in `G` are isomorphic. -/
@[simp]
theorem stageFiberEquiv_iff {G : SimpleGraph V} {n : ℕ} {p q : Quotient (stageSetoid G n)} :
    stageFiberEquiv G n p q ↔ stageQuotientEquiv G n p q ∧
      Nonempty (G.induce {v : V | ⟦v⟧ = p} ≃g G.induce {v : V | ⟦v⟧ = q}) := Iff.rfl

/-- At each step `n → n + 1`, the factor group `seriesSubgroup G (n + 1) / seriesSubgroup G n` is
isomorphic to a direct product of symmetric groups on the `stageFiberEquiv G n` classes. -/
noncomputable def seriesSubgroupSuccFactorMulEquiv (G : SimpleGraph V) (n : ℕ) :
    ↥(seriesSubgroup G (n + 1)) ⧸ (seriesSubgroup G n).subgroupOf (seriesSubgroup G (n + 1)) ≃*
      (∀ c : Quotient (stageFiberEquiv G n),
        Equiv.Perm {q : Quotient (stageSetoid G n) // ⟦q⟧ = c}) :=
  let hP_mod := (isSiblingPartition_stageSetoid G n).isModularSetoid
  let hP_inv := stageSetoid_comap_aut G n
  let hQ_le := stageQuotientEquiv_le_twinEquiv G n
  let hQ_inv := stageQuotientEquiv_comap_aut G n
  have h1 : partFixSubgroup G (liftSetoid (stageSetoid G n) (stageQuotientEquiv G n))
      (liftSetoid_comap_aut G (stageSetoid G n) (stageQuotientEquiv G n) hP_inv hQ_inv) =
      seriesSubgroup G (n + 1) := by
    ext g; simp [seriesSubgroup_def, stageSetoid_succ, mem_partFixSubgroup_iff]
  (QuotientGroup.equivQuotientSubgroupOfOfEq rfl h1.symm).trans
    (liftStepFactorMulEquiv G (stageSetoid G n) (stageQuotientEquiv G n) hP_mod hP_inv hQ_le
      hQ_inv)

/-- Canonical isomorphism between `(K.map (QuotientGroup.mk' H))` in `G ⧸ H` and
`↥K ⧸ H.subgroupOf K` for any subgroups `H, K` with `H.Normal`. -/
noncomputable def subgroupMapQuotientMkMulEquiv {G : Type*} [Group G]
    (H K : Subgroup G) [H.Normal] :
    ↥(K.map (QuotientGroup.mk' H)) ≃* ↥K ⧸ H.subgroupOf K :=
  let φ : ↥K →* ↥(K.map (QuotientGroup.mk' H)) :=
    ((QuotientGroup.mk' H).comp K.subtype).codRestrict _ fun ⟨x, hx⟩ ↦ ⟨x, hx, rfl⟩
  have hsurj : Function.Surjective φ := by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hker : H.subgroupOf K = φ.ker := by
    ext ⟨x, hx⟩
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, Subtype.ext_iff]
    exact (QuotientGroup.eq_one_iff x).symm
  (QuotientGroup.liftEquiv (H.subgroupOf K) hsurj hker).symm

/-- Viewed inside `(G ≃g G) ⧸ seriesSubgroup G n`, the subgroup
`(seriesSubgroup G (n + 1)).map (QuotientGroup.mk' (seriesSubgroup G n))` is isomorphic to a direct
product of symmetric groups. -/
noncomputable def seriesSubgroupMapQuotientMulEquiv (G : SimpleGraph V) (n : ℕ) :
    ↥((seriesSubgroup G (n + 1)).map (QuotientGroup.mk' (seriesSubgroup G n))) ≃*
      (∀ c : Quotient (stageFiberEquiv G n),
        Equiv.Perm {q : Quotient (stageSetoid G n) // ⟦q⟧ = c}) :=
  (subgroupMapQuotientMkMulEquiv (seriesSubgroup G n) (seriesSubgroup G (n + 1))).trans
    (seriesSubgroupSuccFactorMulEquiv G n)

/-- Finite normal series `⊥ = H₀ ⊴ H₁ ⊴ ⋯ ⊴ H_m = ⊤` of `siblingFixSubgroup G` obtained from
alternating open-twin and closed-twin reduction stages. -/
noncomputable def siblingNormalSeries [Finite V] (G : SimpleGraph V) :
    Subgroup.SubnormalSeries ↥(siblingFixSubgroup G) where
  toRelSeries :=
    { length := 2 * Nat.card V + 1
      toFun := fun ⟨i, _⟩ ↦ match i with
        | 0 => ⊥
        | k + 1 => (seriesSubgroup G k).subgroupOf (siblingFixSubgroup G)
      step := fun i ↦ by
        rcases i with ⟨_ | k, hi⟩
        · exact Subgroup.isNormalStep_bot _
        · have hN : ((seriesSubgroup G k).subgroupOf (siblingFixSubgroup G)).Normal :=
            Subgroup.normal_subgroupOf
          exact hN.isNormalStep
            (Subgroup.subgroupOf_mono _ (seriesSubgroup_mono G (Nat.le_succ k))) }
  head_eq_bot := rfl
  last_eq_top := by
    change (seriesSubgroup G (2 * Nat.card V)).subgroupOf (siblingFixSubgroup G) = ⊤
    rw [seriesSubgroup_two_mul_card_eq, Subgroup.subgroupOf_self]

/-- The length of `siblingNormalSeries G` is `2 * Nat.card V + 1`. -/
@[simp]
theorem siblingNormalSeries_length [Finite V] (G : SimpleGraph V) :
    (siblingNormalSeries G).length = 2 * Nat.card V + 1 := rfl

/-- Every term of `siblingNormalSeries G` is normal in `siblingFixSubgroup G`. -/
theorem siblingNormalSeries_normal [Finite V] (G : SimpleGraph V)
    (i : Fin ((siblingNormalSeries G).length + 1)) :
    ((siblingNormalSeries G) i).Normal := by
  rcases i with ⟨_ | k, hi⟩
  · change (⊥ : Subgroup ↥(siblingFixSubgroup G)).Normal; infer_instance
  · change ((seriesSubgroup G k).subgroupOf (siblingFixSubgroup G)).Normal
    exact Subgroup.normal_subgroupOf

/-- Every term of `siblingNormalSeries G`, viewed inside `G ≃g G`, is normal in `G ≃g G`. -/
theorem siblingNormalSeries_map_normal [Finite V] (G : SimpleGraph V)
    (i : Fin ((siblingNormalSeries G).length + 1)) :
    (((siblingNormalSeries G) i).map (siblingFixSubgroup G).subtype).Normal := by
  rcases i with ⟨_ | k, hi⟩
  · change ((⊥ : Subgroup ↥(siblingFixSubgroup G)).map (siblingFixSubgroup G).subtype).Normal
    rw [Subgroup.map_bot]; infer_instance
  · change (((seriesSubgroup G k).subgroupOf (siblingFixSubgroup G)).map
      (siblingFixSubgroup G).subtype).Normal
    have hk_le : k ≤ 2 * Nat.card V := by
      change k + 1 < (2 * Nat.card V + 1) + 1 at hi; omega
    rw [Subgroup.map_subgroupOf_eq_of_le
      ((seriesSubgroup_mono G hk_le).trans (seriesSubgroup_two_mul_card_eq G).le)]
    exact instNormalSeriesSubgroup G k

/-- Factor `0` of `siblingNormalSeries G` is isomorphic to the direct product of symmetric groups
on the open-twin classes of `G`. -/
noncomputable def siblingNormalSeriesFactorZeroMulEquiv [Finite V] (G : SimpleGraph V) :
    (siblingNormalSeries G).Factor ⟨0, by simp⟩ ≃*
      (∀ c : Quotient (openTwinEquiv G), Equiv.Perm {v : V // ⟦v⟧ = c}) :=
  let H₁ := (siblingNormalSeries G) ⟨1, by simp⟩
  let e₁ : (siblingNormalSeries G).Factor ⟨0, by simp⟩ ≃* ↥H₁ :=
    (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf H₁)).trans
      QuotientGroup.quotientBot
  let e₂ : ↥H₁ ≃* ↥(seriesSubgroup G 0) :=
    (MulEquiv.subgroupCongr (rfl : H₁ = (seriesSubgroup G 0).subgroupOf _)).trans
      (Subgroup.subgroupOfEquivOfLe (seriesSubgroup_le_siblingFixSubgroup G 0))
  (e₁.trans e₂).trans (seriesSubgroupZeroMulEquiv G)

/-- Factor `k + 1` of `siblingNormalSeries G` is isomorphic to the direct product of symmetric
groups on the `stageFiberEquiv G k` classes. -/
noncomputable def siblingNormalSeriesFactorSuccMulEquiv [Finite V] (G : SimpleGraph V)
    (k : ℕ) (hk : k + 1 < (siblingNormalSeries G).length) :
    (siblingNormalSeries G).Factor ⟨k + 1, hk⟩ ≃*
      (∀ c : Quotient (stageFiberEquiv G k),
        Equiv.Perm {q : Quotient (stageSetoid G k) // ⟦q⟧ = c}) := by
  let N := siblingFixSubgroup G
  let H_lo := (siblingNormalSeries G) (Fin.castSucc ⟨k + 1, hk⟩)
  let H_hi := (siblingNormalSeries G) (Fin.succ ⟨k + 1, hk⟩)
  have hNorm_lo : H_lo.Normal := siblingNormalSeries_normal G (Fin.castSucc ⟨k + 1, hk⟩)
  let e_hi : ↥H_hi ≃* ↥(seriesSubgroup G (k + 1)) :=
    (MulEquiv.subgroupCongr (rfl : H_hi = (seriesSubgroup G (k + 1)).subgroupOf N)).trans
      (Subgroup.subgroupOfEquivOfLe (seriesSubgroup_le_siblingFixSubgroup G (k + 1)))
  have hmap : (H_lo.subgroupOf H_hi).map (e_hi : ↥H_hi →* ↥(seriesSubgroup G (k + 1))) =
      (seriesSubgroup G k).subgroupOf (seriesSubgroup G (k + 1)) := by
    ext ⟨x, hx⟩
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf,
      show H_lo = (seriesSubgroup G k).subgroupOf N from rfl]
    constructor
    · rintro ⟨⟨y, _⟩, hy_mem, hxy⟩
      have hyx : y.1 = x := congrArg (fun z : ↥(seriesSubgroup G (k + 1)) ↦ z.1) hxy
      exact hyx ▸ hy_mem
    · intro hxk
      refine ⟨⟨⟨x, seriesSubgroup_le_siblingFixSubgroup G (k + 1) hx⟩, hx⟩, hxk, rfl⟩
  exact (QuotientGroup.congr (H_lo.subgroupOf H_hi)
    ((seriesSubgroup G k).subgroupOf (seriesSubgroup G (k + 1))) e_hi hmap).trans
    (seriesSubgroupSuccFactorMulEquiv G k)

/-- Every factor group of `siblingNormalSeries G` is isomorphic to a finite direct product of finite
symmetric groups. -/
theorem siblingNormalSeries_factor_isDirectProductPerm {V : Type u} [Finite V] (G : SimpleGraph V)
    (i : Fin (siblingNormalSeries G).length) :
    ∃ (ι : Type u) (_ : Finite ι) (α : ι → Type u) (_ : ∀ c, Finite (α c)),
      Nonempty ((siblingNormalSeries G).Factor i ≃* (∀ c : ι, Equiv.Perm (α c))) := by
  rcases i with ⟨_ | k, hi⟩
  · exact ⟨Quotient (openTwinEquiv G), inferInstance,
      fun c ↦ {v : V // ⟦v⟧ = c}, fun _ ↦ inferInstance,
      ⟨siblingNormalSeriesFactorZeroMulEquiv G⟩⟩
  · exact ⟨Quotient (stageFiberEquiv G k), inferInstance,
      fun c ↦ {q : Quotient (stageSetoid G k) // ⟦q⟧ = c}, fun _ ↦ inferInstance,
      ⟨siblingNormalSeriesFactorSuccMulEquiv G k hi⟩⟩

/-- Main application result for finite graphs `G`: `siblingFixSubgroup G` is a normal subgroup `N`
of `G ≃g G` such that `N` admits a normal series (with terms normal in both `N` and `G ≃g G`)
whose factors are finite direct products of symmetric groups, and `(G ≃g G) ⧸ N` embeds
injectively into the automorphism group of a finite twin-free graph. -/
theorem siblingFixSubgroup_normal_series_and_quotient_embedding {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    ∃ (N : Subgroup (G ≃g G)) (_ : N.Normal),
      N = siblingFixSubgroup G ∧
      (∃ s : Subgroup.SubnormalSeries ↥N,
        (∀ i : Fin (s.length + 1), (s i).Normal ∧ ((s i).map N.subtype).Normal) ∧
        ∀ i : Fin s.length,
          ∃ (ι : Type u) (_ : Finite ι) (α : ι → Type u) (_ : ∀ c, Finite (α c)),
            Nonempty (s.Factor i ≃* (∀ c : ι, Equiv.Perm (α c)))) ∧
      (∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W),
        ¬ H.HasTwinPair ∧
          ∃ φ : (G ≃g G) ⧸ N →* (H ≃g H), Function.Injective φ) :=
  ⟨siblingFixSubgroup G, siblingFixSubgroup_normal G, rfl,
    ⟨siblingNormalSeries G,
      fun i ↦ ⟨siblingNormalSeries_normal G i, siblingNormalSeries_map_normal G i⟩,
      siblingNormalSeries_factor_isDirectProductPerm G⟩,
    exists_injective_hom_aut_twinFree G⟩

end DirectProductSymmFactorsAndNormalSeries

/-! ### Extremal cases and concrete witnesses -/

section ExtremalCasesAndWitnesses

variable {V : Type*}

/-- If `maxSiblingPartition G = ⊥`, then `siblingFixSubgroup G = ⊥`. -/
theorem siblingFixSubgroup_eq_bot_of_maxSiblingPartition_eq_bot {G : SimpleGraph V}
    (h : maxSiblingPartition G = ⊥) : siblingFixSubgroup G = ⊥ := by
  ext g; rw [mem_siblingFixSubgroup_iff, h]; simp [RelIso.ext_iff]

/-- If `G` is a finite twin-free graph, then `siblingFixSubgroup G = ⊥`. -/
theorem siblingFixSubgroup_eq_bot_of_not_hasTwinPair [Finite V] {G : SimpleGraph V}
    (h : ¬ G.HasTwinPair) : siblingFixSubgroup G = ⊥ :=
  siblingFixSubgroup_eq_bot_of_maxSiblingPartition_eq_bot (maxSiblingPartition_eq_bot_iff.mpr h)

/-- If `G` has a pair of twins, then `siblingFixSubgroup G ≠ ⊥` (witnessed by `swapTwinsIso`). -/
theorem siblingFixSubgroup_ne_bot_of_hasTwinPair {G : SimpleGraph V} (h : G.HasTwinPair) :
    siblingFixSubgroup G ≠ ⊥ := by
  obtain ⟨u, v, huv⟩ := h
  let sw : G ≃g G := swapTwinsIso huv
  have hmem : sw ∈ siblingFixSubgroup G := by
    rw [mem_siblingFixSubgroup_iff]; intro w; classical
    by_cases hwu : w = u
    · subst hwu; rw [swapTwinsIso_apply_left]
      exact twinEquiv_le_maxSiblingPartition G (Or.inr huv.symm)
    · by_cases hwv : w = v
      · subst hwv; rw [swapTwinsIso_apply_right]
        exact twinEquiv_le_maxSiblingPartition G (Or.inr huv)
      · rw [swapTwinsIso_apply_of_ne huv hwu hwv]
  have hne : sw ≠ 1 := fun h1 ↦ huv.ne.symm (by
    have h1u := congrArg (fun f : G ≃g G ↦ f u) h1
    dsimp [sw] at h1u; rw [swapTwinsIso_apply_left] at h1u; exact h1u)
  intro hbot; exact hne (Subgroup.mem_bot.mp (hbot ▸ hmem))

/-- On a finite graph `G`, `siblingFixSubgroup G = ⊥` if and only if `G` is twin-free. -/
theorem siblingFixSubgroup_eq_bot_iff [Finite V] {G : SimpleGraph V} :
    siblingFixSubgroup G = ⊥ ↔ ¬ G.HasTwinPair :=
  ⟨fun h htw ↦ siblingFixSubgroup_ne_bot_of_hasTwinPair htw h,
    siblingFixSubgroup_eq_bot_of_not_hasTwinPair⟩

/-- If `G` is a cograph, then `siblingFixSubgroup G = ⊤`. -/
theorem IsCograph.siblingFixSubgroup_eq_top {G : SimpleGraph V} (hG : G.IsCograph) :
    siblingFixSubgroup G = ⊤ := by
  ext g; rw [mem_siblingFixSubgroup_iff, maxSiblingPartition_eq_top_iff.mpr hG]; simp

/-- For the cograph `pawGraph`, `siblingFixSubgroup pawGraph = ⊤`. -/
theorem siblingFixSubgroup_pawGraph : siblingFixSubgroup pawGraph = ⊤ :=
  IsCograph.siblingFixSubgroup_eq_top pawGraph_isCograph

/-- `siblingFixSubgroup pawGraph` is nontrivial, containing the twin transposition
`swapTwinsIso pawGraph_isTrueTwin_zero_one.areTwins`. -/
theorem nontrivial_siblingFixSubgroup_pawGraph : Nontrivial (siblingFixSubgroup pawGraph) := by
  refine nontrivial_iff_exists_ne 1 |>.mpr ?_
  by_contra h; push Not at h
  have hbot : siblingFixSubgroup pawGraph = ⊥ :=
    Subgroup.eq_bot_iff_forall _ |>.mpr fun g hg ↦ congrArg Subtype.val (h ⟨g, hg⟩)
  exact siblingFixSubgroup_ne_bot_of_hasTwinPair
    ⟨0, 1, pawGraph_isTrueTwin_zero_one.areTwins⟩ hbot

/-- In `pawGraph`, stage `0` (`openTwinEquiv pawGraph`) equals `⊥`. -/
theorem stageSetoid_pawGraph_zero_eq_bot : stageSetoid pawGraph 0 = ⊥ := by
  rw [stageSetoid_zero, openTwinEquiv_eq_bot_iff]; decide

/-- Stage `1` of `pawGraph` merges the closed twins `0` and `1`, so factor `1` of
`siblingNormalSeries pawGraph` is nontrivial. -/
theorem nontrivial_siblingNormalSeries_pawGraph_factor_one :
    Nontrivial ((siblingNormalSeries pawGraph).Factor ⟨1, by simp⟩) := by
  let sw : pawGraph ≃g pawGraph := swapTwinsIso pawGraph_isTrueTwin_zero_one.areTwins
  have h1 : stageSetoid pawGraph 1 0 1 := by
    rw [stageSetoid_succ, liftSetoid_iff, stageQuotientEquiv_of_even pawGraph ⟨0, rfl⟩]
    right
    let eBot : quotientGraph pawGraph (stageSetoid pawGraph 0) ≃g pawGraph :=
      (Iso.quotientGraphOfComap (RelIso.refl pawGraph.Adj : pawGraph ≃g pawGraph)
        (by ext u v; rw [stageSetoid_pawGraph_zero_eq_bot]; rfl)).trans
        (quotientGraphBotIso pawGraph)
    rw [← eBot.isTrueTwin_iff]
    exact pawGraph_isTrueTwin_zero_one
  have hmem1 : sw ∈ seriesSubgroup pawGraph 1 := by
    rw [seriesSubgroup_def, mem_partFixSubgroup_iff]; intro v; dsimp [sw]
    fin_cases v
    · change stageSetoid pawGraph 1 (swapTwinsIso _ 0) 0
      rw [swapTwinsIso_apply_left]; exact (stageSetoid pawGraph 1).symm h1
    · change stageSetoid pawGraph 1 (swapTwinsIso _ 1) 1
      rw [swapTwinsIso_apply_right]; exact h1
    · change stageSetoid pawGraph 1 (swapTwinsIso _ 2) 2
      rw [swapTwinsIso_apply_of_ne _ (by decide) (by decide)]
    · change stageSetoid pawGraph 1 (swapTwinsIso _ 3) 3
      rw [swapTwinsIso_apply_of_ne _ (by decide) (by decide)]
  have hnmem0 : sw ∉ seriesSubgroup pawGraph 0 := by
    rw [seriesSubgroup_def, mem_partFixSubgroup_iff, stageSetoid_pawGraph_zero_eq_bot]
    intro hfix; have h01 := hfix 0; change sw 0 = 0 at h01
    dsimp [sw] at h01; rw [swapTwinsIso_apply_left] at h01; exact absurd h01 (by decide)
  have hmemN : sw ∈ siblingFixSubgroup pawGraph :=
    seriesSubgroup_le_siblingFixSubgroup pawGraph 1 hmem1
  let i₁ : Fin (siblingNormalSeries pawGraph).length := ⟨1, by simp⟩
  let x : ↥((siblingNormalSeries pawGraph) i₁.succ) := ⟨⟨sw, hmemN⟩, hmem1⟩
  let q : (siblingNormalSeries pawGraph).Factor i₁ := QuotientGroup.mk x
  refine nontrivial_iff.mpr ⟨q, 1, fun hq1 ↦ hnmem0 ?_⟩
  exact (QuotientGroup.eq_one_iff x).mp hq1

/-- For the twin-free graph `pathGraph 4`, `siblingFixSubgroup (pathGraph 4) = ⊥`. -/
theorem siblingFixSubgroup_pathGraph_four :
    siblingFixSubgroup (SimpleGraph.pathGraph 4) = ⊥ :=
  siblingFixSubgroup_eq_bot_of_not_hasTwinPair SimpleGraph.not_hasTwinPair_pathGraph_four

private def pathFourRevIso : SimpleGraph.pathGraph 4 ≃g SimpleGraph.pathGraph 4 where
  toFun i := ⟨3 - i.val, by omega⟩
  invFun i := ⟨3 - i.val, by omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' := by decide

/-- The quotient `(pathGraph 4 ≃g pathGraph 4) ⧸ siblingFixSubgroup (pathGraph 4)` is nontrivial
(witnessed by path reversal). -/
theorem nontrivial_quotient_siblingFixSubgroup_pathGraph_four :
    Nontrivial ((SimpleGraph.pathGraph 4 ≃g SimpleGraph.pathGraph 4) ⧸
      siblingFixSubgroup (SimpleGraph.pathGraph 4)) := by
  refine nontrivial_iff.mpr ⟨pathFourRevIso, 1, fun h ↦ ?_⟩
  rw [QuotientGroup.eq_one_iff, siblingFixSubgroup_pathGraph_four, Subgroup.mem_bot] at h
  have h03 := congrArg (fun f : SimpleGraph.pathGraph 4 ≃g SimpleGraph.pathGraph 4 ↦ f 0) h
  revert h03; decide

/-- For the twin-free graph `cycleGraph 5`, `siblingFixSubgroup (cycleGraph 5) = ⊥`. -/
theorem siblingFixSubgroup_cycleGraph_five :
    siblingFixSubgroup (SimpleGraph.cycleGraph 5) = ⊥ :=
  siblingFixSubgroup_eq_bot_of_not_hasTwinPair SimpleGraph.not_hasTwinPair_cycleGraph_five

/-- Intermediate mixed witness: on `pathGraph 4 ⊕g (⊤ : SimpleGraph (Fin 2))`,
`siblingFixSubgroup` satisfies `⊥ < N < ⊤`, so both `N` and `G / N` are nontrivial. -/
theorem bot_lt_siblingFixSubgroup_and_lt_top_witness :
    let G := SimpleGraph.pathGraph 4 ⊕g (⊤ : SimpleGraph (Fin 2))
    ⊥ < siblingFixSubgroup G ∧ siblingFixSubgroup G < ⊤ ∧
      Nontrivial (siblingFixSubgroup G) ∧
      Nontrivial ((G ≃g G) ⧸ siblingFixSubgroup G) := by
  let G := SimpleGraph.pathGraph 4 ⊕g (⊤ : SimpleGraph (Fin 2))
  have htw : G.HasTwinPair :=
    ⟨.inr 0, .inr 1, (SimpleGraph.areTwins_top_iff.mpr (by decide)).sum_inr⟩
  have hne_bot : siblingFixSubgroup G ≠ ⊥ := siblingFixSubgroup_ne_bot_of_hasTwinPair htw
  let g_rev : G ≃g G :=
    { toEquiv := Equiv.sumCongr pathFourRevIso.toEquiv (Equiv.refl (Fin 2))
      map_rel_iff' := fun {x y} ↦ by
        rcases x with x | x <;> rcases y with y | y <;> simp [G, pathFourRevIso.map_adj_iff] }
  have hg_not_mem : g_rev ∉ siblingFixSubgroup G := by
    rw [mem_siblingFixSubgroup_iff]; intro hfix
    have h30 : maxSiblingPartition G (Sum.inl 3) (Sum.inl 0) := hfix (Sum.inl 0)
    have hnot := (isSiblingPartition_maxSiblingPartition G).not_rel_of_p4
      (a := Sum.inl 0) (b := Sum.inl 1) (c := Sum.inl 2) (d := Sum.inl 3)
      ⟨SimpleGraph.sum_adj_inl.mpr (by decide), SimpleGraph.sum_adj_inl.mpr (by decide),
        SimpleGraph.sum_adj_inl.mpr (by decide), mt SimpleGraph.sum_adj_inl.mp (by decide),
        mt SimpleGraph.sum_adj_inl.mp (by decide), mt SimpleGraph.sum_adj_inl.mp (by decide)⟩
    exact hnot.2.2.1 ((maxSiblingPartition G).symm h30)
  have hne_top : siblingFixSubgroup G ≠ ⊤ := fun htop ↦ hg_not_mem (htop ▸ Subgroup.mem_top _)
  refine ⟨bot_lt_iff_ne_bot.mpr hne_bot, lt_top_iff_ne_top.mpr hne_top, ?_, ?_⟩
  · by_contra hsub
    have hsub' : Subsingleton (siblingFixSubgroup G) := not_nontrivial_iff_subsingleton.mp hsub
    exact hne_bot (Subgroup.eq_bot_iff_forall _ |>.mpr fun x hx ↦
      congrArg Subtype.val (hsub'.elim ⟨x, hx⟩ 1))
  · exact nontrivial_iff.mpr ⟨g_rev, 1, fun h ↦ hg_not_mem ((QuotientGroup.eq_one_iff g_rev).mp h)⟩

end ExtremalCasesAndWitnesses

end Papers.arxiv_2507_10189
