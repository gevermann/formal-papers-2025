module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, "A new look at twin
   reduction", arXiv:2507.10189, https://arxiv.org/abs/2507.10189. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Twin
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Order.Setoid.Basic

/-!
# Twins, Modular Setoid Quotients, and Twin Reduction

This module formalizes the foundational definitions, constructions, and examples from Section 1
(including Figure 1) of Peter J. Cameron, *"A new look at twin reduction"* (`arXiv:2507.10189`),
under standard Lean axioms:

1. **Open/closed twin exclusivity, mutual-twin partition, and twin-class automorphisms**:
   - No vertex can simultaneously possess an open (false) twin and a closed (true) twin
     (`not_isFalseTwin_and_isTrueTwin_of_vertex`), yielding transitivity of `SimpleGraph.AreTwins`
     across distinct vertices (`areTwins_trans_of_ne`) and the mutual-twin equivalence relation
     `twinEquiv G : Setoid V`.
   - Every twin pair `u, v` admits an involution automorphism `swapTwinsIso` exchanging `u` and `v`
     and fixing all other vertices, and the full direct product of symmetric groups on the
     equivalence classes of `twinEquiv G` embeds injectively into `G ≃g G` via
     `twinClassPermToAut`, whose range is precisely the subgroup of automorphisms preserving every
     `twinEquiv G`-class (`mem_range_twinClassPermToAut_iff`).
2. **Setoid quotient graphs and modular setoids**:
   - The quotient simple graph `quotientGraph G P` on `Quotient P` induced by shrinking each
     equivalence class of `P : Setoid V` to a single vertex, together with the isomorphism
     `quotientGraphBotIso : quotientGraph G ⊥ ≃g G`.
   - Modular setoids `IsModularSetoid G P` (every `P`-class is a module of `G`), equivalence with
     `SimpleGraph.IsModularPartition` (`IsModularSetoid.isModularPartition`), uniform empty-or-full
     inter-part adjacency (`isModularSetoid_iff_uniform`), quotient adjacency
     (`IsModularSetoid.quotientGraph_adj_mk`), induced union decompositions into disjoint sums or
     complete joins (`IsModularSetoid.induceUnionIsoSumOfNotAdj`,
     `IsModularSetoid.induceUnionIsoJoinOfAdj`), and closure under setoid joins
     (`IsModularSetoid.sup`).
3. **Partition-merging and vertex-deletion twin reductions**:
   - Coarsening `mergeParts P a b` identifying two parts `a, b : Quotient P`, strict lattice
     refinement `lt_mergeParts_of_ne`, class decomposition `setOf_quotient_mk_mergeParts_eq`, and
     preservation of modularity across quotient twin pairs (`mergeParts_preserves_isModularSetoid`).
   - Partition-level twin reduction (`TwinReductionStep`, `TwinReductionReachable`,
     `IsCompleteTwinReduction`), vertex-deletion twin reduction (`TwinDeleteStep`,
     `TwinDeleteReachable`, `IsCompleteTwinDeleteReduction`), exact transversal equivalence between
     the two formulations on arbitrary vertex types
     (`TwinReductionReachable.exists_twinDeleteReachable`,
     `TwinDeleteReachable.exists_twinReductionReachable`,
     `exists_isCompleteTwinDeleteReduction_of_quotient`,
     `exists_isCompleteTwinReduction_of_delete`), and finite termination
     (`exists_isCompleteTwinReduction`, `exists_isCompleteTwinDeleteReduction`).
4. **Paw graph witness**:
   - Explicit `4`-vertex paw graph `pawGraph : SimpleGraph (Fin 4)` (`K₃` on `{0, 1, 2}` with
     pendant vertex `3` attached to `2`), having unique initial closed-twin pair `{0, 1}` while `3`
     initially has no twins (`pawGraph_not_areTwins_three`), whose first reduction step creates new
     open twins `⟦0⟧` and `⟦3⟧` (`pawGraph_step1_new_open_twins`), second step creates new closed
     twins `⟦0⟧` and `⟦2⟧` (`pawGraph_step2_new_closed_twins`), and third step reaches complete
     twin reduction at `⊤` (`isCompleteTwinReduction_pawGraph_top`).

## Main declarations

* `Papers.arxiv_2507_10189.not_isFalseTwin_and_isTrueTwin_of_vertex`,
  `Papers.arxiv_2507_10189.areTwins_trans_of_ne`,
  `Papers.arxiv_2507_10189.twinEquiv`
* `Papers.arxiv_2507_10189.swapTwinsIso`,
  `Papers.arxiv_2507_10189.twinClassPermToAut`,
  `Papers.arxiv_2507_10189.twinClassPermToAut_injective`,
  `Papers.arxiv_2507_10189.mem_range_twinClassPermToAut_iff`
* `Papers.arxiv_2507_10189.quotientGraph`,
  `Papers.arxiv_2507_10189.quotientGraphBotIso`,
  `Papers.arxiv_2507_10189.IsModularSetoid`,
  `Papers.arxiv_2507_10189.isModularSetoid_iff_uniform`,
  `Papers.arxiv_2507_10189.IsModularSetoid.quotientGraph_adj_mk`
* `Papers.arxiv_2507_10189.mergeParts`,
  `Papers.arxiv_2507_10189.mergeParts_preserves_isModularSetoid`,
  `Papers.arxiv_2507_10189.TwinReductionStep`,
  `Papers.arxiv_2507_10189.TwinReductionReachable`,
  `Papers.arxiv_2507_10189.IsCompleteTwinReduction`
* `Papers.arxiv_2507_10189.TwinDeleteStep`,
  `Papers.arxiv_2507_10189.TwinDeleteReachable`,
  `Papers.arxiv_2507_10189.IsCompleteTwinDeleteReduction`,
  `Papers.arxiv_2507_10189.exists_isCompleteTwinDeleteReduction_of_quotient`,
  `Papers.arxiv_2507_10189.exists_isCompleteTwinReduction_of_delete`
* `Papers.arxiv_2507_10189.pawGraph`,
  `Papers.arxiv_2507_10189.pawGraph_isTrueTwin_zero_one`,
  `Papers.arxiv_2507_10189.pawGraph_not_areTwins_three`,
  `Papers.arxiv_2507_10189.pawGraph_step1_new_open_twins`,
  `Papers.arxiv_2507_10189.isCompleteTwinReduction_pawGraph_top`

## Source correspondence

Corresponds to `twins.tex`, Section 1 ("Twins and twin reduction",
lines 22–87) and Figure 1 (lines 46–69):
* Lines 24–30 (twins, open twins, closed twins): reuses `SimpleGraph.AreTwins`,
  `SimpleGraph.IsFalseTwin`, and `SimpleGraph.IsTrueTwin` from
  `PaperLib.Combinatorics.StructuralDecomposition.Twin`.
* Lines 32–40 (exclusivity of open/closed twins on a common vertex, mutual-twin partition, twin
  transpositions, and direct product of symmetric groups in $\mathrm{Aut}(\Gamma)$):
  `not_isFalseTwin_and_isTrueTwin_of_vertex`, `areTwins_trans_of_ne`, `twinEquiv`, `swapTwinsIso`,
  `twinClassPermToAut`, `twinClassPermToAut_injective`, `mem_range_twinClassPermToAut_iff`.
* Lines 46–69 (Figure 1, paw graph reduction creating new twins): `pawGraph`,
  `pawGraph_isTrueTwin_zero_one`, `pawGraph_not_areTwins_three`, `pawGraph_step1_new_open_twins`,
  `pawGraph_step2_new_closed_twins`, `pawGraph_step3_eq_top`,
  `isCompleteTwinReduction_pawGraph_top`.
* Lines 71–87 (vertex-deletion complete twin reduction, quotient graph $\Gamma/\Pi$, and
  partition-merging twin reduction): `quotientGraph`, `IsModularSetoid`, `mergeParts`,
  `TwinReductionStep`, `TwinReductionReachable`, `IsCompleteTwinReduction`, `TwinDeleteStep`,
  `TwinDeleteReachable`, `IsCompleteTwinDeleteReduction`, and their two-way equivalence theorems.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_10189

/-! ### Open/closed twin exclusivity, mutual-twin equivalence, and twin automorphisms -/

section TwinEquivAndAut

variable {V : Type*}

/-- A vertex `v` in a simple graph `G` cannot simultaneously have an open (false) twin `u` and a
closed (true) twin `w`: `w` is adjacent to `v` and hence to `u`, yet `u` is nonadjacent to `v` and
hence nonadjacent to `w`. -/
theorem not_isFalseTwin_and_isTrueTwin_of_vertex {G : SimpleGraph V} {u v w : V}
    (hu : G.IsFalseTwin v u) (hw : G.IsTrueTwin v w) : False := by
  have huw : u ≠ w := fun h ↦ hu.not_adj (h ▸ hw.adj)
  have hwu_adj : G.Adj u w := (hu.adj_iff hw.ne.symm huw.symm).mp hw.adj
  have hwu_nadj : ¬ G.Adj w u := fun h ↦ hu.not_adj ((hw.adj_iff hu.ne.symm huw).mpr h)
  exact hwu_nadj hwu_adj.symm

/-- Transitivity of `SimpleGraph.IsFalseTwin` across distinct endpoints: if `u` and `v` are open
twins, `v` and `w` are open twins, and `u ≠ w`, then `u` and `w` are open twins. -/
theorem isFalseTwin_trans_of_ne {G : SimpleGraph V} {u v w : V}
    (huv : G.IsFalseTwin u v) (hvw : G.IsFalseTwin v w) (huw : u ≠ w) :
    G.IsFalseTwin u w := by
  rw [SimpleGraph.isFalseTwin_iff_neighborSet_eq] at huv hvw ⊢
  exact ⟨huw, huv.2.trans hvw.2⟩

/-- Transitivity of `SimpleGraph.IsTrueTwin` across distinct endpoints: if `u` and `v` are closed
twins, `v` and `w` are closed twins, and `u ≠ w`, then `u` and `w` are closed twins. -/
theorem isTrueTwin_trans_of_ne {G : SimpleGraph V} {u v w : V}
    (huv : G.IsTrueTwin u v) (hvw : G.IsTrueTwin v w) (huw : u ≠ w) :
    G.IsTrueTwin u w := by
  rw [SimpleGraph.isTrueTwin_iff_insert_neighborSet_eq] at huv hvw ⊢
  exact ⟨huw, huv.2.trans hvw.2⟩

/-- Transitivity of `SimpleGraph.AreTwins` across distinct endpoints: if `u` and `v` are twins, `v`
and `w` are twins, and `u ≠ w`, then `u` and `w` are twins. -/
theorem areTwins_trans_of_ne {G : SimpleGraph V} {u v w : V}
    (huv : G.AreTwins u v) (hvw : G.AreTwins v w) (huw : u ≠ w) : G.AreTwins u w := by
  rcases huv.symm.isFalseTwin_or_isTrueTwin with huv_f | huv_t <;>
    rcases hvw.isFalseTwin_or_isTrueTwin with hvw_f | hvw_t
  · exact (isFalseTwin_trans_of_ne huv_f.symm hvw_f huw).areTwins
  · exact (not_isFalseTwin_and_isTrueTwin_of_vertex huv_f hvw_t).elim
  · exact (not_isFalseTwin_and_isTrueTwin_of_vertex hvw_f huv_t).elim
  · exact (isTrueTwin_trans_of_ne huv_t.symm hvw_t huw).areTwins

/-- The mutual-twin equivalence relation on the vertex type `V` of a simple graph `G`: two vertices
are equivalent if and only if they are equal or twins in `G`. -/
def twinEquiv (G : SimpleGraph V) : Setoid V where
  r u v := u = v ∨ G.AreTwins u v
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
            · exact Or.inr (areTwins_trans_of_ne huv' hvw' huw) }

/-- Definitional expansion of `twinEquiv`. -/
theorem twinEquiv_def (G : SimpleGraph V) (u v : V) :
    twinEquiv G u v = (u = v ∨ G.AreTwins u v) := rfl

/-- Two vertices are related by `twinEquiv G` if and only if they are equal or twins in `G`. -/
@[simp]
theorem twinEquiv_iff {G : SimpleGraph V} {u v : V} :
    twinEquiv G u v ↔ u = v ∨ G.AreTwins u v := Iff.rfl

/-- Adjacency between pairs of distinct vertices `(x, y)` and `(x', y')` is preserved when `x, x'`
and `y, y'` lie in the same `twinEquiv G` classes. -/
theorem adj_iff_of_twinEquiv {G : SimpleGraph V} {x x' y y' : V}
    (hx : twinEquiv G x x') (hy : twinEquiv G y y') (hxy : x ≠ y) (hxy' : x' ≠ y') :
    G.Adj x y ↔ G.Adj x' y' := by
  by_cases heqv : twinEquiv G x y
  · have htw : G.AreTwins x y := heqv.resolve_left hxy
    have heqv' : twinEquiv G x' y' :=
      (twinEquiv G).trans ((twinEquiv G).symm hx) ((twinEquiv G).trans heqv hy)
    have htw' : G.AreTwins x' y' := heqv'.resolve_left hxy'
    suffices ∀ {a b a' b' : V}, twinEquiv G a a' → G.AreTwins a b → G.AreTwins a' b' →
        G.Adj a b → G.Adj a' b' from
      ⟨this hx htw htw', this ((twinEquiv G).symm hx) htw' htw⟩
    intro a b a' b' ha hab hab' hadj
    have htrue_ab : G.IsTrueTwin a b := ⟨hadj, hab.2⟩
    have hex_true : ∃ z : V, G.IsTrueTwin a' z := by
      rcases ha with rfl | ha_tw
      · exact ⟨b, htrue_ab⟩
      · rcases ha_tw.isFalseTwin_or_isTrueTwin with hf | ht
        · exact (not_isFalseTwin_and_isTrueTwin_of_vertex hf htrue_ab).elim
        · exact ⟨a, ht.symm⟩
    obtain ⟨z, hz⟩ := hex_true
    rcases hab'.isFalseTwin_or_isTrueTwin with hf' | ht'
    · exact (not_isFalseTwin_and_isTrueTwin_of_vertex hf' hz).elim
    · exact ht'.adj
  · have step1 : G.Adj x y ↔ G.Adj x' y := by
      rcases hx with rfl | hx_tw
      · rfl
      · have hyx' : y ≠ x' := fun h ↦ heqv (h ▸ Or.inr hx_tw)
        exact hx_tw.adj_iff hxy.symm hyx'
    have step2 : G.Adj x' y ↔ G.Adj x' y' := by
      rcases hy with rfl | hy_tw
      · rfl
      · have hx'y : x' ≠ y := fun h ↦ heqv (h ▸ hx)
        rw [G.adj_comm x' y, G.adj_comm x' y']
        exact hy_tw.adj_iff hx'y hxy'
    exact step1.trans step2

/-- A permutation `e : Equiv.Perm V` mapping every vertex into its own `twinEquiv G` class
preserves adjacency in `G`. -/
theorem map_rel_iff_of_perm_twinEquiv {G : SimpleGraph V} (e : Equiv.Perm V)
    (he : ∀ v : V, twinEquiv G v (e v)) {x y : V} :
    G.Adj (e x) (e y) ↔ G.Adj x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · exact (adj_iff_of_twinEquiv (he x) (he y) hxy (e.injective.ne hxy)).symm

/-- Graph automorphism of `G` exchanging a pair of twins `u` and `v` and fixing every other vertex
of `V`. -/
noncomputable def swapTwinsIso {G : SimpleGraph V} {u v : V} (h : G.AreTwins u v) : G ≃g G where
  toEquiv := @Equiv.swap V (Classical.decEq V) u v
  map_rel_iff' {x y} := by
    classical
    refine map_rel_iff_of_perm_twinEquiv (@Equiv.swap V (Classical.decEq V) u v) (fun w ↦ ?_)
    by_cases hwu : w = u
    · subst hwu; simp [h]
    · by_cases hwv : w = v
      · subst hwv; simp [h.symm]
      · have hsw : @Equiv.swap V (Classical.decEq V) u v w = w :=
          @Equiv.swap_apply_of_ne_of_ne V (Classical.decEq V) u v w hwu hwv
        rw [hsw]

/-- Applying `swapTwinsIso h` coincides with `Equiv.swap u v`. -/
@[simp]
theorem swapTwinsIso_apply [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (h : G.AreTwins u v) (x : V) : swapTwinsIso h x = Equiv.swap u v x := by
  change @Equiv.swap V (Classical.decEq V) u v x = @Equiv.swap V _ u v x
  by_cases hxu : x = u
  · subst hxu; simp
  · by_cases hxv : x = v
    · subst hxv; simp
    · have hsw : @Equiv.swap V (Classical.decEq V) u v x = x :=
        @Equiv.swap_apply_of_ne_of_ne V (Classical.decEq V) u v x hxu hxv
      rw [hsw, Equiv.swap_apply_of_ne_of_ne hxu hxv]

/-- `swapTwinsIso h` sends `u` to `v`. -/
theorem swapTwinsIso_apply_left {G : SimpleGraph V} {u v : V} (h : G.AreTwins u v) :
    swapTwinsIso h u = v := by
  classical
  simp

/-- `swapTwinsIso h` sends `v` to `u`. -/
theorem swapTwinsIso_apply_right {G : SimpleGraph V} {u v : V} (h : G.AreTwins u v) :
    swapTwinsIso h v = u := by
  classical
  simp

/-- `swapTwinsIso h` fixes every vertex distinct from `u` and `v`. -/
theorem swapTwinsIso_apply_of_ne {G : SimpleGraph V} {u v w : V} (h : G.AreTwins u v)
    (hwu : w ≠ u) (hwv : w ≠ v) : swapTwinsIso h w = w := by
  classical
  simp [Equiv.swap_apply_of_ne_of_ne hwu hwv]

/-- Group homomorphism embedding the direct product of symmetric groups on the `twinEquiv G`
equivalence classes into the graph automorphism group `G ≃g G`. -/
def twinClassPermToAut (G : SimpleGraph V) :
    (∀ c : Quotient (twinEquiv G), Equiv.Perm {v : V // ⟦v⟧ = c}) →* (G ≃g G) where
  toFun σ :=
    { toEquiv := (Equiv.sigmaFiberEquiv (Quotient.mk (twinEquiv G))).permCongr
        (Equiv.sigmaCongrRight σ)
      map_rel_iff' := by
        exact map_rel_iff_of_perm_twinEquiv _ fun v ↦
          (twinEquiv G).symm (Quotient.exact (σ ⟦v⟧ ⟨v, rfl⟩).2) }
  map_one' := by
    ext v
    rfl
  map_mul' σ τ := by
    let fib := Equiv.sigmaFiberEquiv (Quotient.mk (twinEquiv G))
    apply RelIso.toEquiv_injective
    change fib.permCongrHom (Equiv.Perm.sigmaCongrRightHom _ (σ * τ)) =
      fib.permCongrHom (Equiv.Perm.sigmaCongrRightHom _ σ) *
        fib.permCongrHom (Equiv.Perm.sigmaCongrRightHom _ τ)
    rw [map_mul, map_mul]

/-- Definitional action of `twinClassPermToAut G` on a vertex `v : V`. -/
@[simp]
theorem twinClassPermToAut_apply (G : SimpleGraph V)
    (σ : ∀ c : Quotient (twinEquiv G), Equiv.Perm {v : V // ⟦v⟧ = c}) (v : V) :
    twinClassPermToAut G σ v = (σ ⟦v⟧ ⟨v, rfl⟩).1 := rfl

/-- Every automorphism in the image of `twinClassPermToAut G` fixes every `twinEquiv G` class. -/
theorem quotient_mk_twinClassPermToAut_apply (G : SimpleGraph V)
    (σ : ∀ c : Quotient (twinEquiv G), Equiv.Perm {v : V // ⟦v⟧ = c}) (v : V) :
    (⟦twinClassPermToAut G σ v⟧ : Quotient (twinEquiv G)) = ⟦v⟧ :=
  (σ ⟦v⟧ ⟨v, rfl⟩).2

/-- The embedding `twinClassPermToAut G` of the direct product of symmetric groups on the twin
classes into `G ≃g G` is injective. -/
theorem twinClassPermToAut_injective (G : SimpleGraph V) :
    Function.Injective (twinClassPermToAut G) := by
  intro σ τ h
  ext c ⟨v, hv⟩
  subst hv
  exact congrArg (fun f : G ≃g G ↦ (f v : V)) h

/-- An automorphism `g : G ≃g G` belongs to the range of `twinClassPermToAut G` if and only if `g`
maps every vertex into its own `twinEquiv G` equivalence class. -/
theorem mem_range_twinClassPermToAut_iff {G : SimpleGraph V} {g : G ≃g G} :
    g ∈ (twinClassPermToAut G).range ↔
      ∀ v : V, (⟦g v⟧ : Quotient (twinEquiv G)) = ⟦v⟧ := by
  refine ⟨fun ⟨σ, hσ⟩ v ↦ hσ ▸ quotient_mk_twinClassPermToAut_apply G σ v, fun hg ↦ ?_⟩
  have hg_symm : ∀ v : V, (⟦g.symm v⟧ : Quotient (twinEquiv G)) = ⟦v⟧ := fun v ↦ by
    simpa only [RelIso.apply_symm_apply] using (hg (g.symm v)).symm
  refine ⟨fun c ↦
    { toFun := fun ⟨v, hv⟩ ↦ ⟨g v, (hg v).trans hv⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨g.symm v, (hg_symm v).trans hv⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (g.symm_apply_apply v)
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (g.apply_symm_apply v) }, ?_⟩
  ext v
  rfl

end TwinEquivAndAut

/-! ### Quotient graphs `quotientGraph G P` and modular setoids -/

section QuotientAndModularSetoid

variable {V : Type*}

/-- The quotient simple graph `quotientGraph G P` on `Quotient P` obtained by shrinking each part
of `P : Setoid V` to a single vertex, joining distinct parts when at least one edge of `G` crosses
between them. -/
def quotientGraph (G : SimpleGraph V) (P : Setoid V) : SimpleGraph (Quotient P) :=
  G.modularQuotient (fun q : Quotient P ↦ {v : V | ⟦v⟧ = q})

/-- Definitional expansion of `quotientGraph` in terms of `SimpleGraph.modularQuotient`. -/
theorem quotientGraph_def (G : SimpleGraph V) (P : Setoid V) :
    quotientGraph G P = G.modularQuotient (fun q : Quotient P ↦ {v : V | ⟦v⟧ = q}) := rfl

/-- Adjacency characterization in `quotientGraph G P` on arbitrary quotient elements. -/
@[simp, grind =]
theorem quotientGraph_adj {G : SimpleGraph V} {P : Setoid V} {p q : Quotient P} :
    (quotientGraph G P).Adj p q ↔
      p ≠ q ∧ ∃ u : V, ⟦u⟧ = p ∧ ∃ v : V, ⟦v⟧ = q ∧ G.Adj u v := Iff.rfl

/-- Adjacency characterization in `quotientGraph G P` on explicit vertex representatives `⟦u⟧` and
`⟦v⟧`. -/
theorem quotientGraph_adj_mk {G : SimpleGraph V} {P : Setoid V} {u v : V} :
    (quotientGraph G P).Adj ⟦u⟧ ⟦v⟧ ↔
      ¬ P u v ∧ ∃ u' : V, P u' u ∧ ∃ v' : V, P v' v ∧ G.Adj u' v' := by
  simp only [quotientGraph_adj, ne_eq, Quotient.eq]

/-- Canonical graph isomorphism `quotientGraph G ⊥ ≃g G` identifying singleton equivalence classes
with vertices of `G`. -/
def quotientGraphBotIso (G : SimpleGraph V) : quotientGraph G ⊥ ≃g G where
  toEquiv := Setoid.quotientBotEquiv
  map_rel_iff' {p q} := by
    induction p using Quotient.inductionOn' with | _ u =>
    induction q using Quotient.inductionOn' with | _ v =>
    change G.Adj u v ↔ (quotientGraph G ⊥).Adj ⟦u⟧ ⟦v⟧
    rw [quotientGraph_adj_mk]
    simp only [Setoid.bot_def]
    exact ⟨fun h ↦ ⟨h.ne, u, rfl, v, rfl, h⟩,
      fun ⟨_, _, rfl, _, rfl, h⟩ ↦ h⟩

/-- `quotientGraphBotIso G` sends the singleton class `⟦v⟧` to `v`. -/
@[simp]
theorem quotientGraphBotIso_apply_mk (G : SimpleGraph V) (v : V) :
    quotientGraphBotIso G ⟦v⟧ = v := rfl

/-- The inverse of `quotientGraphBotIso G` sends `v` to its singleton class `⟦v⟧`. -/
@[simp]
theorem quotientGraphBotIso_symm_apply (G : SimpleGraph V) (v : V) :
    (quotientGraphBotIso G).symm v = ⟦v⟧ := rfl

/-- The quotient of `G` by the coarse partition `⊤` is a `1`-part (or empty) graph and therefore
never contains a pair of twins. -/
theorem not_hasTwinPair_quotientGraph_top (G : SimpleGraph V) :
    ¬ (quotientGraph G ⊤).HasTwinPair := by
  have : Subsingleton (Quotient (⊤ : Setoid V)) := Quotient.subsingleton_iff.mpr rfl
  exact SimpleGraph.not_hasTwinPair_of_subsingleton _

/-- A setoid `P : Setoid V` is a *modular setoid* of `G : SimpleGraph V` if every equivalence class
`{v : V | ⟦v⟧ = q}` is a graph module of `G`. -/
def IsModularSetoid (G : SimpleGraph V) (P : Setoid V) : Prop :=
  ∀ q : Quotient P, G.IsModule {v : V | ⟦v⟧ = q}

/-- Definitional expansion of `IsModularSetoid`. -/
theorem isModularSetoid_def (G : SimpleGraph V) (P : Setoid V) :
    IsModularSetoid G P = ∀ q : Quotient P, G.IsModule {v : V | ⟦v⟧ = q} := rfl

/-- Equivalence unfolding `IsModularSetoid`. -/
@[grind =]
theorem isModularSetoid_iff {G : SimpleGraph V} {P : Setoid V} :
    IsModularSetoid G P ↔ ∀ q : Quotient P, G.IsModule {v : V | ⟦v⟧ = q} := Iff.rfl

/-- The singleton partition `⊥ : Setoid V` is a modular setoid of every simple graph `G`. -/
@[simp]
theorem isModularSetoid_bot (G : SimpleGraph V) : IsModularSetoid G ⊥ := by
  intro q
  induction q using Quotient.inductionOn' with | _ u =>
  have hset : {v : V | (⟦v⟧ : Quotient (⊥ : Setoid V)) = ⟦u⟧} = {u} := by
    ext v; simp [Quotient.eq]
  rw [hset]
  exact G.isModule_singleton u

/-- The single-part partition `⊤ : Setoid V` is a modular setoid of every simple graph `G`. -/
@[simp]
theorem isModularSetoid_top (G : SimpleGraph V) : IsModularSetoid G ⊤ := by
  intro q
  induction q using Quotient.inductionOn' with | _ u =>
  have hset : {v : V | (⟦v⟧ : Quotient (⊤ : Setoid V)) = ⟦u⟧} = Set.univ := by
    ext v; simp [Quotient.eq]
  rw [hset]
  exact G.isModule_univ

/-- Modularity of a setoid `P` is invariant under graph complementation. -/
@[simp]
theorem isModularSetoid_compl {G : SimpleGraph V} {P : Setoid V} :
    IsModularSetoid Gᶜ P ↔ IsModularSetoid G P := by
  simp only [isModularSetoid_iff, SimpleGraph.isModule_compl]

/-- The mutual-twin equivalence `twinEquiv G` is always a modular setoid of `G`. -/
theorem isModularSetoid_twinEquiv (G : SimpleGraph V) : IsModularSetoid G (twinEquiv G) := by
  intro q
  induction q using Quotient.inductionOn' with | _ w =>
  intro x hx u v hu hv
  change (⟦x⟧ : Quotient (twinEquiv G)) ≠ ⟦w⟧ at hx
  change (⟦u⟧ : Quotient (twinEquiv G)) = ⟦w⟧ at hu
  change (⟦v⟧ : Quotient (twinEquiv G)) = ⟦w⟧ at hv
  have huv : twinEquiv G u v := Quotient.exact (hu.trans hv.symm)
  have hxu : x ≠ u := fun h ↦ hx (h ▸ hu)
  have hxv : x ≠ v := fun h ↦ hx (h ▸ hv)
  exact adj_iff_of_twinEquiv ((twinEquiv G).refl x) huv hxu hxv

/-- Every `IsModularSetoid G P` induces a `SimpleGraph.IsModularPartition` indexed by
`Quotient P`. -/
theorem IsModularSetoid.isModularPartition {G : SimpleGraph V} {P : Setoid V}
    (hP : IsModularSetoid G P) :
    G.IsModularPartition (fun q : Quotient P ↦ {v : V | ⟦v⟧ = q}) := by
  refine ⟨fun q ↦ ?_, fun p q hpq ↦ Set.disjoint_left.mpr fun v hvp hvq ↦ hpq (hvp.symm.trans hvq),
    ?_, hP⟩
  · obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    exact ⟨v, rfl⟩
  · ext v
    simp

/-- A setoid `P` is a modular setoid of `G` if and only if between any two distinct parts of `P`
there are either no edges or all possible edges. -/
theorem isModularSetoid_iff_uniform {G : SimpleGraph V} {P : Setoid V} :
    IsModularSetoid G P ↔
      ∀ p q : Quotient P, p ≠ q →
        (∀ u : V, ⟦u⟧ = p → ∀ v : V, ⟦v⟧ = q → ¬ G.Adj u v) ∨
        (∀ u : V, ⟦u⟧ = p → ∀ v : V, ⟦v⟧ = q → G.Adj u v) := by
  refine ⟨fun hP p q hpq ↦ ?_, fun hunif q x hx u v hu hv ↦ ?_⟩
  · by_cases hadj : (quotientGraph G P).Adj p q
    · exact Or.inr ((hP.isModularPartition.modularQuotient_adj_iff_forall hpq).mp hadj)
    · refine Or.inl fun u hu v hv huv ↦ hadj ⟨hpq, u, hu, v, hv, huv⟩
  · change (⟦x⟧ : Quotient P) ≠ q at hx
    rcases hunif ⟦x⟧ q hx with hnone | hall
    · simp [hnone x rfl u hu, hnone x rfl v hv]
    · simp [hall x rfl u hu, hall x rfl v hv]

/-- For a modular setoid `P`, two classes `⟦u⟧` and `⟦v⟧` are adjacent in `quotientGraph G P` if
and only if `u` and `v` lie in distinct `P`-classes and `G.Adj u v`. -/
theorem IsModularSetoid.quotientGraph_adj_mk {G : SimpleGraph V} {P : Setoid V}
    (hP : IsModularSetoid G P) {u v : V} :
    (quotientGraph G P).Adj ⟦u⟧ ⟦v⟧ ↔ ¬ P u v ∧ G.Adj u v := by
  refine ⟨fun h ↦ ?_, fun ⟨hne, hadj⟩ ↦ ⟨mt Quotient.exact hne, u, rfl, v, rfl, hadj⟩⟩
  have hne : (⟦u⟧ : Quotient P) ≠ ⟦v⟧ := h.1
  exact ⟨mt Quotient.sound hne,
    (hP.isModularPartition.modularQuotient_adj_iff_forall hne).mp h u rfl v rfl⟩

/-- When `P` is a modular setoid and distinct parts `a ≠ b` are nonadjacent in `quotientGraph G P`,
the subgraph of `G` induced on the union of parts `a` and `b` is isomorphic to the disjoint union
of the subgraphs induced on each part. -/
noncomputable def IsModularSetoid.induceUnionIsoSumOfNotAdj {G : SimpleGraph V}
    {P : Setoid V} (hP : IsModularSetoid G P) {a b : Quotient P} (hab : a ≠ b)
    (hnadj : ¬ (quotientGraph G P).Adj a b) :
    G.induce ({v : V | ⟦v⟧ = a} ∪ {v : V | ⟦v⟧ = b}) ≃g
      G.induce {v : V | ⟦v⟧ = a} ⊕g G.induce {v : V | ⟦v⟧ = b} := by
  classical
  have hdisj : Disjoint {v : V | ⟦v⟧ = a} {v : V | ⟦v⟧ = b} :=
    hP.isModularPartition.disjoint hab
  refine ⟨Equiv.Set.union hdisj, fun {x y} ↦ ?_⟩
  rcases x with ⟨u, hua | hub⟩ <;> rcases y with ⟨v, hva | hvb⟩
  · rw [Equiv.Set.union_apply_left hdisj hua, Equiv.Set.union_apply_left hdisj hva]
    simp
  · rw [Equiv.Set.union_apply_left hdisj hua, Equiv.Set.union_apply_right hdisj hvb]
    have hn : ¬ G.Adj u v := fun hadj ↦ hnadj ⟨hab, u, hua, v, hvb, hadj⟩
    simp [hn]
  · rw [Equiv.Set.union_apply_right hdisj hub, Equiv.Set.union_apply_left hdisj hva]
    have hn : ¬ G.Adj u v := fun hadj ↦ hnadj ⟨hab, v, hva, u, hub, hadj.symm⟩
    simp [hn]
  · rw [Equiv.Set.union_apply_right hdisj hub, Equiv.Set.union_apply_right hdisj hvb]
    simp

@[simp]
theorem IsModularSetoid.induceUnionIsoSumOfNotAdj_apply_left {G : SimpleGraph V}
    {P : Setoid V} (hP : IsModularSetoid G P) {a b : Quotient P} (hab : a ≠ b)
    (hnadj : ¬ (quotientGraph G P).Adj a b) {u : V} (hu : ⟦u⟧ = a) :
    hP.induceUnionIsoSumOfNotAdj hab hnadj ⟨u, Or.inl hu⟩ = Sum.inl ⟨u, hu⟩ := by
  classical
  exact Equiv.Set.union_apply_left (hP.isModularPartition.disjoint hab) hu

@[simp]
theorem IsModularSetoid.induceUnionIsoSumOfNotAdj_apply_right {G : SimpleGraph V}
    {P : Setoid V} (hP : IsModularSetoid G P) {a b : Quotient P} (hab : a ≠ b)
    (hnadj : ¬ (quotientGraph G P).Adj a b) {u : V} (hu : ⟦u⟧ = b) :
    hP.induceUnionIsoSumOfNotAdj hab hnadj ⟨u, Or.inr hu⟩ = Sum.inr ⟨u, hu⟩ := by
  classical
  exact Equiv.Set.union_apply_right (hP.isModularPartition.disjoint hab) hu

@[simp]
theorem IsModularSetoid.induceUnionIsoSumOfNotAdj_symm_inl {G : SimpleGraph V}
    {P : Setoid V} (hP : IsModularSetoid G P) {a b : Quotient P} (hab : a ≠ b)
    (hnadj : ¬ (quotientGraph G P).Adj a b) (x : {v : V | ⟦v⟧ = a}) :
    (hP.induceUnionIsoSumOfNotAdj hab hnadj).symm (Sum.inl x) = ⟨x.1, Or.inl x.2⟩ :=
  (hP.induceUnionIsoSumOfNotAdj hab hnadj).symm_apply_eq.mpr
    (hP.induceUnionIsoSumOfNotAdj_apply_left hab hnadj x.2).symm

@[simp]
theorem IsModularSetoid.induceUnionIsoSumOfNotAdj_symm_inr {G : SimpleGraph V}
    {P : Setoid V} (hP : IsModularSetoid G P) {a b : Quotient P} (hab : a ≠ b)
    (hnadj : ¬ (quotientGraph G P).Adj a b) (x : {v : V | ⟦v⟧ = b}) :
    (hP.induceUnionIsoSumOfNotAdj hab hnadj).symm (Sum.inr x) = ⟨x.1, Or.inr x.2⟩ :=
  (hP.induceUnionIsoSumOfNotAdj hab hnadj).symm_apply_eq.mpr
    (hP.induceUnionIsoSumOfNotAdj_apply_right hab hnadj x.2).symm

/-- When `P` is a modular setoid and parts `a, b` are adjacent in `quotientGraph G P`, the subgraph
of `G` induced on the union of parts `a` and `b` is isomorphic to the complete join of the
subgraphs induced on each part. -/
noncomputable def IsModularSetoid.induceUnionIsoJoinOfAdj {G : SimpleGraph V}
    {P : Setoid V} (hP : IsModularSetoid G P) {a b : Quotient P}
    (hadj : (quotientGraph G P).Adj a b) :
    G.induce ({v : V | ⟦v⟧ = a} ∪ {v : V | ⟦v⟧ = b}) ≃g
      (G.induce {v : V | ⟦v⟧ = a}).join (G.induce {v : V | ⟦v⟧ = b}) := by
  classical
  have hab : a ≠ b := hadj.1
  have hall := (hP.isModularPartition.modularQuotient_adj_iff_forall hab).mp hadj
  have hdisj : Disjoint {v : V | ⟦v⟧ = a} {v : V | ⟦v⟧ = b} :=
    hP.isModularPartition.disjoint hab
  refine ⟨Equiv.Set.union hdisj, fun {x y} ↦ ?_⟩
  rcases x with ⟨u, hua | hub⟩ <;> rcases y with ⟨v, hva | hvb⟩
  · rw [Equiv.Set.union_apply_left hdisj hua, Equiv.Set.union_apply_left hdisj hva]
    simp
  · rw [Equiv.Set.union_apply_left hdisj hua, Equiv.Set.union_apply_right hdisj hvb]
    simp [hall u hua v hvb]
  · rw [Equiv.Set.union_apply_right hdisj hub, Equiv.Set.union_apply_left hdisj hva]
    simp [(hall v hva u hub).symm]
  · rw [Equiv.Set.union_apply_right hdisj hub, Equiv.Set.union_apply_right hdisj hvb]
    simp

@[simp]
theorem IsModularSetoid.induceUnionIsoJoinOfAdj_apply_left {G : SimpleGraph V}
    {P : Setoid V} (hP : IsModularSetoid G P) {a b : Quotient P}
    (hadj : (quotientGraph G P).Adj a b) {u : V} (hu : ⟦u⟧ = a) :
    hP.induceUnionIsoJoinOfAdj hadj ⟨u, Or.inl hu⟩ = Sum.inl ⟨u, hu⟩ := by
  classical
  exact Equiv.Set.union_apply_left (hP.isModularPartition.disjoint hadj.1) hu

@[simp]
theorem IsModularSetoid.induceUnionIsoJoinOfAdj_apply_right {G : SimpleGraph V}
    {P : Setoid V} (hP : IsModularSetoid G P) {a b : Quotient P}
    (hadj : (quotientGraph G P).Adj a b) {u : V} (hu : ⟦u⟧ = b) :
    hP.induceUnionIsoJoinOfAdj hadj ⟨u, Or.inr hu⟩ = Sum.inr ⟨u, hu⟩ := by
  classical
  exact Equiv.Set.union_apply_right (hP.isModularPartition.disjoint hadj.1) hu

@[simp]
theorem IsModularSetoid.induceUnionIsoJoinOfAdj_symm_inl {G : SimpleGraph V}
    {P : Setoid V} (hP : IsModularSetoid G P) {a b : Quotient P}
    (hadj : (quotientGraph G P).Adj a b) (x : {v : V | ⟦v⟧ = a}) :
    (hP.induceUnionIsoJoinOfAdj hadj).symm (Sum.inl x) = ⟨x.1, Or.inl x.2⟩ :=
  (hP.induceUnionIsoJoinOfAdj hadj).symm_apply_eq.mpr
    (hP.induceUnionIsoJoinOfAdj_apply_left hadj x.2).symm

@[simp]
theorem IsModularSetoid.induceUnionIsoJoinOfAdj_symm_inr {G : SimpleGraph V}
    {P : Setoid V} (hP : IsModularSetoid G P) {a b : Quotient P}
    (hadj : (quotientGraph G P).Adj a b) (x : {v : V | ⟦v⟧ = b}) :
    (hP.induceUnionIsoJoinOfAdj hadj).symm (Sum.inr x) = ⟨x.1, Or.inr x.2⟩ :=
  (hP.induceUnionIsoJoinOfAdj hadj).symm_apply_eq.mpr
    (hP.induceUnionIsoJoinOfAdj_apply_right hadj x.2).symm

/-- The join `P₁ ⊔ P₂` of two modular setoids of `G` is again a modular setoid of `G`. -/
theorem IsModularSetoid.sup {G : SimpleGraph V} {P₁ P₂ : Setoid V}
    (h₁ : IsModularSetoid G P₁) (h₂ : IsModularSetoid G P₂) :
    IsModularSetoid G (P₁ ⊔ P₂) := by
  intro q x hx u v hu hv
  change (⟦x⟧ : Quotient (P₁ ⊔ P₂)) ≠ q at hx
  have huv : (P₁ ⊔ P₂) u v := Quotient.exact (hu.trans hv.symm)
  have hx_not : ∀ w : V, (P₁ ⊔ P₂) u w → ¬ (P₁ ⊔ P₂) x w := fun w huw hxw ↦
    hx ((Quotient.sound ((P₁ ⊔ P₂).trans hxw ((P₁ ⊔ P₂).symm huw))).trans hu)
  rw [Setoid.sup_eq_eqvGen] at huv
  change Relation.EqvGen (fun a b ↦ P₁ a b ∨ P₂ a b) u v at huv
  suffices ∀ a b : V, Relation.EqvGen (fun y z ↦ P₁ y z ∨ P₂ y z) a b →
      ((P₁ ⊔ P₂) u a → (G.Adj x a ↔ G.Adj x b) ∧ (P₁ ⊔ P₂) u b) from
    (this u v huv ((P₁ ⊔ P₂).refl u)).1
  intro a b hab
  induction hab with
  | rel y z hyz =>
    intro huy
    have hyz_sup : (P₁ ⊔ P₂) y z :=
      hyz.elim (fun h ↦ Setoid.le_def.mp le_sup_left h)
        (fun h ↦ Setoid.le_def.mp le_sup_right h)
    have huz : (P₁ ⊔ P₂) u z := (P₁ ⊔ P₂).trans huy hyz_sup
    have hxy : ¬ (P₁ ⊔ P₂) x y := hx_not y huy
    refine ⟨?_, huz⟩
    rcases hyz with h1 | h2
    · have hx1 : (⟦x⟧ : Quotient P₁) ≠ ⟦y⟧ :=
        fun heq ↦ hxy (Setoid.le_def.mp le_sup_left (Quotient.exact heq))
      exact h₁ ⟦y⟧ hx1 rfl (Quotient.sound (P₁.symm h1))
    · have hx2 : (⟦x⟧ : Quotient P₂) ≠ ⟦y⟧ :=
        fun heq ↦ hxy (Setoid.le_def.mp le_sup_right (Quotient.exact heq))
      exact h₂ ⟦y⟧ hx2 rfl (Quotient.sound (P₂.symm h2))
  | refl y => exact fun huy ↦ ⟨Iff.rfl, huy⟩
  | symm y z hyz ih =>
    intro huz
    have hyz_sup : (P₁ ⊔ P₂) y z := by
      rw [Setoid.sup_eq_eqvGen]; exact hyz
    have huy : (P₁ ⊔ P₂) u y := (P₁ ⊔ P₂).trans huz ((P₁ ⊔ P₂).symm hyz_sup)
    exact ⟨(ih huy).1.symm, huy⟩
  | trans y z w _ _ ihyz ihzw =>
    intro huy
    obtain ⟨h1, huz⟩ := ihyz huy
    obtain ⟨h2, huw⟩ := ihzw huz
    exact ⟨h1.trans h2, huw⟩

/-- When `S : Set V` is a transversal of a modular setoid `P` (`x ↦ ⟦x.1⟧` is a bijection
`S → Quotient P`), `quotientGraph G P` is isomorphic to the induced subgraph `G.induce S`. -/
noncomputable def IsModularSetoid.quotientGraphIsoInduce {G : SimpleGraph V} {P : Setoid V}
    (hP : IsModularSetoid G P) {S : Set V}
    (hbij : Function.Bijective (fun x : S ↦ (⟦x.1⟧ : Quotient P))) :
    quotientGraph G P ≃g G.induce S :=
  let e : S ≃ Quotient P := Equiv.ofBijective (fun x : S ↦ (⟦x.1⟧ : Quotient P)) hbij
  { toEquiv := e.symm
    map_rel_iff' := fun {p q} ↦ by
      obtain ⟨x, rfl⟩ := e.surjective p
      obtain ⟨y, rfl⟩ := e.surjective q
      simp only [Equiv.symm_apply_apply, SimpleGraph.comap_adj, Function.Embedding.coe_subtype]
      change G.Adj x.1 y.1 ↔ (quotientGraph G P).Adj ⟦x.1⟧ ⟦y.1⟧
      rw [hP.quotientGraph_adj_mk]
      refine ⟨fun hadj ↦ ⟨?_, hadj⟩, fun ⟨_, hadj⟩ ↦ hadj⟩
      intro hrel
      have heq : x = y := e.injective (Quotient.sound hrel)
      exact G.loopless.irrefl x.1 (heq ▸ hadj) }

@[simp]
theorem IsModularSetoid.quotientGraphIsoInduce_symm_apply {G : SimpleGraph V} {P : Setoid V}
    (hP : IsModularSetoid G P) {S : Set V}
    (hbij : Function.Bijective (fun x : S ↦ (⟦x.1⟧ : Quotient P))) (x : S) :
    (hP.quotientGraphIsoInduce hbij).symm x = ⟦x.1⟧ := rfl

@[simp]
theorem IsModularSetoid.mk_quotientGraphIsoInduce {G : SimpleGraph V} {P : Setoid V}
    (hP : IsModularSetoid G P) {S : Set V}
    (hbij : Function.Bijective (fun x : S ↦ (⟦x.1⟧ : Quotient P))) (q : Quotient P) :
    (⟦(hP.quotientGraphIsoInduce hbij q).1⟧ : Quotient P) = q :=
  Equiv.ofBijective_apply_symm_apply _ hbij q

end QuotientAndModularSetoid

/-! ### Partition-merging and vertex-deletion twin reductions -/

section TwinReduction

variable {V : Type*}

/-- Coarsening of a setoid `P : Setoid V` obtained by merging the equivalence classes
`a, b : Quotient P` into a single class while leaving all other classes unchanged. -/
def mergeParts (P : Setoid V) (a b : Quotient P) : Setoid V where
  r u v := P u v ∨ (⟦u⟧ = a ∧ ⟦v⟧ = b) ∨ (⟦u⟧ = b ∧ ⟦v⟧ = a)
  iseqv :=
    { refl := fun u ↦ Or.inl (P.refl u)
      symm := fun h ↦ h.elim (fun h1 ↦ Or.inl (P.symm h1))
        (fun h2 ↦ h2.elim (fun ⟨ha, hb⟩ ↦ Or.inr (Or.inr ⟨hb, ha⟩))
          (fun ⟨hb, ha⟩ ↦ Or.inr (Or.inl ⟨ha, hb⟩)))
      trans := fun {u v w} huv hvw ↦ by
        have huv' : (⟦u⟧ : Quotient P) = ⟦v⟧ ∨ (⟦u⟧ = a ∧ ⟦v⟧ = b) ∨ (⟦u⟧ = b ∧ ⟦v⟧ = a) :=
          huv.imp Quotient.sound id
        have hvw' : (⟦v⟧ : Quotient P) = ⟦w⟧ ∨ (⟦v⟧ = a ∧ ⟦w⟧ = b) ∨ (⟦v⟧ = b ∧ ⟦w⟧ = a) :=
          hvw.imp Quotient.sound id
        suffices (⟦u⟧ : Quotient P) = ⟦w⟧ ∨ (⟦u⟧ = a ∧ ⟦w⟧ = b) ∨ (⟦u⟧ = b ∧ ⟦w⟧ = a) from
          this.imp Quotient.exact id
        rcases huv' with heq | ⟨hua, hvb⟩ | ⟨hub, hva⟩
        · rwa [heq]
        · rcases hvw' with heq' | ⟨hva, hwb⟩ | ⟨_, hwa⟩
          · exact Or.inr (Or.inl ⟨hua, heq' ▸ hvb⟩)
          · exact Or.inl (hua.trans ((hva.symm.trans hvb).trans hwb.symm))
          · exact Or.inl (hua.trans hwa.symm)
        · rcases hvw' with heq' | ⟨_, hwb⟩ | ⟨hvb, hwa⟩
          · exact Or.inr (Or.inr ⟨hub, heq' ▸ hva⟩)
          · exact Or.inl (hub.trans hwb.symm)
          · exact Or.inl (hub.trans ((hvb.symm.trans hva).trans hwa.symm)) }

/-- Definitional expansion of `mergeParts`. -/
theorem mergeParts_def (P : Setoid V) (a b : Quotient P) (u v : V) :
    mergeParts P a b u v = (P u v ∨ (⟦u⟧ = a ∧ ⟦v⟧ = b) ∨ (⟦u⟧ = b ∧ ⟦v⟧ = a)) := rfl

/-- Two vertices are related by `mergeParts P a b` iff they are already `P`-related or represent
`a` and `b` in either order. -/
@[simp]
theorem mergeParts_iff {P : Setoid V} {a b : Quotient P} {u v : V} :
    mergeParts P a b u v ↔ P u v ∨ (⟦u⟧ = a ∧ ⟦v⟧ = b) ∨ (⟦u⟧ = b ∧ ⟦v⟧ = a) := Iff.rfl

/-- Merging a part `a` with itself leaves `P` unchanged. -/
@[simp]
theorem mergeParts_self (P : Setoid V) (a : Quotient P) : mergeParts P a a = P := by
  ext u v
  simp only [mergeParts_iff, or_self]
  exact ⟨fun h ↦ h.elim id (fun ⟨hu, hv⟩ ↦ Quotient.exact (hu.trans hv.symm)), Or.inl⟩

/-- `mergeParts P a b` is symmetric in `a` and `b`. -/
theorem mergeParts_comm (P : Setoid V) (a b : Quotient P) :
    mergeParts P a b = mergeParts P b a := by
  ext u v
  simp only [mergeParts_iff]
  tauto

/-- `mergeParts P a b` is coarser than or equal to `P`. -/
theorem le_mergeParts (P : Setoid V) (a b : Quotient P) : P ≤ mergeParts P a b :=
  fun _ _ h ↦ Or.inl h

/-- Merging two distinct parts `a ≠ b` produces a strictly coarser setoid `P < mergeParts P a b`. -/
theorem lt_mergeParts_of_ne {P : Setoid V} {a b : Quotient P} (hab : a ≠ b) :
    P < mergeParts P a b := by
  refine lt_of_le_not_ge (le_mergeParts P a b) fun hge ↦ hab ?_
  obtain ⟨u, rfl⟩ := Quotient.exists_rep a
  obtain ⟨v, rfl⟩ := Quotient.exists_rep b
  exact Quotient.sound (hge (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- Strictly coarsening a setoid on a finite type strictly decreases the number of quotient
classes. -/
theorem card_quotient_lt_of_lt [Finite V] {P Q : Setoid V} (hPQ : P < Q) :
    Nat.card (Quotient Q) < Nat.card (Quotient P) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let _ : Fintype (Quotient P) := Fintype.ofFinite (Quotient P)
  let _ : Fintype (Quotient Q) := Fintype.ofFinite (Quotient Q)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let f : Quotient P → Quotient Q := Setoid.map_of_le hPQ.le
  have hf_surj : Function.Surjective f := fun q ↦ by
    induction q using Quotient.inductionOn' with | _ v => exact ⟨⟦v⟧, rfl⟩
  have hf_not_inj : ¬ Function.Injective f := fun hinj ↦ hPQ.not_ge fun u v huv ↦
    Quotient.exact (hinj (Quotient.sound huv))
  exact Fintype.card_lt_of_surjective_not_injective f hf_surj hf_not_inj

/-- Merging two distinct parts `a ≠ b` strictly decreases the number of quotient classes on a
finite type. -/
theorem card_quotient_mergeParts_lt [Finite V] {P : Setoid V} {a b : Quotient P}
    (hab : a ≠ b) :
    Nat.card (Quotient (mergeParts P a b)) < Nat.card (Quotient P) :=
  card_quotient_lt_of_lt (lt_mergeParts_of_ne hab)

/-- Explicit formula for each equivalence class of `mergeParts P a b`: the classes `a` and `b`
merge into `{v | ⟦v⟧ = a} ∪ {v | ⟦v⟧ = b}`, while every other class `{v | ⟦v⟧ = ⟦u⟧}` is
unchanged. -/
theorem setOf_quotient_mk_mergeParts_eq (P : Setoid V) [DecidableEq (Quotient P)]
    (a b : Quotient P) (u : V) :
    {v : V | (⟦v⟧ : Quotient (mergeParts P a b)) = ⟦u⟧} =
      if (⟦u⟧ : Quotient P) = a ∨ (⟦u⟧ : Quotient P) = b then
        {v : V | (⟦v⟧ : Quotient P) = a} ∪ {v : V | (⟦v⟧ : Quotient P) = b}
      else
        {v : V | (⟦v⟧ : Quotient P) = ⟦u⟧} := by
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [Quotient.eq, mergeParts_iff, ← Quotient.eq (r := P)]
  split_ifs with h
  · simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases h with hua | hub
    · rw [hua]; exact ⟨fun h' ↦ h'.elim Or.inl (fun h2 ↦ h2.elim (fun h3 ↦ Or.inl h3.1)
        (fun h3 ↦ Or.inr h3.1)), fun h' ↦ h'.elim Or.inl (fun hvb ↦ Or.inr (Or.inr ⟨hvb, rfl⟩))⟩
    · rw [hub]; exact ⟨fun h' ↦ h'.elim Or.inr (fun h2 ↦ h2.elim (fun h3 ↦ Or.inl h3.1)
        (fun h3 ↦ Or.inr h3.1)), fun h' ↦ h'.elim (fun hva ↦ Or.inr (Or.inl ⟨hva, rfl⟩)) Or.inl⟩
  · push Not at h
    simp [Set.mem_ofPred_eq, h.1, h.2]

/-- Merging a pair of twins `a, b` of `quotientGraph G P` preserves `IsModularSetoid`. -/
theorem mergeParts_preserves_isModularSetoid {G : SimpleGraph V} {P : Setoid V}
    (hP : IsModularSetoid G P) {a b : Quotient P} (hab : (quotientGraph G P).AreTwins a b) :
    IsModularSetoid G (mergeParts P a b) := by
  classical
  intro q'
  induction q' using Quotient.inductionOn' with | _ u =>
  change G.IsModule {v : V | (⟦v⟧ : Quotient (mergeParts P a b)) = ⟦u⟧}
  rw [setOf_quotient_mk_mergeParts_eq]
  split_ifs with h
  · intro x hx y z hy hz
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hx hy hz
    obtain ⟨hxa, hxb⟩ := hx
    have haux : ∀ w : V, ((⟦w⟧ : Quotient P) = a ∨ (⟦w⟧ : Quotient P) = b) →
        (G.Adj x w ↔ (quotientGraph G P).Adj ⟦x⟧ a) := by
      rintro w (hwa | hwb)
      · have hne : ¬ P x w := fun hrel ↦ hxa ((Quotient.sound hrel).trans hwa)
        rw [← hwa, hP.quotientGraph_adj_mk]
        simp [hne]
      · have hne : ¬ P x w := fun hrel ↦ hxb ((Quotient.sound hrel).trans hwb)
        have htw_eq : (quotientGraph G P).Adj ⟦x⟧ b ↔ (quotientGraph G P).Adj ⟦x⟧ a := by
          rw [(quotientGraph G P).adj_comm ⟦x⟧ b, (quotientGraph G P).adj_comm ⟦x⟧ a]
          exact (hab.adj_iff hxa hxb).symm
        rw [← htw_eq, ← hwb, hP.quotientGraph_adj_mk]
        simp [hne]
    exact (haux y hy).trans (haux z hz).symm
  · exact hP ⟦u⟧

/-- Single step of partition-level twin reduction on `G`: `P'` is obtained from `P` by merging the
parts corresponding to a pair of twins `a, b` in `quotientGraph G P`. -/
def TwinReductionStep (G : SimpleGraph V) (P P' : Setoid V) : Prop :=
  ∃ a b : Quotient P, (quotientGraph G P).AreTwins a b ∧ P' = mergeParts P a b

/-- Definitional expansion of `TwinReductionStep`. -/
theorem twinReductionStep_def (G : SimpleGraph V) (P P' : Setoid V) :
    TwinReductionStep G P P' =
      ∃ a b : Quotient P, (quotientGraph G P).AreTwins a b ∧ P' = mergeParts P a b := rfl

/-- Equivalence unfolding `TwinReductionStep`. -/
@[grind =]
theorem twinReductionStep_iff {G : SimpleGraph V} {P P' : Setoid V} :
    TwinReductionStep G P P' ↔
      ∃ a b : Quotient P, (quotientGraph G P).AreTwins a b ∧ P' = mergeParts P a b := Iff.rfl

/-- Every `TwinReductionStep` strictly coarsens the partition `P < P'`. -/
theorem TwinReductionStep.lt {G : SimpleGraph V} {P P' : Setoid V}
    (h : TwinReductionStep G P P') : P < P' := by
  obtain ⟨a, b, hab, rfl⟩ := h
  exact lt_mergeParts_of_ne hab.ne

/-- Every `TwinReductionStep` preserves `IsModularSetoid`. -/
theorem TwinReductionStep.isModularSetoid {G : SimpleGraph V} {P P' : Setoid V}
    (hP : IsModularSetoid G P) (hstep : TwinReductionStep G P P') : IsModularSetoid G P' := by
  obtain ⟨a, b, hab, rfl⟩ := hstep
  exact mergeParts_preserves_isModularSetoid hP hab

/-- A partition `P : Setoid V` is reachable in the course of twin reduction on `G` if it is
obtained from the singleton partition `⊥` by finitely many `TwinReductionStep`s. -/
def TwinReductionReachable (G : SimpleGraph V) (P : Setoid V) : Prop :=
  Relation.ReflTransGen (TwinReductionStep G) ⊥ P

/-- Definitional expansion of `TwinReductionReachable`. -/
theorem twinReductionReachable_def (G : SimpleGraph V) (P : Setoid V) :
    TwinReductionReachable G P = Relation.ReflTransGen (TwinReductionStep G) ⊥ P := rfl

/-- The initial singleton partition `⊥` is always reachable by twin reduction. -/
@[simp]
theorem TwinReductionReachable.bot (G : SimpleGraph V) : TwinReductionReachable G ⊥ :=
  Relation.ReflTransGen.refl

/-- Every partition reachable by twin reduction is a modular setoid of `G`. -/
theorem TwinReductionReachable.isModularSetoid {G : SimpleGraph V} {P : Setoid V}
    (h : TwinReductionReachable G P) : IsModularSetoid G P := by
  induction h with
  | refl => exact isModularSetoid_bot G
  | tail _ hstep ih => exact hstep.isModularSetoid ih

/-- A partition `P : Setoid V` is a *complete twin reduction* of `G` if `P` is reachable from `⊥`
by twin-reduction steps and `quotientGraph G P` has no remaining twin pair. -/
def IsCompleteTwinReduction (G : SimpleGraph V) (P : Setoid V) : Prop :=
  TwinReductionReachable G P ∧ ¬ (quotientGraph G P).HasTwinPair

/-- Definitional expansion of `IsCompleteTwinReduction`. -/
theorem isCompleteTwinReduction_def (G : SimpleGraph V) (P : Setoid V) :
    IsCompleteTwinReduction G P =
      (TwinReductionReachable G P ∧ ¬ (quotientGraph G P).HasTwinPair) := rfl

/-- Equivalence unfolding `IsCompleteTwinReduction`. -/
@[grind =]
theorem isCompleteTwinReduction_iff {G : SimpleGraph V} {P : Setoid V} :
    IsCompleteTwinReduction G P ↔
      TwinReductionReachable G P ∧ ¬ (quotientGraph G P).HasTwinPair := Iff.rfl

/-- Every complete twin-reduction partition of `G` is a modular setoid of `G`. -/
theorem IsCompleteTwinReduction.isModularSetoid {G : SimpleGraph V} {P : Setoid V}
    (h : IsCompleteTwinReduction G P) : IsModularSetoid G P :=
  h.1.isModularSetoid

/-- `⊤` is a complete twin reduction of `G` if and only if `⊤` is reachable by twin reduction. -/
@[simp]
theorem isCompleteTwinReduction_top_iff (G : SimpleGraph V) :
    IsCompleteTwinReduction G ⊤ ↔ TwinReductionReachable G ⊤ :=
  ⟨And.left, fun h ↦ ⟨h, not_hasTwinPair_quotientGraph_top G⟩⟩

/-- `⊥` is a complete twin reduction of `G` if and only if `G` is twin-free. -/
@[simp]
theorem isCompleteTwinReduction_bot_iff (G : SimpleGraph V) :
    IsCompleteTwinReduction G ⊥ ↔ ¬ G.HasTwinPair := by
  simp only [isCompleteTwinReduction_iff, TwinReductionReachable.bot, true_and,
    (quotientGraphBotIso G).symm.hasTwinPair_iff]

/-- Single step of vertex-deletion twin reduction: `S'` is obtained from `S ⊆ V` by finding a pair
of twins `u, v` in `G.induce S` and deleting `v`. -/
def TwinDeleteStep (G : SimpleGraph V) (S S' : Set V) : Prop :=
  ∃ u v : S, (G.induce S).AreTwins u v ∧ S' = S \ {v.1}

/-- Definitional expansion of `TwinDeleteStep`. -/
theorem twinDeleteStep_def (G : SimpleGraph V) (S S' : Set V) :
    TwinDeleteStep G S S' = ∃ u v : S, (G.induce S).AreTwins u v ∧ S' = S \ {v.1} := rfl

/-- Equivalence unfolding `TwinDeleteStep`. -/
@[grind =]
theorem twinDeleteStep_iff {G : SimpleGraph V} {S S' : Set V} :
    TwinDeleteStep G S S' ↔ ∃ u v : S, (G.induce S).AreTwins u v ∧ S' = S \ {v.1} := Iff.rfl

/-- A vertex subset `S ⊆ V` is reachable by vertex-deletion twin reduction if it is obtained from
`Set.univ` by finitely many `TwinDeleteStep`s. -/
def TwinDeleteReachable (G : SimpleGraph V) (S : Set V) : Prop :=
  Relation.ReflTransGen (TwinDeleteStep G) Set.univ S

/-- Definitional expansion of `TwinDeleteReachable`. -/
theorem twinDeleteReachable_def (G : SimpleGraph V) (S : Set V) :
    TwinDeleteReachable G S = Relation.ReflTransGen (TwinDeleteStep G) Set.univ S := rfl

/-- `Set.univ` is always reachable by zero vertex-deletion twin-reduction steps. -/
@[simp]
theorem TwinDeleteReachable.univ (G : SimpleGraph V) : TwinDeleteReachable G Set.univ :=
  Relation.ReflTransGen.refl

/-- A vertex subset `S ⊆ V` is a *complete vertex-deletion twin reduction* of `G` if `S` is
reachable from `Set.univ` by deleting twins and `G.induce S` has no remaining twin pair. -/
def IsCompleteTwinDeleteReduction (G : SimpleGraph V) (S : Set V) : Prop :=
  TwinDeleteReachable G S ∧ ¬ (G.induce S).HasTwinPair

/-- Definitional expansion of `IsCompleteTwinDeleteReduction`. -/
theorem isCompleteTwinDeleteReduction_def (G : SimpleGraph V) (S : Set V) :
    IsCompleteTwinDeleteReduction G S = (TwinDeleteReachable G S ∧ ¬ (G.induce S).HasTwinPair) :=
  rfl

/-- Equivalence unfolding `IsCompleteTwinDeleteReduction`. -/
@[grind =]
theorem isCompleteTwinDeleteReduction_iff {G : SimpleGraph V} {S : Set V} :
    IsCompleteTwinDeleteReduction G S ↔
      TwinDeleteReachable G S ∧ ¬ (G.induce S).HasTwinPair := Iff.rfl

private lemma bijective_mk_sdiff_mergeParts {P : Setoid V} {S : Set V}
    (hbij : Function.Bijective (fun x : S ↦ (⟦x.1⟧ : Quotient P))) {u v : S} (huv : u ≠ v) :
    Function.Bijective
      (fun x : (S \ {v.1} : Set V) ↦ (⟦x.1⟧ : Quotient (mergeParts P ⟦u.1⟧ ⟦v.1⟧))) := by
  refine ⟨fun x y hxy ↦ ?_, fun q' ↦ ?_⟩
  · have hrel : mergeParts P ⟦u.1⟧ ⟦v.1⟧ x.1 y.1 := Quotient.exact hxy
    have hxv : (⟦x.1⟧ : Quotient P) ≠ ⟦v.1⟧ := fun heq ↦
      x.2.2 (congrArg (Subtype.val : S → V) (hbij.1 (a₁ := ⟨x.1, x.2.1⟩) (a₂ := v) heq))
    have hyv : (⟦y.1⟧ : Quotient P) ≠ ⟦v.1⟧ := fun heq ↦
      y.2.2 (congrArg (Subtype.val : S → V) (hbij.1 (a₁ := ⟨y.1, y.2.1⟩) (a₂ := v) heq))
    rcases hrel with hP_xy | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Subtype.ext (congrArg (Subtype.val : S → V)
        (hbij.1 (a₁ := ⟨x.1, x.2.1⟩) (a₂ := ⟨y.1, y.2.1⟩) (Quotient.sound hP_xy)))
    · exact (hyv h2).elim
    · exact (hxv h1).elim
  · induction q' using Quotient.inductionOn' with | _ w =>
    obtain ⟨z, hz⟩ := hbij.2 (⟦w⟧ : Quotient P)
    change (⟦z.1⟧ : Quotient P) = ⟦w⟧ at hz
    have hzw : mergeParts P ⟦u.1⟧ ⟦v.1⟧ z.1 w := Or.inl (Quotient.exact hz)
    by_cases hzv : z.1 = v.1
    · refine ⟨⟨u.1, u.2, Subtype.coe_ne_coe.mpr huv⟩, Quotient.sound ?_⟩
      have huv_m : mergeParts P ⟦u.1⟧ ⟦v.1⟧ u.1 v.1 := Or.inr (Or.inl ⟨rfl, rfl⟩)
      exact (mergeParts P ⟦u.1⟧ ⟦v.1⟧).trans huv_m (hzv ▸ hzw)
    · exact ⟨⟨z.1, z.2, hzv⟩, Quotient.sound hzw⟩

/-- Every partition `P` reachable by `TwinReductionReachable G P` admits a transversal `S ⊆ V`
reachable by `TwinDeleteReachable G S` with `quotientGraph G P ≃g G.induce S`. -/
theorem TwinReductionReachable.exists_twinDeleteReachable {G : SimpleGraph V} {P : Setoid V}
    (h : TwinReductionReachable G P) :
    ∃ S : Set V, TwinDeleteReachable G S ∧
      Function.Bijective (fun x : S ↦ (⟦x.1⟧ : Quotient P)) ∧
      Nonempty (quotientGraph G P ≃g G.induce S) := by
  suffices ∀ {P : Setoid V}, TwinReductionReachable G P →
      ∃ S : Set V, TwinDeleteReachable G S ∧
        Function.Bijective (fun x : S ↦ (⟦x.1⟧ : Quotient P)) by
    obtain ⟨S, hS, hbij⟩ := this h
    exact ⟨S, hS, hbij, ⟨h.isModularSetoid.quotientGraphIsoInduce hbij⟩⟩
  intro P hreach
  induction hreach with
  | refl =>
    refine ⟨Set.univ, .refl, fun x y hxy ↦ Subtype.ext (Quotient.exact hxy), fun q ↦ ?_⟩
    induction q using Quotient.inductionOn' with | _ w =>
    exact ⟨⟨w, trivial⟩, rfl⟩
  | @tail P₁ P₂ hreach₁ hstep ih =>
    obtain ⟨S, hS, hbij⟩ := ih
    obtain ⟨a, b, hab, rfl⟩ := hstep
    let hP₁ : IsModularSetoid G P₁ := TwinReductionReachable.isModularSetoid hreach₁
    let iso : quotientGraph G P₁ ≃g G.induce S := hP₁.quotientGraphIsoInduce hbij
    let u : S := iso a
    let v : S := iso b
    have hu_mk : (⟦u.1⟧ : Quotient P₁) = a :=
      Equiv.ofBijective_apply_symm_apply _ hbij a
    have hv_mk : (⟦v.1⟧ : Quotient P₁) = b :=
      Equiv.ofBijective_apply_symm_apply _ hbij b
    have huv_tw : (G.induce S).AreTwins u v := iso.areTwins_iff.mpr hab
    refine ⟨S \ {v.1}, hS.tail ⟨u, v, huv_tw, rfl⟩, ?_⟩
    rw [← hu_mk, ← hv_mk]
    exact bijective_mk_sdiff_mergeParts hbij huv_tw.ne

/-- Every vertex subset `S ⊆ V` reachable by `TwinDeleteReachable G S` is a transversal of some
partition `P` reachable by `TwinReductionReachable G P` with `quotientGraph G P ≃g G.induce S`. -/
theorem TwinDeleteReachable.exists_twinReductionReachable {G : SimpleGraph V} {S : Set V}
    (h : TwinDeleteReachable G S) :
    ∃ P : Setoid V, TwinReductionReachable G P ∧
      Function.Bijective (fun x : S ↦ (⟦x.1⟧ : Quotient P)) ∧
      Nonempty (quotientGraph G P ≃g G.induce S) := by
  suffices ∀ {S : Set V}, TwinDeleteReachable G S →
      ∃ P : Setoid V, TwinReductionReachable G P ∧
        Function.Bijective (fun x : S ↦ (⟦x.1⟧ : Quotient P)) by
    obtain ⟨P, hP, hbij⟩ := this h
    exact ⟨P, hP, hbij, ⟨hP.isModularSetoid.quotientGraphIsoInduce hbij⟩⟩
  intro S hreach
  induction hreach with
  | refl =>
    refine ⟨⊥, .refl, fun x y hxy ↦ Subtype.ext (Quotient.exact hxy), fun q ↦ ?_⟩
    induction q using Quotient.inductionOn' with | _ w =>
    exact ⟨⟨w, trivial⟩, rfl⟩
  | @tail S₁ S₂ _ hstep ih =>
    obtain ⟨P, hP_reach, hbij⟩ := ih
    obtain ⟨u, v, huv_tw, rfl⟩ := hstep
    let hP : IsModularSetoid G P := hP_reach.isModularSetoid
    let iso : quotientGraph G P ≃g G.induce S₁ := hP.quotientGraphIsoInduce hbij
    have hsu : iso ⟦u.1⟧ = u :=
      (Equiv.ofBijective (fun x : S₁ ↦ (⟦x.1⟧ : Quotient P)) hbij).symm_apply_apply u
    have hsv : iso ⟦v.1⟧ = v :=
      (Equiv.ofBijective (fun x : S₁ ↦ (⟦x.1⟧ : Quotient P)) hbij).symm_apply_apply v
    have hab : (quotientGraph G P).AreTwins ⟦u.1⟧ ⟦v.1⟧ :=
      iso.areTwins_iff.mp (hsu.symm ▸ hsv.symm ▸ huv_tw)
    exact ⟨mergeParts P ⟦u.1⟧ ⟦v.1⟧, hP_reach.tail ⟨⟦u.1⟧, ⟦v.1⟧, hab, rfl⟩,
      bijective_mk_sdiff_mergeParts hbij huv_tw.ne⟩

/-- Every complete partition-level twin reduction `IsCompleteTwinReduction G P` corresponds to a
complete vertex-deletion twin reduction `IsCompleteTwinDeleteReduction G S` with
`quotientGraph G P ≃g G.induce S`. -/
theorem exists_isCompleteTwinDeleteReduction_of_quotient {G : SimpleGraph V} {P : Setoid V}
    (h : IsCompleteTwinReduction G P) :
    ∃ S : Set V, IsCompleteTwinDeleteReduction G S ∧
      Nonempty (quotientGraph G P ≃g G.induce S) := by
  obtain ⟨S, hS, _, ⟨iso⟩⟩ := h.1.exists_twinDeleteReachable
  exact ⟨S, ⟨hS, iso.hasTwinPair_iff.not.mpr h.2⟩, ⟨iso⟩⟩

/-- Every complete vertex-deletion twin reduction `IsCompleteTwinDeleteReduction G S` corresponds
to a complete partition-level twin reduction `IsCompleteTwinReduction G P` with
`quotientGraph G P ≃g G.induce S`. -/
theorem exists_isCompleteTwinReduction_of_delete {G : SimpleGraph V} {S : Set V}
    (h : IsCompleteTwinDeleteReduction G S) :
    ∃ P : Setoid V, IsCompleteTwinReduction G P ∧
      Nonempty (quotientGraph G P ≃g G.induce S) := by
  obtain ⟨P, hP, _, ⟨iso⟩⟩ := h.1.exists_twinReductionReachable
  exact ⟨P, ⟨hP, iso.hasTwinPair_iff.not.mp h.2⟩, ⟨iso⟩⟩

private lemma exists_complete_from_aux [Finite V] (G : SimpleGraph V) :
    ∀ n : ℕ, ∀ P₀ : Setoid V, Nat.card (Quotient P₀) = n →
      ∃ P : Setoid V, Relation.ReflTransGen (TwinReductionStep G) P₀ P ∧
        ¬ (quotientGraph G P).HasTwinPair := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro P₀ hn
    by_cases htw : (quotientGraph G P₀).HasTwinPair
    · obtain ⟨a, b, hab⟩ := htw
      have hlt : Nat.card (Quotient (mergeParts P₀ a b)) < n :=
        hn ▸ card_quotient_mergeParts_lt hab.ne
      obtain ⟨P, hreach, hdone⟩ := ih _ hlt (mergeParts P₀ a b) rfl
      exact ⟨P, Relation.ReflTransGen.head ⟨a, b, hab, rfl⟩ hreach, hdone⟩
    · exact ⟨P₀, .refl, htw⟩

/-- Every finite simple graph admits at least one complete partition-level twin reduction. -/
theorem exists_isCompleteTwinReduction [Finite V] (G : SimpleGraph V) :
    ∃ P : Setoid V, IsCompleteTwinReduction G P :=
  exists_complete_from_aux G (Nat.card (Quotient (⊥ : Setoid V))) ⊥ rfl

/-- Every finite simple graph admits at least one complete vertex-deletion twin reduction. -/
theorem exists_isCompleteTwinDeleteReduction [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, IsCompleteTwinDeleteReduction G S := by
  obtain ⟨P, hP⟩ := exists_isCompleteTwinReduction G
  obtain ⟨S, hS, _⟩ := exists_isCompleteTwinDeleteReduction_of_quotient hP
  exact ⟨S, hS⟩

end TwinReduction

/-! ### Paw graph witness: twin reduction creating new twins -/

section PawGraphWitness

/-- The `4`-vertex paw graph on `Fin 4`, consisting of the triangle `K₃` on `{0, 1, 2}` together
with the pendant edge joining `2` and `3`. -/
def pawGraph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ((i.val < 3 ∧ j.val < 3) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))
  symm.symm i j := by
    rintro ⟨hne, ⟨hi, hj⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hne.symm, Or.inl ⟨hj, hi⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `pawGraph.Adj`. -/
theorem pawGraph_def (i j : Fin 4) :
    pawGraph.Adj i j =
      (i ≠ j ∧ ((i.val < 3 ∧ j.val < 3) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))) := rfl

/-- Adjacency characterization in `pawGraph`. -/
@[simp, grind =]
theorem pawGraph_adj {i j : Fin 4} :
    pawGraph.Adj i j ↔
      i ≠ j ∧ ((i.val < 3 ∧ j.val < 3) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) := Iff.rfl

/-- Decidability of adjacency in `pawGraph`. -/
instance instDecidableRelPawGraphAdj : DecidableRel pawGraph.Adj :=
  fun i j ↦ decidable_of_iff' _ (pawGraph_adj (i := i) (j := j))

/-- In `pawGraph`, vertices `0` and `1` form a closed (true) twin pair. -/
theorem pawGraph_isTrueTwin_zero_one : pawGraph.IsTrueTwin 0 1 := by
  decide

/-- In `pawGraph`, the pendant vertex `3` initially has no twins. -/
theorem pawGraph_not_areTwins_three : ∀ x : Fin 4, ¬ pawGraph.AreTwins 3 x := by
  decide

/-- `{0, 1}` is the unique twin pair in `pawGraph`. -/
theorem pawGraph_areTwins_iff {x y : Fin 4} :
    pawGraph.AreTwins x y ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  revert x y
  decide

private lemma pawGraph_step1 :
    TwinReductionStep pawGraph ⊥ (mergeParts ⊥ ⟦0⟧ ⟦1⟧) := by
  refine ⟨⟦0⟧, ⟦1⟧, ?_, rfl⟩
  exact ((quotientGraphBotIso pawGraph).isTrueTwin_iff.mp pawGraph_isTrueTwin_zero_one).areTwins

/-- After merging the closed twins `0` and `1` of `pawGraph` in the first reduction step, the
merged class `⟦0⟧` and the formerly twin-free vertex `⟦3⟧` become new open (false) twins in the
quotient graph. -/
theorem pawGraph_step1_new_open_twins :
    (quotientGraph pawGraph (mergeParts ⊥ ⟦0⟧ ⟦1⟧)).IsFalseTwin ⟦0⟧ ⟦3⟧ := by
  let P₁ : Setoid (Fin 4) := mergeParts ⊥ ⟦0⟧ ⟦1⟧
  have hP₁ : IsModularSetoid pawGraph P₁ :=
    pawGraph_step1.isModularSetoid (isModularSetoid_bot pawGraph)
  have hrel : ∀ x y : Fin 4, P₁ x y ↔ x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := fun x y ↦ by
    simp [P₁, mergeParts_iff, Quotient.eq]
  refine ⟨fun heq ↦ ?_, ?_, fun q hq0 hq3 ↦ ?_⟩
  · have h03 := (hrel 0 3).mp (Quotient.exact heq)
    omega
  · rw [hP₁.quotientGraph_adj_mk]
    intro ⟨_, hadj⟩
    revert hadj; decide
  · induction q using Quotient.inductionOn' with | _ w =>
    match w with
    | 0 => exact (hq0 rfl).elim
    | 1 => exact (hq0 (Quotient.sound ((hrel 1 0).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))))).elim
    | 2 =>
      change (quotientGraph pawGraph P₁).Adj ⟦0⟧ ⟦2⟧ ↔ (quotientGraph pawGraph P₁).Adj ⟦3⟧ ⟦2⟧
      rw [hP₁.quotientGraph_adj_mk, hP₁.quotientGraph_adj_mk]
      have hn02 : ¬ P₁ 0 2 := by rw [hrel]; decide
      have hn32 : ¬ P₁ 3 2 := by rw [hrel]; decide
      have ha02 : pawGraph.Adj 0 2 := by decide
      have ha32 : pawGraph.Adj 3 2 := by decide
      exact ⟨fun _ ↦ ⟨hn32, ha32⟩, fun _ ↦ ⟨hn02, ha02⟩⟩
    | 3 => exact (hq3 rfl).elim

/-- After subsequently merging the new open twins `⟦0⟧` and `⟦3⟧`, the classes `⟦0⟧` and `⟦2⟧`
become closed (true) twins in the second quotient graph. -/
theorem pawGraph_step2_new_closed_twins :
    (quotientGraph pawGraph (mergeParts (mergeParts ⊥ ⟦0⟧ ⟦1⟧) ⟦0⟧ ⟦3⟧)).IsTrueTwin ⟦0⟧ ⟦2⟧ := by
  let P₁ : Setoid (Fin 4) := mergeParts ⊥ ⟦0⟧ ⟦1⟧
  let P₂ : Setoid (Fin 4) := mergeParts P₁ ⟦0⟧ ⟦3⟧
  have hP₁ : IsModularSetoid pawGraph P₁ :=
    pawGraph_step1.isModularSetoid (isModularSetoid_bot pawGraph)
  have hP₂ : IsModularSetoid pawGraph P₂ :=
    mergeParts_preserves_isModularSetoid hP₁ pawGraph_step1_new_open_twins.areTwins
  have h10 : P₁ 1 0 := Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hn20 : ¬ P₂ 0 2 := by
    simp [P₂, P₁, mergeParts_iff, Quotient.eq]
  refine ⟨(hP₂.quotientGraph_adj_mk).mpr ⟨hn20, by decide⟩, fun q hq0 hq2 ↦ ?_⟩
  induction q using Quotient.inductionOn' with | _ w =>
  match w with
  | 0 => exact (hq0 rfl).elim
  | 1 => exact (hq0 (Quotient.sound (Or.inl h10))).elim
  | 2 => exact (hq2 rfl).elim
  | 3 => exact (hq0 (Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩)))).elim

/-- Merging the remaining closed twins `⟦0⟧` and `⟦2⟧` at step 3 collapses the partition of
`pawGraph` to `⊤`. -/
theorem pawGraph_step3_eq_top :
    mergeParts (mergeParts (mergeParts (⊥ : Setoid (Fin 4)) ⟦0⟧ ⟦1⟧) ⟦0⟧ ⟦3⟧) ⟦0⟧ ⟦2⟧ = ⊤ := by
  let P₁ : Setoid (Fin 4) := mergeParts ⊥ ⟦0⟧ ⟦1⟧
  let P₂ : Setoid (Fin 4) := mergeParts P₁ ⟦0⟧ ⟦3⟧
  let P₃ : Setoid (Fin 4) := mergeParts P₂ ⟦0⟧ ⟦2⟧
  rw [Setoid.eq_top_iff]
  suffices ∀ x : Fin 4, P₃ x 0 from fun x y ↦ P₃.trans (this x) (P₃.symm (this y))
  intro x
  fin_cases x
  · exact P₃.refl 0
  · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- Complete twin reduction on `pawGraph` reaches the single-part partition `⊤` in three steps
(`⊥ → mergeParts ⊥ ⟦0⟧ ⟦1⟧ → mergeParts _ ⟦0⟧ ⟦3⟧ → ⊤`), even though `pawGraph` initially has only
one twin pair `{0, 1}`. -/
theorem isCompleteTwinReduction_pawGraph_top : IsCompleteTwinReduction pawGraph ⊤ := by
  rw [isCompleteTwinReduction_top_iff, ← pawGraph_step3_eq_top]
  exact (((Relation.ReflTransGen.single pawGraph_step1).tail
    ⟨⟦0⟧, ⟦3⟧, pawGraph_step1_new_open_twins.areTwins, rfl⟩).tail
    ⟨⟦0⟧, ⟦2⟧, pawGraph_step2_new_closed_twins.areTwins, rfl⟩)

end PawGraphWitness

end Papers.arxiv_2507_10189
