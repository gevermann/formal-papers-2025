module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanga Bavuma, Francesco G. Russo, Stefano
   Spessato, "On the subdirect product of graph bundles", arXiv:2507.14530,
   https://arxiv.org/abs/2507.14530, DOI: https://doi.org/10.1007/s10986-026-09716-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14530.NetworkKTheory

/-!
# Tree Network $K$-Theory, Subsingleton Collapse, and Concrete Witnesses

Formalization of the tree $K$-theory calculation, subsingleton-fiber collapse counterexamples, and
Möbius pullback trivialization from Section 4.2 (lines 1220–1238) of Yanga Bavuma, Francesco G.
Russo, and Stefano Spessato, *On the subdirect product of graph bundles* (`arXiv:2507.14530`),
inside `namespace Papers.arxiv_2507_14530`.

## Main declarations

- **Subsingleton collapse & tree counterexamples**:
  `subsingleton_bundleMonoid_of_subsingleton_fiber`, `subsingleton_networkK0_of_subsingleton_fiber`,
  `not_nonempty_networkK0_tree_unit_addEquiv_int`, `isTree_cycleGraph_two`,
  `not_nonempty_networkK0_cycleGraph_two_unit_addEquiv_int`,
  `not_nonempty_networkK0_completeGraph_one_unit_addEquiv_int`,
  `not_nonempty_networkK0_tree_empty_addEquiv_int`,
  `not_nonempty_networkK0_cycleGraph_two_empty_addEquiv_int`.
- **Repaired tree $K$-theory classification (`2 ≤ Nat.card V_F`)**:
  `PowerBundle.rank_eq_of_bundleEquiv`, `bundleMonoidTreeAddEquiv`, `networkK0TreeAddEquiv`,
  `networkK0TreeAddEquiv_ofMonoid`, `networkK0TreeAddEquiv_mk`, `networkK0TreeAddEquiv_ofBundle`,
  `networkK0TreeAddEquiv_symm_one`.
- **Concrete non-degenerate instantiations**: `networkK0PathGraph3Complete2AddEquiv`,
  `moebiusLadder3PowerBundle`, `moebiusLadder3_bundleMonoid_ne_triv`,
  `pullbackHom_cycleCover6To3_moebiusLadder3`, `networkK0Map_cycleCover6To3_moebiusLadder3`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.14530`), Section 4.2:
- Example (lines 1220–1222): `subsingleton_bundleMonoid_of_subsingleton_fiber`,
  `subsingleton_networkK0_of_subsingleton_fiber`, `not_nonempty_networkK0_tree_unit_addEquiv_int`,
  `not_nonempty_networkK0_tree_empty_addEquiv_int`, `bundleMonoidTreeAddEquiv`,
  `networkK0TreeAddEquiv`.
- Corollary  (lines 1227–1237): `pullbackHom_cycleCover6To3_moebiusLadder3`,
  `networkK0Map_cycleCover6To3_moebiusLadder3`.

## Formalization notes

In `main.tex` (`arXiv:2507.14530`), the Example at lines 1220–1222
states that `K_0(T, F) = \mathbb{Z}` for any tree `T` and *any* graph `F` via `[X] \mapsto n`.
When `|V_F| \le 1` — including `F = (\{1\}, \emptyset)` (`completeGraph (Fin 1)`, line 1197) and
`(\emptyset, \emptyset)` — every `F^n`-bundle over `T` is equivalent to `(T, \mathrm{id}, T)`,
collapsing the bundle monoid and `K_0(T, F)` to singletons
(`not_nonempty_networkK0_tree_unit_addEquiv_int`,
`not_nonempty_networkK0_tree_empty_addEquiv_int`). For any tree `T` and finite `F` with
`|V_F| \ge 2`, fiber cardinality `|V_F|^n` separates all `n \in \mathbb{N}`, giving
`BundleMonoid T F ≃+ ℕ` (`bundleMonoidTreeAddEquiv`) and `NetworkK0 T F ≃+ ℤ`
(`networkK0TreeAddEquiv`).
-/

@[expose] public section

namespace Papers.arxiv_2507_14530

open SimpleGraph

universe u v w

/-! ### 1. Subsingleton Fiber Collapse and Tree Counterexamples -/

section TreeAndCounterexamples

private noncomputable def bundleIsoIdOfSubsingletonFiber {V_Γ V_X V_F' : Type*}
    [Subsingleton V_F'] {Γ : SimpleGraph V_Γ} {X : SimpleGraph V_X} {F' : SimpleGraph V_F'}
    {p : WeakHom X Γ} (hB : IsGraphBundle F' X Γ p) : BundleIso X p Γ (WeakHom.id Γ) :=
  have hinj : Function.Injective p := fun x y hxy ↦ by
    obtain ⟨e⟩ := hB.nonempty_fiberIso (p y)
    have hsub : Subsingleton (p ⁻¹' {p y}) := e.toEquiv.subsingleton
    exact congrArg Subtype.val (hsub.elim ⟨x, hxy⟩ ⟨y, rfl⟩)
  { toIso :=
      { toEquiv := Equiv.ofBijective p ⟨hinj, hB.surjective⟩
        map_rel_iff' := fun {x y} ↦ by
          change Γ.Adj (p x) (p y) ↔ X.Adj x y
          refine ⟨fun hΓ ↦ ?_, fun hX ↦ (p.map_adj_or_eq hX).resolve_left fun heq ↦
            X.loopless.irrefl y (hinj heq ▸ hX)⟩
          obtain ⟨y', ⟨hy'adj, hy'p⟩, _⟩ := hB.isCovering.existsUnique_adj_lift x (p y) hΓ
          exact hinj hy'p ▸ hy'adj.1 }
    proj_comp := fun x ↦ WeakHom.id_apply Γ (p x) }

/-- Whenever `V_F` is a `Subsingleton`, every `F^n`-graph bundle over `Γ` is equivalent to
`(Γ, id, Γ)`, so `BundleMonoid Γ F` is a `Subsingleton`. -/
theorem subsingleton_bundleMonoid_of_subsingleton_fiber {V_Γ : Type u} (Γ : SimpleGraph V_Γ)
    {V_F : Type v} (F : SimpleGraph V_F) [Subsingleton V_F] : Subsingleton (BundleMonoid Γ F) :=
  ⟨BundleMonoid.ind₂ fun B₁ B₂ ↦ BundleMonoid.mk_eq_mk_iff.mpr
    ((bundleIsoIdOfSubsingletonFiber B₁.isGraphBundle).toBundleEquiv.trans
      (bundleIsoIdOfSubsingletonFiber B₂.isGraphBundle).symm.toBundleEquiv)⟩

/-- Whenever `V_F` is a `Subsingleton`, `NetworkK0 Γ F` is trivial (`Subsingleton`). -/
theorem subsingleton_networkK0_of_subsingleton_fiber {V_Γ : Type u} (Γ : SimpleGraph V_Γ)
    {V_F : Type v} (F : SimpleGraph V_F) [Subsingleton V_F] : Subsingleton (NetworkK0 Γ F) := by
  have hsub : Subsingleton (BundleMonoid Γ F) := subsingleton_bundleMonoid_of_subsingleton_fiber Γ F
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨B₁, B₂, rfl⟩ := NetworkK0.exists_mk_sub_mk x
  obtain ⟨B₃, B₄, rfl⟩ := NetworkK0.exists_mk_sub_mk y
  have h12 : NetworkK0.mk B₁ = NetworkK0.mk B₂ := congrArg NetworkK0.ofMonoid (hsub.elim _ _)
  have h34 : NetworkK0.mk B₃ = NetworkK0.mk B₄ := congrArg NetworkK0.ofMonoid (hsub.elim _ _)
  rw [h12, h34, sub_self, sub_self]

private lemma not_nonempty_networkK0_addEquiv_int_of_mk_eq_zero {V_Γ V_F : Type*}
    {Γ : SimpleGraph V_Γ} {F : SimpleGraph V_F}
    (h0 : ∀ B : PowerBundle Γ F, BundleMonoid.mk B = 0) : ¬ Nonempty (NetworkK0 Γ F ≃+ ℤ) := by
  rintro ⟨e⟩; obtain ⟨B₁, B₂, h1⟩ := NetworkK0.exists_mk_sub_mk (e.symm 1)
  have hzero : e.symm 1 = 0 := by
    rw [h1, NetworkK0.mk_def, NetworkK0.mk_def, h0 B₁, h0 B₂, sub_self]
  have h10 : (1 : ℤ) = 0 := by simpa [map_zero] using congrArg e hzero
  omega

/-- Counterexample for the single-vertex graph `F = completeGraph (Fin 1)`: for every tree `T`,
`NetworkK0 T (completeGraph (Fin 1))` is trivial and not additively isomorphic to `ℤ`. -/
theorem not_nonempty_networkK0_tree_unit_addEquiv_int {V_T : Type*} {T : SimpleGraph V_T}
    (hT : T.IsTree) : ¬ Nonempty (NetworkK0 T (completeGraph (Fin 1)) ≃+ ℤ) :=
  not_nonempty_networkK0_addEquiv_int_of_mk_eq_zero fun B ↦ by
    have htriv := isTrivialBundle_of_isTree hT B.isGraphBundle
    have hbox : BundleEquiv (T □ boxPower B.rank (completeGraph (Fin 1)))
        (trivProj T (boxPower B.rank (completeGraph (Fin 1)))) T (WeakHom.id T) :=
      ⟨{ toFun := Prod.fst, invFun := fun v ↦ (v, fun _ ↦ 0)
         left_inv := fun vf ↦ Prod.ext rfl (Subsingleton.elim _ _), right_inv := fun _ ↦ rfl
         map_rel_iff' := fun {a b} ↦ by
           dsimp only [Equiv.coe_fn_mk]; simp [boxProd_adj, Subsingleton.elim a.2 b.2] },
       fun vf ↦ (WeakHom.id_apply T vf.1).trans (trivProj_apply T _ vf).symm⟩
    rw [← BundleMonoid.mk_trivZero, BundleMonoid.mk_eq_mk_iff]
    exact (htriv.trans hbox).trans (triv_boxPower_zero_bundleEquiv T (completeGraph (Fin 1))).symm

/-- The 2-vertex graph `cycleGraph 2` (equal to `pathGraph 2`) is a tree. -/
theorem isTree_cycleGraph_two : (cycleGraph 2).IsTree := by
  have heq : cycleGraph 2 = pathGraph 2 := by ext u v; fin_cases u <;> fin_cases v <;> decide
  rw [heq]; exact isTree_pathGraph_add_one 1

/-- Explicit tree counterexample on `T = cycleGraph 2` and `F = completeGraph (Fin 1)`. -/
theorem not_nonempty_networkK0_cycleGraph_two_unit_addEquiv_int :
    ¬ Nonempty (NetworkK0 (cycleGraph 2) (completeGraph (Fin 1)) ≃+ ℤ) :=
  not_nonempty_networkK0_tree_unit_addEquiv_int isTree_cycleGraph_two

/-- Explicit tree counterexample on `T = completeGraph (Fin 1)` and `F = completeGraph (Fin 1)`. -/
theorem not_nonempty_networkK0_completeGraph_one_unit_addEquiv_int :
    ¬ Nonempty (NetworkK0 (completeGraph (Fin 1)) (completeGraph (Fin 1)) ≃+ ℤ) :=
  not_nonempty_networkK0_tree_unit_addEquiv_int IsTree.of_subsingleton

/-- Counterexample for the empty graph `F = (⊥ : SimpleGraph Empty)`: for every tree `T`,
`NetworkK0 T (⊥ : SimpleGraph Empty)` is trivial and not additively isomorphic to `ℤ`. -/
theorem not_nonempty_networkK0_tree_empty_addEquiv_int {V_T : Type*} {T : SimpleGraph V_T}
    (hT : T.IsTree) : ¬ Nonempty (NetworkK0 T (⊥ : SimpleGraph Empty) ≃+ ℤ) := by
  obtain ⟨v₀⟩ := hT.connected.nonempty
  refine not_nonempty_networkK0_addEquiv_int_of_mk_eq_zero fun B ↦ ?_
  have hrank : B.rank = 0 := by
    by_contra hne
    obtain ⟨x₀, hx₀⟩ := B.isGraphBundle.surjective v₀
    obtain ⟨iso⟩ := B.isGraphBundle.nonempty_fiberIso v₀
    exact isEmptyElim (iso ⟨x₀, hx₀⟩ ⟨0, Nat.pos_of_ne_zero hne⟩)
  have htriv := isTrivialBundle_of_isTree hT B.isGraphBundle
  rw [← BundleMonoid.mk_trivZero, BundleMonoid.mk_eq_mk_iff]
  cases B with | mk rk tot pr hB => dsimp only at hrank htriv ⊢; subst hrank; exact htriv

/-- Explicit tree counterexample on `T = cycleGraph 2` and `F = (⊥ : SimpleGraph Empty)`. -/
theorem not_nonempty_networkK0_cycleGraph_two_empty_addEquiv_int :
    ¬ Nonempty (NetworkK0 (cycleGraph 2) (⊥ : SimpleGraph Empty) ≃+ ℤ) :=
  not_nonempty_networkK0_tree_empty_addEquiv_int isTree_cycleGraph_two

/-- Over any nonempty base graph `Γ` and finite fiber `F` with `2 ≤ Nat.card V_F`,
bundle-equivalent `PowerBundle`s have equal box-power exponent `rank`. -/
theorem PowerBundle.rank_eq_of_bundleEquiv {V_Γ : Type u} {Γ : SimpleGraph V_Γ} [Nonempty V_Γ]
    {V_F : Type v} {F : SimpleGraph V_F} [Finite V_F] (hF : 2 ≤ Nat.card V_F)
    {B₁ B₂ : PowerBundle Γ F} (h : BundleEquiv B₁.total B₁.proj B₂.total B₂.proj) :
    B₁.rank = B₂.rank := by
  obtain ⟨v₀⟩ := ‹Nonempty V_Γ›; obtain ⟨Φ, hΦ⟩ := h
  obtain ⟨e₁⟩ := B₁.isGraphBundle.nonempty_fiberIso v₀
  obtain ⟨e₂⟩ := B₂.isGraphBundle.nonempty_fiberIso v₀
  let efib : (B₁.proj ⁻¹' {v₀}) ≃ (B₂.proj ⁻¹' {v₀}) :=
    { toFun := fun x ↦ ⟨Φ x.1, by
        have hx : B₁.proj x.1 = v₀ := x.2; change B₂.proj (Φ x.1) = v₀; rw [hΦ, hx]⟩
      invFun := fun y ↦ ⟨Φ.symm y.1, by
        have hy : B₂.proj y.1 = v₀ := y.2
        change B₁.proj (Φ.symm y.1) = v₀; rw [← hΦ (Φ.symm y.1), Φ.apply_symm_apply, hy]⟩
      left_inv := fun x ↦ Subtype.ext (Φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (Φ.apply_symm_apply y.1) }
  have hcard := Nat.card_congr ((e₁.toEquiv.symm.trans efib).trans e₂.toEquiv)
  have := Fintype.ofFinite V_F
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card] at hcard
  exact Nat.pow_right_injective hF hcard

/-! ### 2. Repaired Tree $K$-Theory Classification (`2 ≤ Nat.card V_F`) -/

section TreeEquiv

variable {V_T : Type u} {T : SimpleGraph V_T} {V_F : Type v} {F : SimpleGraph V_F} [Finite V_F]

/-- **Classification of the bundle monoid over a tree**: for every tree `T` and finite fiber `F`
with `2 ≤ Nat.card V_F`, `[B] ↦ B.rank` gives an additive isomorphism `BundleMonoid T F ≃+ ℕ`. -/
noncomputable def bundleMonoidTreeAddEquiv (hT : T.IsTree) (hF : 2 ≤ Nat.card V_F) :
    BundleMonoid T F ≃+ ℕ :=
  have : Nonempty V_T := hT.connected.nonempty
  have hneF : Nonempty V_F := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card V_F)).1
  let hnePow : ∀ n : ℕ, Nonempty (Fin n → V_F) := fun _ ↦ ⟨fun _ ↦ Classical.choice hneF⟩
  { toFun := Quotient.lift PowerBundle.rank fun _ _ h ↦ PowerBundle.rank_eq_of_bundleEquiv hF h
    invFun := fun n ↦ have := hnePow n; BundleMonoid.mk (PowerBundle.triv T F n)
    left_inv := BundleMonoid.ind fun B ↦ by
      have := hnePow B.rank
      exact BundleMonoid.mk_eq_mk_iff.mpr (isTrivialBundle_of_isTree hT B.isGraphBundle).symm
    right_inv := fun _ ↦ rfl, map_add' := BundleMonoid.ind₂ fun _ _ ↦ rfl }

@[simp, grind =]
theorem bundleMonoidTreeAddEquiv_mk (hT : T.IsTree) (hF : 2 ≤ Nat.card V_F)
    (B : PowerBundle T F) : bundleMonoidTreeAddEquiv hT hF (BundleMonoid.mk B) = B.rank := rfl

@[simp, grind =]
theorem bundleMonoidTreeAddEquiv_ofBundle (hT : T.IsTree) (hF : 2 ≤ Nat.card V_F)
    (n : ℕ) (B : GraphBundle.{u, v, w} T (boxPower n F)) :
    bundleMonoidTreeAddEquiv hT hF (BundleMonoid.ofBundle n B) = n := rfl

@[simp]
theorem bundleMonoidTreeAddEquiv_symm_apply (hT : T.IsTree) (hF : 2 ≤ Nat.card V_F)
    (n : ℕ) : (bundleMonoidTreeAddEquiv (F := F) hT hF).symm n =
      have : Nonempty (Fin n → V_F) :=
        ⟨fun _ ↦ Classical.choice (Nat.card_pos_iff.mp (by omega : 0 < Nat.card V_F)).1⟩
      BundleMonoid.mk (PowerBundle.triv T F n) := rfl

/-- **Network $K$-theory of a tree**: for every tree `T` and finite fiber graph `F` with
`2 ≤ Nat.card V_F`, `NetworkK0 T F ≃+ ℤ` via `[B] ↦ (B.rank : ℤ)`. -/
noncomputable def networkK0TreeAddEquiv (hT : T.IsTree) (hF : 2 ≤ Nat.card V_F) :
    NetworkK0 T F ≃+ ℤ :=
  let eM := bundleMonoidTreeAddEquiv (T := T) (F := F) hT hF
  let toZ : NetworkK0 T F →+ ℤ :=
    NetworkK0.lift ((Nat.castAddMonoidHom ℤ).comp eM.toAddMonoidHom)
  let fromZ : ℤ →+ NetworkK0 T F := zmultiplesHom (NetworkK0 T F) (NetworkK0.ofMonoid (eM.symm 1))
  have hright : ∀ k : ℤ, toZ (fromZ k) = k := fun k ↦ by
    have hcomp : toZ.comp fromZ = AddMonoidHom.id ℤ := by
      apply AddMonoidHom.ext_int; simp [toZ, fromZ]
    exact DFunLike.congr_fun hcomp k
  have hleft : ∀ z : NetworkK0 T F, fromZ (toZ z) = z := by
    have hcomp : fromZ.comp toZ = AddMonoidHom.id (NetworkK0 T F) := by
      apply NetworkK0.hom_ext; ext x
      have hx : x = eM x • eM.symm 1 := by
        apply eM.injective; rw [map_nsmul, eM.apply_symm_apply, smul_eq_mul, mul_one]
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]; dsimp only [toZ, fromZ]
      rw [NetworkK0.lift_ofMonoid, AddMonoidHom.comp_apply, Nat.coe_castAddMonoidHom,
        AddEquiv.coe_toAddMonoidHom, zmultiplesHom_apply, natCast_zsmul,
        ← map_nsmul NetworkK0.ofMonoid, ← hx]
    exact fun z ↦ DFunLike.congr_fun hcomp z
  AddEquiv.mk' (Equiv.mk toZ fromZ hleft hright) (map_add toZ)

@[simp, grind =]
theorem networkK0TreeAddEquiv_ofMonoid (hT : T.IsTree) (hF : 2 ≤ Nat.card V_F)
    (x : BundleMonoid T F) : networkK0TreeAddEquiv hT hF (NetworkK0.ofMonoid x) =
      (bundleMonoidTreeAddEquiv hT hF x : ℤ) := NetworkK0.lift_ofMonoid _ x

@[simp, grind =]
theorem networkK0TreeAddEquiv_mk (hT : T.IsTree) (hF : 2 ≤ Nat.card V_F)
    (B : PowerBundle T F) : networkK0TreeAddEquiv hT hF (NetworkK0.mk B) = (B.rank : ℤ) :=
  networkK0TreeAddEquiv_ofMonoid hT hF (BundleMonoid.mk B)

@[simp, grind =]
theorem networkK0TreeAddEquiv_ofBundle (hT : T.IsTree) (hF : 2 ≤ Nat.card V_F)
    (n : ℕ) (B : GraphBundle.{u, v, w} T (boxPower n F)) :
    networkK0TreeAddEquiv hT hF (NetworkK0.ofBundle n B) = (n : ℤ) :=
  networkK0TreeAddEquiv_ofMonoid hT hF (BundleMonoid.ofBundle n B)

/-- Generator evaluation `(networkK0TreeAddEquiv hT hF).symm 1`. -/
theorem networkK0TreeAddEquiv_symm_one (hT : T.IsTree) (hF : 2 ≤ Nat.card V_F) :
    (networkK0TreeAddEquiv (T := T) (F := F) hT hF).symm 1 =
      NetworkK0.ofMonoid ((bundleMonoidTreeAddEquiv hT hF).symm 1) := one_smul ℤ _

end TreeEquiv

/-! ### 3. Concrete Non-Degenerate Instantiations -/

/-- Explicit isomorphism `NetworkK0 (pathGraph 3) (completeGraph (Fin 2)) ≃+ ℤ` on `P₃` and `K₂`. -/
noncomputable def networkK0PathGraph3Complete2AddEquiv :
    NetworkK0 (pathGraph 3) (completeGraph (Fin 2)) ≃+ ℤ :=
  networkK0TreeAddEquiv (isTree_pathGraph_add_one 2) (by simp)

@[simp]
theorem networkK0PathGraph3Complete2AddEquiv_mk
    (B : PowerBundle (pathGraph 3) (completeGraph (Fin 2))) :
    networkK0PathGraph3Complete2AddEquiv (NetworkK0.mk B) = (B.rank : ℤ) :=
  networkK0TreeAddEquiv_mk (isTree_pathGraph_add_one 2) (by simp) B

/-- The twisted Möbius ladder `(moebiusLadder3, moebiusLadder3Proj)` over `cycleGraph 3` packaged
as a rank-`1` `PowerBundle (cycleGraph 3) (completeGraph (Fin 2))`. -/
def moebiusLadder3PowerBundle : PowerBundle (cycleGraph 3) (completeGraph (Fin 2)) where
  rank := 1; total := moebiusLadder3; proj := moebiusLadder3Proj
  isGraphBundle := isGraphBundle_moebiusLadder3.congr_fiber (boxPowerOneIso _).symm

@[simp]
theorem moebiusLadder3PowerBundle_rank : moebiusLadder3PowerBundle.rank = 1 := rfl

private def trivBoxPowerOneIso {V_Γ V_F : Type*} (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) :
    BundleIso (Γ □ boxPower 1 F) (trivProj Γ (boxPower 1 F)) (Γ □ F) (trivProj Γ F) where
  toIso :=
    { toEquiv := (Equiv.refl V_Γ).prodCongr (boxPowerOneIso F).toEquiv
      map_rel_iff' := fun {a b} ↦ by
        have h2 : a.2 0 = b.2 0 ↔ a.2 = b.2 :=
          ⟨fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h, fun h ↦ congrFun h 0⟩
        have hadj : F.Adj (a.2 0) (b.2 0) ↔ (boxPower 1 F).Adj a.2 b.2 :=
          (boxPowerOneIso F).map_rel_iff
        change (Γ □ F).Adj (a.1, a.2 0) (b.1, b.2 0) ↔ (Γ □ boxPower 1 F).Adj a b
        rw [boxProd_adj, boxProd_adj, h2, hadj] }
  proj_comp := fun vf ↦ (trivProj_apply Γ F _).trans (trivProj_apply Γ (boxPower 1 F) vf).symm

/-- Over `cycleGraph 3`, the twisted Möbius ladder class in `BundleMonoid` is distinct from the
trivial rank-`1` bundle class, witnessing nontriviality of the bundle monoid over cycles. -/
theorem moebiusLadder3_bundleMonoid_ne_triv :
    BundleMonoid.mk moebiusLadder3PowerBundle ≠
      BundleMonoid.mk (PowerBundle.triv (cycleGraph 3) (completeGraph (Fin 2)) 1) := by
  intro heq; rw [BundleMonoid.mk_eq_mk_iff] at heq
  exact not_isTrivialBundle_moebiusLadder3
    (heq.trans (trivBoxPowerOneIso (cycleGraph 3) (completeGraph (Fin 2))).toBundleEquiv)

/-- Pulling back `moebiusLadder3PowerBundle` along `cycleCover6To3 : C₆ → C₃` trivializes its class
in `BundleMonoid (cycleGraph 6) (completeGraph (Fin 2))`. -/
theorem pullbackHom_cycleCover6To3_moebiusLadder3 :
    BundleMonoid.pullbackHom (completeGraph (Fin 2)) cycleCover6To3
        (BundleMonoid.mk moebiusLadder3PowerBundle) =
      BundleMonoid.mk (PowerBundle.triv (cycleGraph 6) (completeGraph (Fin 2)) 1) := by
  rw [BundleMonoid.pullbackHom_mk, BundleMonoid.mk_eq_mk_iff]
  exact (moebiusLadder3PowerBundle.bundleEquiv_pullback cycleCover6To3).trans
    (isTrivialBundle_pullback_cycleCover6To3_moebiusLadder3.trans
      (trivBoxPowerOneIso (cycleGraph 6) (completeGraph (Fin 2))).symm.toBundleEquiv)

/-- Pulling back `moebiusLadder3PowerBundle` along `cycleCover6To3` trivializes its $K$-theory
class in `NetworkK0 (cycleGraph 6) (completeGraph (Fin 2))`. -/
theorem networkK0Map_cycleCover6To3_moebiusLadder3 :
    networkK0Map (completeGraph (Fin 2)) cycleCover6To3
        (NetworkK0.mk moebiusLadder3PowerBundle) =
      NetworkK0.mk (PowerBundle.triv (cycleGraph 6) (completeGraph (Fin 2)) 1) := by
  rw [NetworkK0.mk_def, networkK0Map_ofMonoid, pullbackHom_cycleCover6To3_moebiusLadder3,
    NetworkK0.mk_def]

end TreeAndCounterexamples

end Papers.arxiv_2507_14530
