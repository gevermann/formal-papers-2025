module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoumeh Koohestani, Doost Ali Mojdeh,
   Mohsen Ghasemi, Hassan Khodaiemehr, "Some results on perfect codes in Cayley sum graphs",
   arXiv:2505.03952, https://arxiv.org/abs/2505.03952v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.PerfectCode
public import PaperLib.Combinatorics.TotalDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# Cayley Sum Graphs, Subgroup Perfect Codes, and Total Perfect Codes

Foundational definitions and structural characterizations proved under standard Lean axioms for
Cayley sum graphs $\mathrm{CS}(G, X)$ of arbitrary groups with respect to normal connection sets,
total perfect codes on simple graphs, neighborhood and regularity formulas, left-transversal
characterizations of subgroup perfect codes and subgroup total perfect codes, and the connectivity
criterion for $\mathrm{CS}(G, X)$ (`arXiv:2505.03952v1`).

## Main declarations

- **Total perfect codes on simple graphs**: `IsTotalPerfectCode`,
  `isTotalPerfectCode_iff_pairwiseDisjoint_neighborSet`, `IsTotalPerfectCode.sigmaNeighborSetEquiv`,
  `isTotalPerfectCode_image_iff`, `isTotalPerfectCode_preimage_iff`,
  `IsTotalPerfectCode.natCard_mul_eq_of_isRegularOfDegree`.
- **Square-free subsets, normal subsets, and Cayley sum graphs**: `IsSquareFreeSubset`,
  `IsNormalSubset`, `isNormalSubset_iff_conj_image_eq`, `IsNormalSubset.mul_comm_mem`,
  `cayleySumGraph`, `cayleySumGraph_adj_of_isNormalSubset`, `neighborSet_cayleySumGraph`,
  `neighborSet_cayleySumGraph_of_sq_mem`, `neighborSet_cayleySumGraph_of_sq_notMem`,
  `degree_cayleySumGraph_of_sq_notMem`, `degree_cayleySumGraph_of_sq_mem`,
  `exists_isRegularOfDegree_cayleySumGraph_iff`.
- **Code families and characterizations**: `perfectCodes`, `totalPerfectCodes`,
  `IsSubgroupPerfectCode`, `IsSubgroupTotalPerfectCode`,
  `isSubgroupPerfectCode_iff_exists_isNormalSubset_isComplement`,
  `connected_cayleySumGraph_iff`, `connected_cayleySumGraph_iff_of_finite`,
  `isTotalPerfectCode_cayleySumGraph_of_isComplement_nonsquare`,
  `exists_isNormalSubset_one_notMem_isTotalPerfectCode_iff`,
  `isTotalPerfectCode_cayleySumGraph_iff`,
  `quaternionGroup_two_counterexample_totalPerfectCode`,
  `quaternionGroup_two_regular_cayleySumGraph_counterexample`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (lines 78–94): `IsTotalPerfectCode`, `IsSquareFreeSubset`, `IsNormalSubset`,
  `cayleySumGraph`, `perfectCodes`, `totalPerfectCodes`, `IsSubgroupPerfectCode`,
  `IsSubgroupTotalPerfectCode`, `neighborSet_cayleySumGraph`,
  `neighborSet_cayleySumGraph_of_sq_mem`, `neighborSet_cayleySumGraph_of_sq_notMem`,
  `exists_isRegularOfDegree_cayleySumGraph_iff`,
  `quaternionGroup_two_regular_cayleySumGraph_counterexample`.
- `\label{transversal}`: `isComplement_union_singleton_one_of_isPerfectCode`,
  `isPerfectCode_cayleySumGraph_of_isComplement_of_one_notMem`,
  `isSubgroupPerfectCode_iff_exists_isNormalSubset_isComplement`.
- `\label{connect}`: `connected_cayleySumGraph_iff`, `connected_cayleySumGraph_iff_of_finite`.
- `\label{Total-Zhang-2024}`: `isTotalPerfectCode_cayleySumGraph_of_isComplement_nonsquare`,
  `exists_isNormalSubset_one_notMem_isTotalPerfectCode_iff`,
  `isTotalPerfectCode_cayleySumGraph_iff`,
  `existsUnique_mem_leftCoset_inter_of_isTotalPerfectCode`, `natCard_sdiff_singleton_one_mul_eq`,
  `quaternionGroup_two_counterexample_totalPerfectCode`.

## Formalization Notes

- **Section 1 regularity remark (lines 91–93)**: The prose states that $\mathrm{CS}(G, X)$ is
  regular iff $X$ is square-free or "consists of all squares of $G$". Since $\deg(g) = |X|$ when
  $g^2 \notin X$ and $|X| - 1$ when $g^2 \in X$, on finite $G$ regularity holds iff $X$ is
  square-free or *contains* all squares (`{x : G | IsSquare x} ⊆ X`,
  `exists_isRegularOfDegree_cayleySumGraph_iff`), as witnessed on $Q_8$ (`QuaternionGroup 2`) by
  taking $X = \{1, a, a^2, a^3\}$ (`quaternionGroup_two_regular_cayleySumGraph_counterexample`).
- **`\label{Total-Zhang-2024}` when $1 \in Y$ is permitted**: Section 1 defines $\mathrm{CS}(G, X)$
  without requiring $1 \notin X$, whereas Zhang (2024) assumes $1 \notin Y$. When $1 \in Y$ is
  allowed, $G = Q_8$ (`QuaternionGroup 2`) with $H = G$ and $Y = \{1, -1\}$ admits $H$ as a subgroup
  total perfect code, though every normal singleton in $Q_8$ is a square
  (`quaternionGroup_two_counterexample_totalPerfectCode`). Both the exact $1 \notin Y$ equivalence
  and general fixed-$Y$ characterization are proved.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2505_03952

/-! ### 1. Total Perfect Codes on Simple Graphs -/

section TotalPerfectCode

variable {V W : Type*}

/-- A subset `C ⊆ V` is a **total perfect code** of `Γ` if every vertex has a unique neighbor in
`C`. -/
def IsTotalPerfectCode (Γ : SimpleGraph V) (C : Set V) : Prop :=
  ∀ v : V, ∃! c : V, c ∈ C ∧ Γ.Adj v c

theorem isTotalPerfectCode_def (Γ : SimpleGraph V) (C : Set V) :
    IsTotalPerfectCode Γ C = (∀ v : V, ∃! c : V, c ∈ C ∧ Γ.Adj v c) := rfl

@[simp, grind =] theorem isTotalPerfectCode_iff {Γ : SimpleGraph V} {C : Set V} :
    IsTotalPerfectCode Γ C ↔ ∀ v : V, ∃! c : V, c ∈ C ∧ Γ.Adj v c := Iff.rfl

/-- Every vertex has a unique neighbor in a total perfect code `C`. -/
theorem IsTotalPerfectCode.existsUnique_adj {Γ : SimpleGraph V} {C : Set V}
    (h : IsTotalPerfectCode Γ C) (v : V) : ∃! c : V, c ∈ C ∧ Γ.Adj v c := h v

/-- Every total perfect code of `Γ` is a total dominating set of `Γ`. -/
theorem IsTotalPerfectCode.isTotalDominatingSet {Γ : SimpleGraph V} {C : Set V}
    (h : IsTotalPerfectCode Γ C) : PaperLib.SimpleGraph.IsTotalDominatingSet Γ C :=
  (PaperLib.SimpleGraph.isTotalDominatingSet_iff Γ C).mpr
    fun v ↦ let ⟨c, hc, _⟩ := h v; ⟨c, hc.1, hc.2⟩

/-- Open-neighborhood partition characterization of `IsTotalPerfectCode`. -/
theorem isTotalPerfectCode_iff_pairwiseDisjoint_neighborSet {Γ : SimpleGraph V} {C : Set V} :
    IsTotalPerfectCode Γ C ↔
      C.PairwiseDisjoint Γ.neighborSet ∧ (⋃ c ∈ C, Γ.neighborSet c) = Set.univ := by
  rw [isTotalPerfectCode_iff]
  refine ⟨fun h ↦ ⟨fun c₁ hc₁ c₂ hc₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_, ?_⟩,
    fun ⟨hdisj, hcov⟩ v ↦ ?_⟩
  · obtain ⟨c, -, hcuniq⟩ := h v
    exact (hcuniq c₁ ⟨hc₁, ((Γ.mem_neighborSet c₁ v).mp hv₁).symm⟩).trans
      (hcuniq c₂ ⟨hc₂, ((Γ.mem_neighborSet c₂ v).mp hv₂).symm⟩).symm
  · refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
    obtain ⟨c, ⟨hc, hadj⟩, -⟩ := h v
    exact Set.mem_biUnion hc ((Γ.mem_neighborSet c v).mpr hadj.symm)
  · obtain ⟨c, hc, hvc⟩ := Set.mem_iUnion₂.mp (hcov.symm ▸ Set.mem_univ v)
    refine ⟨c, ⟨hc, ((Γ.mem_neighborSet c v).mp hvc).symm⟩, fun c' ⟨hc', hadj'⟩ ↦ ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hc' hc hne) ((Γ.mem_neighborSet c' v).mpr hadj'.symm) hvc

/-- A total perfect code `C` partitions `V` into `(c : C)` and `Γ.neighborSet c`. -/
noncomputable def IsTotalPerfectCode.sigmaNeighborSetEquiv {Γ : SimpleGraph V} {C : Set V}
    (h : IsTotalPerfectCode Γ C) : ((c : C) × Γ.neighborSet c.1) ≃ V where
  toFun p := p.2.1
  invFun v := ⟨⟨(h v).choose, (h v).choose_spec.1.1⟩,
    ⟨v, (Γ.mem_neighborSet _ v).mpr (h v).choose_spec.1.2.symm⟩⟩
  left_inv := by
    rintro ⟨⟨c, hc⟩, ⟨v, hv⟩⟩
    have hEq : (h v).choose = c :=
      ((h v).choose_spec.2 c ⟨hc, ((Γ.mem_neighborSet c v).mp hv).symm⟩).symm
    ext
    · exact hEq
    · rfl
  right_inv _ := rfl

@[simp] theorem IsTotalPerfectCode.sigmaNeighborSetEquiv_apply {Γ : SimpleGraph V} {C : Set V}
    (h : IsTotalPerfectCode Γ C) (p : (c : C) × Γ.neighborSet c.1) :
    h.sigmaNeighborSetEquiv p = p.2.1 := rfl

/-- Graph isomorphisms preserve and reflect total perfect codes under direct images. -/
theorem isTotalPerfectCode_image_iff {Γ : SimpleGraph V} {Γ' : SimpleGraph W} (e : Γ ≃g Γ')
    {C : Set V} : IsTotalPerfectCode Γ' (e '' C) ↔ IsTotalPerfectCode Γ C := by
  simp only [isTotalPerfectCode_iff]
  refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · obtain ⟨c', ⟨⟨c, hc, rfl⟩, hadj⟩, hcuniq⟩ := h (e v)
    exact ⟨c, ⟨hc, e.map_adj_iff.mp hadj⟩, fun c₁ ⟨hc₁, hadj₁⟩ ↦ e.injective
      (hcuniq (e c₁) ⟨⟨c₁, hc₁, rfl⟩, e.map_adj_iff.mpr hadj₁⟩)⟩
  · obtain ⟨c, ⟨hc, hadj⟩, hcuniq⟩ := h (e.symm w)
    refine ⟨e c, ⟨⟨c, hc, rfl⟩, by simpa using e.map_adj_iff.mpr hadj⟩, ?_⟩
    rintro c' ⟨⟨c₁, hc₁, rfl⟩, hadj₁⟩
    exact congrArg e (hcuniq c₁ ⟨hc₁, e.map_adj_iff.mp (by simpa using hadj₁)⟩)

/-- Graph isomorphisms preserve and reflect total perfect codes under preimages. -/
theorem isTotalPerfectCode_preimage_iff {Γ : SimpleGraph V} {Γ' : SimpleGraph W} (e : Γ ≃g Γ')
    {D : Set W} : IsTotalPerfectCode Γ (e ⁻¹' D) ↔ IsTotalPerfectCode Γ' D := by
  have hpre : e ⁻¹' D = e.symm '' D := Set.ext fun v ↦
    ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩, by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
  rw [hpre, isTotalPerfectCode_image_iff e.symm]

@[simp high] theorem isTotalPerfectCode_empty_iff {Γ : SimpleGraph V} :
    IsTotalPerfectCode Γ ∅ ↔ IsEmpty V :=
  ⟨fun h ↦ (PaperLib.SimpleGraph.isTotalDominatingSet_empty_iff Γ).mp h.isTotalDominatingSet,
    fun _ ↦ isTotalPerfectCode_iff.mpr fun v ↦ isEmptyElim v⟩

/-- **Regular open-neighborhood sphere-packing identity**: `|C| * k = |V|`. -/
theorem IsTotalPerfectCode.natCard_mul_eq_of_isRegularOfDegree [Finite V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {C : Set V} {k : ℕ} (hC : IsTotalPerfectCode Γ C)
    (hreg : Γ.IsRegularOfDegree k) : Nat.card C * k = Nat.card V := by
  let eFib : ∀ c : C, Γ.neighborSet c.1 ≃ Fin k := fun c ↦ Finite.equivFinOfCardEq
    (by rw [Nat.card_eq_fintype_card, Γ.card_neighborSet_eq_degree c.1, hreg c.1])
  have eProd : (C × Fin k) ≃ V := (Equiv.sigmaEquivProd C (Fin k)).symm.trans
    ((Equiv.sigmaCongrRight fun c ↦ (eFib c).symm).trans hC.sigmaNeighborSetEquiv)
  simpa [Nat.card_prod, Nat.card_fin] using Nat.card_congr eProd

end TotalPerfectCode

/-! ### 2. Square-Free Subsets, Normal Subsets, and Cayley Sum Graphs -/

section SquareFree

/-- A subset `X` of `G` is **square-free** if no element of `X` is a square in `G`. -/
def IsSquareFreeSubset {G : Type*} [Mul G] (X : Set G) : Prop := ∀ x ∈ X, ¬ IsSquare x

theorem isSquareFreeSubset_def {G : Type*} [Mul G] (X : Set G) :
    IsSquareFreeSubset X = (∀ x ∈ X, ¬ IsSquare x) := rfl

@[simp, grind =]
theorem isSquareFreeSubset_iff {G : Type*} [Mul G] {X : Set G} :
    IsSquareFreeSubset X ↔ ∀ x ∈ X, ¬ IsSquare x := Iff.rfl

@[simp high]
theorem isSquareFreeSubset_empty {G : Type*} [Mul G] : IsSquareFreeSubset (∅ : Set G) :=
  fun _ hx ↦ False.elim hx

private lemma isSquare_iff_exists_sq {G : Type*} [Monoid G] {x : G} :
    IsSquare x ↔ ∃ y : G, x = y ^ 2 := by simp_rw [IsSquare, sq]

/-- In a monoid `G`, `X` is square-free if and only if no element of `X` equals `y ^ 2`. -/
theorem isSquareFreeSubset_iff_forall_ne_sq {G : Type*} [Monoid G] {X : Set G} :
    IsSquareFreeSubset X ↔ ∀ x ∈ X, ∀ y : G, x ≠ y ^ 2 := by
  simp_rw [isSquareFreeSubset_iff, isSquare_iff_exists_sq, not_exists]

end SquareFree

section NormalSubset

variable {G : Type*} [Group G]

/-- A subset `X` of a group `G` is a **normal subset** if it is closed under conjugation in `G`. -/
def IsNormalSubset (X : Set G) : Prop := ∀ g : G, ∀ x ∈ X, g⁻¹ * x * g ∈ X

theorem isNormalSubset_def (X : Set G) :
    IsNormalSubset X = (∀ g : G, ∀ x ∈ X, g⁻¹ * x * g ∈ X) := rfl

@[simp, grind =]
theorem isNormalSubset_iff {X : Set G} :
    IsNormalSubset X ↔ ∀ g : G, ∀ x ∈ X, g⁻¹ * x * g ∈ X := Iff.rfl

/-- Conjugation invariance `g * x * g⁻¹ ∈ X` of a normal subset. -/
theorem IsNormalSubset.conj_mem' {X : Set G} (hX : IsNormalSubset X) (g : G) {x : G}
    (hx : x ∈ X) : g * x * g⁻¹ ∈ X := by simpa using hX g⁻¹ x hx

/-- Conjugation preserves and reflects membership in a normal subset. -/
theorem IsNormalSubset.conj_mem_iff {X : Set G} (hX : IsNormalSubset X) (g x : G) :
    g⁻¹ * x * g ∈ X ↔ x ∈ X := ⟨fun h ↦ by simpa [mul_assoc] using hX.conj_mem' g h, hX g x⟩

/-- A subset `X ⊆ G` is normal if and only if `g⁻¹ X g = X` for every `g : G`. -/
theorem isNormalSubset_iff_conj_image_eq {X : Set G} :
    IsNormalSubset X ↔ ∀ g : G, (fun x ↦ g⁻¹ * x * g) '' X = X := by
  refine ⟨fun hX g ↦ Set.Subset.antisymm ?_ ?_, fun h g x hx ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hX g x hx
  · intro y hy; exact ⟨g * y * g⁻¹, hX.conj_mem' g hy, by group⟩
  · rw [← h g]; exact ⟨x, hx, rfl⟩

/-- Normal subsets are symmetric with respect to products: `x * y ∈ X ↔ y * x ∈ X`. -/
theorem IsNormalSubset.mul_comm_mem {X : Set G} (hX : IsNormalSubset X) {x y : G} :
    x * y ∈ X ↔ y * x ∈ X :=
  ⟨fun h ↦ by simpa [mul_assoc] using hX x (x * y) h,
    fun h ↦ by simpa [mul_assoc] using hX y (y * x) h⟩

/-- Every subset of a commutative group is a normal subset. -/
theorem isNormalSubset_of_commGroup {A : Type*} [CommGroup A] (X : Set A) : IsNormalSubset X :=
  fun _ _ hx ↦ by simpa [mul_comm, mul_left_comm] using hx

@[simp high] theorem isNormalSubset_empty : IsNormalSubset (∅ : Set G) := fun _ _ hx ↦ False.elim hx
@[simp high] theorem isNormalSubset_univ : IsNormalSubset (Set.univ : Set G) := fun _ _ _ ↦ trivial

@[simp high]
theorem isNormalSubset_singleton_one : IsNormalSubset ({1} : Set G) := by
  intro g x hx; rw [Set.mem_singleton_iff.mp hx]; simp

/-- Normal subsets are closed under binary union. -/
theorem IsNormalSubset.union {X Y : Set G} (hX : IsNormalSubset X) (hY : IsNormalSubset Y) :
    IsNormalSubset (X ∪ Y) := fun g x h ↦ h.elim (Or.inl ∘ hX g x) (Or.inr ∘ hY g x)

/-- Normal subsets are closed under binary intersection. -/
theorem IsNormalSubset.inter {X Y : Set G} (hX : IsNormalSubset X) (hY : IsNormalSubset Y) :
    IsNormalSubset (X ∩ Y) := fun g x ⟨hx, hy⟩ ↦ ⟨hX g x hx, hY g x hy⟩

/-- Normal subsets are closed under set difference. -/
theorem IsNormalSubset.sdiff {X Y : Set G} (hX : IsNormalSubset X) (hY : IsNormalSubset Y) :
    IsNormalSubset (X \ Y) :=
  fun g x ⟨hx, hny⟩ ↦ ⟨hX g x hx, fun hy ↦ hny ((hY.conj_mem_iff g x).mp hy)⟩

/-- Normal subsets are closed under elementwise inversion. -/
theorem IsNormalSubset.inv {X : Set G} (hX : IsNormalSubset X) : IsNormalSubset X⁻¹ := by
  intro g x hx; rw [Set.mem_inv] at hx ⊢
  exact (show (g⁻¹ * x * g)⁻¹ = g⁻¹ * x⁻¹ * g by group) ▸ hX g x⁻¹ hx

/-- Inserting `1` into a normal subset yields a normal subset. -/
theorem IsNormalSubset.insert_one {X : Set G} (hX : IsNormalSubset X) :
    IsNormalSubset (insert (1 : G) X) := by
  rw [← Set.singleton_union]; exact isNormalSubset_singleton_one.union hX

/-- Removing `1` from a normal subset yields a normal subset. -/
theorem IsNormalSubset.erase_one {X : Set G} (hX : IsNormalSubset X) : IsNormalSubset (X \ {1}) :=
  hX.sdiff isNormalSubset_singleton_one

/-- The carrier of any normal subgroup is a normal subset. -/
theorem isNormalSubset_coe_subgroup (H : Subgroup G) [hN : H.Normal] :
    IsNormalSubset (H : Set G) := fun g x hx ↦ by simpa using hN.conj_mem x hx g⁻¹

/-- Pulling a normal subset of `G` back to a subgroup `K ≤ G` yields a normal subset of `K`. -/
theorem IsNormalSubset.preimage_subtypeVal {X : Set G} (hX : IsNormalSubset X) (K : Subgroup G) :
    IsNormalSubset ((Subtype.val : K → G) ⁻¹' X) := fun k x hx ↦ hX k.1 x.1 hx

/-- Pushing a normal subset of `G` forward to a quotient `G ⧸ N` yields a normal subset. -/
theorem IsNormalSubset.image_quotientMk {X : Set G} (hX : IsNormalSubset X) (N : Subgroup G)
    [N.Normal] : IsNormalSubset (((↑) : G → G ⧸ N) '' X) := by
  rintro q y ⟨x, hx, rfl⟩
  induction q using QuotientGroup.induction_on with
  | H g => exact ⟨g⁻¹ * x * g, hX g x hx, by simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv]⟩

/-- Pulling a normal subset of `G ⧸ N` back along the quotient map yields a normal subset of `G`. -/
theorem IsNormalSubset.preimage_quotientMk {N : Subgroup G} [N.Normal] {Y : Set (G ⧸ N)}
    (hY : IsNormalSubset Y) : IsNormalSubset (((↑) : G → G ⧸ N) ⁻¹' Y) := fun g x hx ↦ by
  change ((g⁻¹ * x * g : G) : G ⧸ N) ∈ Y
  simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hY (g : G ⧸ N) (x : G ⧸ N) hx

end NormalSubset

/-! ### 3. Cayley Sum Graphs, Neighborhoods, and Regularity -/

section CayleySumGraph

variable {G : Type*} [Group G]

/-- The **Cayley sum graph** $\mathrm{CS}(G, X)$ on `G` generated by `g * h ∈ X`. -/
def cayleySumGraph (X : Set G) : SimpleGraph G := SimpleGraph.fromRel (fun g h ↦ g * h ∈ X)

theorem cayleySumGraph_def (X : Set G) :
    cayleySumGraph X = SimpleGraph.fromRel (fun g h ↦ g * h ∈ X) := rfl

/-- Raw adjacency characterization in `cayleySumGraph X` for an arbitrary subset `X ⊆ G`. -/
theorem cayleySumGraph_adj {X : Set G} (g h : G) :
    (cayleySumGraph X).Adj g h ↔ g ≠ h ∧ (g * h ∈ X ∨ h * g ∈ X) := SimpleGraph.fromRel_adj _ g h

theorem cayleySumGraph_adj_of_isNormalSubset {X : Set G} (hX : IsNormalSubset X) (g h : G) :
    (cayleySumGraph X).Adj g h ↔ g ≠ h ∧ g * h ∈ X := by
  rw [cayleySumGraph_adj, hX.mul_comm_mem (x := h) (y := g), or_self]

/-- Open neighborhood `(X \ {g ^ 2}) * {g⁻¹}` of `g` in `cayleySumGraph X` for normal `X`. -/
theorem neighborSet_cayleySumGraph {X : Set G} (hX : IsNormalSubset X) (g : G) :
    (cayleySumGraph X).neighborSet g = (X \ {g ^ 2}) * {g⁻¹} := by
  ext h
  rw [SimpleGraph.mem_neighborSet, cayleySumGraph_adj_of_isNormalSubset hX, Set.mem_mul]
  refine ⟨fun ⟨hne, hgh⟩ ↦ ⟨h * g, ⟨hX.mul_comm_mem.mp hgh, fun hsq ↦ ?_⟩, g⁻¹, rfl, by group⟩, ?_⟩
  · have hsq' : h * g = g ^ 2 := Set.mem_singleton_iff.mp hsq
    rw [sq, mul_right_cancel_iff] at hsq'; exact hne hsq'.symm
  · rintro ⟨x, ⟨hx, hxsq⟩, t, ht, rfl⟩; rw [Set.mem_singleton_iff.mp ht]
    refine ⟨fun hEq ↦ hxsq (Set.mem_singleton_iff.mpr ?_),
      hX.mul_comm_mem.mpr (by simpa [mul_assoc] using hx)⟩
    calc x = (x * g⁻¹) * g := by group
      _ = g ^ 2 := by rw [← hEq, sq]

/-- Open neighborhood of `g` in `cayleySumGraph X` when `g ^ 2 ∈ X` (and in general). -/
theorem neighborSet_cayleySumGraph_of_sq_mem {X : Set G} (hX : IsNormalSubset X) (g : G) :
    (cayleySumGraph X).neighborSet g = (X \ {g ^ 2}) * {g⁻¹} := neighborSet_cayleySumGraph hX g

/-- When `g ^ 2 ∈ X` and `X` is normal, inserting `g` into `(cayleySumGraph X).neighborSet g`
recovers `X * {g⁻¹}`. -/
theorem insert_neighborSet_cayleySumGraph_of_sq_mem {X : Set G} (hX : IsNormalSubset X) {g : G}
    (hg : g ^ 2 ∈ X) : insert g ((cayleySumGraph X).neighborSet g) = X * {g⁻¹} := by
  ext y
  rw [Set.mem_insert_iff, neighborSet_cayleySumGraph hX g, Set.mem_mul, Set.mem_mul]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨x, ⟨hx, _⟩, t, ht, rfl⟩)
    · exact ⟨y ^ 2, hg, y⁻¹, rfl, by rw [sq]; group⟩
    · exact ⟨x, hx, t, ht, rfl⟩
  · rintro ⟨x, hx, t, ht, rfl⟩; rw [Set.mem_singleton_iff.mp ht]
    by_cases hEq : x = g ^ 2
    · left; rw [hEq, sq]; group
    · right; exact ⟨x, ⟨hx, hEq⟩, g⁻¹, rfl, rfl⟩

/-- When `g ^ 2 ∉ X` and `X` is a normal subset, `(cayleySumGraph X).neighborSet g = X * {g⁻¹}`. -/
theorem neighborSet_cayleySumGraph_of_sq_notMem {X : Set G} (hX : IsNormalSubset X) {g : G}
    (hg : g ^ 2 ∉ X) : (cayleySumGraph X).neighborSet g = X * {g⁻¹} := by
  rw [neighborSet_cayleySumGraph hX g, sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hg)]

private lemma natCard_mul_singleton_eq (S : Set G) (a : G) :
    Nat.card (S * ({a} : Set G) : Set G) = Nat.card S :=
  Nat.card_congr
    { toFun := fun p ↦ ⟨p.1 * a⁻¹, by
        rcases Set.mem_mul.mp p.2 with ⟨s, hs, t, ht, hp⟩
        rw [Set.mem_singleton_iff.mp ht] at hp; rw [← hp]; simpa [mul_assoc] using hs⟩
      invFun := fun s ↦ ⟨s.1 * a, Set.mul_mem_mul s.2 (Set.mem_singleton a)⟩
      left_inv := fun p ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun s ↦ Subtype.ext (by simp [mul_assoc]) }

/-- Cardinality of `(cayleySumGraph X).neighborSet g` when `g ^ 2 ∉ X`. -/
theorem natCard_neighborSet_cayleySumGraph_of_sq_notMem {X : Set G} (hX : IsNormalSubset X) {g : G}
    (hg : g ^ 2 ∉ X) : Nat.card ((cayleySumGraph X).neighborSet g) = Nat.card X := by
  rw [neighborSet_cayleySumGraph_of_sq_notMem hX hg, natCard_mul_singleton_eq]

/-- Cardinality of `(cayleySumGraph X).neighborSet g` when `g ^ 2 ∈ X` (for finite `X`, or `0` if
`X` is infinite via `Nat.card`). -/
theorem natCard_neighborSet_cayleySumGraph_of_sq_mem {X : Set G} (hX : IsNormalSubset X)
    {g : G} (hg : g ^ 2 ∈ X) : Nat.card ((cayleySumGraph X).neighborSet g) = Nat.card X - 1 := by
  rw [neighborSet_cayleySumGraph hX g, natCard_mul_singleton_eq, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem hg]

/-- Vertex degree of `g` in `cayleySumGraph X` when `g ^ 2 ∉ X`. -/
theorem degree_cayleySumGraph_of_sq_notMem {X : Set G} [(cayleySumGraph X).LocallyFinite]
    (hX : IsNormalSubset X) {g : G} (hg : g ^ 2 ∉ X) :
    (cayleySumGraph X).degree g = Nat.card X := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    natCard_neighborSet_cayleySumGraph_of_sq_notMem hX hg]

/-- Vertex degree of `g` in a locally finite `cayleySumGraph X` when `g ^ 2 ∈ X`. -/
theorem degree_cayleySumGraph_of_sq_mem {X : Set G} [(cayleySumGraph X).LocallyFinite]
    (hX : IsNormalSubset X) {g : G} (hg : g ^ 2 ∈ X) :
    (cayleySumGraph X).degree g = Nat.card X - 1 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    natCard_neighborSet_cayleySumGraph_of_sq_mem hX hg]

/-- If `X` is a square-free normal subset, `cayleySumGraph X` is regular of degree `Nat.card X`. -/
theorem isRegularOfDegree_cayleySumGraph_of_isSquareFreeSubset {X : Set G}
    [(cayleySumGraph X).LocallyFinite] (hX : IsNormalSubset X) (hsq : IsSquareFreeSubset X) :
    (cayleySumGraph X).IsRegularOfDegree (Nat.card X) := fun g ↦
  degree_cayleySumGraph_of_sq_notMem hX fun hg ↦
    (isSquareFreeSubset_iff_forall_ne_sq.mp hsq) (g ^ 2) hg g rfl

/-- If `X` contains all squares of `G` and `cayleySumGraph X` is locally finite, `cayleySumGraph X`
is regular of degree `Nat.card X - 1`. -/
theorem isRegularOfDegree_cayleySumGraph_of_squares_subset {X : Set G}
    [(cayleySumGraph X).LocallyFinite] (hX : IsNormalSubset X) (hsq : {x : G | IsSquare x} ⊆ X) :
    (cayleySumGraph X).IsRegularOfDegree (Nat.card X - 1) := fun g ↦
  degree_cayleySumGraph_of_sq_mem hX (hsq ⟨g, sq g⟩)

/-- **Regularity criterion for Cayley sum graphs**: on a finite group `G` with normal `X ⊆ G`,
`cayleySumGraph X` is regular if and only if `X` is square-free or contains all squares of `G`. -/
theorem exists_isRegularOfDegree_cayleySumGraph_iff [Finite G] {X : Set G}
    [(cayleySumGraph X).LocallyFinite] (hX : IsNormalSubset X) :
    (∃ k : ℕ, (cayleySumGraph X).IsRegularOfDegree k) ↔
      IsSquareFreeSubset X ∨ {x : G | IsSquare x} ⊆ X := by
  refine ⟨?_, fun h ↦ h.elim
    (fun hsq ↦ ⟨Nat.card X, isRegularOfDegree_cayleySumGraph_of_isSquareFreeSubset hX hsq⟩)
    (fun hsq ↦ ⟨Nat.card X - 1, isRegularOfDegree_cayleySumGraph_of_squares_subset hX hsq⟩)⟩
  rintro ⟨k, hreg⟩; by_cases hsf : IsSquareFreeSubset X
  · exact Or.inl hsf
  · refine Or.inr fun x hx ↦ ?_
    rw [isSquareFreeSubset_iff_forall_ne_sq] at hsf; push Not at hsf
    obtain ⟨x₀, hx₀, g₀, rfl⟩ := hsf; obtain ⟨g, rfl⟩ := isSquare_iff_exists_sq.mp hx
    by_contra hg
    have hk₀ : k = Nat.card X - 1 := by rw [← hreg g₀, degree_cayleySumGraph_of_sq_mem hX hx₀]
    have hk₁ : k = Nat.card X := by rw [← hreg g, degree_cayleySumGraph_of_sq_notMem hX hg]
    have hpos : 0 < Nat.card X := let _ : Nonempty X := ⟨⟨g₀ ^ 2, hx₀⟩⟩; Nat.card_pos
    omega

end CayleySumGraph

/-! ### 4. Code Families and Subgroup (Total) Perfect Codes -/

section CodeFamilies

variable {G : Type*} [Group G]

/-- The family $\mathcal{P}(G, X)$ of all perfect codes of `cayleySumGraph X`. -/
def perfectCodes (X : Set G) : Set (Set G) := {C : Set G | (cayleySumGraph X).IsPerfectCode C}

theorem perfectCodes_def (X : Set G) :
    perfectCodes X = {C : Set G | (cayleySumGraph X).IsPerfectCode C} := rfl

@[simp, grind =] theorem mem_perfectCodes_iff {X C : Set G} :
    C ∈ perfectCodes X ↔ (cayleySumGraph X).IsPerfectCode C := Iff.rfl

/-- The family $\mathcal{T}(G, X)$ of all total perfect codes of `cayleySumGraph X`. -/
def totalPerfectCodes (X : Set G) : Set (Set G) :=
  {C : Set G | IsTotalPerfectCode (cayleySumGraph X) C}

theorem totalPerfectCodes_def (X : Set G) :
    totalPerfectCodes X = {C : Set G | IsTotalPerfectCode (cayleySumGraph X) C} := rfl

@[simp, grind =] theorem mem_totalPerfectCodes_iff {X C : Set G} :
    C ∈ totalPerfectCodes X ↔ IsTotalPerfectCode (cayleySumGraph X) C := Iff.rfl

/-- A subgroup `H ≤ G` is a **subgroup perfect code** of `G` if `H` is a perfect code in
`cayleySumGraph X` for some normal subset `X ⊆ G`. -/
def IsSubgroupPerfectCode (H : Subgroup G) : Prop :=
  ∃ X : Set G, IsNormalSubset X ∧ (cayleySumGraph X).IsPerfectCode (H : Set G)

theorem isSubgroupPerfectCode_def (H : Subgroup G) :
    IsSubgroupPerfectCode H =
      (∃ X : Set G, IsNormalSubset X ∧ (cayleySumGraph X).IsPerfectCode (H : Set G)) := rfl

@[simp, grind =] theorem isSubgroupPerfectCode_iff {H : Subgroup G} :
    IsSubgroupPerfectCode H ↔
      ∃ X : Set G, IsNormalSubset X ∧ (cayleySumGraph X).IsPerfectCode (H : Set G) := Iff.rfl

/-- A subgroup `H ≤ G` is a **subgroup total perfect code** of `G` if `H` is a total perfect code in
`cayleySumGraph X` for some normal subset `X ⊆ G`. -/
def IsSubgroupTotalPerfectCode (H : Subgroup G) : Prop :=
  ∃ X : Set G, IsNormalSubset X ∧ IsTotalPerfectCode (cayleySumGraph X) (H : Set G)

theorem isSubgroupTotalPerfectCode_def (H : Subgroup G) :
    IsSubgroupTotalPerfectCode H =
      (∃ X : Set G, IsNormalSubset X ∧ IsTotalPerfectCode (cayleySumGraph X) (H : Set G)) := rfl

@[simp, grind =] theorem isSubgroupTotalPerfectCode_iff {H : Subgroup G} :
    IsSubgroupTotalPerfectCode H ↔
      ∃ X : Set G, IsNormalSubset X ∧ IsTotalPerfectCode (cayleySumGraph X) (H : Set G) := Iff.rfl

end CodeFamilies

/-! ### 5. Left-Transversal Characterization of Subgroup Perfect Codes -/

section TransversalPerfectCode

variable {G : Type*} [Group G]

private lemma isComplement_iff_forall_existsUnique_leftCoset {S : Set G} {H : Subgroup G} :
    Subgroup.IsComplement S (H : Set G) ↔ ∀ g : G, ∃! y : G, y ∈ g • (H : Set G) ∧ y ∈ S := by
  rw [Subgroup.isComplement_iff_existsUnique_mul_inv_mem]
  refine forall_congr' fun g ↦ ⟨fun ⟨⟨t, ht⟩, htS, huniq⟩ ↦ ?_, fun ⟨y, ⟨hyH, hyS⟩, huniq⟩ ↦ ?_⟩
  · refine ⟨g * t⁻¹, ⟨⟨t⁻¹, inv_mem ht, rfl⟩, htS⟩, ?_⟩
    rintro _ ⟨⟨h, hh, rfl⟩, hyS⟩
    have htEq : h⁻¹ = t := Subtype.ext_iff.mp (huniq ⟨h⁻¹, inv_mem hh⟩ (by simpa using hyS))
    change g * h = g * t⁻¹; rw [← inv_inv h, htEq]
  · rcases hyH with ⟨h, hh, rfl⟩
    refine ⟨⟨h⁻¹, inv_mem hh⟩, by simpa using hyS, fun ⟨t, ht⟩ htS ↦ Subtype.ext ?_⟩
    exact inv_eq_iff_eq_inv.mp (mul_left_cancel (huniq (g * t⁻¹) ⟨⟨t⁻¹, inv_mem ht, rfl⟩, htS⟩))

/-- If a subgroup `H` is a perfect code in `cayleySumGraph X`, then `H ∩ X ⊆ {1}`. -/
theorem inter_subset_singleton_one_of_isPerfectCode {X : Set G} {H : Subgroup G}
    (hPC : (cayleySumGraph X).IsPerfectCode (H : Set G)) : (H : Set G) ∩ X ⊆ {1} := by
  rintro x ⟨hxH, hxX⟩; rw [Set.mem_singleton_iff]; by_contra hx1
  exact hPC.isIndepSet (one_mem H) hxH (Ne.symm hx1)
    ((cayleySumGraph_adj 1 x).mpr ⟨Ne.symm hx1, Or.inl (by simpa using hxX)⟩)

/-- If `X` is normal and `H` is a perfect code in `cayleySumGraph X`, every `g ∉ H` has a unique
`h : H` with `g * h ∈ X`. -/
theorem existsUnique_mul_mem_of_isPerfectCode {X : Set G} {H : Subgroup G} (hX : IsNormalSubset X)
    (hPC : (cayleySumGraph X).IsPerfectCode (H : Set G)) {g : G} (hg : g ∉ H) :
    ∃! h : H, g * (h : G) ∈ X := by
  obtain ⟨c, ⟨hcH, hadj⟩, hcuniq⟩ := hPC.existsUnique_adj (v := g) hg
  rw [cayleySumGraph_adj_of_isNormalSubset hX] at hadj
  refine ⟨⟨c, hcH⟩, hadj.2, fun ⟨h, hhH⟩ hgh ↦ Subtype.ext ?_⟩
  exact hcuniq h ⟨hhH, (cayleySumGraph_adj_of_isNormalSubset hX g h).mpr
    ⟨fun hEq ↦ hg (hEq ▸ hhH), hgh⟩⟩

/-- If `X` is normal and `H` is a perfect code in `cayleySumGraph X`, `X ∪ {1}` is a left
transversal of `H` in `G`. -/
theorem isComplement_union_singleton_one_of_isPerfectCode {X : Set G} {H : Subgroup G}
    (hX : IsNormalSubset X) (hPC : (cayleySumGraph X).IsPerfectCode (H : Set G)) :
    Subgroup.IsComplement (X ∪ {1}) (H : Set G) := by
  rw [isComplement_iff_forall_existsUnique_leftCoset]; intro g
  by_cases hg : g ∈ H
  · refine ⟨1, ⟨⟨g⁻¹, inv_mem hg, mul_inv_cancel g⟩, Or.inr rfl⟩, ?_⟩
    rintro _ ⟨⟨h, hh, rfl⟩, hyX | hy1⟩
    · exact Set.mem_singleton_iff.mp
        (inter_subset_singleton_one_of_isPerfectCode hPC ⟨mul_mem hg hh, hyX⟩)
    · exact Set.mem_singleton_iff.mp hy1
  · obtain ⟨⟨h, hh⟩, hgh, huniq⟩ := existsUnique_mul_mem_of_isPerfectCode hX hPC hg
    refine ⟨g * h, ⟨⟨h, hh, rfl⟩, Or.inl hgh⟩, ?_⟩
    rintro _ ⟨⟨h', hh', rfl⟩, hyX | hy1⟩
    · exact congrArg (g * ·) (Subtype.ext_iff.mp (huniq ⟨h', hh'⟩ hyX))
    · exact False.elim (hg (eq_inv_of_mul_eq_one_left (Set.mem_singleton_iff.mp hy1) ▸ inv_mem hh'))

/-- Cardinality identity `|X ∪ {1}| * |H| = |G|` for a subgroup perfect code `H`. -/
theorem natCard_union_singleton_one_mul_eq {X : Set G} {H : Subgroup G} (hX : IsNormalSubset X)
    (hPC : (cayleySumGraph X).IsPerfectCode (H : Set G)) :
    Nat.card (X ∪ {1} : Set G) * Nat.card H = Nat.card G :=
  (isComplement_union_singleton_one_of_isPerfectCode hX hPC).card_mul_card

/-- If `X` is normal with `1 ∉ X` and `X ∪ {1}` is a left transversal of `H`, then `H` is a perfect
code of `cayleySumGraph X`. -/
theorem isPerfectCode_cayleySumGraph_of_isComplement_of_one_notMem {X : Set G} {H : Subgroup G}
    (hX : IsNormalSubset X) (h1 : (1 : G) ∉ X) (hC : Subgroup.IsComplement (X ∪ {1}) (H : Set G)) :
    (cayleySumGraph X).IsPerfectCode (H : Set G) := by
  have hdisj : Disjoint (H : Set G) X := by
    refine Set.disjoint_left.mpr fun x hxH hxX ↦ h1 ?_
    have hEq : (⟨x, Or.inl hxX⟩ : (X ∪ {1} : Set G)).1 * (⟨x⁻¹, inv_mem hxH⟩ : H).1 =
        (⟨1, Or.inr rfl⟩ : (X ∪ {1} : Set G)).1 * (⟨1, one_mem H⟩ : H).1 := by simp
    have hPair := hC.1 (a₁ := (⟨x, Or.inl hxX⟩, ⟨x⁻¹, inv_mem hxH⟩))
      (a₂ := (⟨1, Or.inr rfl⟩, ⟨1, one_mem H⟩)) hEq
    have hx1 : x = 1 := Subtype.ext_iff.mp (Prod.ext_iff.mp hPair).1
    exact hx1 ▸ hxX
  rw [SimpleGraph.isPerfectCode_iff]
  refine ⟨fun h₁ hh₁ h₂ hh₂ _ hadj ↦ ?_, fun g hg ↦ ?_⟩
  · rw [cayleySumGraph_adj_of_isNormalSubset hX] at hadj
    exact Set.disjoint_left.mp hdisj (mul_mem hh₁ hh₂) hadj.2
  · obtain ⟨y, ⟨⟨c, hcH, rfl⟩, hy⟩, huniq⟩ :=
      (isComplement_iff_forall_existsUnique_leftCoset.mp hC) g
    have hgcX : g * c ∈ X := hy.resolve_right fun hy1 ↦
      hg (eq_inv_of_mul_eq_one_left (Set.mem_singleton_iff.mp hy1) ▸ inv_mem hcH)
    refine ⟨c, ⟨hcH, (cayleySumGraph_adj_of_isNormalSubset hX g c).mpr
      ⟨fun hEq ↦ hg (hEq ▸ hcH), hgcX⟩⟩, fun c' ⟨hc'H, hadj'⟩ ↦ ?_⟩
    rw [cayleySumGraph_adj_of_isNormalSubset hX] at hadj'
    exact mul_left_cancel (huniq (g * c') ⟨⟨c', hc'H, rfl⟩, Or.inl hadj'.2⟩)

/-- Fixed-`X` characterization when `1 ∉ X`. -/
theorem isPerfectCode_cayleySumGraph_iff_of_one_notMem {X : Set G} {H : Subgroup G}
    (hX : IsNormalSubset X) (h1 : (1 : G) ∉ X) :
    (cayleySumGraph X).IsPerfectCode (H : Set G) ↔ Subgroup.IsComplement (X ∪ {1}) (H : Set G) :=
  ⟨isComplement_union_singleton_one_of_isPerfectCode hX,
    isPerfectCode_cayleySumGraph_of_isComplement_of_one_notMem hX h1⟩

/-- **Left-transversal characterization of subgroup perfect codes**: `H ≤ G` is a subgroup perfect
code of `G` if and only if `G` has a normal subset `X` such that `X ∪ {1}` is a left transversal of
`H` in `G`. -/
theorem isSubgroupPerfectCode_iff_exists_isNormalSubset_isComplement (H : Subgroup G) :
    IsSubgroupPerfectCode H ↔
      ∃ X : Set G, IsNormalSubset X ∧ Subgroup.IsComplement (X ∪ {1}) (H : Set G) := by
  rw [isSubgroupPerfectCode_iff]
  refine ⟨fun ⟨X, hX, hPC⟩ ↦ ⟨X, hX, isComplement_union_singleton_one_of_isPerfectCode hX hPC⟩,
    fun ⟨X, hX, hC⟩ ↦ ⟨X \ {1}, hX.erase_one, ?_⟩⟩
  refine isPerfectCode_cayleySumGraph_of_isComplement_of_one_notMem hX.erase_one
    (fun h ↦ h.2 rfl) ?_
  simpa [Set.sdiff_union_self] using hC

end TransversalPerfectCode

/-! ### 6. Connectivity Criterion for Cayley Sum Graphs -/

section Connectivity

variable {G : Type*} [Group G]

private lemma reachable_mul_inv_mul_of_mem {X : Set G} (hX : IsNormalSubset X) (u : G)
    {x₁ x₂ : G} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) :
    (cayleySumGraph X).Reachable u (u * (x₁⁻¹ * x₂)) := by
  by_cases hx : x₁ = x₂
  · subst hx; simp
  · set w : G := u * (x₁⁻¹ * x₂)
    have huw : u ≠ w := fun hEq ↦ hx <| inv_mul_eq_one.mp <| mul_left_cancel <| by
      rw [mul_one]; exact hEq.symm
    let v : G := x₁ * u⁻¹
    have hvu_mem : v * u ∈ X := by simpa [v, mul_assoc] using hx₁
    have huv_mem : u * v ∈ X := hX.mul_comm_mem.mp hvu_mem
    have hvw_mem : v * w ∈ X := (show v * w = x₂ by simp [v, w, mul_assoc]) ▸ hx₂
    by_cases hvu : v = u
    · exact SimpleGraph.Adj.reachable ((cayleySumGraph_adj_of_isNormalSubset hX u w).mpr
        ⟨huw, hvu ▸ hvw_mem⟩)
    · by_cases hvw : v = w
      · exact SimpleGraph.Adj.reachable ((cayleySumGraph_adj_of_isNormalSubset hX u w).mpr
          ⟨huw, hX.mul_comm_mem.mp (hvw ▸ hvu_mem)⟩)
      · exact ((cayleySumGraph_adj_of_isNormalSubset hX u v).mpr ⟨Ne.symm hvu, huv_mem⟩).reachable
          |>.trans ((cayleySumGraph_adj_of_isNormalSubset hX v w).mpr ⟨hvw, hvw_mem⟩).reachable

private lemma reachable_mul_of_mem_closure_inv_mul {X : Set G} (hX : IsNormalSubset X) {k : G}
    (hk : k ∈ Subgroup.closure (X⁻¹ * X)) :
    ∀ u : G, (cayleySumGraph X).Reachable u (u * k) := by
  induction hk using Subgroup.closure_induction with
  | mem y hy =>
    intro u; rcases Set.mem_mul.mp hy with ⟨a, ha, x₂, hx₂, rfl⟩
    simpa using reachable_mul_inv_mul_of_mem hX u (Set.mem_inv.mp ha) hx₂
  | one => intro u; simp
  | mul k₁ k₂ _ _ ih₁ ih₂ => intro u; rw [← mul_assoc]; exact (ih₁ u).trans (ih₂ (u * k₁))
  | inv k _ ih => intro u; have h := ih (u * k⁻¹); rw [inv_mul_cancel_right] at h; exact h.symm

/-- **Connectivity criterion for Cayley sum graphs** (general group form): for normal `X ⊆ G`,
`cayleySumGraph X` is connected iff `X` generates `G` and `1 ≤ (Subgroup.closure (X⁻¹ * X)).index`
`≤ 2` (guarding `Subgroup.index = 0` for infinite index). -/
theorem connected_cayleySumGraph_iff {X : Set G} (hX : IsNormalSubset X) :
    (cayleySumGraph X).Connected ↔ Subgroup.closure X = ⊤ ∧
      1 ≤ (Subgroup.closure (X⁻¹ * X)).index ∧ (Subgroup.closure (X⁻¹ * X)).index ≤ 2 := by
  set K : Subgroup G := Subgroup.closure (X⁻¹ * X)
  refine ⟨fun hconn ↦ ?_, fun ⟨hgen, h1, h2⟩ ↦ ?_⟩
  · have hwalk_closure : ∀ {u v : G}, (cayleySumGraph X).Reachable u v →
        u ∈ Subgroup.closure X → v ∈ Subgroup.closure X := by
      rintro u v ⟨p⟩; induction p with
      | nil => exact id
      | @cons a b c hadj _ ih =>
        intro ha; rw [cayleySumGraph_adj_of_isNormalSubset hX] at hadj
        exact ih (by simpa [mul_assoc] using mul_mem (inv_mem ha) (Subgroup.subset_closure hadj.2))
    have hgen : Subgroup.closure X = ⊤ :=
      (Subgroup.eq_top_iff' _).mpr fun g ↦ hwalk_closure (hconn 1 g) (one_mem _)
    refine ⟨hgen, ?_⟩; by_cases hsub : Subsingleton G
    · have hKtop : K = ⊤ := (Subgroup.eq_top_iff' K).mpr fun g ↦
        Subsingleton.elim g 1 ▸ one_mem K
      rw [hKtop, Subgroup.index_top]; exact ⟨le_rfl, by omega⟩
    · rw [not_subsingleton_iff_nontrivial] at hsub
      have hXne : X.Nonempty := by
        by_contra hXe; rw [Set.not_nonempty_iff_eq_empty] at hXe
        rw [hXe, Subgroup.closure_empty] at hgen; exact absurd hgen bot_ne_top
      obtain ⟨x₀, hx₀⟩ := hXne
      have hwalk_coset : ∀ {u v : G}, (cayleySumGraph X).Reachable u v →
          (x₀⁻¹ * u ∈ K ∨ u ∈ K) → (x₀⁻¹ * v ∈ K ∨ v ∈ K) := by
        rintro u v ⟨p⟩; induction p with
        | nil => exact id
        | @cons a b c hadj _ ih =>
          intro ha; rw [cayleySumGraph_adj_of_isNormalSubset hX] at hadj
          rcases ha with ha_coset | ha_mem
          · have hp := mul_mem (show a⁻¹ * x₀ ∈ K by simpa using inv_mem ha_coset)
              (Subgroup.subset_closure (Set.mul_mem_mul (Set.inv_mem_inv.mpr hx₀) hadj.2))
            rw [← mul_assoc, ← mul_assoc, mul_inv_cancel_right, inv_mul_cancel, one_mul] at hp
            exact ih (Or.inr hp)
          · have hp := mul_mem (Subgroup.subset_closure
              (Set.mul_mem_mul (Set.inv_mem_inv.mpr hx₀) (hX.mul_comm_mem.mp hadj.2)))
              (inv_mem ha_mem)
            rw [← mul_assoc, mul_inv_cancel_right] at hp; exact ih (Or.inl hp)
      have hdvd : K.index ∣ 2 := K.index_dvd_two_iff'.mpr
        ⟨x₀⁻¹, fun g ↦ hwalk_coset (hconn 1 g) (Or.inr (one_mem K))⟩
      have hpos : 1 ≤ K.index := by
        by_contra h0; have hK0 : K.index = 0 := by omega
        exact absurd (Nat.zero_dvd.mp (hK0 ▸ hdvd)) (by omega)
      exact ⟨hpos, Nat.le_of_dvd (by omega) hdvd⟩
  · refine (cayleySumGraph X).connected_iff_exists_forall_reachable.mpr ⟨1, fun g ↦ ?_⟩
    rcases (show K.index = 1 ∨ K.index = 2 by omega) with hK1 | hK2
    · have hg : g ∈ K := (Subgroup.index_eq_one.mp hK1) ▸ Subgroup.mem_top g
      simpa using reachable_mul_of_mem_closure_inv_mul hX hg 1
    · by_cases hg : g ∈ K
      · simpa using reachable_mul_of_mem_closure_inv_mul hX hg 1
      · have hXnotSub : ¬ X ⊆ (K : Set G) := fun hsub ↦ by
          have htop : (⊤ : Subgroup G) ≤ K := hgen ▸ (Subgroup.closure_le K).mpr hsub
          rw [top_le_iff.mp htop, Subgroup.index_top] at hK2; omega
        obtain ⟨x₀, hx₀X, hx₀K⟩ := Set.not_subset.mp hXnotSub
        have hadj₀ : (cayleySumGraph X).Adj 1 x₀ :=
          (cayleySumGraph_adj_of_isNormalSubset hX 1 x₀).mpr
            ⟨fun hEq ↦ hx₀K (hEq ▸ one_mem K), by simpa using hx₀X⟩
        have hcoset : x₀⁻¹ * g ∈ K := (K.mul_mem_iff_of_index_two hK2).mpr
          (iff_of_false (fun h ↦ hx₀K (inv_inv x₀ ▸ inv_mem h)) hg)
        have hreach := reachable_mul_of_mem_closure_inv_mul hX hcoset x₀
        rw [mul_inv_cancel_left] at hreach; exact hadj₀.reachable.trans hreach

/-- **Connectivity criterion for Cayley sum graphs** (finite-group form). -/
theorem connected_cayleySumGraph_iff_of_finite [Finite G] {X : Set G} (hX : IsNormalSubset X) :
    (cayleySumGraph X).Connected ↔
      Subgroup.closure X = ⊤ ∧ (Subgroup.closure (X⁻¹ * X)).index ≤ 2 := by
  rw [connected_cayleySumGraph_iff hX]
  exact ⟨fun ⟨hgen, _, hle⟩ ↦ ⟨hgen, hle⟩, fun ⟨hgen, hle⟩ ↦ ⟨hgen, Nat.card_pos, hle⟩⟩

end Connectivity

/-! ### 7. Subgroup Total Perfect Codes and Quaternion Counterexample -/

section TotalPerfectCodeSubgroup

variable {G : Type*} [Group G]

/-- Every non-identity left coset `g • H` (`g ∉ H`) intersects a normal total-perfect-code
connection set `Y` in a unique element. -/
theorem existsUnique_mem_leftCoset_inter_of_isTotalPerfectCode {Y : Set G} {H : Subgroup G}
    (hY : IsNormalSubset Y) (hTPC : IsTotalPerfectCode (cayleySumGraph Y) (H : Set G))
    {g : G} (hg : g ∉ H) : ∃! y : G, y ∈ g • (H : Set G) ∧ y ∈ Y := by
  obtain ⟨c, ⟨hcH, hadj⟩, hcuniq⟩ := hTPC g
  rw [cayleySumGraph_adj_of_isNormalSubset hY] at hadj
  refine ⟨g * c, ⟨⟨c, hcH, rfl⟩, hadj.2⟩, ?_⟩
  rintro _ ⟨⟨c', hc'H, rfl⟩, hyY⟩
  exact congrArg (g * ·) (hcuniq c' ⟨hc'H,
    (cayleySumGraph_adj_of_isNormalSubset hY g c').mpr ⟨fun hEq ↦ hg (hEq ▸ hc'H), hyY⟩⟩)

/-- If `Y` is normal and `H` is a total perfect code in `cayleySumGraph Y`, `Y \ {1}` is a left
transversal of `H` in `G`. -/
theorem isComplement_sdiff_singleton_one_of_isTotalPerfectCode {Y : Set G} {H : Subgroup G}
    (hY : IsNormalSubset Y) (hTPC : IsTotalPerfectCode (cayleySumGraph Y) (H : Set G)) :
    Subgroup.IsComplement (Y \ {1}) (H : Set G) := by
  rw [isComplement_iff_forall_existsUnique_leftCoset]; intro g
  by_cases hg : g ∈ H
  · obtain ⟨z, ⟨hzH, hadj⟩, hzuniq⟩ := hTPC 1
    rw [cayleySumGraph_adj_of_isNormalSubset hY, one_mul] at hadj
    refine ⟨z, ⟨⟨g⁻¹ * z, mul_mem (inv_mem hg) hzH, mul_inv_cancel_left g z⟩,
        ⟨hadj.2, Ne.symm hadj.1⟩⟩, ?_⟩
    rintro _ ⟨⟨h, hhH, rfl⟩, hyY, hy1⟩
    exact hzuniq (g * h) ⟨mul_mem hg hhH, (cayleySumGraph_adj_of_isNormalSubset hY 1 (g * h)).mpr
      ⟨Ne.symm (Set.mem_singleton_iff.not.mp hy1), by simpa using hyY⟩⟩
  · obtain ⟨y, ⟨hyH, hyY⟩, huniq⟩ :=
      existsUnique_mem_leftCoset_inter_of_isTotalPerfectCode hY hTPC hg
    have hy1 : y ∉ ({1} : Set G) := fun h1 ↦ by
      rcases hyH with ⟨h, hhH, rfl⟩
      exact hg (eq_inv_of_mul_eq_one_left (Set.mem_singleton_iff.mp h1) ▸ inv_mem hhH)
    exact ⟨y, ⟨hyH, hyY, hy1⟩, fun y' ⟨hy'H, hy'Y, _⟩ ↦ huniq y' ⟨hy'H, hy'Y⟩⟩

/-- Cardinality identity `|Y \ {1}| * |H| = |G|` for a subgroup total perfect code `H`. -/
theorem natCard_sdiff_singleton_one_mul_eq {Y : Set G} {H : Subgroup G}
    (hY : IsNormalSubset Y) (hTPC : IsTotalPerfectCode (cayleySumGraph Y) (H : Set G)) :
    Nat.card (Y \ {1} : Set G) * Nat.card H = Nat.card G :=
  (isComplement_sdiff_singleton_one_of_isTotalPerfectCode hY hTPC).card_mul_card

/-- **Sufficiency for subgroup total perfect codes**: if `Y` is a normal left transversal of `H`
meeting `H` in a unique non-square `h₀` of `H`, then `H` is a total perfect code of
`cayleySumGraph Y`. -/
theorem isTotalPerfectCode_cayleySumGraph_of_isComplement_nonsquare {Y : Set G} {H : Subgroup G}
    (hY : IsNormalSubset Y) (hT : Subgroup.IsComplement Y (H : Set G)) {h₀ : H}
    (hinter : (H : Set G) ∩ Y = {(h₀ : G)}) (hnsq : ¬ IsSquare h₀) :
    IsTotalPerfectCode (cayleySumGraph Y) (H : Set G) := by
  rw [isTotalPerfectCode_iff]; intro g
  by_cases hg : g ∈ H
  · let k : H := ⟨g, hg⟩; let c : G := g⁻¹ * (h₀ : G)
    have hgc : g * c = (h₀ : G) := mul_inv_cancel_left g (h₀ : G)
    have hh₀Y : (h₀ : G) ∈ Y := (hinter.symm ▸ Set.mem_singleton (h₀ : G)).2
    have hgne : g ≠ c := fun hEq ↦ hnsq ⟨k, Subtype.ext (show (h₀ : G) = g * g by
      rw [← hgc, ← hEq])⟩
    refine ⟨c, ⟨mul_mem (inv_mem hg) h₀.2,
        (cayleySumGraph_adj_of_isNormalSubset hY g c).mpr ⟨hgne, hgc ▸ hh₀Y⟩⟩,
      fun c' ⟨hc'H, hadj'⟩ ↦ ?_⟩
    rw [cayleySumGraph_adj_of_isNormalSubset hY] at hadj'
    have hmem : g * c' ∈ (H : Set G) ∩ Y := ⟨mul_mem hg hc'H, hadj'.2⟩
    rw [hinter, Set.mem_singleton_iff] at hmem; exact mul_left_cancel (hmem.trans hgc.symm)
  · obtain ⟨y, ⟨⟨c, hcH, rfl⟩, hyY⟩, huniq⟩ :=
      (isComplement_iff_forall_existsUnique_leftCoset.mp hT) g
    refine ⟨c, ⟨hcH, (cayleySumGraph_adj_of_isNormalSubset hY g c).mpr
      ⟨fun hEq ↦ hg (hEq ▸ hcH), hyY⟩⟩, fun c' ⟨hc'H, hadj'⟩ ↦ ?_⟩
    rw [cayleySumGraph_adj_of_isNormalSubset hY] at hadj'
    exact mul_left_cancel (huniq (g * c') ⟨⟨c', hc'H, rfl⟩, hadj'.2⟩)

/-- **General fixed-`Y` characterization of subgroup total perfect codes** for both `1 ∉ Y` and
`1 ∈ Y`. -/
theorem isTotalPerfectCode_cayleySumGraph_iff {Y : Set G} {H : Subgroup G} (hY : IsNormalSubset Y) :
    IsTotalPerfectCode (cayleySumGraph Y) (H : Set G) ↔
      ((1 : G) ∉ Y ∧ Subgroup.IsComplement Y (H : Set G) ∧
          ∃ h₀ : H, (H : Set G) ∩ Y = {(h₀ : G)} ∧ ¬ IsSquare h₀) ∨
        ((1 : G) ∈ Y ∧ (∀ g ∉ H, ∃! y : G, y ∈ g • (H : Set G) ∧ y ∈ Y) ∧
          ∃ z : H, (z : G) ≠ 1 ∧ (H : Set G) ∩ Y = {1, (z : G)} ∧
            ∀ h : H, ((h ^ 2 : H) : G) ∈ ({1, (z : G)} : Set G)) := by
  refine ⟨fun hTPC ↦ ?_, ?_⟩
  · by_cases h1 : (1 : G) ∈ Y
    · refine Or.inr ⟨h1, fun g hg ↦ existsUnique_mem_leftCoset_inter_of_isTotalPerfectCode hY
        hTPC hg, ?_⟩
      obtain ⟨z₀, ⟨hz₀H, hadj₀⟩, hz₀uniq⟩ := hTPC 1
      rw [cayleySumGraph_adj_of_isNormalSubset hY, one_mul] at hadj₀
      refine ⟨⟨z₀, hz₀H⟩, Ne.symm hadj₀.1, ?_, fun h ↦ ?_⟩
      · ext x
        simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hxH, hxY⟩ ↦ ?_, fun h ↦ h.elim (fun hEq ↦ hEq ▸ ⟨one_mem H, h1⟩)
          (fun hEq ↦ hEq ▸ ⟨hz₀H, hadj₀.2⟩)⟩
        by_cases hx1 : x = 1
        · exact Or.inl hx1
        · exact Or.inr (hz₀uniq x ⟨hxH, (cayleySumGraph_adj_of_isNormalSubset hY 1 x).mpr
            ⟨Ne.symm hx1, by simpa using hxY⟩⟩)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        by_contra! hne; rcases hne with ⟨hsq1, hsqz⟩; obtain ⟨_, -, huniq⟩ := hTPC (h : G)
        have hc₁_ne : (h : G) ≠ (h : G)⁻¹ := fun hEq ↦ hsq1 <| by
          change (h : G) ^ 2 = 1; rw [sq, mul_eq_one_iff_eq_inv]; exact hEq
        have hc₂_ne : (h : G) ≠ (h : G)⁻¹ * z₀ := fun hEq ↦ hsqz <| by
          change (h : G) ^ 2 = z₀; rw [sq, ← mul_inv_cancel_left (h : G) z₀, ← hEq]
        have hadj₁ := (cayleySumGraph_adj_of_isNormalSubset hY (h : G) (h : G)⁻¹).mpr
          ⟨hc₁_ne, by simpa using h1⟩
        have hadj₂ := (cayleySumGraph_adj_of_isNormalSubset hY (h : G) ((h : G)⁻¹ * z₀)).mpr
          ⟨hc₂_ne, by simpa [mul_inv_cancel_left] using hadj₀.2⟩
        have hEq : (h : G)⁻¹ * 1 = (h : G)⁻¹ * z₀ := by
          rw [mul_one]
          exact (huniq (h : G)⁻¹ ⟨inv_mem h.2, hadj₁⟩).trans
            (huniq ((h : G)⁻¹ * z₀) ⟨mul_mem (inv_mem h.2) hz₀H, hadj₂⟩).symm
        exact hadj₀.1 (mul_left_cancel hEq)
    · refine Or.inl ⟨h1, ?_, ?_⟩
      · have hsdiff : Y \ {1} = Y := sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr h1)
        simpa [hsdiff] using isComplement_sdiff_singleton_one_of_isTotalPerfectCode hY hTPC
      · obtain ⟨z₀, ⟨hz₀H, hadj₀⟩, hz₀uniq⟩ := hTPC 1
        rw [cayleySumGraph_adj_of_isNormalSubset hY, one_mul] at hadj₀
        have hinter : (H : Set G) ∩ Y = {z₀} := by
          ext x; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
          exact ⟨fun ⟨hxH, hxY⟩ ↦ hz₀uniq x ⟨hxH, (cayleySumGraph_adj_of_isNormalSubset hY 1 x).mpr
            ⟨fun hEq ↦ h1 (hEq ▸ hxY), by simpa using hxY⟩⟩, fun hEq ↦ hEq ▸ ⟨hz₀H, hadj₀.2⟩⟩
        refine ⟨⟨z₀, hz₀H⟩, hinter, fun ⟨k, hk⟩ ↦ ?_⟩
        obtain ⟨c, ⟨hcH, hadj⟩, -⟩ := hTPC (k : G)
        rw [cayleySumGraph_adj_of_isNormalSubset hY] at hadj
        have hmem : (k : G) * c ∈ (H : Set G) ∩ Y := ⟨mul_mem k.2 hcH, hadj.2⟩
        rw [hinter, Set.mem_singleton_iff] at hmem
        exact hadj.1 (mul_left_cancel (hmem.trans (congrArg Subtype.val hk)).symm)
  · rintro (⟨_, hT, h₀, hinter, hnsq⟩ | ⟨h1, hcoset, z, hz1, hinter, hsq⟩)
    · exact isTotalPerfectCode_cayleySumGraph_of_isComplement_nonsquare hY hT hinter hnsq
    · rw [isTotalPerfectCode_iff]; intro g
      by_cases hg : g ∈ H
      · have hk2 := hsq ⟨g, hg⟩
        simp only [Subgroup.coe_pow, Set.mem_insert_iff, Set.mem_singleton_iff] at hk2
        have hzY : (z : G) ∈ Y :=
          ((hinter.symm ▸ Set.mem_insert_of_mem 1 (Set.mem_singleton (z : G))) :
            (z : G) ∈ (H : Set G) ∩ Y).2
        rcases hk2 with hsq1 | hsqz
        · refine ⟨g⁻¹ * (z : G), ⟨mul_mem (inv_mem hg) z.2,
              (cayleySumGraph_adj_of_isNormalSubset hY _ _).mpr
                ⟨fun hEq ↦ hz1 (by rw [← mul_inv_cancel_left g (z : G), ← hEq, ← sq, hsq1]),
                  by simpa [mul_inv_cancel_left] using hzY⟩⟩, fun c' ⟨hc'H, hadj'⟩ ↦ ?_⟩
          rw [cayleySumGraph_adj_of_isNormalSubset hY] at hadj'
          have hmem : g * c' ∈ (H : Set G) ∩ Y := ⟨mul_mem hg hc'H, hadj'.2⟩
          rw [hinter, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          exact hmem.elim
            (fun hgc1 ↦ False.elim (hadj'.1 (mul_left_cancel (by rw [← sq, hsq1, hgc1]))))
            (fun hgcz ↦ mul_left_cancel (hgcz.trans (mul_inv_cancel_left g (z : G)).symm))
        · refine ⟨g⁻¹, ⟨inv_mem hg, (cayleySumGraph_adj_of_isNormalSubset hY _ _).mpr
              ⟨fun hEq ↦ hz1 (by rw [← hsqz, sq, mul_eq_one_iff_eq_inv]; exact hEq),
                by simpa using h1⟩⟩, fun c' ⟨hc'H, hadj'⟩ ↦ ?_⟩
          rw [cayleySumGraph_adj_of_isNormalSubset hY] at hadj'
          have hmem : g * c' ∈ (H : Set G) ∩ Y := ⟨mul_mem hg hc'H, hadj'.2⟩
          rw [hinter, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          exact hmem.elim (fun hgc1 ↦ mul_left_cancel (hgc1.trans (mul_inv_cancel g).symm))
            (fun hgcz ↦ False.elim (hadj'.1 (mul_left_cancel (by rw [← sq, hsqz, hgcz]))))
      · obtain ⟨y, ⟨⟨c, hcH, rfl⟩, hyY⟩, huniq⟩ := hcoset g hg
        refine ⟨c, ⟨hcH, (cayleySumGraph_adj_of_isNormalSubset hY g c).mpr
          ⟨fun hEq ↦ hg (hEq ▸ hcH), hyY⟩⟩, fun c' ⟨hc'H, hadj'⟩ ↦ ?_⟩
        rw [cayleySumGraph_adj_of_isNormalSubset hY] at hadj'
        exact mul_left_cancel (huniq (g * c') ⟨⟨c', hc'H, rfl⟩, hadj'.2⟩)

/-- **Exact `1 ∉ Y` characterization of subgroup total perfect codes**. -/
theorem exists_isNormalSubset_one_notMem_isTotalPerfectCode_iff (H : Subgroup G) :
    (∃ Y : Set G, IsNormalSubset Y ∧ (1 : G) ∉ Y ∧
        IsTotalPerfectCode (cayleySumGraph Y) (H : Set G)) ↔
      ∃ Y : Set G, IsNormalSubset Y ∧ Subgroup.IsComplement Y (H : Set G) ∧
        ∃ h₀ : H, (H : Set G) ∩ Y = {(h₀ : G)} ∧ ¬ IsSquare h₀ := by
  refine ⟨fun ⟨Y, hY, h1, hTPC⟩ ↦ ?_, fun ⟨Y, hY, hT, h₀, hinter, hnsq⟩ ↦ ?_⟩
  · rcases (isTotalPerfectCode_cayleySumGraph_iff hY).mp hTPC with ⟨_, hT, h₀, hinter, hnsq⟩ |
      ⟨h1in, -⟩
    · exact ⟨Y, hY, hT, h₀, hinter, hnsq⟩
    · exact absurd h1in h1
  · have h1 : (1 : G) ∉ Y := fun h1Y ↦ by
      have h1mem : (1 : G) ∈ (H : Set G) ∩ Y := ⟨one_mem H, h1Y⟩
      rw [hinter, Set.mem_singleton_iff] at h1mem
      have hh₀1 : h₀ = 1 := Subtype.ext h1mem.symm
      exact hnsq ⟨1, by simp [hh₀1]⟩
    exact ⟨Y, hY, h1, isTotalPerfectCode_cayleySumGraph_of_isComplement_nonsquare hY hT hinter hnsq⟩

end TotalPerfectCodeSubgroup

section QuaternionCounterexample

private lemma isNormalSubset_pair_quaternionGroup_two :
    IsNormalSubset ({1, QuaternionGroup.a 2} : Set (QuaternionGroup 2)) := by
  intro g x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  rcases hx with rfl | rfl
  · left; group
  · right; rcases g with i | i <;> fin_cases i <;> decide

private lemma sq_mem_pair_quaternionGroup_two (g : QuaternionGroup 2) :
    g ^ 2 ∈ ({1, QuaternionGroup.a 2} : Set (QuaternionGroup 2)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases g with i | i <;> fin_cases i <;> decide

/-- In $Q_8$ (`QuaternionGroup 2`), `⊤` is a subgroup total perfect code via `{1, a 2}`. -/
theorem isSubgroupTotalPerfectCode_top_quaternionGroup_two :
    IsSubgroupTotalPerfectCode (⊤ : Subgroup (QuaternionGroup 2)) := by
  refine ⟨{1, QuaternionGroup.a 2}, isNormalSubset_pair_quaternionGroup_two, ?_⟩
  rw [isTotalPerfectCode_cayleySumGraph_iff isNormalSubset_pair_quaternionGroup_two]
  refine Or.inr ⟨Set.mem_insert 1 _, fun g hg ↦ False.elim (hg trivial),
    ⟨QuaternionGroup.a 2, trivial⟩, by decide, by simp, fun h ↦ sq_mem_pair_quaternionGroup_two h.1⟩

/-- In $Q_8$ (`QuaternionGroup 2`), no normal left transversal of `⊤` is a non-square singleton. -/
theorem not_exists_isNormalSubset_isComplement_nonsquare_quaternionGroup_two :
    ¬ ∃ Y : Set (QuaternionGroup 2), IsNormalSubset Y ∧
        Subgroup.IsComplement Y ((⊤ : Subgroup (QuaternionGroup 2)) : Set (QuaternionGroup 2)) ∧
        ∃ h₀ : (⊤ : Subgroup (QuaternionGroup 2)),
          ((⊤ : Subgroup (QuaternionGroup 2)) : Set (QuaternionGroup 2)) ∩ Y =
            {(h₀ : QuaternionGroup 2)} ∧ ¬ IsSquare h₀ := by
  rintro ⟨Y, hY, -, ⟨x, hx⟩, hinter, hnsq⟩
  rw [Subgroup.coe_top, Set.univ_inter] at hinter; subst hinter
  have hconj1 : ∀ g : QuaternionGroup 2, g⁻¹ * x * g = x := fun g ↦
    Set.mem_singleton_iff.mp (hY g x (Set.mem_singleton x))
  have hx_cases : x = 1 ∨ x = QuaternionGroup.a 2 := by
    have ha1 := hconj1 (QuaternionGroup.a 1); have hxa0 := hconj1 (QuaternionGroup.xa 0)
    rcases x with i | i <;> fin_cases i <;> revert ha1 hxa0 <;> decide
  rcases hx_cases with rfl | rfl
  · exact hnsq ⟨1, Subtype.ext (show (1 : QuaternionGroup 2) = 1 * 1 from rfl)⟩
  · refine hnsq ⟨⟨QuaternionGroup.a 1, trivial⟩, Subtype.ext ?_⟩
    change QuaternionGroup.a 2 = QuaternionGroup.a 1 * QuaternionGroup.a 1; decide

/-- Counterexample on $Q_8$ (`QuaternionGroup 2`) separating `IsSubgroupTotalPerfectCode` (when
`1 ∈ Y` is permitted) from the `1 ∉ Y` transversal condition. -/
theorem quaternionGroup_two_counterexample_totalPerfectCode :
    IsSubgroupTotalPerfectCode (⊤ : Subgroup (QuaternionGroup 2)) ∧
      ¬ ∃ Y : Set (QuaternionGroup 2), IsNormalSubset Y ∧
          Subgroup.IsComplement Y ((⊤ : Subgroup (QuaternionGroup 2)) : Set (QuaternionGroup 2)) ∧
          ∃ h₀ : (⊤ : Subgroup (QuaternionGroup 2)),
            ((⊤ : Subgroup (QuaternionGroup 2)) : Set (QuaternionGroup 2)) ∩ Y =
              {(h₀ : QuaternionGroup 2)} ∧ ¬ IsSquare h₀ :=
  ⟨isSubgroupTotalPerfectCode_top_quaternionGroup_two,
    not_exists_isNormalSubset_isComplement_nonsquare_quaternionGroup_two⟩

/-- Counterexample on $Q_8$ (`QuaternionGroup 2`) showing that a regular Cayley sum graph can
have a non-square-free normal connection set strictly containing all squares of the group. -/
theorem quaternionGroup_two_regular_cayleySumGraph_counterexample :
    ∃ X : Set (QuaternionGroup 2), IsNormalSubset X ∧
      (∀ g : QuaternionGroup 2, Nat.card ((cayleySumGraph X).neighborSet g) = 3) ∧
      ¬ IsSquareFreeSubset X ∧ X ≠ {x : QuaternionGroup 2 | IsSquare x} := by
  let S : Finset (QuaternionGroup 2) :=
    {1, QuaternionGroup.a 1, QuaternionGroup.a 2, QuaternionGroup.a 3}
  let X : Set (QuaternionGroup 2) := (S : Set (QuaternionGroup 2))
  have hX_norm : IsNormalSubset X := by
    intro g x hx
    simp only [X, S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · left; group
    · rcases g with i | i <;> fin_cases i <;> decide
    · rcases g with i | i <;> fin_cases i <;> decide
    · rcases g with i | i <;> fin_cases i <;> decide
  have hsq : {x : QuaternionGroup 2 | IsSquare x} ⊆ X := by
    intro x hx
    rcases isSquare_iff_exists_sq.mp hx with ⟨y, rfl⟩
    simp only [X, S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rcases y with i | i <;> fin_cases i <;> decide
  have hcard : Nat.card X = 4 := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide
  refine ⟨X, hX_norm, fun g ↦ ?_, ?_, ?_⟩
  · rw [natCard_neighborSet_cayleySumGraph_of_sq_mem hX_norm (hsq ⟨g, sq g⟩), hcard]
  · intro hsf
    exact (isSquareFreeSubset_iff_forall_ne_sq.mp hsf) 1
      (by simp [X, S]) 1 (by simp)
  · intro hEq
    have ha1 : (QuaternionGroup.a 1 : QuaternionGroup 2) ∈
        {x : QuaternionGroup 2 | IsSquare x} :=
      hEq ▸ (by simp [X, S] : (QuaternionGroup.a 1 : QuaternionGroup 2) ∈ X)
    rcases isSquare_iff_exists_sq.mp ha1 with ⟨y, hy⟩
    rcases y with i | i <;> fin_cases i <;> exact absurd hy (by decide)

end QuaternionCounterexample

end Papers.arxiv_2505_03952
