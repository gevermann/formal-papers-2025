module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Adaricheva, A. Mata, S. Silberger, A.
   Zamojska-Dzienio, "Conjecture on Maximal Sublattices of Finite Semidistributive Lattices and
   Beyond", arXiv:2507.22682 (v3), https://arxiv.org/abs/2507.22682, DOI:
   https://doi.org/10.46298/dmtcs.16374. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22682.ConvexGeometryBasic
public import Papers.arxiv_2507_22682.GeneralObservations
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Tactic.FinCases

/-!
# Maximal Sublattices of Convex Geometries with Convex Dimension 2

Formalization of Section 6.1–6.2 (Theorem 6.1, Corollary 6.6, Lemma 6.7, Algorithm 6.8, and
Proposition 6.10) of `arXiv:2507.22682v3`:

1. Structural reduction to trivial chain intersection (`cgChainPt_eq_or_lt_mem_range`,
   `exists_two_atoms_closeds`, `exists_two_coatoms_closeds`,
   `isZeroOneSublattice_of_hasTrivialChainIntersection`, `two_le_natCard_of_convexDim_eq_two`) and
   repaired `IsBigCGComplement` (`bigCGThm_forward`, `bigCGThm_converse`, `bigCGThm`,
   `bigCGThm_of_convexDim_eq_two`).
2. Corollaries: `hyp4forCGcdim2`, `hyp2_for_cg_cdim2`, `hyp3_for_cg_cdim2`, `ques2_for_cg_cdim2`,
   `ordConnected_complSet_of_hyp4`, and `hyp4implieshyp3`.
3. Canonical 2-chain geometry (`permChains`, `permClosure`), Algorithm 6.8
   (`cdimTwoComplementsAlg`, `cdimTwoComplementsAlg_sound`, `mem_cdimTwoComplementsAlg_iff`,
   `nodup_cdimTwoComplementsAlg`), and computable two-phase `O(n)` execution (`ComplDesc`,
   `cdimTwoComplementsExec`, `cdimTwoComplementsExec_map_eval`,
   `cdimTwoComplementsExec_steps_le`, `prop_complexity`).

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_22682

open ClosureOperator

/-! ### 1. Structural Reduction and Repaired Theorem `BigCGThm` -/

section StructuralReduction

/-- Any closed set in both generating chains compares with every closed set of `c.Closeds`. -/
theorem cgChainPt_eq_or_lt_mem_range {X : Type*} {c : ClosureOperator (Set X)}
    {L : Fin 2 → LinearOrder X}
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    {A : c.Closeds}
    (hA : A ∈ Set.range (cgChain c L hL 0) ∩ Set.range (cgChain c L hL 1)) :
    ∀ B : c.Closeds, A ≤ B ∨ B ≤ A := fun B ↦
  ((isChain_range_cgChain c L hL 0).total hA.1 (Set.mem_range_self B)).elim
    (fun h0 ↦ ((isChain_range_cgChain c L hL 1).total hA.2 (Set.mem_range_self B)).elim
      (fun h1 ↦ Or.inl (eq_inf_cgChain hL 0 B ▸ le_inf h0 (otherIdx_zero ▸ h1)))
      fun h1 ↦ Or.inr ((le_cgChain c L hL 1 B).trans h1))
    fun h0 ↦ Or.inr ((le_cgChain c L hL 0 B).trans h0)

/-- By `obs0`, `complSet M` lies on one side of any element common to both chains. -/
theorem complSet_subset_of_mem_inter_range_cgChain {X : Type*} {c : ClosureOperator (Set X)}
    {L : Fin 2 → LinearOrder X}
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    {A : c.Closeds}
    (hA : A ∈ Set.range (cgChain c L hL 0) ∩ Set.range (cgChain c L hL 1))
    {M : Sublattice c.Closeds} (hM : IsMaximalSublattice M) :
    complSet M ⊆ Set.Iic A ∨ complSet M ⊆ Set.Ici A :=
  obs0 hM (cgChainPt_eq_or_lt_mem_range hL hA)

private theorem nonempty_of_two_le_natCard {X : Type*} (hcard : 2 ≤ Nat.card X) : Nonempty X :=
  by_contra fun h ↦ by
    have : IsEmpty X := not_nonempty_iff.mp h
    have : Nat.card X = 0 := Nat.card_of_isEmpty; omega

/-- When `2 ≤ Nat.card X` and `L` has trivial chain intersection, `c.Closeds` has at least two
distinct atoms `(a₀)` and `(a₁)`. -/
theorem exists_two_atoms_closeds {X : Type*} [Finite X] {c : ClosureOperator (Set X)}
    (L : Fin 2 → LinearOrder X)
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    (hcard : 2 ≤ Nat.card X) (htriv : HasTrivialChainIntersection L) :
    ∃ a₀ a₁ : c.Closeds, IsAtom a₀ ∧ IsAtom a₁ ∧ a₀ ≠ a₁ := by
  let _ : Nonempty X := nonempty_of_two_le_natCard hcard
  have minOf (i : Fin 2) : ∃ a : X, ∀ y : X, @LE.le X (L i).toLE a y := by
    let _ := L i
    obtain ⟨a, -, hmin⟩ := (Set.univ : Set X).toFinite.exists_minimal Set.univ_nonempty
    exact ⟨a, fun y ↦ (le_total a y).elim id (hmin (Set.mem_univ y))⟩
  obtain ⟨a₀, ha₀⟩ := minOf 0; obtain ⟨a₁, ha₁⟩ := minOf 1
  have hcoe {i : Fin 2} {a : X} (ha : ∀ y : X, @LE.le X (L i).toLE a y) :
      ((ptClosed c a : c.Closeds) : Set X) = {a} := by
    ext x; rw [coe_ptClosed, hL {a}]; simp only [Set.mem_iInter, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    exact ⟨fun hx ↦ let ⟨y, hy, hxy⟩ := hx i; @le_antisymm X (L i).toPartialOrder x a
      (hy ▸ hxy) (ha x), fun h k ↦ ⟨a, rfl, h ▸ @le_refl X (L k).toPreorder a⟩⟩
  have hbot : ((⊥ : c.Closeds) : Set X) = ∅ := by
    change c ∅ = ∅; rw [hL ∅]; ext x; simp
  have hatom {i : Fin 2} {a : X} (ha : ∀ y : X, @LE.le X (L i).toLE a y) :
      IsAtom (ptClosed c a) := by
    refine ⟨fun h ↦ Set.notMem_empty a (hbot ▸ h ▸ (ptClosed_le_iff c a _).mp le_rfl),
      fun B hB ↦ Subtype.ext ?_⟩
    rw [hbot]; ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hxB
    have hxa : x = a := by have := hB.le hxB; rwa [hcoe ha, Set.mem_singleton_iff] at this
    exact hB.ne (le_antisymm hB.le ((ptClosed_le_iff c a B).mpr (hxa ▸ hxB)))
  refine ⟨ptClosed c a₀, ptClosed c a₁, hatom ha₀, hatom ha₁, fun heq ↦ ?_⟩
  have ha01 : a₀ = a₁ := Set.singleton_eq_singleton_iff.mp (by rw [← hcoe ha₀, ← hcoe ha₁, heq])
  have hlow (i : Fin 2) {a : X} (ha : ∀ y : X, @LE.le X (L i).toLE a y) :
      ({a} : Set X) ∈ Set.linearOrderLowerSetFamily (L i) := by
    rintro x y rfl hyx; exact @le_antisymm X (L i).toPartialOrder y x hyx (ha y)
  rcases (hasTrivialChainIntersection_iff L).mp htriv {a₀} (hlow 0 ha₀) (ha01 ▸ hlow 1 ha₁) with
    hemp | huniv
  · exact Set.singleton_ne_empty a₀ hemp
  · have : Nat.card X = 1 := by rw [← Set.ncard_univ, ← huniv, Set.ncard_singleton]
    omega

/-- When `2 ≤ Nat.card X` and `L` has trivial chain intersection, `c.Closeds` has at least two
distinct coatoms `{b₀}ᶜ` and `{b₁}ᶜ`. -/
theorem exists_two_coatoms_closeds {X : Type*} [Finite X] {c : ClosureOperator (Set X)}
    (L : Fin 2 → LinearOrder X)
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    (hcard : 2 ≤ Nat.card X) (htriv : HasTrivialChainIntersection L) :
    ∃ c₀ c₁ : c.Closeds, IsCoatom c₀ ∧ IsCoatom c₁ ∧ c₀ ≠ c₁ := by
  let _ : Nonempty X := nonempty_of_two_le_natCard hcard
  have maxOf (i : Fin 2) : ∃ b : X, ∀ y : X, @LE.le X (L i).toLE y b := by
    let _ := L i
    obtain ⟨b, -, hmax⟩ := (Set.univ : Set X).toFinite.exists_maximal Set.univ_nonempty
    exact ⟨b, fun y ↦ (le_total y b).elim id (hmax (Set.mem_univ y))⟩
  obtain ⟨b₀, hb₀⟩ := maxOf 0; obtain ⟨b₁, hb₁⟩ := maxOf 1
  have hlow {i : Fin 2} {b : X} (hb : ∀ y : X, @LE.le X (L i).toLE y b) :
      ({b}ᶜ : Set X) ∈ Set.linearOrderLowerSetFamily (L i) := fun x y hx hyx hyeq ↦
    hx (@le_antisymm X (L i).toPartialOrder x b (hb x) (hyeq ▸ hyx))
  have hcl {i : Fin 2} {b : X} (hb : ∀ y : X, @LE.le X (L i).toLE y b) :
      c.IsClosed ({b}ᶜ : Set X) := c.mem_closedSetFamily_iff.mp
    (Set.mem_closedSetFamily_of_mem_linearOrderLowerSetFamily hL (hlow hb))
  have hcoatom {b : X} (hclb : c.IsClosed ({b}ᶜ : Set X)) :
      IsCoatom (⟨{b}ᶜ, hclb⟩ : c.Closeds) := by
    refine ⟨fun h ↦ (show b ∈ ({b}ᶜ : Set X) from
      (congrArg Subtype.val h ▸ Set.mem_univ b : b ∈ ((⟨{b}ᶜ, hclb⟩ : c.Closeds) : Set X))) rfl,
      fun B hB ↦ le_antisymm le_top fun x _ ↦ ?_⟩
    by_cases hxb : x = b
    · obtain ⟨y, hyB, hyC⟩ := Set.not_subset.mp hB.not_ge
      have hyb : y = b := by_contra fun hne' ↦ hyC hne'
      exact hxb ▸ hyb ▸ hyB
    · exact hB.le hxb
  refine ⟨⟨{b₀}ᶜ, hcl hb₀⟩, ⟨{b₁}ᶜ, hcl hb₁⟩, hcoatom (hcl hb₀), hcoatom (hcl hb₁), fun heq ↦ ?_⟩
  have hb01 : b₀ = b₁ := by
    have hset : ({b₀}ᶜ : Set X) = {b₁}ᶜ := congrArg Subtype.val heq
    by_contra hne'; have hmem : b₀ ∈ ({b₁}ᶜ : Set X) := hne'; rw [← hset] at hmem; exact hmem rfl
  rcases (hasTrivialChainIntersection_iff L).mp htriv ({b₀}ᶜ) (hlow hb₀) (hb01 ▸ hlow hb₁) with
    hemp | huniv
  · have : Nat.card X = 1 := by
      rw [← Set.ncard_univ, ← Set.compl_empty_iff.mp hemp, Set.ncard_singleton]
    omega
  · exact (huniv ▸ Set.mem_univ b₀ : b₀ ∈ ({b₀}ᶜ : Set X)) rfl

/-- Under `2 ≤ Nat.card X` and `HasTrivialChainIntersection L`, every maximal sublattice of
`c.Closeds` is a `(0,1)`-sublattice. -/
theorem isZeroOneSublattice_of_hasTrivialChainIntersection {X : Type*} [Finite X]
    {c : ClosureOperator (Set X)} {L : Fin 2 → LinearOrder X}
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    (hcard : 2 ≤ Nat.card X) (htriv : HasTrivialChainIntersection L)
    {M : Sublattice c.Closeds} (hM : IsMaximalSublattice M) : IsZeroOneSublattice M := by
  obtain ⟨a₀, a₁, ha₀, ha₁, hane⟩ := exists_two_atoms_closeds L hL hcard htriv
  obtain ⟨c₀, c₁, hc₀, hc₁, hcne⟩ := exists_two_coatoms_closeds L hL hcard htriv
  exact (isZeroOneSublattice_iff M).mpr ⟨obs1_bot hM ha₀ ha₁ hane, obs1_top hM hc₀ hc₁ hcne⟩

/-- A finite convex geometry of convex dimension `2` has at least two elements. -/
theorem two_le_natCard_of_convexDim_eq_two {X : Type*} [Finite X]
    {c : ClosureOperator (Set X)} (hc : c.IsConvexGeometry) (hdim : c.convexDim = 2) :
    2 ≤ Nat.card X := by
  by_contra! hlt
  have hss : Subsingleton X := Finite.card_le_one_iff_subsingleton.mp (by omega)
  have hchain : IsChain (· ⊆ ·) c.closedSetFamily := fun A _ B _ _ ↦
    A.eq_empty_or_nonempty.elim (fun h ↦ Or.inl (h ▸ Set.empty_subset B)) fun ⟨x, hx⟩ ↦
      Or.inr ((Set.eq_univ_iff_forall.mpr fun y ↦ (Subsingleton.elim y x).symm ▸ hx) ▸
        Set.subset_univ B)
  have hle1 : c.convexDim ≤ 1 := hc.convexDim_le_iff.mpr (Set.hasConvexDimAtMost_one_iff.mpr
    ⟨(c.isConvexGeometry_iff_isConvexGeometryFamily).mp hc, hchain⟩)
  omega

/-- Repaired classification predicate (`Theorem 6.1` / `BigCGThm`) for complements of maximal
sublattices of a 2-chain convex geometry `c` generated by chains `L 0` and `L 1`. -/
def IsBigCGComplement {X : Type*} (c : ClosureOperator (Set X)) (L : Fin 2 → LinearOrder X)
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    (C : Set c.Closeds) : Prop :=
  (∃ (j : X) (i : Fin 2) (x : X), cgChainPt c L hL i j ⋖ cgChainPt c L hL i x ∧
    cgChainPt c L hL (otherIdx i) x < cgChainPt c L hL (otherIdx i) j ∧
    C = Set.Icc (ptClosed c j) (cgChainPt c L hL i j)) ∨
  (∃ (j : X) (i : Fin 2) (x : X), cgChainPt c L hL i j ⋖ cgChainPt c L hL i x ∧
    cgChainPt c L hL (otherIdx i) j ⋖ cgChainPt c L hL (otherIdx i) x ∧
    ptClosed c j = cgChainPt c L hL (otherIdx i) j ∧
    C = Set.Icc (ptClosed c j) (cgChainPt c L hL i j)) ∨
  (∃ (j x : X), cgChainPt c L hL 0 j ⋖ cgChainPt c L hL 0 x ∧
    cgChainPt c L hL 1 j ⋖ cgChainPt c L hL 1 x ∧
    ptClosed c j ≠ cgChainPt c L hL 0 j ∧ ptClosed c j ≠ cgChainPt c L hL 1 j ∧
    C = Set.Icc (ptClosed c j) (cgChainPt c L hL 0 j) ∪
      Set.Icc (ptClosed c j) (cgChainPt c L hL 1 j))

/-- Definitional equality for `IsBigCGComplement`. -/
theorem isBigCGComplement_def {X : Type*} (c : ClosureOperator (Set X))
    (L : Fin 2 → LinearOrder X)
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    (C : Set c.Closeds) :
    IsBigCGComplement c L hL C =
      ((∃ (j : X) (i : Fin 2) (x : X), cgChainPt c L hL i j ⋖ cgChainPt c L hL i x ∧
        cgChainPt c L hL (otherIdx i) x < cgChainPt c L hL (otherIdx i) j ∧
        C = Set.Icc (ptClosed c j) (cgChainPt c L hL i j)) ∨
      (∃ (j : X) (i : Fin 2) (x : X), cgChainPt c L hL i j ⋖ cgChainPt c L hL i x ∧
        cgChainPt c L hL (otherIdx i) j ⋖ cgChainPt c L hL (otherIdx i) x ∧
        ptClosed c j = cgChainPt c L hL (otherIdx i) j ∧
        C = Set.Icc (ptClosed c j) (cgChainPt c L hL i j)) ∨
      (∃ (j x : X), cgChainPt c L hL 0 j ⋖ cgChainPt c L hL 0 x ∧
        cgChainPt c L hL 1 j ⋖ cgChainPt c L hL 1 x ∧
        ptClosed c j ≠ cgChainPt c L hL 0 j ∧ ptClosed c j ≠ cgChainPt c L hL 1 j ∧
        C = Set.Icc (ptClosed c j) (cgChainPt c L hL 0 j) ∪
          Set.Icc (ptClosed c j) (cgChainPt c L hL 1 j))) := by rfl

/-- Characterization of `IsBigCGComplement`. -/
@[simp] theorem isBigCGComplement_iff {X : Type*} (c : ClosureOperator (Set X))
    (L : Fin 2 → LinearOrder X)
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    (C : Set c.Closeds) :
    IsBigCGComplement c L hL C ↔
      (∃ (j : X) (i : Fin 2) (x : X), cgChainPt c L hL i j ⋖ cgChainPt c L hL i x ∧
        cgChainPt c L hL (otherIdx i) x < cgChainPt c L hL (otherIdx i) j ∧
        C = Set.Icc (ptClosed c j) (cgChainPt c L hL i j)) ∨
      (∃ (j : X) (i : Fin 2) (x : X), cgChainPt c L hL i j ⋖ cgChainPt c L hL i x ∧
        cgChainPt c L hL (otherIdx i) j ⋖ cgChainPt c L hL (otherIdx i) x ∧
        ptClosed c j = cgChainPt c L hL (otherIdx i) j ∧
        C = Set.Icc (ptClosed c j) (cgChainPt c L hL i j)) ∨
      (∃ (j x : X), cgChainPt c L hL 0 j ⋖ cgChainPt c L hL 0 x ∧
        cgChainPt c L hL 1 j ⋖ cgChainPt c L hL 1 x ∧
        ptClosed c j ≠ cgChainPt c L hL 0 j ∧ ptClosed c j ≠ cgChainPt c L hL 1 j ∧
        C = Set.Icc (ptClosed c j) (cgChainPt c L hL 0 j) ∪
          Set.Icc (ptClosed c j) (cgChainPt c L hL 1 j)) := by rfl

private theorem exists_covBy_cgChainPt_of_ne_top {X : Type*} [Finite X]
    {c : ClosureOperator (Set X)} {L : Fin 2 → LinearOrder X}
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    (i : Fin 2) (j : X) (hne : cgChainPt c L hL i j ≠ ⊤) :
    ∃ x : X, cgChainPt c L hL i j ⋖ cgChainPt c L hL i x := by
  let _ := L i
  have hS : {y : X | @LT.lt X (L i).toLT j y}.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; apply hne; apply Subtype.ext
    rw [coe_top_closeds, Set.top_eq_univ, coe_cgChainPt]; ext y
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact @le_of_not_gt X (L i) y j fun hlt ↦
      (Set.mem_empty_iff_false y).mp (hemp ▸ (hlt : y ∈ {z : X | @LT.lt X (L i).toLT j z}))
  obtain ⟨x, hx, hxmin⟩ := (Set.toFinite {y : X | @LT.lt X (L i).toLT j y}).exists_minimal hS
  exact ⟨x, (cgChainPt_covBy_iff c L hL i j x).mpr ⟨hx, fun z h1 h2 ↦
    not_lt_of_ge (hxmin h1 h2.le) h2⟩⟩

/-- When `C₀(j) ⋖ C₀(x)` and `C₁(j) ⋖ C₁(x)`, `(j) ⋖ (x)` in `c.Closeds`. -/
theorem ptClosed_covBy_ptClosed_of_covBy {X : Type*} [Finite X]
    {c : ClosureOperator (Set X)} (hc : c.IsConvexGeometry) {L : Fin 2 → LinearOrder X}
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    {j x : X} (hc0 : cgChainPt c L hL 0 j ⋖ cgChainPt c L hL 0 x)
    (hc1 : cgChainPt c L hL 1 j ⋖ cgChainPt c L hL 1 x) :
    ptClosed c j ⋖ ptClosed c x := by
  have hinf_cov (k : Fin 2) : cgChainPt c L hL k j ⊓ ptClosed c x ⋖ ptClosed c x := by
    have hk : cgChainPt c L hL k j ⋖ cgChainPt c L hL k x := by fin_cases k <;> assumption
    have htop := inf_of_le_right (ptClosed_le_cgChainPt c L hL k x)
    refine (Lattice.isLowerModularLattice_iff_inf_covBy_or_eq.mp hc.isLowerModularLattice_closeds
      _ _ (ptClosed c x) hk).elim (fun heq ↦ absurd ?_ (not_mem_cgChainPt_of_covBy c L hL hk))
      fun hcov ↦ by rwa [htop] at hcov
    exact (ptClosed_le_iff c x _).mp ((htop ▸ heq).symm ▸ inf_le_left)
  have hcov_eq (k : Fin 2) := (supIrred_ptClosed hc x).eq_uniqueCover_of_covBy (hinf_cov k)
  have hjx : ptClosed c j ≤ ptClosed c x := ptClosed_eq_inf_cgChainPt hL 0 x ▸
    le_inf ((ptClosed_le_cgChainPt c L hL 0 j).trans hc0.le)
      (otherIdx_zero ▸ ((ptClosed_le_cgChainPt c L hL 1 j).trans hc1.le))
  have hu : (supIrred_ptClosed hc x).uniqueCover = ptClosed c j :=
    Set.mem_singleton_iff.mp ((jiintersection hL j).2 ▸
      ⟨⟨(hcov_eq 0).symm ▸ le_inf (ptClosed_le_cgChainPt c L hL 0 j) hjx,
        (hcov_eq 0).symm ▸ inf_le_left⟩,
       ⟨(hcov_eq 1).symm ▸ le_inf (ptClosed_le_cgChainPt c L hL 1 j) hjx,
        (hcov_eq 1).symm ▸ inf_le_left⟩⟩)
  exact hu ▸ (supIrred_ptClosed hc x).uniqueCover_covBy

/-- When `C₀(j) ⋖ C₀(x)` and `C₁(j) ⋖ C₁(x)`, `(j) = C_i(j) ↔ (x) = C_i(x)`. -/
theorem ptClosed_eq_cgChainPt_iff_succ {X : Type*} [Finite X]
    {c : ClosureOperator (Set X)} (hc : c.IsConvexGeometry) {L : Fin 2 → LinearOrder X}
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    {j x : X} (i : Fin 2) (hc0 : cgChainPt c L hL 0 j ⋖ cgChainPt c L hL 0 x)
    (hc1 : cgChainPt c L hL 1 j ⋖ cgChainPt c L hL 1 x) :
    ptClosed c j = cgChainPt c L hL i j ↔ ptClosed c x = cgChainPt c L hL i x := by
  have hjx := ptClosed_covBy_ptClosed_of_covBy hc hL hc0 hc1
  have hci : cgChainPt c L hL i j ⋖ cgChainPt c L hL i x := by fin_cases i <;> assumption
  exact ⟨fun h ↦ ((h ▸ hci).eq_or_eq hjx.le (ptClosed_le_cgChainPt c L hL i x)).resolve_left
      hjx.ne.symm,
    fun h ↦ ((hjx.eq_or_eq (ptClosed_le_cgChainPt c L hL i j) (h ▸ hci).lt.le).resolve_right
      (h ▸ hci).lt.ne).symm⟩

private theorem complSet_eq_of_isMaximalSublattice {X : Type*} {c : ClosureOperator (Set X)}
    {M : Sublattice c.Closeds} (hM : IsMaximalSublattice M) {C : Set c.Closeds}
    (hCsub : C ⊆ complSet M) {hsub : IsSublattice Cᶜ}
    (hS : IsMaximalSublattice (Sublattice.ofIsSublattice Cᶜ hsub)) : complSet M = C := by
  have hMS : M ≤ Sublattice.ofIsSublattice Cᶜ hsub :=
    fun z hzM hzC ↦ (mem_complSet_iff M z).mp (hCsub hzC) hzM
  rw [complSet_def, (isMaximalSublattice_iff_forall_eq M).mp hM |>.2 _ hS.ne_top hMS]
  exact compl_compl C

private theorem complSet_ofIsSublattice_compl {L : Type*} [Lattice L] (C : Set L)
    (h : IsSublattice Cᶜ) : complSet (Sublattice.ofIsSublattice Cᶜ h) = C := by
  rw [complSet_def]; exact compl_compl C

/-- Forward direction of `BigCGThm`: assuming `2 ≤ Nat.card X` and trivial chain intersection,
every maximal sublattice of `c.Closeds` has a complement satisfying `IsBigCGComplement`. -/
theorem bigCGThm_forward {X : Type*} [Finite X] {c : ClosureOperator (Set X)}
    (hc : c.IsConvexGeometry) (L : Fin 2 → LinearOrder X)
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    (hcard : 2 ≤ Nat.card X) (htriv : HasTrivialChainIntersection L)
    {M : Sublattice c.Closeds} (hM : IsMaximalSublattice M) :
    IsBigCGComplement c L hL (complSet M) := by
  have h01 := isZeroOneSublattice_of_hasTrivialChainIntersection hL hcard htriv hM
  obtain ⟨u₀, hu₀min⟩ := Set.toFinite (complSet M) |>.exists_minimal hM.complSet_nonempty
  obtain ⟨u, hu, humax⟩ := Set.toFinite {v : c.Closeds | SupIrred v ∧ v ∈ complSet M}
    |>.exists_maximal ⟨u₀, supIrred_of_minimal_complSet h01 hu₀min, hu₀min.1⟩
  obtain ⟨j, rfl⟩ := exists_eq_ptClosed_of_supIrred c hu.1
  have hjmax : Maximal (fun v : c.Closeds ↦ SupIrred v ∧ v ∈ complSet M) (ptClosed c j) :=
    ⟨hu, humax⟩
  by_cases htop : ∃ i : Fin 2, cgChainPt c L hL (otherIdx i) j = ⊤
  · obtain ⟨i, hti⟩ := htop
    have hni : cgChainPt c L hL i j ≠ ⊤ := fun h ↦ (mem_complSet_iff M _).mp hu.2 <|
      ((ptClosed_eq_inf_cgChainPt hL i j).trans (by rw [h, hti, top_inf_eq])) ▸
        ((isZeroOneSublattice_iff M).mp h01).2
    have hji : ptClosed c j = cgChainPt c L hL i j :=
      (jiCi_eq_top hL hti).1.trans (by rw [otherIdx_otherIdx])
    obtain ⟨x, hcov⟩ := exists_covBy_cgChainPt_of_ne_top hL i j hni
    have hlt : cgChainPt c L hL (otherIdx i) x < cgChainPt c L hL (otherIdx i) j := hti ▸
      lt_top_iff_ne_top.mpr fun h ↦ hcov.lt.ne
        ((congrArg (cgChainPt c L hL i) ((cgChainPt_inj c L hL).mp (h.trans hti.symm))).symm)
    have hsub : Set.Icc (ptClosed c j) (cgChainPt c L hL i j) ⊆ complSet M :=
      fun _ hz ↦ (le_antisymm (hji ▸ hz.2) hz.1) ▸ hu.2
    exact Or.inl ⟨j, i, x, hcov, hlt, complSet_eq_of_isMaximalSublattice hM hsub
      (theyarecomps_2 hL (x_seq := fun _ ↦ x) hcov (hti ▸ Set.mem_univ x))⟩
  · push Not at htop
    have hnt (k : Fin 2) : cgChainPt c L hL k j ≠ ⊤ := otherIdx_otherIdx k ▸ htop (otherIdx k)
    obtain ⟨x₀, hc0⟩ := exists_covBy_cgChainPt_of_ne_top hL 0 j (hnt 0)
    obtain ⟨x₁, hc1⟩ := exists_covBy_cgChainPt_of_ne_top hL 1 j (hnt 1)
    by_cases hxne : x₀ ≠ x₁
    · let x_seq : Fin 2 → X := ![x₀, x₁]
      have hcov_all : ∀ k : Fin 2, cgChainPt c L hL k j ⋖ cgChainPt c L hL k (x_seq k) :=
        fun k ↦ by fin_cases k <;> assumption
      obtain ⟨i, hlt, hsub, _, hmaxS⟩ := maxji3 hL hc M hjmax hxne hcov_all
      exact Or.inl ⟨j, i, x_seq i, hcov_all i, hlt,
        complSet_eq_of_isMaximalSublattice hM hsub hmaxS⟩
    · push Not at hxne; subst hxne
      have hsub := maxji1 hL hc M hjmax ⟨x₀, fun k ↦ by fin_cases k <;> assumption⟩
      by_cases h0 : ptClosed c j = cgChainPt c L hL 0 j
      · obtain ⟨-, -, hmaxS⟩ := theyarecomps_1b hL hc htriv hc0 hc1
          ((ptClosed_eq_cgChainPt_iff_succ hc hL 0 hc0 hc1).mp h0)
        have hsub0 : Set.Icc (ptClosed c j) (cgChainPt c L hL (otherIdx 0) j) ⊆ complSet M := by
          rw [otherIdx_zero]; exact Set.subset_union_right.trans hsub
        have hC := complSet_eq_of_isMaximalSublattice hM hsub0 hmaxS
        exact Or.inr (Or.inl ⟨j, 1, x₀, hc1, otherIdx_one ▸ hc0, otherIdx_one ▸ h0,
          otherIdx_zero ▸ hC⟩)
      · by_cases h1 : ptClosed c j = cgChainPt c L hL 1 j
        · obtain ⟨-, -, hmaxS⟩ := theyarecomps_1b hL hc htriv hc0 hc1
            ((ptClosed_eq_cgChainPt_iff_succ hc hL 1 hc0 hc1).mp h1)
          have hsub1 : Set.Icc (ptClosed c j) (cgChainPt c L hL (otherIdx 1) j) ⊆ complSet M := by
            rw [otherIdx_one]; exact Set.subset_union_left.trans hsub
          have hC := complSet_eq_of_isMaximalSublattice hM hsub1 hmaxS
          exact Or.inr (Or.inl ⟨j, 0, x₀, hc0, otherIdx_zero ▸ hc1, otherIdx_zero ▸ h1,
            otherIdx_one ▸ hC⟩)
        · obtain ⟨-, -, hmaxS⟩ := theyarecomps_1a hL hc hc0 hc1
            (mt (ptClosed_eq_cgChainPt_iff_succ hc hL 0 hc0 hc1).mpr h0)
            (mt (ptClosed_eq_cgChainPt_iff_succ hc hL 1 hc0 hc1).mpr h1)
          exact Or.inr (Or.inr ⟨j, x₀, hc0, hc1, h0, h1,
            complSet_eq_of_isMaximalSublattice hM hsub hmaxS⟩)

/-- Converse of `BigCGThm`: under trivial chain intersection, every set `C` satisfying
`IsBigCGComplement` is the complement of a maximal sublattice of `c.Closeds`. -/
theorem bigCGThm_converse {X : Type*} [Finite X] {c : ClosureOperator (Set X)}
    (hc : c.IsConvexGeometry) (L : Fin 2 → LinearOrder X)
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    (htriv : HasTrivialChainIntersection L) {C : Set c.Closeds}
    (hC : IsBigCGComplement c L hL C) :
    ∃ M : Sublattice c.Closeds, IsMaximalSublattice M ∧ complSet M = C := by
  rcases hC with ⟨j, i, x, hc_i, hlt, rfl⟩ | ⟨j, i, x, hc_i, hc_i', hji', rfl⟩ |
    ⟨j, x, hc0, hc1, h0, h1, rfl⟩
  · have hmem : x ∈ (cgChainPt c L hL (otherIdx i) j : Set X) :=
      (mem_cgChainPt_iff c L hL (otherIdx i) j x).mpr
        ((cgChainPt_le_cgChainPt_iff c L hL (otherIdx i) x j).mp hlt.le)
    exact ⟨_, theyarecomps_2 hL (x_seq := fun _ ↦ x) hc_i hmem,
      complSet_ofIsSublattice_compl _ _⟩
  · have hc0 : cgChainPt c L hL 0 j ⋖ cgChainPt c L hL 0 x := by
      fin_cases i <;> [exact hc_i; exact otherIdx_one ▸ hc_i']
    have hc1 : cgChainPt c L hL 1 j ⋖ cgChainPt c L hL 1 x := by
      fin_cases i <;> [exact otherIdx_zero ▸ hc_i'; exact hc_i]
    obtain ⟨-, -, hmaxS⟩ := theyarecomps_1b hL hc htriv hc0 hc1
      ((ptClosed_eq_cgChainPt_iff_succ hc hL (otherIdx i) hc0 hc1).mp hji')
    exact ⟨_, hmaxS, by rw [complSet_ofIsSublattice_compl, otherIdx_otherIdx]⟩
  · obtain ⟨-, -, hmaxS⟩ := theyarecomps_1a hL hc hc0 hc1
      (mt (ptClosed_eq_cgChainPt_iff_succ hc hL 0 hc0 hc1).mpr h0)
      (mt (ptClosed_eq_cgChainPt_iff_succ hc hL 1 hc0 hc1).mpr h1)
    exact ⟨_, hmaxS, complSet_ofIsSublattice_compl _ _⟩

/-- **Theorem 6.1 (`BigCGThm`, repaired)**: for a 2-chain finite convex geometry with
`2 ≤ Nat.card X` and trivial chain intersection, `C` is the complement of a maximal sublattice iff
`IsBigCGComplement c L hL C`. -/
theorem bigCGThm {X : Type*} [Finite X] {c : ClosureOperator (Set X)}
    (hc : c.IsConvexGeometry) (L : Fin 2 → LinearOrder X)
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    (hcard : 2 ≤ Nat.card X) (htriv : HasTrivialChainIntersection L)
    (C : Set c.Closeds) :
    (∃ M : Sublattice c.Closeds, IsMaximalSublattice M ∧ complSet M = C) ↔
      IsBigCGComplement c L hL C :=
  ⟨fun ⟨_, hM, hMC⟩ ↦ hMC ▸ bigCGThm_forward hc L hL hcard htriv hM,
   bigCGThm_converse hc L hL htriv⟩

/-- Form of `BigCGThm` assuming `c.convexDim = 2` directly. -/
theorem bigCGThm_of_convexDim_eq_two {X : Type*} [Finite X] {c : ClosureOperator (Set X)}
    (hc : c.IsConvexGeometry) (hdim : c.convexDim = 2) (L : Fin 2 → LinearOrder X)
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    (htriv : HasTrivialChainIntersection L) (C : Set c.Closeds) :
    (∃ M : Sublattice c.Closeds, IsMaximalSublattice M ∧ complSet M = C) ↔
      IsBigCGComplement c L hL C :=
  bigCGThm hc L hL (two_le_natCard_of_convexDim_eq_two hc hdim) htriv C

/-- Note after `BigCGThm` (`\label{BigCGThm}`, lines 927–929): in cases `(1)` and `(2)` of
`IsBigCGComplement`, `C_i(j) = M_i(j)`, and in case `(3)` both `C_0(j) = M_0(j)` and
`C_1(j) = M_1(j)`. -/
theorem bigCGThm_cgMeetIrred {X : Type*} [Finite X] {c : ClosureOperator (Set X)}
    (hc : c.IsConvexGeometry) (L : Fin 2 → LinearOrder X)
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    {C : Set c.Closeds} (hC : IsBigCGComplement c L hL C) :
    (∃ (j : X) (i : Fin 2) (x : X), cgChainPt c L hL i j ⋖ cgChainPt c L hL i x ∧
      cgChainPt c L hL (otherIdx i) x < cgChainPt c L hL (otherIdx i) j ∧
      C = Set.Icc (ptClosed c j) (cgChainPt c L hL i j) ∧
      cgChainPt c L hL i j = cgMeetIrred c L i j) ∨
    (∃ (j : X) (i : Fin 2) (x : X), cgChainPt c L hL i j ⋖ cgChainPt c L hL i x ∧
      cgChainPt c L hL (otherIdx i) j ⋖ cgChainPt c L hL (otherIdx i) x ∧
      ptClosed c j = cgChainPt c L hL (otherIdx i) j ∧
      C = Set.Icc (ptClosed c j) (cgChainPt c L hL i j) ∧
      cgChainPt c L hL i j = cgMeetIrred c L i j) ∨
    (∃ (j x : X), cgChainPt c L hL 0 j ⋖ cgChainPt c L hL 0 x ∧
      cgChainPt c L hL 1 j ⋖ cgChainPt c L hL 1 x ∧
      ptClosed c j ≠ cgChainPt c L hL 0 j ∧ ptClosed c j ≠ cgChainPt c L hL 1 j ∧
      C = Set.Icc (ptClosed c j) (cgChainPt c L hL 0 j) ∪
        Set.Icc (ptClosed c j) (cgChainPt c L hL 1 j) ∧
      cgChainPt c L hL 0 j = cgMeetIrred c L 0 j ∧
      cgChainPt c L hL 1 j = cgMeetIrred c L 1 j) := by
  rcases hC with ⟨j, i, x, hc_i, hlt, rfl⟩ | ⟨j, i, x, hc_i, hc_i', hji', rfl⟩ |
    ⟨j, x, hc0, hc1, h0, h1, rfl⟩
  · have hmem : x ∈ (cgChainPt c L hL (otherIdx i) j : Set X) :=
      (mem_cgChainPt_iff c L hL (otherIdx i) j x).mpr
        ((cgChainPt_le_cgChainPt_iff c L hL (otherIdx i) x j).mp hlt.le)
    exact Or.inl ⟨j, i, x, hc_i, hlt, rfl, C_eq_M_of_mem hL hc_i hmem⟩
  · have hc0 : cgChainPt c L hL 0 j ⋖ cgChainPt c L hL 0 x := by
      fin_cases i <;> [exact hc_i; exact otherIdx_one ▸ hc_i']
    have hc1 : cgChainPt c L hL 1 j ⋖ cgChainPt c L hL 1 x := by
      fin_cases i <;> [exact otherIdx_zero ▸ hc_i'; exact hc_i]
    have hxi' := (ptClosed_eq_cgChainPt_iff_succ hc hL (otherIdx i) hc0 hc1).mp hji'
    have hM := theyarecomps_1b_cgMeetIrred hL hc hc0 hc1 hxi'
    rw [otherIdx_otherIdx] at hM
    exact Or.inr (Or.inl ⟨j, i, x, hc_i, hc_i', hji', rfl, hM⟩)
  · obtain ⟨hM0, hM1⟩ := theyarecomps_1a_cgMeetIrred hL hc hc0 hc1
      (mt (ptClosed_eq_cgChainPt_iff_succ hc hL 0 hc0 hc1).mpr h0)
      (mt (ptClosed_eq_cgChainPt_iff_succ hc hL 1 hc0 hc1).mpr h1)
    exact Or.inr (Or.inr ⟨j, x, hc0, hc1, h0, h1, rfl, hM0, hM1⟩)

private lemma cgChainPt_le_of_ptClosed_le_of_mem_range {X : Type*} {c : ClosureOperator (Set X)}
    {L : Fin 2 → LinearOrder X}
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    {j : X} {i : Fin 2} {m : c.Closeds} (hj : ptClosed c j ≤ m)
    (hm : m ∈ Set.range (cgChain c L hL i)) : cgChainPt c L hL i j ≤ m := by
  obtain ⟨A, rfl⟩ := hm; rw [← cgChain_idempotent c L hL i A, cgChainPt_def]
  exact cgChain_mono c L hL i hj

/-- Remark after `BigCGThm` (line 932): a singleton complement `{(j)}` of a doubly irreducible
closed set falls into Case `(1)` of `IsBigCGComplement` unless `(j), (j)_*, (j)^* ∈ C_0 ∩ C_1`,
in which case all three lie in `C_0 ∩ C_1` and `{(j)}` falls into Case `(2)`. -/
theorem doublyIrred_singleton_bigCGComplement {X : Type*} [Finite X]
    {c : ClosureOperator (Set X)} (hc : c.IsConvexGeometry) (L : Fin 2 → LinearOrder X)
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    {j : X} (hm : InfIrred (ptClosed c j)) :
    (¬ (ptClosed c j ∈ Set.range (cgChain c L hL 0) ∧
          ptClosed c j ∈ Set.range (cgChain c L hL 1)) ∧
        ∃ (i : Fin 2) (x : X), cgChainPt c L hL i j ⋖ cgChainPt c L hL i x ∧
          cgChainPt c L hL (otherIdx i) x < cgChainPt c L hL (otherIdx i) j ∧
          ({ptClosed c j} : Set c.Closeds) = Set.Icc (ptClosed c j) (cgChainPt c L hL i j)) ∨
      (ptClosed c j ∈ Set.range (cgChain c L hL 0) ∩ Set.range (cgChain c L hL 1) ∧
        (supIrred_ptClosed hc j).uniqueCover ∈
          Set.range (cgChain c L hL 0) ∩ Set.range (cgChain c L hL 1) ∧
        hm.uniqueCover ∈ Set.range (cgChain c L hL 0) ∩ Set.range (cgChain c L hL 1) ∧
        ∃ (i : Fin 2) (x : X), cgChainPt c L hL i j ⋖ cgChainPt c L hL i x ∧
          cgChainPt c L hL (otherIdx i) j ⋖ cgChainPt c L hL (otherIdx i) x ∧
          ptClosed c j = cgChainPt c L hL (otherIdx i) j ∧
          ({ptClosed c j} : Set c.Closeds) = Set.Icc (ptClosed c j) (cgChainPt c L hL i j)) := by
  by_cases hboth : ptClosed c j ∈ Set.range (cgChain c L hL 0) ∧
      ptClosed c j ∈ Set.range (cgChain c L hL 1)
  · have hpt_eq (k : Fin 2) : ptClosed c j = cgChainPt c L hL k j := by
      have hk : ptClosed c j ∈ Set.range (cgChain c L hL k) := by
        fin_cases k <;> [exact hboth.1; exact hboth.2]
      exact le_antisymm (ptClosed_le_cgChainPt c L hL k j)
        (cgChainPt_le_of_ptClosed_le_of_mem_range hL le_rfl hk)
    obtain ⟨x₀, hc0⟩ := exists_covBy_cgChainPt_of_ne_top hL 0 j (hpt_eq 0 ▸ hm.ne_top)
    obtain ⟨x₁, hc1⟩ := exists_covBy_cgChainPt_of_ne_top hL 1 j (hpt_eq 1 ▸ hm.ne_top)
    have huc0 : cgChainPt c L hL 0 x₀ = hm.uniqueCover :=
      hm.eq_uniqueCover_of_covBy (hpt_eq 0 ▸ hc0)
    have huc1 : cgChainPt c L hL 1 x₁ = hm.uniqueCover :=
      hm.eq_uniqueCover_of_covBy (hpt_eq 1 ▸ hc1)
    have hx_eq : x₀ = x₁ := by
      have hx0_mem : x₀ ∈ (cgChainPt c L hL 1 x₁ : Set X) := by
        rw [huc1, ← huc0]
        exact (coe_cgChainPt_of_covBy c L hL hc0).symm ▸ Set.mem_insert _ _
      rw [coe_cgChainPt_of_covBy c L hL hc1, Set.mem_insert_iff] at hx0_mem
      refine hx0_mem.resolve_right fun hmem ↦ ?_
      rw [← hpt_eq 1, hpt_eq 0] at hmem
      exact not_mem_cgChainPt_of_covBy c L hL hc0 hmem
    subst hx_eq
    have huc_mem : hm.uniqueCover ∈ Set.range (cgChain c L hL 0) ∩ Set.range (cgChain c L hL 1) :=
      ⟨huc0 ▸ cgChainPt_mem_range c L hL 0 x₀, huc1 ▸ cgChainPt_mem_range c L hL 1 x₀⟩
    have hj_sup := supIrred_ptClosed hc j
    have hj_low : ∀ k : Fin 2,
        (hj_sup.uniqueCover : Set X) ∈ Set.linearOrderLowerSetFamily (L k) := by
      obtain ⟨y, hy_not, -, hy_eq⟩ := hc.exists_insert_eq_of_covBy hj_sup.uniqueCover_covBy
      have hyj : y = j := by
        by_contra hne
        have hj_in : j ∈ (ptClosed c j : Set X) := (ptClosed_le_iff c j _).mp le_rfl
        rw [hy_eq, Set.mem_insert_iff] at hj_in
        exact hj_sup.uniqueCover_covBy.lt.not_ge
          ((ptClosed_le_iff c j _).mpr (hj_in.resolve_left (Ne.symm hne)))
      rw [hyj] at hy_not hy_eq
      intro k a b ha hba
      have ha_pt : a ∈ (ptClosed c j : Set X) := hj_sup.uniqueCover_covBy.le ha
      have ha_ne : a ≠ j := fun h ↦ hy_not (h ▸ ha)
      have ha_lt : @LT.lt X (L k).toLT a j := @lt_of_le_of_ne X (L k).toPartialOrder a j
        ((mem_cgChainPt_iff c L hL k j a).mp (hpt_eq k ▸ ha_pt)) ha_ne
      have hb_lt : @LT.lt X (L k).toLT b j := @lt_of_le_of_lt X (L k).toPreorder b a j hba ha_lt
      have hb_pt : b ∈ (ptClosed c j : Set X) :=
        hpt_eq k ▸ (mem_cgChainPt_iff c L hL k j b).mpr (@le_of_lt X (L k).toPreorder b j hb_lt)
      rw [hy_eq, Set.mem_insert_iff] at hb_pt
      exact hb_pt.resolve_left (@ne_of_lt X (L k).toPreorder b j hb_lt)
    have hlow_mem : hj_sup.uniqueCover ∈
        Set.range (cgChain c L hL 0) ∩ Set.range (cgChain c L hL 1) :=
      ⟨⟨hj_sup.uniqueCover, cgChain_eq_self_of_mem c L hL (hj_low 0)⟩,
       ⟨hj_sup.uniqueCover, cgChain_eq_self_of_mem c L hL (hj_low 1)⟩⟩
    exact Or.inr ⟨hboth, hlow_mem, huc_mem, 0, x₀, hc0, otherIdx_zero ▸ hc1,
      otherIdx_zero ▸ hpt_eq 1, by rw [← hpt_eq 0, Set.Icc_self]⟩
  · obtain ⟨i, hi⟩ := infIrred_mem_range_cgChain c L hL hm
    have hpt_i : ptClosed c j = cgChainPt c L hL i j :=
      le_antisymm (ptClosed_le_cgChainPt c L hL i j)
        (cgChainPt_le_of_ptClosed_le_of_mem_range hL le_rfl hi)
    have hpt_not : ptClosed c j ∉ Set.range (cgChain c L hL (otherIdx i)) := by
      intro hi'; apply hboth
      fin_cases i
      · exact ⟨hi, otherIdx_zero ▸ hi'⟩
      · exact ⟨otherIdx_one ▸ hi', hi⟩
    have hlt_other : ptClosed c j < cgChainPt c L hL (otherIdx i) j :=
      lt_of_le_of_ne (ptClosed_le_cgChainPt c L hL (otherIdx i) j) fun heq ↦
        hpt_not (heq ▸ cgChainPt_mem_range c L hL (otherIdx i) j)
    obtain ⟨x, hc_i⟩ := exists_covBy_cgChainPt_of_ne_top hL i j (hpt_i ▸ hm.ne_top)
    have huc : hm.uniqueCover = cgChainPt c L hL i x :=
      (hm.eq_uniqueCover_of_covBy (hpt_i ▸ hc_i)).symm
    have hle_other : cgChainPt c L hL i x ≤ cgChainPt c L hL (otherIdx i) j :=
      huc ▸ hm.lt_iff_uniqueCover_le.mp hlt_other
    have hx_mem : x ∈ (cgChainPt c L hL (otherIdx i) j : Set X) :=
      hle_other (mem_cgChainPt_iff c L hL i x x |>.mpr (@le_refl X (L i).toPreorder x))
    have hne : x ≠ j := fun h ↦ not_mem_cgChainPt_of_covBy c L hL hc_i
      (h ▸ (mem_cgChainPt_iff c L hL i j j |>.mpr (@le_refl X (L i).toPreorder j)))
    have hlt : cgChainPt c L hL (otherIdx i) x < cgChainPt c L hL (otherIdx i) j :=
      lt_of_le_of_ne ((cgChainPt_le_cgChainPt_iff c L hL (otherIdx i) x j).mpr
        ((mem_cgChainPt_iff c L hL (otherIdx i) j x).mp hx_mem))
        fun h ↦ hne ((cgChainPt_inj c L hL).mp h)
    exact Or.inl ⟨hboth, i, x, hc_i, hlt, by rw [← hpt_i, Set.Icc_self]⟩

/-- A singleton complement `{(j)}` of a doubly irreducible closed set always satisfies
`IsBigCGComplement`. -/
theorem isBigCGComplement_singleton_of_infIrred {X : Type*} [Finite X]
    {c : ClosureOperator (Set X)} (hc : c.IsConvexGeometry) (L : Fin 2 → LinearOrder X)
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    {j : X} (hm : InfIrred (ptClosed c j)) :
    IsBigCGComplement c L hL {ptClosed c j} := by
  rcases doublyIrred_singleton_bigCGComplement hc L hL hm with
    ⟨-, i, x, h1, h2, h3⟩ | ⟨-, -, -, i, x, h1, h2, h3, h4⟩
  · exact Or.inl ⟨j, i, x, h1, h2, h3⟩
  · exact Or.inr (Or.inl ⟨j, i, x, h1, h2, h3, h4⟩)

end StructuralReduction

/-! ### 2. Corollaries for `cdim = 2` and `Hypothesis4 → Hypothesis3` -/

section Corollaries

/-- `(j)` is the unique join-irreducible closed set in `[(j), C_i(j)]`. -/
theorem unique_supIrred_in_Icc_ptClosed_cgChainPt {X : Type*} [Finite X]
    {c : ClosureOperator (Set X)} {L : Fin 2 → LinearOrder X}
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    {i : Fin 2} {j : X} {a : c.Closeds}
    (ha : a ∈ Set.Icc (ptClosed c j) (cgChainPt c L hL i j)) (hsup : SupIrred a) :
    a = ptClosed c j := by
  obtain ⟨s, rfl⟩ := exists_eq_ptClosed_of_supIrred c hsup; rw [cgChainPt_def] at ha
  have h1 : cgChain c L hL i (ptClosed c j) ≤ cgChain c L hL i (ptClosed c s) :=
    cgChain_mono c L hL i ha.1
  have h2 : cgChain c L hL i (ptClosed c s) ≤ cgChain c L hL i (ptClosed c j) :=
    cgChain_idempotent c L hL i (ptClosed c j) ▸ cgChain_mono c L hL i ha.2
  rw [← cgChainPt_def, ← cgChainPt_def] at h1 h2
  rw [(cgChainPt_inj c L hL).mp (le_antisymm h2 h1)]

private lemma isBigCGComplement_bounds {X : Type*} {c : ClosureOperator (Set X)}
    {L : Fin 2 → LinearOrder X}
    {hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y}}
    {C : Set c.Closeds} (hC : IsBigCGComplement c L hL C) :
    ∃ j : X, IsLeast C (ptClosed c j) ∧
      C ⊆ Set.Icc (ptClosed c j) (cgChainPt c L hL 0 j) ∪
        Set.Icc (ptClosed c j) (cgChainPt c L hL 1 j) := by
  rcases hC with ⟨j, i, _, _, _, rfl⟩ | ⟨j, i, _, _, _, _, rfl⟩ | ⟨j, _, _, _, _, _, rfl⟩
  · refine ⟨j, ⟨⟨le_rfl, ptClosed_le_cgChainPt c L hL i j⟩, fun _ h ↦ h.1⟩, ?_⟩
    fin_cases i <;> [exact Set.subset_union_left; exact Set.subset_union_right]
  · refine ⟨j, ⟨⟨le_rfl, ptClosed_le_cgChainPt c L hL i j⟩, fun _ h ↦ h.1⟩, ?_⟩
    fin_cases i <;> [exact Set.subset_union_left; exact Set.subset_union_right]
  · exact ⟨j, ⟨Or.inl ⟨le_rfl, ptClosed_le_cgChainPt c L hL 0 j⟩,
      fun _ h ↦ h.elim And.left And.left⟩, Set.Subset.rfl⟩

/-- Corollary `hyp4forCGcdim2`: for every element `a ∈ complSet M` in a `cdim = 2` convex
geometry (with `2 ≤ Nat.card X` and trivial chain intersection), there is `m ∈ M` with `m ⋖ a`
and `Set.Icc ⊥ m ⊆ M`. -/
theorem hyp4forCGcdim2 {X : Type*} [Finite X] {c : ClosureOperator (Set X)}
    (hc : c.IsConvexGeometry) (L : Fin 2 → LinearOrder X)
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    (hcard : 2 ≤ Nat.card X) (htriv : HasTrivialChainIntersection L)
    {M : Sublattice c.Closeds} (hM : IsMaximalSublattice M) :
    ∀ a ∈ complSet M, ∃ m ∈ M, m ⋖ a ∧ Set.Icc (⊥ : c.Closeds) m ⊆ (M : Set c.Closeds) := by
  classical
  obtain ⟨j, hjleast, hsub⟩ := isBigCGComplement_bounds (bigCGThm_forward hc L hL hcard htriv hM)
  intro a ha
  have hja : j ∈ (a : Set X) := (ptClosed_le_iff c j a).mp (hjleast.2 ha)
  obtain ⟨i, hai⟩ : ∃ i : Fin 2, a ∈ Set.Icc (ptClosed c j) (cgChainPt c L hL i j) :=
    (hsub ha).elim (⟨0, ·⟩) (⟨1, ·⟩)
  have hm_cl : c.IsClosed ((a : Set X) \ {j}) := by
    let _ := L i; rw [c.isClosed_iff_closure_le]; intro z hz
    have hza : z ∈ (a : Set X) := (c.monotone Set.sdiff_subset).trans_eq a.2.closure_eq hz
    obtain ⟨y, hy, hzy⟩ := Set.mem_iInter.mp (hL ((a : Set X) \ {j}) ▸ hz) i
    exact ⟨hza, (lt_of_le_of_lt hzy
      (lt_of_le_of_ne ((mem_cgChainPt_iff c L hL i j y).mp (hai.2 hy.1)) hy.2)).ne⟩
  let m : c.Closeds := ⟨(a : Set X) \ {j}, hm_cl⟩
  have hcov : m ⋖ a := by
    refine ⟨lt_of_le_not_ge Set.sdiff_subset fun hle ↦ (hle hja).2 rfl, fun B hmB hBa ↦ ?_⟩
    obtain ⟨z, hzB, hzm⟩ := Set.not_subset.mp hmB.not_ge
    have hzj : z = j := by_contra fun hne ↦ hzm ⟨hBa.le hzB, hne⟩
    exact hBa.not_ge fun w hw ↦ if hwj : w = j then hwj ▸ hzj ▸ hzB else hmB.le ⟨hw, hwj⟩
  have hIcc : Set.Icc (⊥ : c.Closeds) m ⊆ (M : Set c.Closeds) := fun u hu ↦ by
    by_contra huM
    exact ((hjleast.2 ((mem_complSet_iff M u).mpr huM) |>.trans hu.2)
      ((ptClosed_le_iff c j _).mp le_rfl)).2 rfl
  exact ⟨m, hIcc ⟨bot_le, le_rfl⟩, hcov, hIcc⟩

/-- Form of `hyp4forCGcdim2` assuming `c.convexDim = 2` directly. -/
theorem hyp4forCGcdim2_of_convexDim_eq_two {X : Type*} [Finite X]
    {c : ClosureOperator (Set X)} (hc : c.IsConvexGeometry) (hdim : c.convexDim = 2)
    (L : Fin 2 → LinearOrder X)
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    (htriv : HasTrivialChainIntersection L) {M : Sublattice c.Closeds}
    (hM : IsMaximalSublattice M) :
    ∀ a ∈ complSet M, ∃ m ∈ M, m ⋖ a ∧ Set.Icc (⊥ : c.Closeds) m ⊆ (M : Set c.Closeds) :=
  hyp4forCGcdim2 hc L hL (two_le_natCard_of_convexDim_eq_two hc hdim) htriv hM

/-- Hypothesis 2 (`IsUnionIntervalsWithCommonMin`) holds for 2-chain convex geometries with
`2 ≤ Nat.card X` and trivial chain intersection. -/
theorem hyp2_for_cg_cdim2 {X : Type*} [Finite X] {c : ClosureOperator (Set X)}
    (hc : c.IsConvexGeometry) (L : Fin 2 → LinearOrder X)
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    (hcard : 2 ≤ Nat.card X) (htriv : HasTrivialChainIntersection L)
    {M : Sublattice c.Closeds} (hM : IsMaximalSublattice M) :
    IsUnionIntervalsWithCommonMin (complSet M) := by
  rcases bigCGThm_forward hc L hL hcard htriv hM with
    ⟨j, i, _, _, _, hC⟩ | ⟨j, i, _, _, _, _, hC⟩ | ⟨j, _, _, _, _, _, hC⟩
  · exact IsInterval.isUnionIntervalsWithCommonMin
      ((isInterval_iff _).mpr ⟨_, _, ptClosed_le_cgChainPt c L hL i j, hC⟩)
  · exact IsInterval.isUnionIntervalsWithCommonMin
      ((isInterval_iff _).mpr ⟨_, _, ptClosed_le_cgChainPt c L hL i j, hC⟩)
  · refine (isUnionIntervalsWithCommonMin_iff _).mpr
      ⟨ptClosed c j, {cgChainPt c L hL 0 j, cgChainPt c L hL 1 j},
        Set.insert_nonempty _ _, fun b hb ↦ ?_, by simp [hC]⟩
    rcases hb with rfl | rfl <;> exact ptClosed_le_cgChainPt c L hL _ j

/-- Per-sublattice form of `hyp4implieshyp3`: `Hypothesis4` forces `OrdConnected`. -/
theorem ordConnected_complSet_of_hyp4 {X : Type*} {c : ClosureOperator (Set X)}
    {M : Sublattice c.Closeds}
    (h4 : ∀ x ∈ complSet M, ∃ m ∈ M, m ⋖ x ∧ Set.Icc (⊥ : c.Closeds) m ⊆ (M : Set c.Closeds)) :
    (complSet M).OrdConnected := by
  refine Set.ordConnected_iff.mpr fun c₁ hc₁ c₂ hc₂ _ m hm ↦ ?_
  by_contra hmC
  have hmM : m ∈ M := by_contra fun h ↦ hmC ((mem_complSet_iff M m).mpr h)
  obtain ⟨m₁, hm₁M, hm₁cov, hIcc⟩ := h4 c₂ hc₂
  have hm_le : m ≤ m₁ := by_contra fun hnot ↦
    have hlt : m₁ < m₁ ⊔ m :=
      lt_of_le_of_ne le_sup_left fun h ↦ hnot (le_sup_right.trans_eq h.symm)
    (mem_complSet_iff M c₂).mp hc₂
      (((hm₁cov.eq_or_eq hlt.le (sup_le hm₁cov.le hm.2)).resolve_left hlt.ne.symm) ▸
        M.sup_mem hm₁M hmM)
  exact (mem_complSet_iff M c₁).mp hc₁ (hIcc ⟨bot_le, hm.1.trans hm_le⟩)

/-- Hypothesis 3 (`OrdConnected`) holds for 2-chain convex geometries with `2 ≤ Nat.card X` and
trivial chain intersection. -/
theorem hyp3_for_cg_cdim2 {X : Type*} [Finite X] {c : ClosureOperator (Set X)}
    (hc : c.IsConvexGeometry) (L : Fin 2 → LinearOrder X)
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    (hcard : 2 ≤ Nat.card X) (htriv : HasTrivialChainIntersection L)
    {M : Sublattice c.Closeds} (hM : IsMaximalSublattice M) :
    (complSet M).OrdConnected :=
  ordConnected_complSet_of_hyp4 (hyp4forCGcdim2 hc L hL hcard htriv hM)

/-- Lemma `hyp4implieshyp3`: global `Hypothesis4` (guarded for `(0,1)`-sublattices) still implies
unqualified `OrdConnected` complements for finite convex geometries (`Hypothesis3`). -/
theorem hyp4implieshyp3.{u} :
    Hypothesis4.{u} → ∀ {X : Type u} [Finite X] (c : ClosureOperator (Set X)),
      c.IsConvexGeometry → ∀ (M : Sublattice c.Closeds),
        IsMaximalSublattice M → (complSet M).OrdConnected := by
  intro h4 X _ c hc M hM
  by_cases hcard : 1 < (complSet M).ncard
  · exact ordConnected_complSet_of_hyp4 ((hypothesis4_iff.mp h4) c hc M hM
      (isZeroOneSublattice_of_isMaximalSublattice hM hcard))
  · have hpos : 0 < (complSet M).ncard :=
      hM.complSet_nonempty.ncard_pos (Set.toFinite _)
    have hone : (complSet M).ncard = 1 := by omega
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hone
    exact ha ▸ Set.ordConnected_singleton

/-- Question 2 holds affirmatively for 2-chain convex geometries with `2 ≤ Nat.card X` and trivial
chain intersection. -/
theorem ques2_for_cg_cdim2 {X : Type*} [Finite X] {c : ClosureOperator (Set X)}
    (hc : c.IsConvexGeometry) (L : Fin 2 → LinearOrder X)
    (hL : ∀ Y : Set X, c Y = ⋂ i, {x : X | ∃ y ∈ Y, @LE.le X (L i).toLE x y})
    (hcard : 2 ≤ Nat.card X) (htriv : HasTrivialChainIntersection L)
    {M : Sublattice c.Closeds} (hM : IsMaximalSublattice M) :
    (∀ u ∈ complSet M, SupIrred u → IsLeast (complSet M) u) ∧
      (∀ m ∈ complSet M, InfIrred m → Maximal (· ∈ complSet M) m) := by
  have hbig := bigCGThm_forward hc L hL hcard htriv hM
  obtain ⟨j, _, hsub⟩ := isBigCGComplement_bounds hbig
  refine ⟨fun u hu hsup ↦ ?_, fun m hm hinf ↦ ?_⟩
  · rcases hsub hu with hu0 | hu1
    · rwa [unique_supIrred_in_Icc_ptClosed_cgChainPt hL hu0 hsup]
    · rwa [unique_supIrred_in_Icc_ptClosed_cgChainPt hL hu1 hsup]
  · obtain ⟨k, hkrange⟩ := infIrred_mem_range_cgChain c L hL hinf
    rcases hbig with ⟨j', i, x, hci, hlt, hC⟩ | ⟨j', i, x, hci, hci', hji', hC⟩ |
      ⟨j', x, _, _, h0, h1, hC⟩
    · have hm' : m ∈ Set.Icc (ptClosed c j') (cgChainPt c L hL i j') := hC ▸ hm
      have hCk := cgChainPt_le_of_ptClosed_le_of_mem_range hL hm'.1 hkrange
      by_cases hki : k = i
      · exact ⟨hm, fun b hb _ ↦ (le_antisymm hm'.2 (hki ▸ hCk)) ▸ (hC ▸ hb).2⟩
      · have hk_other : k = otherIdx i := by fin_cases i <;> fin_cases k <;> simp_all
        have hmem_x : x ∈ (cgChainPt c L hL (otherIdx i) j' : Set X) :=
          (mem_cgChainPt_iff c L hL (otherIdx i) j' x).mpr
            ((cgChainPt_le_cgChainPt_iff c L hL (otherIdx i) x j').mp hlt.le)
        exact absurd ((hk_other ▸ hCk).trans hm'.2 hmem_x) (not_mem_cgChainPt_of_covBy c L hL hci)
    · have hm' : m ∈ Set.Icc (ptClosed c j') (cgChainPt c L hL i j') := hC ▸ hm
      have hCk := cgChainPt_le_of_ptClosed_le_of_mem_range hL hm'.1 hkrange
      by_cases hki : k = i
      · exact ⟨hm, fun b hb _ ↦ (le_antisymm hm'.2 (hki ▸ hCk)) ▸ (hC ▸ hb).2⟩
      · have hk_other : k = otherIdx i := by fin_cases i <;> fin_cases k <;> simp_all
        have hmeq : m = ptClosed c j' := hm'.1.eq_or_lt.elim Eq.symm fun hlt' ↦ False.elim <| by
          obtain ⟨A, rfl⟩ := hk_other ▸ hkrange
          obtain ⟨z, hzA, hzj⟩ := Set.not_subset.mp (hji' ▸ hlt').not_ge
          let _ := L (otherIdx i)
          have hz_gt : j' < z :=
            lt_of_not_ge fun hle ↦ hzj ((mem_cgChainPt_iff c L hL _ j' z).mpr hle)
          have hx_le : x ≤ z := le_of_not_gt fun hzx ↦
            ((cgChainPt_covBy_iff c L hL (otherIdx i) j' x).mp hci').2 hz_gt hzx
          exact not_mem_cgChainPt_of_covBy c L hL hci
            (hm'.2 ((cgChain_mem_linearOrderLowerSetFamily c L hL (otherIdx i) A) hzA hx_le))
        have hlt_pt : ptClosed c j' < cgChainPt c L hL i j' :=
          lt_of_le_of_ne (ptClosed_le_cgChainPt c L hL i j') fun heq ↦ by
            rcases htriv.eq_empty_or_univ i
              (cgChainPt_def c L hL i j' ▸ cgChain_mem_linearOrderLowerSetFamily c L hL i _)
              (heq.symm.trans hji' ▸ cgChainPt_def c L hL (otherIdx i) j' ▸
                cgChain_mem_linearOrderLowerSetFamily c L hL (otherIdx i) _) with hemp | huniv
            · exact (hemp ▸ (ptClosed_le_iff c j' _).mp (ptClosed_le_cgChainPt c L hL i j') :
                j' ∈ (∅ : Set X))
            · exact hci.lt.ne_top (Subtype.ext huniv)
        have hcard2 : 1 < (complSet M).ncard := Set.one_lt_ncard_iff_nontrivial_and_finite.mpr
          ⟨⟨ptClosed c j', hC ▸ ⟨le_rfl, hlt_pt.le⟩, cgChainPt c L hL i j',
            hC ▸ ⟨hlt_pt.le, le_rfl⟩, hlt_pt.ne⟩, Set.toFinite _⟩
        exact absurd ⟨hmeq ▸ supIrred_ptClosed hc j', hinf⟩
          (not_supIrred_and_infIrred_of_one_lt_ncard hM hcard2 m hm)
    · have hm' : m ∈ Set.Icc (ptClosed c j') (cgChainPt c L hL 0 j') ∨
          m ∈ Set.Icc (ptClosed c j') (cgChainPt c L hL 1 j') := by rwa [hC] at hm
      have hCk := cgChainPt_le_of_ptClosed_le_of_mem_range hL (hm'.elim And.left And.left) hkrange
      have huniq {z : c.Closeds} (hz0 : z ∈ Set.Icc (ptClosed c j') (cgChainPt c L hL 0 j'))
          (hz1 : z ∈ Set.Icc (ptClosed c j') (cgChainPt c L hL 1 j')) : z = ptClosed c j' :=
        Set.mem_singleton_iff.mp ((jiintersection hL j').2 ▸ ⟨hz0, hz1⟩)
      rcases hm' with hm0 | hm1
      · fin_cases k
        · have hmeq : m = cgChainPt c L hL 0 j' := le_antisymm hm0.2 hCk
          refine ⟨hm, fun b hb hmb ↦ (hC ▸ hb).elim (fun hb0 ↦ hmeq ▸ hb0.2) fun hb1 ↦ ?_⟩
          exact False.elim (h0 (huniq ⟨ptClosed_le_cgChainPt c L hL 0 j', le_rfl⟩
            ⟨ptClosed_le_cgChainPt c L hL 0 j', (hmeq ▸ hmb).trans hb1.2⟩).symm)
        · exact False.elim (h1 (huniq ⟨ptClosed_le_cgChainPt c L hL 1 j', hCk.trans hm0.2⟩
            ⟨ptClosed_le_cgChainPt c L hL 1 j', le_rfl⟩).symm)
      · fin_cases k
        · exact False.elim (h0 (huniq ⟨ptClosed_le_cgChainPt c L hL 0 j', le_rfl⟩
            ⟨ptClosed_le_cgChainPt c L hL 0 j', hCk.trans hm1.2⟩).symm)
        · have hmeq : m = cgChainPt c L hL 1 j' := le_antisymm hm1.2 hCk
          refine ⟨hm, fun b hb hmb ↦ (hC ▸ hb).elim (fun hb0 ↦ ?_) fun hb1 ↦ hmeq ▸ hb1.2⟩
          exact False.elim (h1 (huniq ⟨ptClosed_le_cgChainPt c L hL 1 j',
            (hmeq ▸ hmb).trans hb0.2⟩ ⟨ptClosed_le_cgChainPt c L hL 1 j', le_rfl⟩).symm)

end Corollaries

/-! ### 3. Algorithm 6.8 (`cdimTwoComplementsAlg`) and `O(n)` Complexity -/

section AlgorithmAndComplexity

/-- The canonical pair of generating linear orders on `Fin n` for `φ : Equiv.Perm (Fin n)`:
chain `0` is the standard order `0 < ... < n - 1` and chain `1` is `φ 0 < ... < φ (n - 1)`. -/
@[instance_reducible]
def permChains {n : ℕ} (φ : Equiv.Perm (Fin n)) : Fin 2 → LinearOrder (Fin n)
  | 0 => inferInstance
  | 1 => LinearOrder.lift' φ.symm φ.symm.injective

/-- Definitional equality for `permChains`. -/
theorem permChains_def {n : ℕ} (φ : Equiv.Perm (Fin n)) :
    permChains φ = fun i : Fin 2 ↦ match i with
      | 0 => (inferInstance : LinearOrder (Fin n))
      | 1 => LinearOrder.lift' φ.symm φ.symm.injective := by rfl

theorem permChains_zero {n : ℕ} (φ : Equiv.Perm (Fin n)) :
    permChains φ 0 = (inferInstance : LinearOrder (Fin n)) := by rfl
theorem permChains_one {n : ℕ} (φ : Equiv.Perm (Fin n)) :
    permChains φ 1 = LinearOrder.lift' φ.symm φ.symm.injective := by rfl
@[simp] theorem permChains_zero_le_iff {n : ℕ} (φ : Equiv.Perm (Fin n)) (a b : Fin n) :
    @LE.le (Fin n) (permChains φ 0).toLE a b ↔ a ≤ b := by rfl
@[simp] theorem permChains_one_le_iff {n : ℕ} (φ : Equiv.Perm (Fin n)) (a b : Fin n) :
    @LE.le (Fin n) (permChains φ 1).toLE a b ↔ φ.symm a ≤ φ.symm b := by rfl
@[simp] theorem permChains_zero_lt_iff {n : ℕ} (φ : Equiv.Perm (Fin n)) (a b : Fin n) :
    @LT.lt (Fin n) (permChains φ 0).toLT a b ↔ a < b := by rfl
@[simp] theorem permChains_one_lt_iff {n : ℕ} (φ : Equiv.Perm (Fin n)) (a b : Fin n) :
    @LT.lt (Fin n) (permChains φ 1).toLT a b ↔ φ.symm a < φ.symm b := by rfl

/-- The 2-chain convex geometry closure operator on `Fin n` generated by `permChains φ`. -/
def permClosure {n : ℕ} (φ : Equiv.Perm (Fin n)) : ClosureOperator (Set (Fin n)) :=
  (Set.isClosureSpace_closureJoinFam fun i : Fin 2 ↦
    (Set.isMonotoneClosureSpace_linearOrderLowerSetFamily (permChains φ i)).1).closureOperator

/-- Definitional equality for `permClosure`. -/
theorem permClosure_def {n : ℕ} (φ : Equiv.Perm (Fin n)) :
    permClosure φ = (Set.isClosureSpace_closureJoinFam fun i : Fin 2 ↦
      (Set.isMonotoneClosureSpace_linearOrderLowerSetFamily
        (permChains φ i)).1).closureOperator := by rfl

/-- Intersection representation of `permClosure φ`. -/
theorem permClosure_eq_iInter {n : ℕ} (φ : Equiv.Perm (Fin n)) (Y : Set (Fin n)) :
    permClosure φ Y =
      ⋂ i : Fin 2, {x : Fin n | ∃ y ∈ Y, @LE.le (Fin n) (permChains φ i).toLE x y} := by
  rw [permClosure_def, Set.IsClosureSpace.coe_closureOperator, Set.convexityHull_closureJoinFam]
  · exact Set.iInter_congr fun i ↦ Set.convexityHull_linearOrderLowerSetFamily (permChains φ i) Y
  · exact fun i ↦ (Set.isMonotoneClosureSpace_linearOrderLowerSetFamily (permChains φ i)).1

/-- `permClosure φ` is a convex geometry on `Fin n`. -/
theorem isConvexGeometry_permClosure {n : ℕ} (φ : Equiv.Perm (Fin n)) :
    (permClosure φ).IsConvexGeometry := by
  rw [ClosureOperator.isConvexGeometry_iff_isConvexGeometryFamily, permClosure_def,
    ClosureOperator.closedSetFamily_closureOperator]
  exact Set.IsConvexGeometryFamily.closureJoinFam fun i ↦
    (Set.isMonotoneConvexGeometry_linearOrderLowerSetFamily (permChains φ i)).1

private theorem mem_ptClosed_permClosure_iff {n : ℕ} (φ : Equiv.Perm (Fin n)) (j z : Fin n) :
    z ∈ (ptClosed (permClosure φ) j : Set (Fin n)) ↔ z ≤ j ∧ φ.symm z ≤ φ.symm j := by
  rw [coe_ptClosed, permClosure_eq_iInter φ {j}, Set.mem_iInter, Fin.forall_fin_two]; simp

private theorem fin_covBy_iff {n : ℕ} (j x : Fin n) :
    j ⋖ x ↔ ∃ hj : j.val + 1 < n, x = ⟨j.val + 1, hj⟩ := by
  refine ⟨fun h ↦ ⟨Nat.lt_of_le_of_lt h.lt x.isLt, Fin.ext ?_⟩,
    fun ⟨_, h⟩ ↦ h ▸ ⟨Nat.lt_succ_self j.val, fun z h1 h2 ↦ by
      change j.val < z.val at h1; change z.val < j.val + 1 at h2; omega⟩⟩
  by_contra hne
  exact h.2 (show j < ⟨j.val + 1, Nat.lt_of_le_of_lt h.lt x.isLt⟩ from Nat.lt_succ_self j.val)
    (lt_of_le_of_ne h.lt (Fin.ne_of_val_ne (Ne.symm hne)))

private theorem cgChainPt_permClosure_covBy_zero_iff {n : ℕ} (φ : Equiv.Perm (Fin n))
    (j x : Fin n) :
    cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) 0 j ⋖
        cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) 0 x ↔
      ∃ hj : j.val + 1 < n, x = ⟨j.val + 1, hj⟩ :=
  (cgChainPt_covBy_iff _ _ _ 0 j x).trans (fin_covBy_iff j x)

private theorem cgChainPt_permClosure_covBy_one_iff {n : ℕ} (φ : Equiv.Perm (Fin n))
    (j x : Fin n) :
    cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) 1 j ⋖
        cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) 1 x ↔
      ∃ hk : (φ.symm j).val + 1 < n, x = φ ⟨(φ.symm j).val + 1, hk⟩ := by
  rw [cgChainPt_covBy_iff]
  have hcov : @CovBy (Fin n) (permChains φ 1).toLT j x ↔ φ.symm j ⋖ φ.symm x :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun c hjc hcx ↦ h2 (c := φ c) (by simpa using hjc) (by simpa using hcx)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun c hjc hcx ↦ h2 hjc hcx⟩⟩
  rw [hcov, fin_covBy_iff]
  exact ⟨fun ⟨hk, h⟩ ↦ ⟨hk, φ.symm.injective (by simpa using h)⟩, fun ⟨hk, h⟩ ↦ ⟨hk, by simp [h]⟩⟩

private theorem ptClosed_eq_cgChainPt_zero_iff {n : ℕ} (φ : Equiv.Perm (Fin n)) (j : Fin n) :
    ptClosed (permClosure φ) j =
        cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) 0 j ↔
      ∀ u : Fin n, u.val ≤ j.val → (φ.symm u).val ≤ (φ.symm j).val := by
  refine ⟨fun heq u hu ↦ ?_,
    fun hle ↦ le_antisymm (ptClosed_le_cgChainPt _ _ _ 0 j) fun u hu ↦ ?_⟩
  · have hmem : u ∈ (ptClosed (permClosure φ) j : Set (Fin n)) := by
      rw [heq, mem_cgChainPt_iff, permChains_zero_le_iff]; exact hu
    exact ((mem_ptClosed_permClosure_iff φ j u).mp hmem).2
  · rw [mem_cgChainPt_iff, permChains_zero_le_iff] at hu
    exact (mem_ptClosed_permClosure_iff φ j u).mpr ⟨hu, hle u hu⟩

private theorem ptClosed_eq_cgChainPt_one_iff {n : ℕ} (φ : Equiv.Perm (Fin n)) (j : Fin n) :
    ptClosed (permClosure φ) j =
        cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) 1 j ↔
      ∀ k : Fin n, k.val ≤ (φ.symm j).val → (φ k).val ≤ j.val := by
  refine ⟨fun heq k hk ↦ ?_,
    fun hle ↦ le_antisymm (ptClosed_le_cgChainPt _ _ _ 1 j) fun u hu ↦ ?_⟩
  · have hmem : φ k ∈ (ptClosed (permClosure φ) j : Set (Fin n)) := by
      rw [heq, mem_cgChainPt_iff, permChains_one_le_iff, φ.symm_apply_apply]; exact hk
    exact ((mem_ptClosed_permClosure_iff φ j (φ k)).mp hmem).1
  · rw [mem_cgChainPt_iff, permChains_one_le_iff] at hu
    exact (mem_ptClosed_permClosure_iff φ j u).mpr ⟨by simpa using hle (φ.symm u) hu, hu⟩

/-- Per-element emission rule of Algorithm 6.8 at `j : Fin n`. -/
noncomputable def cdimTwoComplementsStep {n : ℕ} (φ : Equiv.Perm (Fin n)) (j : Fin n) :
    List (Set (permClosure φ).Closeds) :=
  let _ := Classical.propDecidable
  let C := cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ)
  let pt := ptClosed (permClosure φ) j
  if ∃ hk : (φ.symm j).val + 1 < n, ∃ hj : j.val + 1 < n,
      φ ⟨(φ.symm j).val + 1, hk⟩ = ⟨j.val + 1, hj⟩ then
    if pt = C 1 j then [Set.Icc pt (C 0 j)]
    else if pt = C 0 j then [Set.Icc pt (C 1 j)]
    else [Set.Icc pt (C 0 j) ∪ Set.Icc pt (C 1 j)]
  else
    (if ∃ hj : j.val + 1 < n, φ.symm ⟨j.val + 1, hj⟩ ≤ φ.symm j then [Set.Icc pt (C 0 j)]
      else []) ++
    (if ∃ hk : (φ.symm j).val + 1 < n, (φ ⟨(φ.symm j).val + 1, hk⟩).val ≤ j.val then
      [Set.Icc pt (C 1 j)] else [])

/-- Definitional equality for `cdimTwoComplementsStep`. -/
theorem cdimTwoComplementsStep_def {n : ℕ} (φ : Equiv.Perm (Fin n)) (j : Fin n) :
    cdimTwoComplementsStep φ j =
      (let _ := Classical.propDecidable
       let C := cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ)
       let pt := ptClosed (permClosure φ) j
       if ∃ hk : (φ.symm j).val + 1 < n, ∃ hj : j.val + 1 < n,
           φ ⟨(φ.symm j).val + 1, hk⟩ = ⟨j.val + 1, hj⟩ then
         if pt = C 1 j then [Set.Icc pt (C 0 j)]
         else if pt = C 0 j then [Set.Icc pt (C 1 j)]
         else [Set.Icc pt (C 0 j) ∪ Set.Icc pt (C 1 j)]
       else
         (if ∃ hj : j.val + 1 < n, φ.symm ⟨j.val + 1, hj⟩ ≤ φ.symm j then
           [Set.Icc pt (C 0 j)] else []) ++
         (if ∃ hk : (φ.symm j).val + 1 < n, (φ ⟨(φ.symm j).val + 1, hk⟩).val ≤ j.val then
           [Set.Icc pt (C 1 j)] else [])) := by rfl

/-- Algorithm 6.8 computing all complements of maximal sublattices of `permClosure φ` on
`Fin n`. -/
noncomputable def cdimTwoComplementsAlg {n : ℕ} (φ : Equiv.Perm (Fin n)) :
    List (Set (permClosure φ).Closeds) :=
  (List.finRange n).flatMap (cdimTwoComplementsStep φ)

/-- Definitional equality for `cdimTwoComplementsAlg`. -/
theorem cdimTwoComplementsAlg_def {n : ℕ} (φ : Equiv.Perm (Fin n)) :
    cdimTwoComplementsAlg φ = (List.finRange n).flatMap (cdimTwoComplementsStep φ) := by rfl

/-- Soundness of `cdimTwoComplementsAlg` under `HasTrivialChainIntersection (permChains φ)`. -/
theorem cdimTwoComplementsAlg_sound {n : ℕ} {φ : Equiv.Perm (Fin n)}
    (htriv : HasTrivialChainIntersection (permChains φ))
    {S : Set (permClosure φ).Closeds} (hS : S ∈ cdimTwoComplementsAlg φ) :
    ∃ M : Sublattice (permClosure φ).Closeds, IsMaximalSublattice M ∧ complSet M = S := by
  refine bigCGThm_converse (isConvexGeometry_permClosure φ) (permChains φ)
    (permClosure_eq_iInter φ) htriv ?_
  rw [cdimTwoComplementsAlg_def, List.mem_flatMap] at hS
  obtain ⟨j, -, hSj⟩ := hS
  rw [cdimTwoComplementsStep_def] at hSj; dsimp only at hSj
  by_cases hboth : ∃ hk : (φ.symm j).val + 1 < n,
      ∃ hj : j.val + 1 < n, φ ⟨(φ.symm j).val + 1, hk⟩ = ⟨j.val + 1, hj⟩
  · simp only [hboth, ↓reduceIte] at hSj; obtain ⟨hk, hj, hphi⟩ := hboth
    split_ifs at hSj with hpt1 hpt0
    · exact Or.inr (Or.inl ⟨j, 0, ⟨j.val + 1, hj⟩,
        (cgChainPt_permClosure_covBy_zero_iff φ j _).mpr ⟨hj, rfl⟩,
        otherIdx_zero ▸ (cgChainPt_permClosure_covBy_one_iff φ j _).mpr ⟨hk, hphi.symm⟩,
        otherIdx_zero ▸ hpt1, by simpa using hSj⟩)
    · exact Or.inr (Or.inl ⟨j, 1, ⟨j.val + 1, hj⟩,
        (cgChainPt_permClosure_covBy_one_iff φ j _).mpr ⟨hk, hphi.symm⟩,
        otherIdx_one ▸ (cgChainPt_permClosure_covBy_zero_iff φ j _).mpr ⟨hj, rfl⟩,
        otherIdx_one ▸ hpt0, by simpa using hSj⟩)
    · exact Or.inr (Or.inr ⟨j, ⟨j.val + 1, hj⟩,
        (cgChainPt_permClosure_covBy_zero_iff φ j _).mpr ⟨hj, rfl⟩,
        (cgChainPt_permClosure_covBy_one_iff φ j _).mpr ⟨hk, hphi.symm⟩,
        hpt0, hpt1, by simpa using hSj⟩)
  · simp only [hboth, ↓reduceIte, List.mem_append] at hSj
    rcases hSj with hS0 | hS1
    · by_cases h0 : ∃ hj : j.val + 1 < n, φ.symm ⟨j.val + 1, hj⟩ ≤ φ.symm j
      · simp only [h0, ↓reduceIte, List.mem_singleton] at hS0; obtain ⟨hj, hle⟩ := h0
        have hne : (⟨j.val + 1, hj⟩ : Fin n) ≠ j := fun h ↦ by
          have h' := congrArg Fin.val h; change j.val + 1 = j.val at h'; omega
        have hlt : cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ)
            (otherIdx 0) ⟨j.val + 1, hj⟩ < cgChainPt (permClosure φ) (permChains φ)
            (permClosure_eq_iInter φ) (otherIdx 0) j := by
          rw [otherIdx_zero, cgChainPt_lt_cgChainPt_iff, permChains_one_lt_iff]
          exact lt_of_le_of_ne hle fun h ↦ hne (φ.symm.injective h)
        exact Or.inl ⟨j, 0, ⟨j.val + 1, hj⟩,
          (cgChainPt_permClosure_covBy_zero_iff φ j _).mpr ⟨hj, rfl⟩, hlt, hS0⟩
      · simp only [h0, ↓reduceIte, List.not_mem_nil] at hS0
    · by_cases h1 : ∃ hk : (φ.symm j).val + 1 < n, (φ ⟨(φ.symm j).val + 1, hk⟩).val ≤ j.val
      · simp only [h1, ↓reduceIte, List.mem_singleton] at hS1; obtain ⟨hk, hle⟩ := h1
        have hne : φ ⟨(φ.symm j).val + 1, hk⟩ ≠ j := fun h ↦ by
          have h' := congrArg (fun u ↦ (φ.symm u).val) h
          rw [φ.symm_apply_apply] at h'; change (φ.symm j).val + 1 = (φ.symm j).val at h'; omega
        have hlt : cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ)
            (otherIdx 1) (φ ⟨(φ.symm j).val + 1, hk⟩) < cgChainPt (permClosure φ) (permChains φ)
            (permClosure_eq_iInter φ) (otherIdx 1) j := by
          rw [otherIdx_one, cgChainPt_lt_cgChainPt_iff, permChains_zero_lt_iff]
          exact lt_of_le_of_ne hle hne
        exact Or.inl ⟨j, 1, φ ⟨(φ.symm j).val + 1, hk⟩,
          (cgChainPt_permClosure_covBy_one_iff φ j _).mpr ⟨hk, rfl⟩, hlt, hS1⟩
      · simp only [h1, ↓reduceIte, List.not_mem_nil] at hS1

private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> [left; right] <;> rfl

private theorem mem_cdimTwoComplementsAlg_of_isBigCGComplement {n : ℕ} {φ : Equiv.Perm (Fin n)}
    (htriv : HasTrivialChainIntersection (permChains φ)) {S : Set (permClosure φ).Closeds}
    (hS : IsBigCGComplement (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) S) :
    S ∈ cdimTwoComplementsAlg φ := by
  rw [cdimTwoComplementsAlg_def, List.mem_flatMap]
  let C := cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ)
  rcases hS with ⟨j, i, x, hc_i, hlt, rfl⟩ | ⟨j, i, x, hc_i, hc_i', hji', rfl⟩ |
    ⟨j, x, hc0, hc1, h0, h1, rfl⟩
  · refine ⟨j, List.mem_finRange j, ?_⟩; rw [cdimTwoComplementsStep_def]; dsimp only
    have hnot_both : ¬ ∃ hk : (φ.symm j).val + 1 < n,
        ∃ hj : j.val + 1 < n, φ ⟨(φ.symm j).val + 1, hk⟩ = ⟨j.val + 1, hj⟩ := by
      rintro ⟨hk, hj, hphi⟩
      have hcov0 := (cgChainPt_permClosure_covBy_zero_iff φ j ⟨j.val + 1, hj⟩).mpr ⟨hj, rfl⟩
      have hcov1 := (cgChainPt_permClosure_covBy_one_iff φ j ⟨j.val + 1, hj⟩).mpr ⟨hk, hphi.symm⟩
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · obtain ⟨hj', hx⟩ := (cgChainPt_permClosure_covBy_zero_iff φ j x).mp hc_i
        rw [otherIdx_zero] at hlt; exact hcov1.lt.not_gt (hx ▸ hlt : C 1 ⟨j.val + 1, hj'⟩ < C 1 j)
      · obtain ⟨hk', hx⟩ := (cgChainPt_permClosure_covBy_one_iff φ j x).mp hc_i
        rw [otherIdx_one] at hlt
        have hlt' : C 0 (φ ⟨(φ.symm j).val + 1, hk⟩) < C 0 j := hx ▸ hlt
        exact hcov0.lt.not_gt (hphi ▸ hlt')
    simp only [hnot_both, ↓reduceIte]
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · obtain ⟨hj, rfl⟩ := (cgChainPt_permClosure_covBy_zero_iff φ j x).mp hc_i
      rw [otherIdx_zero, cgChainPt_lt_cgChainPt_iff, permChains_one_lt_iff] at hlt
      exact List.mem_append_left _ (by simp only [show ∃ hj' : j.val + 1 < n,
        φ.symm ⟨j.val + 1, hj'⟩ ≤ φ.symm j from ⟨hj, hlt.le⟩, ↓reduceIte, List.mem_singleton])
    · obtain ⟨hk, rfl⟩ := (cgChainPt_permClosure_covBy_one_iff φ j x).mp hc_i
      rw [otherIdx_one, cgChainPt_lt_cgChainPt_iff, permChains_zero_lt_iff] at hlt
      exact List.mem_append_right _ (by simp only [show ∃ hk' : (φ.symm j).val + 1 < n,
        (φ ⟨(φ.symm j).val + 1, hk'⟩).val ≤ j.val from ⟨hk, hlt.le⟩, ↓reduceIte,
        List.mem_singleton])
  · refine ⟨j, List.mem_finRange j, ?_⟩; rw [cdimTwoComplementsStep_def]; dsimp only
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · obtain ⟨hj, hx0⟩ := (cgChainPt_permClosure_covBy_zero_iff φ j x).mp hc_i
      obtain ⟨hk, hx1⟩ := (cgChainPt_permClosure_covBy_one_iff φ j x).mp (otherIdx_zero ▸ hc_i')
      have hboth : ∃ hk : (φ.symm j).val + 1 < n,
          ∃ hj : j.val + 1 < n, φ ⟨(φ.symm j).val + 1, hk⟩ = ⟨j.val + 1, hj⟩ :=
        ⟨hk, hj, hx1.symm.trans hx0⟩
      rw [otherIdx_zero] at hji'; simp [hboth, hji']
    · obtain ⟨hk, hx1⟩ := (cgChainPt_permClosure_covBy_one_iff φ j x).mp hc_i
      have hc0 : C 0 j ⋖ C 0 x := otherIdx_one ▸ hc_i'
      obtain ⟨hj, hx0⟩ := (cgChainPt_permClosure_covBy_zero_iff φ j x).mp hc0
      have hboth : ∃ hk : (φ.symm j).val + 1 < n,
          ∃ hj : j.val + 1 < n, φ ⟨(φ.symm j).val + 1, hk⟩ = ⟨j.val + 1, hj⟩ :=
        ⟨hk, hj, hx1.symm.trans hx0⟩
      rw [otherIdx_one] at hji'
      have hnot1 : ptClosed (permClosure φ) j ≠
          cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) 1 j := fun hji1 ↦ by
        have hm0 : ((cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) 0 j :
            (permClosure φ).Closeds) : Set (Fin n)) ∈
            Set.linearOrderLowerSetFamily (permChains φ 0) := by
          rw [cgChainPt_def]; exact cgChain_mem_linearOrderLowerSetFamily _ _ _ 0 _
        have hm1 : ((cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) 0 j :
            (permClosure φ).Closeds) : Set (Fin n)) ∈
            Set.linearOrderLowerSetFamily (permChains φ (otherIdx 0)) := by
          rw [otherIdx_zero, ← hji', hji1, cgChainPt_def]
          exact cgChain_mem_linearOrderLowerSetFamily _ _ _ 1 _
        rcases htriv.eq_empty_or_univ 0 hm0 hm1 with hemp | huniv
        · have hmem := (ptClosed_le_iff (permClosure φ) j _).mp
            (ptClosed_le_cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) 0 j)
          rw [hemp] at hmem; exact hmem
        · exact hc0.lt.ne_top (Subtype.ext (by rwa [coe_top_closeds, Set.top_eq_univ]))
      simp only [hboth, ↓reduceIte, eq_false hnot1]
      simp only [↓reduceIte, hji', List.mem_singleton]
  · refine ⟨j, List.mem_finRange j, ?_⟩; rw [cdimTwoComplementsStep_def]; dsimp only
    obtain ⟨hj, hx0⟩ := (cgChainPt_permClosure_covBy_zero_iff φ j x).mp hc0
    obtain ⟨hk, hx1⟩ := (cgChainPt_permClosure_covBy_one_iff φ j x).mp hc1
    simp [show ∃ hk : (φ.symm j).val + 1 < n, ∃ hj : j.val + 1 < n,
      φ ⟨(φ.symm j).val + 1, hk⟩ = ⟨j.val + 1, hj⟩ from ⟨hk, hj, hx1.symm.trans hx0⟩, h0, h1]

/-- Soundness and completeness of Algorithm 6.8 (`cdimTwoComplementsAlg`) when `2 ≤ n` and
`HasTrivialChainIntersection (permChains φ)`. -/
theorem mem_cdimTwoComplementsAlg_iff {n : ℕ} (hn : 2 ≤ n) {φ : Equiv.Perm (Fin n)}
    (htriv : HasTrivialChainIntersection (permChains φ))
    (S : Set (permClosure φ).Closeds) :
    S ∈ cdimTwoComplementsAlg φ ↔
      ∃ M : Sublattice (permClosure φ).Closeds, IsMaximalSublattice M ∧ complSet M = S :=
  ⟨fun h ↦ cdimTwoComplementsAlg_sound htriv h, fun ⟨_, hM, hMS⟩ ↦
    hMS ▸ mem_cdimTwoComplementsAlg_of_isBigCGComplement htriv (bigCGThm_forward
      (isConvexGeometry_permClosure φ) (permChains φ) (permClosure_eq_iInter φ)
      (by simpa using hn) htriv hM)⟩

/-- Algorithm 6.8 (`cdimTwoComplementsAlg`) produces no duplicate complement sets. -/
theorem nodup_cdimTwoComplementsAlg {n : ℕ} (φ : Equiv.Perm (Fin n)) :
    (cdimTwoComplementsAlg φ).Nodup := by
  rw [cdimTwoComplementsAlg_def, List.nodup_flatMap]
  let c := permClosure φ; let L := permChains φ; let hL := permClosure_eq_iInter φ
  have hmem_least (j : Fin n) {S : Set c.Closeds} (hS : S ∈ cdimTwoComplementsStep φ j) :
      IsLeast S (ptClosed c j) := by
    rw [cdimTwoComplementsStep_def] at hS; dsimp only at hS
    split_ifs at hS <;> simp only [List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false, false_or] at hS
    · exact hS ▸ ⟨⟨le_rfl, ptClosed_le_cgChainPt c L hL 0 j⟩, fun _ h ↦ h.1⟩
    · exact hS ▸ ⟨⟨le_rfl, ptClosed_le_cgChainPt c L hL 1 j⟩, fun _ h ↦ h.1⟩
    · exact hS ▸ ⟨Or.inl ⟨le_rfl, ptClosed_le_cgChainPt c L hL 0 j⟩,
        fun _ h ↦ h.elim And.left And.left⟩
    · rcases hS with rfl | rfl <;>
        exact ⟨⟨le_rfl, ptClosed_le_cgChainPt c L hL _ j⟩, fun _ h ↦ h.1⟩
    · exact hS ▸ ⟨⟨le_rfl, ptClosed_le_cgChainPt c L hL 0 j⟩, fun _ h ↦ h.1⟩
    · exact hS ▸ ⟨⟨le_rfl, ptClosed_le_cgChainPt c L hL 1 j⟩, fun _ h ↦ h.1⟩
  refine ⟨fun j _ ↦ ?_, (List.nodup_finRange n).pairwise_of_forall_ne fun j₁ _ j₂ _ hne _ h1 h2 ↦
    hne (ptClosed_injective (isConvexGeometry_permClosure φ)
      ((hmem_least j₁ h1).unique (hmem_least j₂ h2)))⟩
  rw [cdimTwoComplementsStep_def]; dsimp only
  split_ifs with hboth hpt1 hpt0 h0 h1
  · exact List.nodup_singleton _
  · exact List.nodup_singleton _
  · exact List.nodup_singleton _
  · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_singleton,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    intro heq
    obtain ⟨hj, hle⟩ := h0
    have h0_mem : cgChainPt c L hL 0 j ∈ Set.Icc (ptClosed c j) (cgChainPt c L hL 1 j) :=
      heq ▸ ⟨ptClosed_le_cgChainPt c L hL 0 j, le_rfl⟩
    have h1_mem : cgChainPt c L hL 1 j ∈ Set.Icc (ptClosed c j) (cgChainPt c L hL 0 j) :=
      heq.symm ▸ ⟨ptClosed_le_cgChainPt c L hL 1 j, le_rfl⟩
    have hmem : (⟨j.val + 1, hj⟩ : Fin n) ∈ (cgChainPt c L hL 0 j : Set (Fin n)) := by
      rw [le_antisymm h0_mem.2 h1_mem.2, mem_cgChainPt_iff, permChains_one_le_iff]; exact hle
    rw [mem_cgChainPt_iff, permChains_zero_le_iff] at hmem
    change j.val + 1 ≤ j.val at hmem; omega
  · exact List.nodup_singleton _
  · exact List.nodup_singleton _
  · exact List.nodup_nil

/-! ### 4. Computable Two-Phase `O(n)` Implementation and `prop:complexity` -/

/-- Symbolic endpoint descriptor for a complement of a maximal sublattice of `permClosure φ`:
`single i j` represents `[(j), C_i(j)]`, and `union j` represents `[(j), C_0(j)] ∪ [(j), C_1(j)]`.
-/
inductive ComplDesc (n : ℕ) : Type
  | single (i : Fin 2) (j : Fin n)
  | union (j : Fin n)
  deriving DecidableEq, Repr

/-- Interpret a `ComplDesc n` as a subset of `(permClosure φ).Closeds`. -/
noncomputable def evalComplDesc {n : ℕ} (φ : Equiv.Perm (Fin n)) :
    ComplDesc n → Set (permClosure φ).Closeds
  | .single i j => Set.Icc (ptClosed (permClosure φ) j)
      (cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) i j)
  | .union j => Set.Icc (ptClosed (permClosure φ) j)
      (cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) 0 j) ∪
    Set.Icc (ptClosed (permClosure φ) j)
      (cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) 1 j)

/-- Definitional equality for `evalComplDesc`. -/
theorem evalComplDesc_def {n : ℕ} (φ : Equiv.Perm (Fin n)) (d : ComplDesc n) :
    evalComplDesc φ d = match d with
      | .single i j => Set.Icc (ptClosed (permClosure φ) j)
          (cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) i j)
      | .union j => Set.Icc (ptClosed (permClosure φ) j)
            (cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) 0 j) ∪
          Set.Icc (ptClosed (permClosure φ) j)
            (cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) 1 j) := by
  cases d <;> rfl

@[simp] theorem evalComplDesc_single {n : ℕ} (φ : Equiv.Perm (Fin n)) (i : Fin 2) (j : Fin n) :
    evalComplDesc φ (.single i j) = Set.Icc (ptClosed (permClosure φ) j)
      (cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) i j) := by rfl

@[simp] theorem evalComplDesc_union {n : ℕ} (φ : Equiv.Perm (Fin n)) (j : Fin n) :
    evalComplDesc φ (.union j) = Set.Icc (ptClosed (permClosure φ) j)
        (cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) 0 j) ∪
      Set.Icc (ptClosed (permClosure φ) j)
        (cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) 1 j) := by rfl

/-- Phase-1 `O(n)` prefix-maximum preprocessing array for `f : Fin n → Fin n`, returning the
running maximum array and step count (`2 * n`). -/
@[expose] def prefixMaxArray {n : ℕ} (f : Fin n → Fin n) : Array ℕ × ℕ :=
  let res := Fin.foldl n (fun (s : Array ℕ × ℕ × ℕ) (k : Fin n) ↦
    let m := max s.2.1 (f k).val; (s.1.push m, m, s.2.2 + 2)) (Array.emptyWithCapacity n, 0, 0)
  (res.1, res.2.2)

/-- Definitional equality for `prefixMaxArray`. -/
theorem prefixMaxArray_def {n : ℕ} (f : Fin n → Fin n) :
    prefixMaxArray f =
      let res := Fin.foldl n (fun (s : Array ℕ × ℕ × ℕ) (k : Fin n) ↦
        let m := max s.2.1 (f k).val
        (s.1.push m, m, s.2.2 + 2)) (Array.emptyWithCapacity n, 0, 0)
      (res.1, res.2.2) := by rfl

private theorem prefixMaxArray_foldl_aux (g : ℕ → ℕ) (n m : ℕ) :
    let res := Fin.foldl m (fun (s : Array ℕ × ℕ × ℕ) (k : Fin m) ↦
      (s.1.push (max s.2.1 (g k.1)), max s.2.1 (g k.1), s.2.2 + 2))
      (Array.emptyWithCapacity n, 0, 0)
    res.1.size = m ∧ res.2.2 = 2 * m ∧
      (∀ b : ℕ, res.2.1 ≤ b ↔ ∀ t : ℕ, t < m → g t ≤ b) ∧
      (∀ (u : ℕ) (_ : u < m) (b : ℕ), res.1[u]! ≤ b ↔ ∀ t : ℕ, t ≤ u → g t ≤ b) := by
  induction m with
  | zero =>
    rw [Fin.foldl_zero]
    exact ⟨rfl, rfl, fun _ ↦ ⟨fun _ _ h ↦ absurd h (Nat.not_lt_zero _), fun _ ↦ Nat.zero_le _⟩,
      fun _ h ↦ by omega⟩
  | succ m ih =>
    rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
    obtain ⟨hsz, hst, hcur, harr⟩ := ih
    refine ⟨by rw [Array.size_push, hsz], by omega, fun b ↦ ?_, fun u hu b ↦ ?_⟩
    · rw [Nat.max_le, hcur b]
      exact ⟨fun ⟨hl, hr⟩ t ht ↦ (Nat.lt_succ_iff_lt_or_eq.mp ht).elim (hl t) (· ▸ hr),
        fun h ↦ ⟨fun t ht ↦ h t (Nat.lt_succ_of_lt ht), h m (Nat.lt_succ_self m)⟩⟩
    · set F := Fin.foldl m (fun (s : Array ℕ × ℕ × ℕ) (k : Fin m) ↦
        (s.1.push (max s.2.1 (g k.1)), max s.2.1 (g k.1), s.2.2 + 2))
        (Array.emptyWithCapacity n, 0, 0)
      have hsz' : u < (F.1.push (max F.2.1 (g m))).size := by rw [Array.size_push, hsz]; exact hu
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hum | rfl
      · have hlt : u < F.1.size := hsz ▸ hum
        rw [getElem!_pos (F.1.push (max F.2.1 (g m))) u hsz', Array.getElem_push_lt hlt,
          ← getElem!_pos F.1 u hlt]
        exact harr u hum b
      · have hget : (F.1.push (max F.2.1 (g u)))[u] = max F.2.1 (g u) := by
          simpa [hsz] using (Array.getElem_push_eq :
            (F.1.push (max F.2.1 (g u)))[F.1.size] = max F.2.1 (g u))
        rw [getElem!_pos (F.1.push (max F.2.1 (g u))) u hsz', hget, Nat.max_le, hcur b]
        exact ⟨fun ⟨hl, hr⟩ t ht ↦ (Nat.lt_or_eq_of_le ht).elim (hl t) (· ▸ hr),
          fun h ↦ ⟨fun t ht ↦ h t ht.le, h u le_rfl⟩⟩

private theorem prefixMaxArray_spec {n : ℕ} (f : Fin n → Fin n) :
    (prefixMaxArray f).1.size = n ∧ (prefixMaxArray f).2 = 2 * n ∧
      ∀ (u : Fin n) (b : ℕ), (prefixMaxArray f).1[u.val]! ≤ b ↔
        ∀ t : Fin n, t.val ≤ u.val → (f t).val ≤ b := by
  let g (t : ℕ) : ℕ := if h : t < n then (f ⟨t, h⟩).val else 0
  have hfeq : (fun (s : Array ℕ × ℕ × ℕ) (k : Fin n) ↦
      let m := max s.2.1 (f k).val; (s.1.push m, m, s.2.2 + 2)) =
      (fun (s : Array ℕ × ℕ × ℕ) (k : Fin n) ↦
        (s.1.push (max s.2.1 (g k.1)), max s.2.1 (g k.1), s.2.2 + 2)) := by
    funext s k; simp only [g, k.isLt, ↓reduceDIte]
  obtain ⟨hsz, hst, -, harr⟩ := prefixMaxArray_foldl_aux g n n
  rw [prefixMaxArray_def]; dsimp only; rw [hfeq]
  refine ⟨hsz, hst, fun u b ↦ (harr u.val u.isLt b).trans ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩⟩
  · have := h t.val ht; simp only [g, t.isLt, ↓reduceDIte] at this; exact this
  · have htn : t < n := lt_of_le_of_lt ht u.isLt
    simp only [g, htn, ↓reduceDIte]; exact h ⟨t, htn⟩ ht

/-- One `O(1)` iteration of Algorithm 6.8 at `j : Fin n`, evaluating comparisons via preprocessed
`prefMaxPhi` and `prefMaxInv`, pushing descriptors onto `acc`, and updating the step counter. -/
@[expose] def stepComplDesc {n : ℕ} (φ : Equiv.Perm (Fin n))
    (prefMaxPhi prefMaxInv : Array ℕ) (acc : Array (ComplDesc n)) (st : ℕ) (j : Fin n) :
    Array (ComplDesc n) × ℕ :=
  let invj : Fin n := φ.symm j
  let condBoth : Bool := if hk : invj.val + 1 < n then
    if j.val + 1 < n then (φ ⟨invj.val + 1, hk⟩).val == j.val + 1 else false else false
  let sBoth : ℕ := if invj.val + 1 < n then (if j.val + 1 < n then 3 else 2) else 1
  if condBoth then
    if prefMaxPhi[invj.val]! ≤ j.val then (acc.push (.single 0 j), st + sBoth + 2)
    else if prefMaxInv[j.val]! ≤ invj.val then (acc.push (.single 1 j), st + sBoth + 3)
    else (acc.push (.union j), st + sBoth + 3)
  else
    let res0 : Array (ComplDesc n) × ℕ := if hj : j.val + 1 < n then
      if (φ.symm ⟨j.val + 1, hj⟩).val ≤ invj.val then (acc.push (.single 0 j), st + sBoth + 3)
      else (acc, st + sBoth + 2) else (acc, st + sBoth + 1)
    if hk : invj.val + 1 < n then
      if (φ ⟨invj.val + 1, hk⟩).val ≤ j.val then (res0.1.push (.single 1 j), res0.2 + 2)
      else (res0.1, res0.2 + 1) else (res0.1, res0.2 + 1)

/-- Definitional equality for `stepComplDesc`. -/
theorem stepComplDesc_def {n : ℕ} (φ : Equiv.Perm (Fin n))
    (prefMaxPhi prefMaxInv : Array ℕ) (acc : Array (ComplDesc n)) (st : ℕ) (j : Fin n) :
    stepComplDesc φ prefMaxPhi prefMaxInv acc st j =
      (let invj : Fin n := φ.symm j
       let condBoth : Bool := if hk : invj.val + 1 < n then
         if j.val + 1 < n then (φ ⟨invj.val + 1, hk⟩).val == j.val + 1 else false else false
       let sBoth : ℕ := if invj.val + 1 < n then (if j.val + 1 < n then 3 else 2) else 1
       if condBoth then
         if prefMaxPhi[invj.val]! ≤ j.val then (acc.push (.single 0 j), st + sBoth + 2)
         else if prefMaxInv[j.val]! ≤ invj.val then (acc.push (.single 1 j), st + sBoth + 3)
         else (acc.push (.union j), st + sBoth + 3)
       else
         let res0 : Array (ComplDesc n) × ℕ := if hj : j.val + 1 < n then
           if (φ.symm ⟨j.val + 1, hj⟩).val ≤ invj.val then
             (acc.push (.single 0 j), st + sBoth + 3)
           else (acc, st + sBoth + 2) else (acc, st + sBoth + 1)
         if hk : invj.val + 1 < n then
           if (φ ⟨invj.val + 1, hk⟩).val ≤ j.val then (res0.1.push (.single 1 j), res0.2 + 2)
           else (res0.1, res0.2 + 1) else (res0.1, res0.2 + 1)) := by rfl

/-- Computable two-phase `O(n)` implementation of Algorithm 6.8, returning symbolic endpoint
descriptors `(cdimTwoComplementsExec φ).1` and executed operation count
`(cdimTwoComplementsExec φ).2`. -/
@[expose] def cdimTwoComplementsExec {n : ℕ} (φ : Equiv.Perm (Fin n)) :
    List (ComplDesc n) × ℕ :=
  let phase1Phi := prefixMaxArray (fun k ↦ φ k)
  let phase1Inv := prefixMaxArray (fun u ↦ φ.symm u)
  let phase2 := Fin.foldl n (fun (p : Array (ComplDesc n) × ℕ) (j : Fin n) ↦
    stepComplDesc φ phase1Phi.1 phase1Inv.1 p.1 p.2 j) (Array.emptyWithCapacity n, 0)
  (phase2.1.toList, phase1Phi.2 + phase1Inv.2 + phase2.2)

/-- Definitional equality for `cdimTwoComplementsExec`. -/
theorem cdimTwoComplementsExec_def {n : ℕ} (φ : Equiv.Perm (Fin n)) :
    cdimTwoComplementsExec φ =
      (let phase1Phi := prefixMaxArray (fun k ↦ φ k)
       let phase1Inv := prefixMaxArray (fun u ↦ φ.symm u)
       let phase2 := Fin.foldl n (fun (p : Array (ComplDesc n) × ℕ) (j : Fin n) ↦
         stepComplDesc φ phase1Phi.1 phase1Inv.1 p.1 p.2 j) (Array.emptyWithCapacity n, 0)
       (phase2.1.toList, phase1Phi.2 + phase1Inv.2 + phase2.2)) := by rfl

private theorem step0_eval {n : ℕ} (φ : Equiv.Perm (Fin n)) (acc : Array (ComplDesc n))
    (st sB : ℕ) (hsB : sB ≤ 3) (j : Fin n) :
    let res0 : Array (ComplDesc n) × ℕ := if hj : j.val + 1 < n then
      if (φ.symm ⟨j.val + 1, hj⟩).val ≤ (φ.symm j).val then (acc.push (.single 0 j), st + sB + 3)
      else (acc, st + sB + 2) else (acc, st + sB + 1)
    res0.1.toList.map (evalComplDesc φ) = acc.toList.map (evalComplDesc φ) ++
      (let _ := Classical.propDecidable
       if ∃ hj : j.val + 1 < n, φ.symm ⟨j.val + 1, hj⟩ ≤ φ.symm j then
        [Set.Icc (ptClosed (permClosure φ) j)
          (cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) 0 j)] else []) ∧
      res0.2 ≤ st + 6 := by
  dsimp only; refine ⟨?_, by split_ifs <;> omega⟩
  by_cases hj : j.val + 1 < n
  · by_cases hle : (φ.symm ⟨j.val + 1, hj⟩).val ≤ (φ.symm j).val
    · have h0 : ∃ hj' : j.val + 1 < n, φ.symm ⟨j.val + 1, hj'⟩ ≤ φ.symm j := ⟨hj, hle⟩
      simp only [eq_true h0, ↓reduceIte]; simp only [hj, ↓reduceDIte, eq_true hle, ↓reduceIte,
        Array.toList_push, List.map_append, List.map_cons, List.map_nil, evalComplDesc_single]
    · have h0 : ¬ ∃ hj' : j.val + 1 < n, φ.symm ⟨j.val + 1, hj'⟩ ≤ φ.symm j := fun ⟨_, h⟩ ↦ hle h
      simp only [eq_false h0, ↓reduceIte]; simp only [hj, ↓reduceDIte, eq_false hle, ↓reduceIte,
        List.append_nil]
  · have h0 : ¬ ∃ hj' : j.val + 1 < n, φ.symm ⟨j.val + 1, hj'⟩ ≤ φ.symm j := fun ⟨hj', _⟩ ↦ hj hj'
    simp only [eq_false h0, ↓reduceIte]; simp only [hj, ↓reduceDIte, List.append_nil]

private theorem step1_eval {n : ℕ} (φ : Equiv.Perm (Fin n)) (p : Array (ComplDesc n) × ℕ)
    (j : Fin n) :
    let res1 : Array (ComplDesc n) × ℕ := if hk : (φ.symm j).val + 1 < n then
      if (φ ⟨(φ.symm j).val + 1, hk⟩).val ≤ j.val then (p.1.push (.single 1 j), p.2 + 2)
      else (p.1, p.2 + 1) else (p.1, p.2 + 1)
    res1.1.toList.map (evalComplDesc φ) = p.1.toList.map (evalComplDesc φ) ++
      (let _ := Classical.propDecidable
       if ∃ hk : (φ.symm j).val + 1 < n, (φ ⟨(φ.symm j).val + 1, hk⟩).val ≤ j.val then
        [Set.Icc (ptClosed (permClosure φ) j)
          (cgChainPt (permClosure φ) (permChains φ) (permClosure_eq_iInter φ) 1 j)] else []) ∧
      res1.2 ≤ p.2 + 2 := by
  dsimp only; refine ⟨?_, by split_ifs <;> omega⟩
  by_cases hk : (φ.symm j).val + 1 < n
  · by_cases hle : (φ ⟨(φ.symm j).val + 1, hk⟩).val ≤ j.val
    · have h1 : ∃ hk' : (φ.symm j).val + 1 < n, (φ ⟨(φ.symm j).val + 1, hk'⟩).val ≤ j.val :=
        ⟨hk, hle⟩
      simp only [eq_true h1, ↓reduceIte]; simp only [hk, ↓reduceDIte, eq_true hle, ↓reduceIte,
        Array.toList_push, List.map_append, List.map_cons, List.map_nil, evalComplDesc_single]
    · have h1 : ¬ ∃ hk' : (φ.symm j).val + 1 < n, (φ ⟨(φ.symm j).val + 1, hk'⟩).val ≤ j.val :=
        fun ⟨_, h⟩ ↦ hle h
      simp only [eq_false h1, ↓reduceIte]; simp only [hk, ↓reduceDIte, eq_false hle, ↓reduceIte,
        List.append_nil]
  · have h1 : ¬ ∃ hk' : (φ.symm j).val + 1 < n, (φ ⟨(φ.symm j).val + 1, hk'⟩).val ≤ j.val :=
      fun ⟨hk', _⟩ ↦ hk hk'
    simp only [eq_false h1, ↓reduceIte]; simp only [hk, ↓reduceDIte, List.append_nil]

private theorem stepComplDesc_map_eval {n : ℕ} (φ : Equiv.Perm (Fin n))
    (acc : Array (ComplDesc n)) (st : ℕ) (j : Fin n) :
    let res := stepComplDesc φ (prefixMaxArray fun k ↦ φ k).1 (prefixMaxArray fun u ↦ φ.symm u).1
      acc st j
    res.1.toList.map (evalComplDesc φ) =
      acc.toList.map (evalComplDesc φ) ++ cdimTwoComplementsStep φ j ∧ res.2 ≤ st + 8 := by
  have hpt1_iff := ((prefixMaxArray_spec (fun k ↦ φ k)).2.2 (φ.symm j) j.val).trans
    (ptClosed_eq_cgChainPt_one_iff φ j).symm
  have hpt0_iff := ((prefixMaxArray_spec (fun u ↦ φ.symm u)).2.2 j (φ.symm j).val).trans
    (ptClosed_eq_cgChainPt_zero_iff φ j).symm
  have hcb_iff : (if hk : (φ.symm j).val + 1 < n then
      if j.val + 1 < n then (φ ⟨(φ.symm j).val + 1, hk⟩).val == j.val + 1 else false
      else false) = true ↔ ∃ hk : (φ.symm j).val + 1 < n, ∃ hj : j.val + 1 < n,
      φ ⟨(φ.symm j).val + 1, hk⟩ = ⟨j.val + 1, hj⟩ := by
    split_ifs with hk hj
    · exact beq_iff_eq.trans
        ⟨fun h ↦ ⟨hk, hj, Fin.ext h⟩, fun ⟨_, _, hphi⟩ ↦ congrArg Fin.val hphi⟩
    · simp only [false_iff, not_exists]; exact fun _ hj' _ ↦ hj hj'
    · simp only [false_iff, not_exists]; exact fun hk' _ _ ↦ hk hk'
  dsimp only; rw [stepComplDesc_def, cdimTwoComplementsStep_def]; dsimp only
  set condB : Bool := if hk : (φ.symm j).val + 1 < n then
    if j.val + 1 < n then (φ ⟨(φ.symm j).val + 1, hk⟩).val == j.val + 1 else false else false
  set sB : ℕ := if (φ.symm j).val + 1 < n then (if j.val + 1 < n then 3 else 2) else 1
  have hsB : sB ≤ 3 := by dsimp [sB]; split_ifs <;> omega
  by_cases hcb : condB = true
  · have hcb' := hcb_iff.mp hcb; simp only [hcb, ↓reduceIte, hcb']
    by_cases h1 : (prefixMaxArray (fun k ↦ φ k)).1[(φ.symm j).val]! ≤ j.val
    · have h1' := hpt1_iff.mp h1
      refine ⟨by simp only [eq_true h1, eq_true h1', ↓reduceIte, Array.toList_push,
          List.map_append, List.map_cons, List.map_nil, evalComplDesc_single],
        by simp only [eq_true h1, ↓reduceIte]; omega⟩
    · have h1' := mt hpt1_iff.mpr h1
      by_cases h0 : (prefixMaxArray (fun u ↦ φ.symm u)).1[j.val]! ≤ (φ.symm j).val
      · have h0' := hpt0_iff.mp h0
        refine ⟨by simp only [eq_false h1, eq_false h1', eq_true h0, eq_true h0', ↓reduceIte,
            Array.toList_push, List.map_append, List.map_cons, List.map_nil,
            evalComplDesc_single],
          by simp only [eq_false h1, eq_true h0, ↓reduceIte]; omega⟩
      · have h0' := mt hpt0_iff.mpr h0
        refine ⟨by simp only [eq_false h1, eq_false h1', eq_false h0, eq_false h0', ↓reduceIte,
            Array.toList_push, List.map_append, List.map_cons, List.map_nil, evalComplDesc_union],
          by simp only [eq_false h1, eq_false h0, ↓reduceIte]; omega⟩
  · have hcb' : ¬ ∃ hk : (φ.symm j).val + 1 < n,
        ∃ hj : j.val + 1 < n, φ ⟨(φ.symm j).val + 1, hk⟩ = ⟨j.val + 1, hj⟩ :=
      fun h ↦ hcb (hcb_iff.mpr h)
    simp only [Bool.eq_false_iff.mpr hcb, Bool.false_eq_true, ↓reduceIte, hcb']
    let res0 : Array (ComplDesc n) × ℕ := if hj : j.val + 1 < n then
      if (φ.symm ⟨j.val + 1, hj⟩).val ≤ (φ.symm j).val then (acc.push (.single 0 j), st + sB + 3)
      else (acc, st + sB + 2) else (acc, st + sB + 1)
    obtain ⟨h0m, h0s⟩ := step0_eval φ acc st sB hsB j
    obtain ⟨h1m, h1s⟩ := step1_eval φ res0 j
    refine ⟨?_, ?_⟩
    · change (if hk : (φ.symm j).val + 1 < n then
        if (φ ⟨(φ.symm j).val + 1, hk⟩).val ≤ j.val then (res0.1.push (.single 1 j), res0.2 + 2)
        else (res0.1, res0.2 + 1) else (res0.1, res0.2 + 1)).1.toList.map (evalComplDesc φ) = _
      rw [h1m, h0m, List.append_assoc]
    · change (if hk : (φ.symm j).val + 1 < n then
        if (φ ⟨(φ.symm j).val + 1, hk⟩).val ≤ j.val then (res0.1.push (.single 1 j), res0.2 + 2)
        else (res0.1, res0.2 + 1) else (res0.1, res0.2 + 1)).2 ≤ st + 8
      dsimp only [res0] at h1s ⊢; omega

private theorem exec_foldl_aux {n : ℕ} (φ : Equiv.Perm (Fin n)) (m : ℕ) (hm : m ≤ n) :
    let res := Fin.foldl m (fun (p : Array (ComplDesc n) × ℕ) (k : Fin m) ↦
      stepComplDesc φ (prefixMaxArray fun k ↦ φ k).1 (prefixMaxArray fun u ↦ φ.symm u).1
        p.1 p.2 ⟨k.1, k.2.trans_le hm⟩) (Array.emptyWithCapacity n, 0)
    res.1.toList.map (evalComplDesc φ) =
      ((List.finRange m).map fun k ↦ (⟨k.1, k.2.trans_le hm⟩ : Fin n)).flatMap
        (cdimTwoComplementsStep φ) ∧ res.2 ≤ 8 * m := by
  induction m with
  | zero => dsimp only; rw [Fin.foldl_zero]; simp [Array.emptyWithCapacity]
  | succ m ih =>
    dsimp only at ih ⊢
    rw [Fin.foldl_succ_last, List.finRange_succ_last, List.map_append, List.map_cons,
      List.map_nil, List.map_map, List.flatMap_append, List.flatMap_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    obtain ⟨ih_map, ih_st⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨hstep_map, hstep_st⟩ := stepComplDesc_map_eval φ _ _ ⟨m, hm⟩
    exact ⟨by rw [hstep_map, ih_map]; rfl, by omega⟩

/-- Exact equivalence between `cdimTwoComplementsExec` and `cdimTwoComplementsAlg`. -/
theorem cdimTwoComplementsExec_map_eval {n : ℕ} (φ : Equiv.Perm (Fin n)) :
    (cdimTwoComplementsExec φ).1.map (evalComplDesc φ) = cdimTwoComplementsAlg φ := by
  rw [cdimTwoComplementsExec_def, cdimTwoComplementsAlg_def]
  obtain ⟨hmap, -⟩ := exec_foldl_aux φ n le_rfl
  dsimp only at hmap ⊢; simpa using hmap

/-- `(cdimTwoComplementsExec φ).1` has no duplicates. -/
theorem nodup_cdimTwoComplementsExec {n : ℕ} (φ : Equiv.Perm (Fin n)) :
    (cdimTwoComplementsExec φ).1.Nodup :=
  List.Nodup.of_map (evalComplDesc φ)
    ((cdimTwoComplementsExec_map_eval φ).symm ▸ nodup_cdimTwoComplementsAlg φ)

/-- Uniform `12 * n` upper bound on the operation count of `cdimTwoComplementsExec`. -/
theorem cdimTwoComplementsExec_steps_le_twelve_mul {n : ℕ} (φ : Equiv.Perm (Fin n)) :
    (cdimTwoComplementsExec φ).2 ≤ 12 * n := by
  rw [cdimTwoComplementsExec_def]
  have h1 := (prefixMaxArray_spec (fun k ↦ φ k)).2.1
  have h2 := (prefixMaxArray_spec (fun u ↦ φ.symm u)).2.1
  have h3 := (exec_foldl_aux φ n le_rfl).2
  have hfold : (fun (p : Array (ComplDesc n) × ℕ) (j : Fin n) ↦
      stepComplDesc φ (prefixMaxArray fun k ↦ φ k).1 (prefixMaxArray fun u ↦ φ.symm u).1
        p.1 p.2 j) =
      (fun (p : Array (ComplDesc n) × ℕ) (k : Fin n) ↦
        stepComplDesc φ (prefixMaxArray fun k ↦ φ k).1 (prefixMaxArray fun u ↦ φ.symm u).1
          p.1 p.2 ⟨k.1, k.2.trans_le le_rfl⟩) := rfl
  dsimp only at h1 h2 h3 ⊢; rw [hfold]; omega

/-- Uniform linear step bound for `cdimTwoComplementsExec`. -/
theorem cdimTwoComplementsExec_steps_le :
    ∃ C : ℕ, ∀ (n : ℕ) (φ : Equiv.Perm (Fin n)), (cdimTwoComplementsExec φ).2 ≤ C * n :=
  ⟨12, fun _ φ ↦ cdimTwoComplementsExec_steps_le_twelve_mul φ⟩

/-- Proposition 6.10: Algorithm 6.8 runs in `O(n)`. -/
theorem prop_complexity (Φ : (n : ℕ) → Equiv.Perm (Fin n)) :
    (fun n : ℕ ↦ ((cdimTwoComplementsExec (Φ n)).2 : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 12 (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast cdimTwoComplementsExec_steps_le_twelve_mul (Φ n)

end AlgorithmAndComplexity

end Papers.arxiv_2507_22682
