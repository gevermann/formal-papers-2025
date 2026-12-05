module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Radu Curticapean, Julian
   Dörfler, and Christian Ikenmeyer, "Which Graph Motif Parameters Count？", lipics-mfcs-2025-23,
   DOI: https://doi.org/10.4230/LIPIcs.MFCS.2025.23. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2025_23.OrderedGraph
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph motif parameters, linear independence, and the Witness Theorem

Formalizes unordered and ordered graph motif parameters (Definition 10), linear independence of
induced subgraph counts (Fact 9), integer-valuedness characterization (Lemma 11), the quadratic
nonnegative counterexample (Example 1), decomposition of unordered induced counts into ordered ones
(Equation (2)), and The Witness Theorem (Theorem 23).
-/

public section

namespace Papers.lipics_mfcs_2025_23

/-- A finite simple graph on `Fin k` (carrying both its vertex count `k` and adjacency). -/
abbrev FinGraph : Type := Σ k : ℕ, SimpleGraph (Fin k)

/-- Disjoint union of two finite graphs on `Fin n₁` and `Fin n₂`, ordered with `Fin n₁` before
`Fin n₂` under `Fin (n₁ + n₂)`. -/
@[expose] def disjointUnion2 {n₁ n₂ : ℕ} (G₁ : SimpleGraph (Fin n₁))
    (G₂ : SimpleGraph (Fin n₂)) : SimpleGraph (Fin (n₁ + n₂)) where
  Adj x y :=
    match finSumFinEquiv.symm x, finSumFinEquiv.symm y with
    | Sum.inl a, Sum.inl b => G₁.Adj a b
    | Sum.inr a, Sum.inr b => G₂.Adj a b
    | _, _ => False
  symm := ⟨fun x y h => by
    rcases hx : finSumFinEquiv.symm x with a | a <;>
      rcases hy : finSumFinEquiv.symm y with b | b
    · simp only [hx, hy] at h ⊢; exact (G₁.adj_comm a b).mp h
    · simp only [hx, hy] at h
    · simp only [hx, hy] at h
    · simp only [hx, hy] at h ⊢; exact (G₂.adj_comm a b).mp h⟩
  loopless := ⟨fun x h => by
    rcases hx : finSumFinEquiv.symm x with a | a <;> simp only [hx] at h
    · exact G₁.loopless.irrefl a h
    · exact G₂.loopless.irrefl a h⟩

lemma disjointUnion2_isPure {n₁ n₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (h₁ : IsPureGraph G₁) (h₂ : IsPureGraph G₂) : IsPureGraph (disjointUnion2 G₁ G₂) := by
  intro x
  rcases hx : finSumFinEquiv.symm x with a | a
  · obtain ⟨b, hab⟩ := h₁ a
    refine ⟨finSumFinEquiv (Sum.inl b), ?_⟩
    change match finSumFinEquiv.symm x, finSumFinEquiv.symm (finSumFinEquiv (Sum.inl b)) with
      | Sum.inl u, Sum.inl v => G₁.Adj u v | Sum.inr u, Sum.inr v => G₂.Adj u v | _, _ => False
    rw [hx, Equiv.symm_apply_apply]
    exact hab
  · obtain ⟨b, hab⟩ := h₂ a
    refine ⟨finSumFinEquiv (Sum.inr b), ?_⟩
    change match finSumFinEquiv.symm x, finSumFinEquiv.symm (finSumFinEquiv (Sum.inr b)) with
      | Sum.inl u, Sum.inl v => G₁.Adj u v | Sum.inr u, Sum.inr v => G₂.Adj u v | _, _ => False
    rw [hx, Equiv.symm_apply_apply]
    exact hab

/-- Left ordered embedding into `disjointUnion2 G₁ G₂`. -/
@[expose] def disjointUnion2.inlEmb {n₁ n₂ : ℕ} (G₁ : SimpleGraph (Fin n₁))
    (G₂ : SimpleGraph (Fin n₂)) : G₁ ↪og disjointUnion2 G₁ G₂ where
  toFun a := Fin.castAdd n₂ a
  inj' a b h := Fin.ext (by simpa using congrArg Fin.val h)
  map_rel_iff' := fun {a b} => Iff.rfl
  map_adj_iff' := fun {a b} => by
    have h1 : finSumFinEquiv.symm (Fin.castAdd n₂ a) = Sum.inl a := by
      rw [Equiv.symm_apply_eq]; rfl
    have h2 : finSumFinEquiv.symm (Fin.castAdd n₂ b) = Sum.inl b := by
      rw [Equiv.symm_apply_eq]; rfl
    change (match finSumFinEquiv.symm (Fin.castAdd n₂ a),
        finSumFinEquiv.symm (Fin.castAdd n₂ b) with
      | Sum.inl u, Sum.inl v => G₁.Adj u v | Sum.inr u, Sum.inr v => G₂.Adj u v | _, _ => False) ↔
      G₁.Adj a b
    rw [h1, h2]

/-- Right ordered embedding into `disjointUnion2 G₁ G₂`. -/
@[expose] def disjointUnion2.inrEmb {n₁ n₂ : ℕ} (G₁ : SimpleGraph (Fin n₁))
    (G₂ : SimpleGraph (Fin n₂)) : G₂ ↪og disjointUnion2 G₁ G₂ where
  toFun a := Fin.natAdd n₁ a
  inj' a b h := Fin.ext (by
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd] at this
    omega)
  map_rel_iff' := fun {a b} => by
    change n₁ + a.val ≤ n₁ + b.val ↔ a.val ≤ b.val
    exact ⟨Nat.le_of_add_le_add_left, fun h => Nat.add_le_add_left h n₁⟩
  map_adj_iff' := fun {a b} => by
    have h1 : finSumFinEquiv.symm (Fin.natAdd n₁ a) = Sum.inr a := by
      rw [Equiv.symm_apply_eq]; rfl
    have h2 : finSumFinEquiv.symm (Fin.natAdd n₁ b) = Sum.inr b := by
      rw [Equiv.symm_apply_eq]; rfl
    change (match finSumFinEquiv.symm (Fin.natAdd n₁ a),
        finSumFinEquiv.symm (Fin.natAdd n₁ b) with
      | Sum.inl u, Sum.inl v => G₁.Adj u v | Sum.inr u, Sum.inr v => G₂.Adj u v | _, _ => False) ↔
      G₂.Adj a b
    rw [h1, h2]

/-- Disjoint union of a list of `FinGraph`s, preserving the component linear orderings. -/
@[expose] def finGraphDisjointUnion : List FinGraph → FinGraph
  | [] => ⟨0, ⊥⟩
  | p :: rest =>
    let q := finGraphDisjointUnion rest
    ⟨p.1 + q.1, disjointUnion2 p.2 q.2⟩

lemma finGraphDisjointUnion_isPure :
    ∀ L : List FinGraph, (∀ p ∈ L, IsPureGraph p.2) →
      IsPureGraph (finGraphDisjointUnion L).2
  | [], _ => fun x => Fin.elim0 x
  | p :: rest, hL => by
    dsimp only [finGraphDisjointUnion]
    exact disjointUnion2_isPure (hL p (List.mem_cons_self))
      (finGraphDisjointUnion_isPure rest (fun q hq => hL q (List.mem_cons_of_mem p hq)))

lemma finGraphDisjointUnion_emb :
    ∀ (L : List FinGraph) (p : FinGraph), p ∈ L →
      Nonempty (p.2 ↪og (finGraphDisjointUnion L).2)
  | [], _, hp => by simp at hp
  | q :: rest, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact ⟨disjointUnion2.inlEmb p.2 (finGraphDisjointUnion rest).2⟩
    · obtain ⟨e⟩ := finGraphDisjointUnion_emb rest p hrest
      exact ⟨e.trans (disjointUnion2.inrEmb q.2 (finGraphDisjointUnion rest).2)⟩

/-! ### Helper Lemmas on Copy Counts -/

/-- The **unlabeled induced-subgraph copy count** of pattern `H` in host `G`: the number of
vertex subsets `S : Set V` whose induced subgraph `G.induce S` is isomorphic to `H`. -/
@[expose] noncomputable def unorderedIndCount {W V : Type*}
    (H : SimpleGraph W) (G : SimpleGraph V) : ℕ :=
  Nat.card { S : Set V // Nonempty (H ≃g G.induce S) }

lemma unorderedIndCount_def {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) :
    unorderedIndCount H G = Nat.card { S : Set V // Nonempty (H ≃g G.induce S) } :=
  rfl

lemma unorderedIndCount_eq_card_finset {W V : Type*} [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V)
    [DecidablePred fun S : Finset V => Nonempty (H ≃g G.induce (S : Set V))] :
    unorderedIndCount H G =
      (Finset.univ.filter fun S : Finset V => Nonempty (H ≃g G.induce (S : Set V))).card := by
  classical
  rw [unorderedIndCount_def]
  let e : { S : Set V // Nonempty (H ≃g G.induce S) } ≃
      { S : Finset V // Nonempty (H ≃g G.induce (S : Set V)) } :=
    { toFun := fun ⟨S, hS⟩ => ⟨S.toFinset, by rw [Set.coe_toFinset]; exact hS⟩
      invFun := fun ⟨S, hS⟩ => ⟨(S : Set V), hS⟩
      left_inv := fun ⟨S, _⟩ => Subtype.ext (Set.coe_toFinset S)
      right_inv := fun ⟨S, _⟩ => Subtype.ext (by ext x; simp) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma unorderedIndCount_of_isEmpty {W V : Type*} [IsEmpty W]
    (H : SimpleGraph W) (G : SimpleGraph V) :
    unorderedIndCount H G = 1 := by
  rw [unorderedIndCount_def]
  have : Unique { S : Set V // Nonempty (H ≃g G.induce S) } :=
    { default := ⟨∅, ⟨{
        toEquiv := Equiv.equivOfIsEmpty W (∅ : Set V)
        map_rel_iff' := fun {a} => isEmptyElim a }⟩⟩
      uniq := fun ⟨S, ⟨e⟩⟩ => Subtype.ext <| Set.eq_empty_iff_forall_notMem.mpr fun v hv =>
        isEmptyElim (e.symm ⟨v, hv⟩) }
  exact Nat.card_unique

lemma unorderedIndCount_self {V : Type*} [Finite V] (G : SimpleGraph V) :
    unorderedIndCount G G = 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [unorderedIndCount_def]
  have : Unique { S : Set V // Nonempty (G ≃g G.induce S) } :=
    { default := ⟨Set.univ, ⟨{
        toEquiv := (Equiv.Set.univ V).symm
        map_rel_iff' := fun {a b} => Iff.rfl }⟩⟩
      uniq := fun ⟨S, ⟨e⟩⟩ => by
        apply Subtype.ext
        dsimp only
        have hcard : S.toFinset.card = Fintype.card V := by
          rw [Set.toFinset_card]
          exact (Fintype.card_congr e.toEquiv).symm
        have huniv : S.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
        change S = Set.univ
        rw [← Set.coe_toFinset S, huniv, Finset.coe_univ] }
  exact Nat.card_unique

lemma unorderedIndCount_eq_zero_of_card_le {k m : ℕ}
    (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin m))
    (hkm : m ≤ k) (hiso : IsEmpty (H ≃g G)) :
    unorderedIndCount H G = 0 := by
  rw [unorderedIndCount_def, Nat.card_eq_zero]
  left
  rw [isEmpty_subtype]
  rintro S ⟨e⟩
  have hle : Fintype.card (Fin k) ≤ Fintype.card (Fin m) := by
    have : Function.Injective (fun x : Fin k => (e x).1) := fun a b hab =>
      e.injective (Subtype.ext hab)
    exact Fintype.card_le_of_injective _ this
  simp only [Fintype.card_fin] at hle
  have heq : k = m := le_antisymm hle hkm
  subst heq
  have : Fintype S := Fintype.ofFinite S
  have hcardS : Fintype.card S = k := (Fintype.card_congr e.toEquiv).symm.trans (Fintype.card_fin k)
  have hS_univ : S = Set.univ := by
    classical
    have hfin : S.toFinset.card = Fintype.card (Fin k) := by
      rw [Set.toFinset_card, Fintype.card_fin]
      exact hcardS
    have hu := Finset.eq_univ_of_card _ hfin
    rw [← Set.coe_toFinset S, hu, Finset.coe_univ]
  subst hS_univ
  let iso : H ≃g G :=
    { toEquiv := e.toEquiv.trans (Equiv.Set.univ (Fin k))
      map_rel_iff' := fun {a b} => e.map_rel_iff' }
  exact hiso.false iso

lemma orderedIndCount_eq_zero_of_not_iso_le {k m : ℕ}
    (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin m))
    (hkm : m ≤ k) (hiso : IsEmpty (H ≃og G)) :
    orderedIndCount H G = 0 := by
  by_cases hlt : m < k
  · exact orderedIndCount_eq_zero_of_card_lt H G (by simpa using hlt)
  · have heq : k = m := by omega
    subst heq
    exact orderedIndCount_eq_zero_of_not_iso H G rfl hiso

/-! ### Fact 9 (Linear Independence of Induced Subgraph Counts) -/

/-- **Fact 9 (Unordered)**: For any finite list of pairwise non-isomorphic graphs `L`, the
restricted induced subgraph counting functions `G ↦ #Ind(H → G)` on `L` are linearly independent
over `ℚ`. -/
theorem fact_9_unordered (L : List FinGraph)
    (hpair : L.Pairwise fun p q => IsEmpty (p.2 ≃g q.2)) :
    LinearIndependent ℚ (fun i : Fin L.length => fun j : Fin L.length =>
      (unorderedIndCount (L[i]).2 (L[j]).2 : ℚ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  let S : Finset (Fin L.length) := Finset.univ.filter fun i => g i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image S (fun i => (L[i]).1) hS
  have hi₀_ne : g i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hrow := congrFun hg i₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
  have hterm : ∀ i : Fin L.length, i ≠ i₀ →
      g i * (unorderedIndCount (L[i]).2 (L[i₀]).2 : ℚ) = 0 := by
    intro i hii₀
    by_cases hgi : g i = 0
    · simp [hgi]
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩
      have hle : (L[i₀]).1 ≤ (L[i]).1 := hi₀_min i hiS
      have hne_iso : IsEmpty ((L[i]).2 ≃g (L[i₀]).2) := by
        rw [List.pairwise_iff_getElem] at hpair
        rcases lt_or_gt_of_ne hii₀ with hlt | hgt
        · exact hpair i.1 i₀.1 i.2 i₀.2 hlt
        · exact ⟨fun e => (hpair i₀.1 i.1 i₀.2 i.2 hgt).false e.symm⟩
      have hzero := unorderedIndCount_eq_zero_of_card_le (L[i]).2 (L[i₀]).2 hle hne_iso
      change g i * (unorderedIndCount (L[i]).2 (L[i₀]).2 : ℚ) = 0
      rw [hzero]
      simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hrow
  have hsum_zero : ∑ i ∈ Finset.univ.erase i₀,
      g i * (unorderedIndCount (L[i]).2 (L[i₀]).2 : ℚ) = 0 :=
    Finset.sum_eq_zero fun i hi => hterm i (Finset.ne_of_mem_erase hi)
  rw [hsum_zero, add_zero, unorderedIndCount_self] at hrow
  simp only [Nat.cast_one, mul_one] at hrow
  exact hi₀_ne hrow

/-- **Fact 9 (Ordered)**: For any finite list of pairwise non-isomorphic ordered graphs `L`, the
restricted ordered induced subgraph counting functions `G ↦ #Ind(H → G)` on `L` are linearly
independent over `ℚ`. -/
theorem fact_9_ordered (L : List FinGraph)
    (hpair : L.Pairwise fun p q => IsEmpty (p.2 ≃og q.2)) :
    LinearIndependent ℚ (fun i : Fin L.length => fun j : Fin L.length =>
      (orderedIndCount (L[i]).2 (L[j]).2 : ℚ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  let S : Finset (Fin L.length) := Finset.univ.filter fun i => g i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image S (fun i => (L[i]).1) hS
  have hi₀_ne : g i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hrow := congrFun hg i₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
  have hterm : ∀ i : Fin L.length, i ≠ i₀ →
      g i * (orderedIndCount (L[i]).2 (L[i₀]).2 : ℚ) = 0 := by
    intro i hii₀
    by_cases hgi : g i = 0
    · simp [hgi]
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩
      have hle : (L[i₀]).1 ≤ (L[i]).1 := hi₀_min i hiS
      have hne_iso : IsEmpty ((L[i]).2 ≃og (L[i₀]).2) := by
        rw [List.pairwise_iff_getElem] at hpair
        rcases lt_or_gt_of_ne hii₀ with hlt | hgt
        · exact hpair i.1 i₀.1 i.2 i₀.2 hlt
        · exact ⟨fun e => (hpair i₀.1 i.1 i₀.2 i.2 hgt).false e.symm⟩
      have hzero := orderedIndCount_eq_zero_of_not_iso_le (L[i]).2 (L[i₀]).2 hle hne_iso
      change g i * (orderedIndCount (L[i]).2 (L[i₀]).2 : ℚ) = 0
      rw [hzero]
      simp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hrow
  have hsum_zero : ∑ i ∈ Finset.univ.erase i₀,
      g i * (orderedIndCount (L[i]).2 (L[i₀]).2 : ℚ) = 0 :=
    Finset.sum_eq_zero fun i hi => hterm i (Finset.ne_of_mem_erase hi)
  rw [hsum_zero, add_zero, orderedIndCount_self] at hrow
  simp only [Nat.cast_one, mul_one] at hrow
  exact hi₀_ne hrow

/-! ### Definition 10 (Graph Motif Parameters) and Lemma 11 -/

/-- **Unordered graph motif parameter (Definition 10)**: a finite `ℚ`-linear combination of
induced subgraph counts `#Ind(Hᵢ → ★)` over pairwise non-isomorphic finite pattern graphs `Hᵢ`. -/
structure GraphMotifParam where
  /-- List of `(Hᵢ, αᵢ)` pairs. -/
  terms : List (FinGraph × ℚ)
  /-- The pattern graphs are pairwise non-isomorphic. -/
  pairwise_noniso : (terms.map Prod.fst).Pairwise fun p q => IsEmpty (p.2 ≃g q.2)

/-- Evaluation of an unordered graph motif parameter on a graph `G`. -/
@[expose] noncomputable def GraphMotifParam.eval {V : Type*}
    (φ : GraphMotifParam) (G : SimpleGraph V) : ℚ :=
  (φ.terms.map fun t => t.2 * (unorderedIndCount t.1.2 G : ℚ)).sum

/-- Support `supp(φ)`: the pattern graphs appearing with nonzero coefficient. -/
@[expose] def GraphMotifParam.supp (φ : GraphMotifParam) : List FinGraph :=
  (φ.terms.filter fun t => decide (t.2 ≠ 0)).map Prod.fst

/-- A graph motif parameter is **pure** if every pattern in `supp(φ)` has no isolated vertices. -/
@[expose] def GraphMotifParam.IsPure (φ : GraphMotifParam) : Prop :=
  ∀ p ∈ φ.supp, IsPureGraph p.2

/-- Predicate that all coefficients of `φ` are nonnegative integers (`ℕ`). -/
@[expose] def GraphMotifParam.HasNonnegIntCoeffs (φ : GraphMotifParam) : Prop :=
  ∀ t ∈ φ.terms, ∃ n : ℕ, t.2 = n

/-- Predicate that all nonzero coefficients of `φ` are positive integers. -/
@[expose] def GraphMotifParam.HasNonnegIntNonzeroCoeffs (φ : GraphMotifParam) : Prop :=
  ∀ t ∈ φ.terms, t.2 ≠ 0 → ∃ n : ℕ, t.2 = n

/-- **Ordered graph motif parameter (Definition 10)**: a finite `ℚ`-linear combination of ordered
induced subgraph counts `#Ind(Hᵢ → ★)` over pairwise non-isomorphic ordered graphs `Hᵢ`. -/
structure OrderedGraphMotifParam where
  /-- List of `(Hᵢ, αᵢ)` pairs. -/
  terms : List (FinGraph × ℚ)
  /-- The ordered pattern graphs are pairwise non-isomorphic. -/
  pairwise_noniso : (terms.map Prod.fst).Pairwise fun p q => IsEmpty (p.2 ≃og q.2)

/-- Evaluation of an ordered graph motif parameter on an ordered graph `G`. -/
@[expose] noncomputable def OrderedGraphMotifParam.eval {V : Type*} [LinearOrder V]
    (φ : OrderedGraphMotifParam) (G : SimpleGraph V) : ℚ :=
  (φ.terms.map fun t => t.2 * (orderedIndCount t.1.2 G : ℚ)).sum

/-- Support `supp(φ)`: the ordered pattern graphs appearing with nonzero coefficient. -/
@[expose] def OrderedGraphMotifParam.supp (φ : OrderedGraphMotifParam) : List FinGraph :=
  (φ.terms.filter fun t => decide (t.2 ≠ 0)).map Prod.fst

/-- Purity for an ordered graph motif parameter: every pattern in `supp(φ)` has no isolated
vertices. -/
@[expose] def OrderedGraphMotifParam.IsPure (φ : OrderedGraphMotifParam) : Prop :=
  ∀ p ∈ φ.supp, IsPureGraph p.2

/-- Predicate that all coefficients of `φ` are nonnegative integers (`ℕ`). -/
@[expose] def OrderedGraphMotifParam.HasNonnegIntCoeffs (φ : OrderedGraphMotifParam) : Prop :=
  ∀ t ∈ φ.terms, ∃ n : ℕ, t.2 = n

/-- Predicate that `φ` has a negative coefficient. -/
@[expose] def OrderedGraphMotifParam.HasNegCoeff (φ : OrderedGraphMotifParam) : Prop :=
  ∃ t ∈ φ.terms, t.2 < 0

/-- `D`-good ordered graph motif parameter: all coefficients are nonnegative integers and all
patterns in `supp(φ)` satisfy `D`. -/
@[expose] def OrderedGraphMotifParam.IsGoodOn (D : FinGraph → Prop)
    (φ : OrderedGraphMotifParam) : Prop :=
  (∀ p ∈ φ.supp, D p) ∧ φ.HasNonnegIntCoeffs

lemma GraphMotifParam.mem_supp_iff (φ : GraphMotifParam) (p : FinGraph) :
    p ∈ φ.supp ↔ ∃ t ∈ φ.terms, t.2 ≠ 0 ∧ t.1 = p := by
  simp only [GraphMotifParam.supp, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨t, ⟨ht, hne⟩, hp⟩ => ⟨t, ht, hne, hp⟩,
    fun ⟨t, ht, hne, hp⟩ => ⟨t, ⟨ht, hne⟩, hp⟩⟩

lemma OrderedGraphMotifParam.eval_eq {V : Type*} [LinearOrder V]
    (φ : OrderedGraphMotifParam) (G : SimpleGraph V) :
    φ.eval G = (φ.terms.map fun t => t.2 * (orderedIndCount t.1.2 G : ℚ)).sum :=
  rfl

lemma OrderedGraphMotifParam.mem_supp_iff (φ : OrderedGraphMotifParam) (p : FinGraph) :
    p ∈ φ.supp ↔ ∃ t ∈ φ.terms, t.2 ≠ 0 ∧ t.1 = p := by
  simp only [OrderedGraphMotifParam.supp, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨t, ⟨ht, hne⟩, hp⟩ => ⟨t, ht, hne, hp⟩,
    fun ⟨t, ht, hne, hp⟩ => ⟨t, ⟨ht, hne⟩, hp⟩⟩

lemma OrderedGraphMotifParam.hasNonnegIntCoeffs_iff (φ : OrderedGraphMotifParam) :
    φ.HasNonnegIntCoeffs ↔ ∀ t ∈ φ.terms, ∃ n : ℕ, t.2 = n :=
  Iff.rfl

lemma sum_map_add_int {α : Type*} (L : List α) (f : α → ℚ)
    (hf : ∀ x ∈ L, ∃ z : ℤ, f x = z) :
    ∃ z : ℤ, (L.map f).sum = z := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a rest ih =>
    obtain ⟨z₁, hz₁⟩ := hf a List.mem_cons_self
    obtain ⟨z₂, hz₂⟩ := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
    exact ⟨z₁ + z₂, by simp [hz₁, hz₂]⟩

private lemma list_sum_map_eq_sum_fin {α : Type*} (L : List α) (f : α → ℚ) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i] := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ fun i : Fin (rest.length + 1) => f (a :: rest)[i]).symm

/-- **Lemma 11 (Unordered)**: An unordered graph motif parameter `φ` evaluates to an integer on
every finite graph iff all coefficients of `φ` are integers. -/
theorem lemma_11_unordered (φ : GraphMotifParam) :
    (∀ (k : ℕ) (G : SimpleGraph (Fin k)), ∃ z : ℤ, φ.eval G = z) ↔
      ∀ t ∈ φ.terms, ∃ z : ℤ, t.2 = z := by
  classical
  constructor
  · intro heval
    by_contra hbad
    push Not at hbad
    have hex : ∃ i : Fin φ.terms.length, ∀ z : ℤ, φ.terms[i].2 ≠ z := by
      obtain ⟨t, ht, hnt⟩ := hbad
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
      exact ⟨⟨i, hi⟩, hnt⟩
    let S : Finset (Fin φ.terms.length) :=
      Finset.univ.filter fun i => ∀ z : ℤ, φ.terms[i].2 ≠ z
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
      Finset.exists_min_image S (fun i => (φ.terms[i]).1.1) hS
    have hi₀_nonint : ∀ z : ℤ, (φ.terms[i₀]).2 ≠ z := (Finset.mem_filter.mp hi₀_mem).2
    let H := (φ.terms[i₀]).1
    obtain ⟨z_eval, hz_eval⟩ := heval H.1 H.2
    have hsum_split : φ.eval H.2 =
        (φ.terms[i₀]).2 * (unorderedIndCount H.2 H.2 : ℚ) +
          ∑ i ∈ Finset.univ.erase i₀,
            (φ.terms[i]).2 * (unorderedIndCount (φ.terms[i]).1.2 H.2 : ℚ) := by
      dsimp only [GraphMotifParam.eval]
      rw [list_sum_map_eq_sum_fin, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hother_int : ∀ i ∈ Finset.univ.erase i₀,
        ∃ z : ℤ, (φ.terms[i]).2 * (unorderedIndCount (φ.terms[i]).1.2 H.2 : ℚ) = z := by
      intro i hi
      have hii₀ : i ≠ i₀ := Finset.ne_of_mem_erase hi
      by_cases hint : ∃ z : ℤ, (φ.terms[i]).2 = z
      · obtain ⟨z, hz⟩ := hint
        refine ⟨z * unorderedIndCount (φ.terms[i]).1.2 H.2, ?_⟩
        change (φ.terms[i]).2 * (unorderedIndCount (φ.terms[i]).1.2 H.2 : ℚ) = _
        rw [hz]
        push_cast
        rfl
      · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa using hint⟩
        have hle : H.1 ≤ (φ.terms[i]).1.1 := hi₀_min i hiS
        have hpair := List.pairwise_map.mp φ.pairwise_noniso
        rw [List.pairwise_iff_getElem] at hpair
        have hne_iso : IsEmpty ((φ.terms[i]).1.2 ≃g H.2) := by
          rcases lt_or_gt_of_ne hii₀ with hlt | hgt
          · exact hpair i.1 i₀.1 i.2 i₀.2 hlt
          · exact ⟨fun e => (hpair i₀.1 i.1 i₀.2 i.2 hgt).false e.symm⟩
        have hzero := unorderedIndCount_eq_zero_of_card_le
          (φ.terms[i]).1.2 H.2 hle hne_iso
        refine ⟨0, ?_⟩
        change (φ.terms[i]).2 * (unorderedIndCount (φ.terms[i]).1.2 H.2 : ℚ) = 0
        rw [hzero]
        simp
    choose zfn hzfn using hother_int
    let z_rest : ℤ := ∑ i : { i // i ∈ Finset.univ.erase i₀ }, zfn i.1 i.2
    have hrest_eq : (∑ i ∈ Finset.univ.erase i₀,
        (φ.terms[i]).2 * (unorderedIndCount (φ.terms[i]).1.2 H.2 : ℚ)) = z_rest := by
      rw [← Finset.sum_coe_sort (Finset.univ.erase i₀)]
      push_cast [z_rest]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact hzfn i.1 i.2
    rw [unorderedIndCount_self, Nat.cast_one, mul_one,
      hrest_eq, hz_eval] at hsum_split
    exact hi₀_nonint (z_eval - z_rest) (by push_cast; linarith)
  · intro hint k G
    refine sum_map_add_int φ.terms _ fun t ht => ?_
    obtain ⟨z, hz⟩ := hint t ht
    exact ⟨z * unorderedIndCount t.1.2 G, by simp [hz]⟩

/-- **Lemma 11 (Ordered)**: An ordered graph motif parameter `φ` evaluates to an integer on
every finite ordered graph iff all coefficients of `φ` are integers. -/
theorem lemma_11_ordered (φ : OrderedGraphMotifParam) :
    (∀ (k : ℕ) (G : SimpleGraph (Fin k)), ∃ z : ℤ, φ.eval G = z) ↔
      ∀ t ∈ φ.terms, ∃ z : ℤ, t.2 = z := by
  classical
  constructor
  · intro heval
    by_contra hbad
    push Not at hbad
    have hex : ∃ i : Fin φ.terms.length, ∀ z : ℤ, φ.terms[i].2 ≠ z := by
      obtain ⟨t, ht, hnt⟩ := hbad
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
      exact ⟨⟨i, hi⟩, hnt⟩
    let S : Finset (Fin φ.terms.length) :=
      Finset.univ.filter fun i => ∀ z : ℤ, φ.terms[i].2 ≠ z
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
      Finset.exists_min_image S (fun i => (φ.terms[i]).1.1) hS
    have hi₀_nonint : ∀ z : ℤ, (φ.terms[i₀]).2 ≠ z := (Finset.mem_filter.mp hi₀_mem).2
    let H := (φ.terms[i₀]).1
    obtain ⟨z_eval, hz_eval⟩ := heval H.1 H.2
    have hsum_split : φ.eval H.2 =
        (φ.terms[i₀]).2 * (orderedIndCount H.2 H.2 : ℚ) +
          ∑ i ∈ Finset.univ.erase i₀,
            (φ.terms[i]).2 * (orderedIndCount (φ.terms[i]).1.2 H.2 : ℚ) := by
      dsimp only [OrderedGraphMotifParam.eval]
      rw [list_sum_map_eq_sum_fin, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hother_int : ∀ i ∈ Finset.univ.erase i₀,
        ∃ z : ℤ, (φ.terms[i]).2 * (orderedIndCount (φ.terms[i]).1.2 H.2 : ℚ) = z := by
      intro i hi
      have hii₀ : i ≠ i₀ := Finset.ne_of_mem_erase hi
      by_cases hint : ∃ z : ℤ, (φ.terms[i]).2 = z
      · obtain ⟨z, hz⟩ := hint
        refine ⟨z * orderedIndCount (φ.terms[i]).1.2 H.2, ?_⟩
        change (φ.terms[i]).2 * (orderedIndCount (φ.terms[i]).1.2 H.2 : ℚ) = _
        rw [hz]
        push_cast
        rfl
      · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa using hint⟩
        have hle : H.1 ≤ (φ.terms[i]).1.1 := hi₀_min i hiS
        have hpair := List.pairwise_map.mp φ.pairwise_noniso
        rw [List.pairwise_iff_getElem] at hpair
        have hne_iso : IsEmpty ((φ.terms[i]).1.2 ≃og H.2) := by
          rcases lt_or_gt_of_ne hii₀ with hlt | hgt
          · exact hpair i.1 i₀.1 i.2 i₀.2 hlt
          · exact ⟨fun e => (hpair i₀.1 i.1 i₀.2 i.2 hgt).false e.symm⟩
        have hzero := orderedIndCount_eq_zero_of_not_iso_le (φ.terms[i]).1.2 H.2 hle hne_iso
        refine ⟨0, ?_⟩
        change (φ.terms[i]).2 * (orderedIndCount (φ.terms[i]).1.2 H.2 : ℚ) = 0
        rw [hzero]
        simp
    choose zfn hzfn using hother_int
    let z_rest : ℤ := ∑ i : { i // i ∈ Finset.univ.erase i₀ }, zfn i.1 i.2
    have hrest_eq : (∑ i ∈ Finset.univ.erase i₀,
        (φ.terms[i]).2 * (orderedIndCount (φ.terms[i]).1.2 H.2 : ℚ)) = z_rest := by
      rw [← Finset.sum_coe_sort (Finset.univ.erase i₀)]
      push_cast [z_rest]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact hzfn i.1 i.2
    rw [orderedIndCount_self, Nat.cast_one, mul_one, hrest_eq, hz_eval] at hsum_split
    exact hi₀_nonint (z_eval - z_rest) (by push_cast; linarith)
  · intro hint k G
    refine sum_map_add_int φ.terms _ fun t ht => ?_
    obtain ⟨z, hz⟩ := hint t ht
    exact ⟨z * orderedIndCount t.1.2 G, by simp [hz]⟩

/-! ### Example 1 -/

private lemma unorderedIndCount_top_fin_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    unorderedIndCount (⊤ : SimpleGraph (Fin 1)) G = Fintype.card V := by
  classical
  rw [unorderedIndCount_eq_card_finset]
  let e : { S : Finset V // Nonempty ((⊤ : SimpleGraph (Fin 1)) ≃g G.induce (S : Set V)) } ≃ V :=
    { toFun := fun ⟨_, hS⟩ => (Classical.choice hS 0).1
      invFun := fun v => ⟨{v}, ⟨{
        toFun := fun _ => ⟨v, Finset.mem_singleton_self v⟩
        invFun := fun _ => 0
        left_inv := fun x => Fin.ext (by omega)
        right_inv := fun ⟨x, hx⟩ => Subtype.ext (Finset.mem_singleton.mp hx).symm
        map_rel_iff' := fun {a b} => by
          have ha : a = 0 := Fin.ext (by omega)
          have hb : b = 0 := Fin.ext (by omega)
          subst ha; subst hb
          simp [SimpleGraph.irrefl] }⟩⟩
      left_inv := fun ⟨S, hS⟩ => by
        let iso := Classical.choice hS
        apply Subtype.ext
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          rw [hx]
          exact (iso 0).2
        · intro hx
          have h0 : iso.symm ⟨x, hx⟩ = 0 := Fin.ext (by omega)
          have hval : (iso (iso.symm ⟨x, hx⟩)).1 = (iso 0).1 :=
            congrArg (fun y => (iso y).1) h0
          exact (congrArg Subtype.val (iso.apply_symm_apply ⟨x, hx⟩)).symm.trans hval
      right_inv := fun v => by
        let iso := Classical.choice (⟨{
          toFun := fun _ => ⟨v, Finset.mem_singleton_self v⟩
          invFun := fun _ => 0
          left_inv := fun x => Fin.ext (by omega)
          right_inv := fun ⟨x, hx⟩ => Subtype.ext (Finset.mem_singleton.mp hx).symm
          map_rel_iff' := fun {a b} => by
            have ha : a = 0 := Fin.ext (by omega)
            have hb : b = 0 := Fin.ext (by omega)
            subst ha; subst hb
            simp [SimpleGraph.irrefl] }⟩ :
          Nonempty ((⊤ : SimpleGraph (Fin 1)) ≃g G.induce (({v} : Finset V) : Set V)))
        exact Finset.mem_singleton.mp (iso 0).2 }
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr e

private lemma pair_induce_iso_top_or_bot {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (hS : S.card = 2) :
    (Nonempty ((⊤ : SimpleGraph (Fin 2)) ≃g G.induce (S : Set V)) ∧
      ¬ Nonempty ((⊥ : SimpleGraph (Fin 2)) ≃g G.induce (S : Set V))) ∨
    (Nonempty ((⊥ : SimpleGraph (Fin 2)) ≃g G.induce (S : Set V)) ∧
      ¬ Nonempty ((⊤ : SimpleGraph (Fin 2)) ≃g G.induce (S : Set V))) := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
  have ha : a ∈ (({a, b} : Finset V) : Set V) := by simp
  have hb : b ∈ (({a, b} : Finset V) : Set V) := by simp
  let e : Fin 2 ≃ (({a, b} : Finset V) : Set V) :=
    { toFun := fun i => if i = 0 then ⟨a, ha⟩ else ⟨b, hb⟩
      invFun := fun x => if x.1 = a then 0 else 1
      left_inv := fun i => by fin_cases i <;> simp [hab.symm]
      right_inv := fun ⟨x, hx⟩ => by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · simp
        · simp [hab.symm] }
  have hdisj : ¬ (Nonempty ((⊤ : SimpleGraph (Fin 2)) ≃g G.induce (({a, b} : Finset V) : Set V)) ∧
      Nonempty ((⊥ : SimpleGraph (Fin 2)) ≃g G.induce (({a, b} : Finset V) : Set V))) := by
    rintro ⟨⟨e₁⟩, ⟨e₂⟩⟩
    have h1 := (e₂.trans e₁.symm).map_rel_iff (a := (0 : Fin 2)) (b := (1 : Fin 2))
    simp at h1
  by_cases hadj : G.Adj a b
  · have htop : Nonempty ((⊤ : SimpleGraph (Fin 2)) ≃g
        G.induce (({a, b} : Finset V) : Set V)) :=
      ⟨{ toEquiv := e
         map_rel_iff' := by
           intro i j
           fin_cases i <;> fin_cases j <;> dsimp [e]
           · simp
           · simp [hadj]
           · simp [hadj.symm]
           · simp }⟩
    exact Or.inl ⟨htop, fun h => hdisj ⟨htop, h⟩⟩
  · have hbot : Nonempty ((⊥ : SimpleGraph (Fin 2)) ≃g
        G.induce (({a, b} : Finset V) : Set V)) :=
      ⟨{ toEquiv := e
         map_rel_iff' := by
           intro i j
           fin_cases i <;> fin_cases j <;> dsimp [e]
           · simp
           · simp [hadj]
           · simp [G.adj_comm, hadj]
           · simp }⟩
    exact Or.inr ⟨hbot, fun h => hdisj ⟨h, hbot⟩⟩

/-- **Example 1**: For every finite graph `G` on `V`,
`(|V| - 1)^2 = 2 #K₂(G) + 2 #I₂(G) - #K₁(G) + #K₀(G)`, showing a nonnegative graph motif parameter
that has a negative coefficient (`-1` on `K₁`, which is non-pure — `K₁` has an isolated vertex). -/
theorem example_1 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ((Fintype.card V : ℚ) - 1) ^ 2 =
      2 * (unorderedIndCount (⊤ : SimpleGraph (Fin 2)) G : ℚ) +
      2 * (unorderedIndCount (⊥ : SimpleGraph (Fin 2)) G : ℚ) -
      (unorderedIndCount (⊤ : SimpleGraph (Fin 1)) G : ℚ) +
      (unorderedIndCount (⊤ : SimpleGraph (Fin 0)) G : ℚ) := by
  classical
  have hk0 : unorderedIndCount (⊤ : SimpleGraph (Fin 0)) G = 1 :=
    unorderedIndCount_of_isEmpty _ G
  have hk1 : unorderedIndCount (⊤ : SimpleGraph (Fin 1)) G = Fintype.card V :=
    unorderedIndCount_top_fin_one G
  let S₂ := Finset.univ.filter fun S : Finset V => S.card = 2
  let SK₂ := Finset.univ.filter fun S : Finset V =>
    Nonempty ((⊤ : SimpleGraph (Fin 2)) ≃g G.induce (S : Set V))
  let SI₂ := Finset.univ.filter fun S : Finset V =>
    Nonempty ((⊥ : SimpleGraph (Fin 2)) ≃g G.induce (S : Set V))
  have hdisj : Disjoint SK₂ SI₂ := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    have hcard : S.card = 2 := by
      obtain ⟨e⟩ := (Finset.mem_filter.mp hS1).2
      simpa [Fintype.card_coe] using (Fintype.card_congr e.toEquiv).symm
    rcases pair_induce_iso_top_or_bot G S hcard with ⟨_, hnot⟩ | ⟨_, hnot⟩
    · exact hnot (Finset.mem_filter.mp hS2).2
    · exact hnot (Finset.mem_filter.mp hS1).2
  have hunion : SK₂ ∪ SI₂ = S₂ := by
    ext S
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S₂, SK₂, SI₂]
    constructor
    · rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
      · simpa [Fintype.card_coe] using (Fintype.card_congr e.toEquiv).symm
      · simpa [Fintype.card_coe] using (Fintype.card_congr e.toEquiv).symm
    · intro hS
      rcases pair_induce_iso_top_or_bot G S hS with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
  have hsum2 : SK₂.card + SI₂.card = (Fintype.card V).choose 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp [S₂]
  have hK2 : unorderedIndCount (⊤ : SimpleGraph (Fin 2)) G = SK₂.card :=
    unorderedIndCount_eq_card_finset _ G
  have hI2 : unorderedIndCount (⊥ : SimpleGraph (Fin 2)) G = SI₂.card :=
    unorderedIndCount_eq_card_finset _ G
  have hchoose : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd
  rw [hk0, hk1, hK2, hI2]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have hsum0 : SK₂.card + SI₂.card = 0 := by rw [hsum2, h0]; simp
    have hsk : SK₂.card = 0 := by omega
    have hsi : SI₂.card = 0 := by omega
    rw [h0, hsk, hsi]
    norm_num
  · have hq_nat : 2 * (SK₂.card + SI₂.card) = Fintype.card V * (Fintype.card V - 1) :=
      hsum2.symm ▸ hchoose
    have hq_cast : (2 : ℚ) * ((SK₂.card : ℚ) + (SI₂.card : ℚ)) =
        (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) := by
      have hsub := congrArg (Nat.cast (R := ℚ)) hq_nat
      push_cast [Nat.cast_sub hpos] at hsub
      exact hsub
    rw [show (2 : ℚ) * (SK₂.card : ℚ) + 2 * (SI₂.card : ℚ) =
        (2 : ℚ) * ((SK₂.card : ℚ) + (SI₂.card : ℚ)) by ring, hq_cast]
    ring

/-! ### Equation (2): Unordered Counts as Sums of Ordered Counts -/

/-- The finite set of all canonical ordered patterns on `Fin k` whose underlying unordered graph is
isomorphic to `H`. Because `OrderIso (Fin k) (Fin k)` is trivial, distinct elements of this finset
are pairwise non-isomorphic as ordered graphs. -/
@[expose] noncomputable def orderedPatternsIso {k : ℕ} (H : SimpleGraph (Fin k)) :
    Finset (SimpleGraph (Fin k)) := by
  classical
  exact Finset.univ.filter fun F => Nonempty (H ≃g F)

lemma mem_orderedPatternsIso_iff {k : ℕ} (H F : SimpleGraph (Fin k)) :
    F ∈ orderedPatternsIso H ↔ Nonempty (H ≃g F) := by
  classical
  simp [orderedPatternsIso]

lemma orderedPatternsIso_isPure {k : ℕ} {H F : SimpleGraph (Fin k)}
    (hF : F ∈ orderedPatternsIso H) : IsPureGraph F ↔ IsPureGraph H := by
  classical
  rw [orderedPatternsIso, Finset.mem_filter] at hF
  obtain ⟨e⟩ := hF.2
  exact ⟨fun h => IsPureGraph.of_iso e h, fun h => IsPureGraph.of_iso_symm e h⟩

lemma non_iso_of_orderedPatternsIso_ne {k₁ k₂ : ℕ}
    {H₁ : SimpleGraph (Fin k₁)} {H₂ : SimpleGraph (Fin k₂)}
    {F₁ F₂} (_hF₁ : F₁ ∈ orderedPatternsIso H₁) (_hF₂ : F₂ ∈ orderedPatternsIso H₂)
    (hne : (⟨k₁, F₁⟩ : FinGraph) ≠ ⟨k₂, F₂⟩) :
    IsEmpty (F₁ ≃og F₂) := by
  refine ⟨fun e => hne ?_⟩
  have hcard : k₁ = k₂ := by
    have := Fintype.card_congr e.toEquiv
    simpa using this
  subst hcard
  have he_id := OrderedGraphIso.orderIso_self_eq_refl e.toRelIso
  have hF_eq : F₁ = F₂ := by
    ext a b
    have ha : e a = a := congrFun (congrArg DFunLike.coe he_id) a
    have hb : e b = b := congrFun (congrArg DFunLike.coe he_id) b
    have hadj := e.map_adj_iff (a := a) (b := b)
    simp only [ha, hb] at hadj
    exact hadj.symm
  subst hF_eq
  rfl

/-- **Equation (2)**: For any pattern `H : SimpleGraph (Fin k)` and any finite ordered graph
`(V, G)`, the unordered induced subgraph count `#Ind(H → G)` equals the sum of ordered induced
subgraph counts over `F ∈ orderedPatternsIso H`. -/
theorem unorderedIndCount_eq_sum_ordered {k : ℕ} {V : Type*}
    [Finite V] [LinearOrder V] (H : SimpleGraph (Fin k)) (G : SimpleGraph V) :
    unorderedIndCount H G = ∑ F ∈ orderedPatternsIso H, orderedIndCount F G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [unorderedIndCount_eq_card_finset]
  let lhsSet := Finset.univ.filter fun S : Finset V => Nonempty (H ≃g G.induce (S : Set V))
  have hlhs : lhsSet.card =
      ∑ F ∈ orderedPatternsIso H,
        (Finset.univ.filter fun S : Finset V =>
          Nonempty (F ≃og G.induce (S : Set V))).card := by
    have hdisj : ∀ F₁ ∈ orderedPatternsIso H, ∀ F₂ ∈ orderedPatternsIso H, F₁ ≠ F₂ →
        Disjoint
          (Finset.univ.filter fun S : Finset V => Nonempty (F₁ ≃og G.induce (S : Set V)))
          (Finset.univ.filter fun S : Finset V => Nonempty (F₂ ≃og G.induce (S : Set V))) := by
      intro F₁ hF₁ F₂ hF₂ hne
      rw [Finset.disjoint_left]
      intro S h1 h2
      obtain ⟨e₁⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨e₂⟩ := (Finset.mem_filter.mp h2).2
      have hiso := e₁.trans e₂.symm
      have he_id := OrderedGraphIso.orderIso_self_eq_refl hiso.toRelIso
      apply hne
      ext a b
      have ha : hiso a = a := congrFun (congrArg DFunLike.coe he_id) a
      have hb : hiso b = b := congrFun (congrArg DFunLike.coe he_id) b
      have hadj := hiso.map_adj_iff (a := a) (b := b)
      simp only [ha, hb] at hadj
      exact hadj.symm
    have hbind : lhsSet = (orderedPatternsIso H).biUnion
        (fun F => Finset.univ.filter fun S : Finset V =>
          Nonempty (F ≃og G.induce (S : Set V))) := by
      ext S
      simp only [lhsSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨eH⟩
        have hcard : S.card = k := by
          simpa [Fintype.card_coe] using (Fintype.card_congr eH.toEquiv).symm
        let eS : Fin k ≃o (S : Set V) :=
          { toEquiv :=
              { toFun := fun i => ⟨(S.orderIsoOfFin hcard i).1, (S.orderIsoOfFin hcard i).2⟩
                invFun := fun x => (S.orderIsoOfFin hcard).symm ⟨x.1, x.2⟩
                left_inv := fun i => (S.orderIsoOfFin hcard).symm_apply_apply i
                right_inv := fun x => Subtype.ext
                  (congrArg Subtype.val ((S.orderIsoOfFin hcard).apply_symm_apply ⟨x.1, x.2⟩)) }
            map_rel_iff' := fun {a b} => (S.orderIsoOfFin hcard).le_iff_le }
        let F : SimpleGraph (Fin k) := (G.induce (S : Set V)).comap eS
        have hFG : F ≃og G.induce (S : Set V) :=
          { toRelIso := eS
            map_adj_iff' := fun {_ _} => Iff.rfl }
        refine ⟨F, ?_, ⟨hFG⟩⟩
        rw [orderedPatternsIso, Finset.mem_filter]
        exact ⟨Finset.mem_univ F, ⟨eH.trans hFG.symm.toGraphIso⟩⟩
      · rintro ⟨F, hF, ⟨eF⟩⟩
        rw [orderedPatternsIso, Finset.mem_filter] at hF
        obtain ⟨eHF⟩ := hF.2
        exact ⟨eHF.trans eF.toGraphIso⟩
    rw [hbind, Finset.card_biUnion (fun F₁ h1 F₂ h2 hne => hdisj F₁ h1 F₂ h2 hne)]
  rw [hlhs]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [orderedIndCount_def]
  let eSet : { S : Set V // Nonempty (F ≃og G.induce S) } ≃
      { S : Finset V // Nonempty (F ≃og G.induce (S : Set V)) } :=
    { toFun := fun ⟨S, hS⟩ => ⟨S.toFinset, by rw [Set.coe_toFinset]; exact hS⟩
      invFun := fun ⟨S, hS⟩ => ⟨(S : Set V), hS⟩
      left_inv := fun ⟨S, _⟩ => Subtype.ext (Set.coe_toFinset S)
      right_inv := fun ⟨S, _⟩ => Subtype.ext (by ext x; simp) }
  rw [Nat.card_congr eSet, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Convert an unordered graph motif parameter `φ` into an equivalent ordered graph motif
parameter `φ.toOrdered` via Equation (2). -/
@[expose] noncomputable def GraphMotifParam.toOrdered (φ : GraphMotifParam) :
    OrderedGraphMotifParam :=
  { terms := φ.terms.flatMap fun (p, α) =>
      (orderedPatternsIso p.2).toList.map fun F => ((⟨p.1, F⟩ : FinGraph), α)
    pairwise_noniso := by
      have hpair_terms := φ.pairwise_noniso
      let Llist : List (List FinGraph) := φ.terms.map fun (p, α) =>
        (orderedPatternsIso p.2).toList.map fun F => (⟨p.1, F⟩ : FinGraph)
      have hmap_gen : ∀ L : List (FinGraph × ℚ),
          ((L.flatMap fun (p, α) =>
            (orderedPatternsIso p.2).toList.map fun F => ((⟨p.1, F⟩ : FinGraph), α)).map
              Prod.fst) =
          (L.map fun (p, α) =>
            (orderedPatternsIso p.2).toList.map fun F => (⟨p.1, F⟩ : FinGraph)).flatten := by
        intro L
        induction L with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨p, α⟩
          simp only [List.flatMap_cons, List.map_append, List.map_map, Function.comp_def,
            List.map_cons, List.flatten_cons]
          exact congrArg (_ ++ ·) ih
      have hmap : ((φ.terms.flatMap fun (p, α) =>
          (orderedPatternsIso p.2).toList.map fun F => ((⟨p.1, F⟩ : FinGraph), α)).map
            Prod.fst) = Llist.flatten := hmap_gen φ.terms
      rw [hmap, List.pairwise_flatten]
      refine ⟨?_, ?_⟩
      · intro l hl
        simp only [Llist, List.mem_map] at hl
        obtain ⟨⟨⟨k, H⟩, α⟩, _, rfl⟩ := hl
        have hnodup : (orderedPatternsIso H).toList.Nodup := Finset.nodup_toList _
        have hinj : Function.Injective (fun F : SimpleGraph (Fin k) => (⟨k, F⟩ : FinGraph)) := by
          intro F₁ F₂ h
          exact eq_of_heq (Sigma.ext_iff.mp h).2
        have hnodup_map : ((orderedPatternsIso H).toList.map
            fun F => (⟨k, F⟩ : FinGraph)).Nodup := hnodup.map hinj
        rw [List.nodup_iff_pairwise_ne] at hnodup_map
        refine hnodup_map.imp_of_mem fun ha hb hab => ?_
        simp only [List.mem_map, Finset.mem_toList] at ha hb
        obtain ⟨F₁, hF₁, h1eq⟩ := ha
        obtain ⟨F₂, hF₂, h2eq⟩ := hb
        rw [← h1eq, ← h2eq] at hab ⊢
        exact non_iso_of_orderedPatternsIso_ne hF₁ hF₂ hab
      · rw [List.pairwise_map] at hpair_terms
        rw [List.pairwise_map]
        refine hpair_terms.imp_of_mem fun {x} _ {y} _ hpq a ha b hb => ?_
        simp only [List.mem_map, Finset.mem_toList] at ha hb
        obtain ⟨F₁, hF₁, h1eq⟩ := ha
        obtain ⟨F₂, hF₂, h2eq⟩ := hb
        rw [← h1eq, ← h2eq]
        refine ⟨fun e => ?_⟩
        classical
        rw [orderedPatternsIso, Finset.mem_filter] at hF₁ hF₂
        obtain ⟨e₁⟩ := hF₁.2
        obtain ⟨e₂⟩ := hF₂.2
        exact hpq.false ((e₁.trans e.toGraphIso).trans e₂.symm) }

lemma GraphMotifParam.toOrdered_terms (φ : GraphMotifParam) :
    φ.toOrdered.terms = φ.terms.flatMap fun (p, α) =>
      (orderedPatternsIso p.2).toList.map fun F => ((⟨p.1, F⟩ : FinGraph), α) :=
  rfl

private lemma list_sum_flatMap_rat {α β : Type*} (L : List α) (f : α → List β) (g : β → ℚ) :
    ((L.flatMap f).map g).sum = (L.map fun x => ((f x).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

lemma GraphMotifParam.toOrdered_eval {V : Type*} [Finite V] [LinearOrder V]
    (φ : GraphMotifParam) (G : SimpleGraph V) :
    φ.toOrdered.eval G = φ.eval G := by
  classical
  dsimp only [OrderedGraphMotifParam.eval, GraphMotifParam.eval, GraphMotifParam.toOrdered]
  rw [list_sum_flatMap_rat]
  congr 1
  refine List.map_congr_left fun ⟨⟨k, H⟩, α⟩ _ => ?_
  simp only [List.map_map, Function.comp_def, List.sum_map_mul_left]
  rw [unorderedIndCount_eq_sum_ordered H G]
  have hsum : ((orderedPatternsIso H).toList.map fun x => (orderedIndCount x G : ℚ)).sum =
      ∑ x ∈ orderedPatternsIso H, (orderedIndCount x G : ℚ) := by
    rw [← List.sum_toFinset _ (Finset.nodup_toList _)]
    simp
  rw [hsum]
  push_cast
  rfl

lemma GraphMotifParam.toOrdered_isPure (φ : GraphMotifParam) (hpure : φ.IsPure) :
    φ.toOrdered.IsPure := by
  intro p hp
  simp only [OrderedGraphMotifParam.supp, GraphMotifParam.toOrdered, List.mem_map,
    List.mem_filter, List.mem_flatMap, decide_eq_true_eq] at hp
  obtain ⟨⟨q, α⟩, ⟨⟨⟨⟨k, H⟩, β⟩, hmem, F, hF, hq_eq⟩, hne⟩, rfl⟩ := hp
  obtain ⟨rfl, rfl⟩ : q = ⟨k, F⟩ ∧ α = β := by
    cases hq_eq; exact ⟨rfl, rfl⟩
  have hp_supp : ⟨k, H⟩ ∈ φ.supp := by
    simp only [GraphMotifParam.supp, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨(⟨k, H⟩, α), ⟨hmem, hne⟩, rfl⟩
  rw [Finset.mem_toList] at hF
  exact (orderedPatternsIso_isPure hF).mpr (hpure ⟨k, H⟩ hp_supp)

lemma GraphMotifParam.toOrdered_hasNegCoeff (φ : GraphMotifParam)
    (hneg : ∃ t ∈ φ.terms, t.2 < 0) :
    φ.toOrdered.HasNegCoeff := by
  obtain ⟨⟨⟨k, H⟩, α⟩, hmem, hlt⟩ := hneg
  have hH_mem : H ∈ (orderedPatternsIso H).toList := by
    classical
    rw [Finset.mem_toList, orderedPatternsIso, Finset.mem_filter]
    exact ⟨Finset.mem_univ H, ⟨SimpleGraph.Iso.refl⟩⟩
  refine ⟨(⟨k, H⟩, α), ?_, hlt⟩
  simp only [GraphMotifParam.toOrdered, List.mem_flatMap]
  exact ⟨(⟨k, H⟩, α), hmem, List.mem_map.mpr ⟨H, hH_mem, rfl⟩⟩

/-! ### Theorem 23: The Witness Theorem -/

lemma finGraph_ordIso_iff {p q : FinGraph} :
    Nonempty (p.2 ≃og q.2) ↔ p = q := by
  constructor
  · rintro ⟨e⟩
    have hcard : p.1 = q.1 := by
      have := Fintype.card_congr e.toEquiv
      simpa using this
    rcases p with ⟨k₁, H₁⟩
    rcases q with ⟨k₂, H₂⟩
    dsimp only at hcard
    subst hcard
    have he_id := OrderedGraphIso.orderIso_self_eq_refl e.toRelIso
    have hH : H₁ = H₂ := by
      ext a b
      have ha : e a = a := congrFun (congrArg DFunLike.coe he_id) a
      have hb : e b = b := congrFun (congrArg DFunLike.coe he_id) b
      have hadj := e.map_adj_iff (a := a) (b := b)
      simp only [ha, hb] at hadj
      exact hadj.symm
    subst hH
    rfl
  · rintro rfl
    exact ⟨OrderedGraphIso.refl p.2⟩

/-- Coefficient of a `FinGraph` pattern `p` in an ordered graph motif parameter `φ` (equal to `α`
if `(p, α) ∈ φ.terms`, and `0` otherwise). -/
@[expose] noncomputable def OrderedGraphMotifParam.coeff (φ : OrderedGraphMotifParam)
    (p : FinGraph) : ℚ := by
  classical
  exact ((φ.terms.filter fun t => decide (t.1 = p)).map Prod.snd).sum

private lemma OrderedGraphMotifParam.terms_fst_nodup (φ : OrderedGraphMotifParam) :
    (φ.terms.map Prod.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  exact φ.pairwise_noniso.imp_of_mem fun {a} _ {b} _ hab heq =>
    hab.false (Classical.choice (finGraph_ordIso_iff.mpr heq))

lemma OrderedGraphMotifParam.coeff_eq_of_mem (φ : OrderedGraphMotifParam)
    {p : FinGraph} {α : ℚ} (hmem : (p, α) ∈ φ.terms) :
    φ.coeff p = α := by
  classical
  dsimp only [OrderedGraphMotifParam.coeff]
  have hnodup : (φ.terms.map Prod.fst).Nodup := φ.terms_fst_nodup
  have huniq : ∀ t ∈ φ.terms, t.1 = p → t = (p, α) := by
    intro ⟨q, β⟩ hq hqp
    subst hqp
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmem
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hq
    have hij : i = j := by
      have hi' : i < (φ.terms.map Prod.fst).length := by simpa using hi
      have hj' : j < (φ.terms.map Prod.fst).length := by simpa using hj
      exact (@List.Nodup.getElem_inj_iff _ _ hnodup i hi' j hj').mp (by
        rw [List.getElem_map, List.getElem_map, hi_eq, hj_eq])
    subst hij
    rw [hi_eq] at hj_eq
    exact hj_eq.symm
  have hflt : φ.terms.filter (fun t => decide (t.1 = p)) = [(p, α)] := by
    have hsub : ∀ t, t ∈ φ.terms.filter (fun t => decide (t.1 = p)) ↔ t = (p, α) := by
      intro t
      simp only [List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨ht, htp⟩; exact huniq t ht htp
      · rintro rfl; exact ⟨hmem, rfl⟩
    have hnodup_flt : (φ.terms.filter (fun t => decide (t.1 = p))).Nodup :=
      (List.Nodup.of_map Prod.fst hnodup).filter _
    cases hf : φ.terms.filter (fun t => decide (t.1 = p)) with
    | nil =>
      have := (hsub (p, α)).mpr rfl
      rw [hf] at this
      simp at this
    | cons a rest =>
      have ha : a = (p, α) := (hsub a).mp (by rw [hf]; exact List.mem_cons_self)
      subst ha
      have hrest : rest = [] := by
        cases rest with
        | nil => rfl
        | cons b rest' =>
          have hb : b = (p, α) := (hsub b).mp (by
            rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          subst hb
          rw [hf] at hnodup_flt
          simp at hnodup_flt
      subst hrest
      rfl
  rw [hflt]
  simp

lemma OrderedGraphMotifParam.coeff_eq_zero_of_notMem_supp (φ : OrderedGraphMotifParam)
    {p : FinGraph} (hp : p ∉ φ.supp) :
    φ.coeff p = 0 := by
  classical
  by_cases hmem : ∃ α : ℚ, (p, α) ∈ φ.terms
  · obtain ⟨α, hα⟩ := hmem
    rw [φ.coeff_eq_of_mem hα]
    by_contra hne
    apply hp
    simp only [OrderedGraphMotifParam.supp, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨(p, α), ⟨hα, hne⟩, rfl⟩
  · push Not at hmem
    dsimp only [OrderedGraphMotifParam.coeff]
    have hflt : φ.terms.filter (fun t => decide (t.1 = p)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro ⟨q, α⟩ hq
      simp only [decide_eq_true_eq]
      rintro rfl
      exact hmem α hq
    rw [hflt]
    simp

lemma OrderedGraphMotifParam.eval_eq_sum_of_supp_sub (φ : OrderedGraphMotifParam)
    (L : List FinGraph) (hL : ∀ p ∈ φ.supp, p ∈ L) (hL_nodup : L.Nodup)
    {V : Type*} [LinearOrder V] (G : SimpleGraph V) :
    φ.eval G = ∑ i : Fin L.length, φ.coeff L[i] * (orderedIndCount L[i].2 G : ℚ) := by
  classical
  let f : FinGraph → ℚ := fun p => φ.coeff p * (orderedIndCount p.2 G : ℚ)
  have heval1 : φ.eval G = (φ.terms.map (fun t => f t.1)).sum := by
    dsimp only [OrderedGraphMotifParam.eval]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    dsimp only [f]
    rw [φ.coeff_eq_of_mem ht]
  have hnodup := φ.terms_fst_nodup
  have heval2 :
      (φ.terms.map (fun t => f t.1)).sum = ∑ p ∈ (φ.terms.map Prod.fst).toFinset, f p := by
    rw [← Function.comp_def f Prod.fst, ← List.map_map, ← List.sum_toFinset f hnodup]
  have heval3 : ∑ p ∈ (φ.terms.map Prod.fst).toFinset, f p = ∑ p ∈ L.toFinset, f p := by
    let U := (φ.terms.map Prod.fst).toFinset ∪ L.toFinset
    have h1 : ∑ p ∈ (φ.terms.map Prod.fst).toFinset, f p = ∑ p ∈ U, f p := by
      refine Finset.sum_subset Finset.subset_union_left fun p _ hp => ?_
      have hp_not : p ∉ φ.supp := by
        intro hps
        apply hp
        simp only [OrderedGraphMotifParam.supp, List.mem_map, List.mem_filter] at hps
        obtain ⟨t, ht, rfl⟩ := hps
        exact List.mem_toFinset.mpr (List.mem_map_of_mem ht.1)
      simp [f, φ.coeff_eq_zero_of_notMem_supp hp_not]
    have h2 : ∑ p ∈ L.toFinset, f p = ∑ p ∈ U, f p := by
      refine Finset.sum_subset Finset.subset_union_right fun p _ hp => ?_
      have hpL : p ∉ L := fun h => hp (List.mem_toFinset.mpr h)
      have hp_not : p ∉ φ.supp := fun h => hpL (hL p h)
      simp [f, φ.coeff_eq_zero_of_notMem_supp hp_not]
    exact h1.trans h2.symm
  have heval4 : ∑ p ∈ L.toFinset, f p = ∑ i : Fin L.length, f L[i] := by
    rw [List.sum_toFinset f hL_nodup, list_sum_map_eq_sum_fin]
  exact heval1.trans (heval2.trans (heval3.trans heval4))

/-- **Theorem 23 (The Witness Theorem)**: For any bad pure ordered graph motif parameter `φ`
(meaning `φ` is pure and has some coefficient not in `ℕ`, e.g., negative), there exists a pure
ordered graph `G` such that every `(P(G) ∩ OG^pure)`-good ordered graph motif parameter `Ψ`
disagrees with `φ` on some pure induced subgraph `W ⊑ G`. -/
theorem theorem_23 (φ : OrderedGraphMotifParam) (hpure : φ.IsPure)
    (hbad : ∃ t ∈ φ.terms, ¬ ∃ n : ℕ, t.2 = n) :
    ∃ G : FinGraph, IsPureGraph G.2 ∧
      ∀ Ψ : OrderedGraphMotifParam,
        Ψ.IsGoodOn (fun p => Nonempty (p.2 ↪og G.2) ∧ IsPureGraph p.2) →
          ∃ W : FinGraph, Nonempty (W.2 ↪og G.2) ∧ IsPureGraph W.2 ∧
            Ψ.eval W.2 ≠ φ.eval W.2 := by
  classical
  let G := finGraphDisjointUnion φ.supp
  refine ⟨G, finGraphDisjointUnion_isPure φ.supp hpure, fun Ψ hΨ => ?_⟩
  by_contra hagree
  push Not at hagree
  let L := (φ.supp ++ Ψ.supp).dedup
  have hL_nodup : L.Nodup := List.nodup_dedup _
  have hL_pair : L.Pairwise fun p q => IsEmpty (p.2 ≃og q.2) := by
    rw [List.nodup_iff_pairwise_ne] at hL_nodup
    exact hL_nodup.imp_of_mem fun {p} _ {q} _ hne => ⟨fun e => hne (finGraph_ordIso_iff.mp ⟨e⟩)⟩
  have hL_good : ∀ p ∈ L, Nonempty (p.2 ↪og G.2) ∧ IsPureGraph p.2 := by
    intro p hp
    rw [List.mem_dedup, List.mem_append] at hp
    rcases hp with hp_φ | hp_Ψ
    · exact ⟨finGraphDisjointUnion_emb φ.supp p hp_φ, hpure p hp_φ⟩
    · exact hΨ.1 p hp_Ψ
  have hφ_sub : ∀ p ∈ φ.supp, p ∈ L := fun p hp =>
    List.mem_dedup.mpr (List.mem_append.mpr (Or.inl hp))
  have hΨ_sub : ∀ p ∈ Ψ.supp, p ∈ L := fun p hp =>
    List.mem_dedup.mpr (List.mem_append.mpr (Or.inr hp))
  let g : Fin L.length → ℚ := fun i => φ.coeff L[i] - Ψ.coeff L[i]
  have hlin := fact_9_ordered L hL_pair
  rw [Fintype.linearIndependent_iff] at hlin
  have hzero : (∑ i : Fin L.length, g i • fun j : Fin L.length =>
      (orderedIndCount (L[i]).2 (L[j]).2 : ℚ)) = 0 := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, g, sub_mul,
      Finset.sum_sub_distrib]
    rw [← φ.eval_eq_sum_of_supp_sub L hφ_sub hL_nodup (L[j]).2,
      ← Ψ.eval_eq_sum_of_supp_sub L hΨ_sub hL_nodup (L[j]).2]
    have hj := hL_good L[j] (List.getElem_mem j.2)
    have heq := hagree L[j] hj.1 hj.2
    linarith
  have hg_zero := hlin g hzero
  obtain ⟨⟨p₀, α₀⟩, hp₀_mem, hnot_nat⟩ := hbad
  have hα₀_ne : α₀ ≠ 0 := by
    intro h0; exact hnot_nat ⟨0, by simp [h0]⟩
  have hp₀_supp : p₀ ∈ φ.supp := by
    simp only [OrderedGraphMotifParam.supp, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨(p₀, α₀), ⟨hp₀_mem, hα₀_ne⟩, rfl⟩
  have hp₀_L := hφ_sub p₀ hp₀_supp
  obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hp₀_L
  have hgi := hg_zero ⟨i, hi⟩
  dsimp only [g] at hgi
  change φ.coeff L[i] - Ψ.coeff L[i] = 0 at hgi
  rw [hi_eq, φ.coeff_eq_of_mem hp₀_mem] at hgi
  have hΨ_nat : ∃ n : ℕ, Ψ.coeff p₀ = n := by
    by_cases hp₀_Ψ : p₀ ∈ Ψ.supp
    · simp only [OrderedGraphMotifParam.supp, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at hp₀_Ψ
      obtain ⟨⟨q, β⟩, ⟨hq_mem, _⟩, rfl⟩ := hp₀_Ψ
      rw [Ψ.coeff_eq_of_mem hq_mem]
      exact hΨ.2 (q, β) hq_mem
    · exact ⟨0, by simp [Ψ.coeff_eq_zero_of_notMem_supp hp₀_Ψ]⟩
  obtain ⟨n, hn⟩ := hΨ_nat
  exact hnot_nat ⟨n, by linarith⟩

end Papers.lipics_mfcs_2025_23

