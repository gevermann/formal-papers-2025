module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "A Combinatorial Proof of Universal Optimality for Computing a Planar Convex
   Hull", arXiv:2505.01194, https://arxiv.org/abs/2505.01194. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01194.PlanarGeometry

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Ordered Downdrafts and General Combinatorial Counting (`arXiv:2505.01194`, Section 4)

Formalization of fiber orderings, downdrafts, ordered downdrafts $\mathrm{OD}(S, H, \prec)$
(`main.tex:535-549`), exact single-element insertion formulas, upward-closed subset bounds,
disjoint-union factorization, and the universal upper bound $|\mathrm{OD}(S, H, \prec)| \le
|S|^{|S|}$.

## Main definitions

* `Papers.arxiv_2505_01194.FiberOrdering`: duplicate-free total ordering of a finite fiber.
* `Papers.arxiv_2505_01194.Downdraft`, `Papers.arxiv_2505_01194.OrderedDowndraft`:
  downdrafts and ordered downdrafts (`main.tex:535-549`).

## Main results

* `Papers.arxiv_2505_01194.card_orderedDowndraft_eq_sum`: exact cardinality sum over fiber
  factorials.
* `Papers.arxiv_2505_01194.card_orderedDowndraft_insert_singleton`: exact extension count for a
  single discarded point.
* `Papers.arxiv_2505_01194.card_orderedDowndraft_subset_le`: iterative $(2|S|)^{|S \setminus U|}$
  bound for upward-closed subsets.
* `Papers.arxiv_2505_01194.card_orderedDowndraft_disjoint_union`: product decomposition over
  disjoint components with no cross-edges.
* `Papers.arxiv_2505_01194.card_orderedDowndraft_le_pow`: universal bound
  $|\mathrm{OD}(S, H, \prec)| \le |S|^{|S|}$.
-/

public section

namespace Papers.arxiv_2505_01194

/-! ### Ordered Downdrafts $\mathrm{OD}(S, \mathcal{Q})$ and Combinatorial Counting -/

/-- A total ordering of a finite set `F : Finset α`, represented canonically as a duplicate-free
list containing exactly the elements of `F`. -/
@[ext]
structure FiberOrdering {α : Type*} (F : Finset α) where
  /-- The ordered listing of all elements in `F`. -/
  toList : List α
  /-- No duplicate entries. -/
  nodup : toList.Nodup
  /-- Membership matches `F` exactly. -/
  mem_iff : ∀ x, x ∈ toList ↔ x ∈ F

/-- The length of a `FiberOrdering F` equals `F.card`. -/
theorem FiberOrdering.length_eq {α : Type*} {F : Finset α}
    (o : FiberOrdering F) : o.toList.length = F.card := by
  classical
  rw [← List.toFinset_card_of_nodup o.nodup]
  congr 1
  ext x
  simp [o.mem_iff]

/-- Equivalence between `FiberOrdering F` and bijections `Fin F.card ≃ F`. -/
noncomputable def FiberOrdering.equivFin {α : Type*} (F : Finset α) :
    FiberOrdering F ≃ (Fin F.card ≃ {x // x ∈ F}) where
  toFun o :=
    have hlen : o.toList.length = F.card := o.length_eq
    Equiv.ofBijective
      (fun i ↦ ⟨o.toList[i.1]'(hlen.symm ▸ i.2), (o.mem_iff _).mp (List.getElem_mem _)⟩)
      ⟨fun i j hij ↦ by
        have hinj := List.nodup_iff_injective_getElem.mp o.nodup
        have hfin : (⟨i.1, hlen.symm ▸ i.2⟩ : Fin o.toList.length) = ⟨j.1, hlen.symm ▸ j.2⟩ :=
          hinj (congrArg Subtype.val hij)
        exact Fin.ext (Fin.mk.inj hfin),
       fun ⟨x, hx⟩ ↦ by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((o.mem_iff x).mpr hx)
        exact ⟨⟨i, hlen ▸ hi⟩, rfl⟩⟩
  invFun e :=
    { toList := List.ofFn (fun i ↦ (e i).1)
      nodup := List.nodup_ofFn.mpr fun i j hij ↦ e.injective (Subtype.ext hij)
      mem_iff := fun x ↦ by
        simp only [List.mem_ofFn]
        constructor
        · rintro ⟨i, rfl⟩; exact (e i).2
        · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩ }
  left_inv o := by
    apply FiberOrdering.ext
    refine List.ext_getElem (by simp [o.length_eq]) fun i hi₁ hi₂ ↦ ?_
    simp [Equiv.ofBijective]
  right_inv e := by
    ext i
    simp [Equiv.ofBijective]

noncomputable instance instFintypeFiberOrdering {α : Type*} (F : Finset α) :
    Fintype (FiberOrdering F) := by
  classical
  exact Fintype.ofEquiv (Fin F.card ≃ {x // x ∈ F}) (FiberOrdering.equivFin F).symm

/-- Exact cardinality of `FiberOrdering F`: `|FiberOrdering F| = F.card !`. -/
theorem card_fiberOrdering {α : Type*} (F : Finset α) :
    Fintype.card (FiberOrdering F) = Nat.factorial F.card := by
  classical
  rw [Fintype.card_congr (FiberOrdering.equivFin F)]
  let e2 : {x // x ∈ F} ≃ Fin F.card := Fintype.equivFinOfCardEq (Fintype.card_coe F)
  calc Fintype.card (Fin F.card ≃ {x // x ∈ F})
      = Fintype.card (Fin F.card ≃ Fin F.card) :=
        Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) e2)
    _ = Nat.factorial F.card := by rw [Fintype.card_perm, Fintype.card_fin]

/-- A *downdraft* (`main.tex:535-538`) for `(S, H, lt)`: a map from internal points `S \ H` to `S`
strictly increasing under `lt`. -/
@[ext]
structure Downdraft (S H : Finset Point2D) (lt : Point2D → Point2D → Prop) where
  /-- Image of each internal point `p ∈ S \ H` inside `S`. -/
  toFun : {p // p ∈ S \ H} → {q // q ∈ S}
  /-- Strict order condition `p ≺ φ(p)`. -/
  lt_apply : ∀ p, lt p.1 (toFun p).1

/-- The fiber $\varphi^{-1}(\{q\}) \subseteq S \setminus H$ of a downdraft `φ` at `q ∈ S`
(`main.tex:540`). -/
noncomputable def Downdraft.fiber {S H : Finset Point2D} {lt : Point2D → Point2D → Prop}
    (φ : Downdraft S H lt) (q : {q // q ∈ S}) : Finset Point2D := by
  classical
  exact (S \ H).filter (fun p ↦ ∃ hp : p ∈ S \ H, φ.toFun ⟨p, hp⟩ = q)

/-- Membership characterization for `Downdraft.fiber`. -/
theorem Downdraft.mem_fiber_iff {S H : Finset Point2D} {lt : Point2D → Point2D → Prop}
    (φ : Downdraft S H lt) (q : {q // q ∈ S}) {p : Point2D} :
    p ∈ φ.fiber q ↔ ∃ hp : p ∈ S \ H, φ.toFun ⟨p, hp⟩ = q := by
  classical
  simp [Downdraft.fiber]

/-- An *ordered downdraft* $\overline{\varphi} \in \mathrm{OD}(S, \mathcal{Q})$
(`main.tex:543-549`): a downdraft `φ` together with a total ordering on each fiber
$\varphi^{-1}(\{q\})$. -/
@[ext]
structure OrderedDowndraft (S H : Finset Point2D) (lt : Point2D → Point2D → Prop) where
  /-- The underlying downdraft. -/
  downdraft : Downdraft S H lt
  /-- Total order on each fiber `downdraft.fiber q`. -/
  order : ∀ q : {q // q ∈ S}, FiberOrdering (downdraft.fiber q)

noncomputable instance instFintypeDowndraft (S H : Finset Point2D)
    (lt : Point2D → Point2D → Prop) : Fintype (Downdraft S H lt) := by
  classical
  exact Fintype.ofEquiv { f : {p // p ∈ S \ H} → {q // q ∈ S} // ∀ p, lt p.1 (f p).1 }
    { toFun := fun ⟨f, hf⟩ ↦ ⟨f, hf⟩
      invFun := fun φ ↦ ⟨φ.toFun, φ.lt_apply⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

noncomputable instance instFintypeOrderedDowndraft (S H : Finset Point2D)
    (lt : Point2D → Point2D → Prop) : Fintype (OrderedDowndraft S H lt) := by
  classical
  exact Fintype.ofEquiv (Σ φ : Downdraft S H lt, ∀ q : {q // q ∈ S}, FiberOrdering (φ.fiber q))
    { toFun := fun ⟨φ, o⟩ ↦ ⟨φ, o⟩
      invFun := fun ψ ↦ ⟨ψ.downdraft, ψ.order⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Exact cardinality formula: `|OD(S, H, lt)| = ∑ φ, ∏ q, (φ.fiber q).card !`. -/
theorem card_orderedDowndraft_eq_sum (S H : Finset Point2D) (lt : Point2D → Point2D → Prop) :
    Fintype.card (OrderedDowndraft S H lt) =
      ∑ φ : Downdraft S H lt, ∏ q : {q // q ∈ S}, Nat.factorial (φ.fiber q).card := by
  classical
  let e : OrderedDowndraft S H lt ≃
      Σ φ : Downdraft S H lt, ∀ q : {q // q ∈ S}, FiberOrdering (φ.fiber q) :=
    { toFun := fun ψ ↦ ⟨ψ.downdraft, ψ.order⟩
      invFun := fun ⟨φ, o⟩ ↦ ⟨φ, o⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun q _ ↦ card_fiberOrdering (φ.fiber q)

/-- Sum of all fiber sizes of any downdraft `φ` equals `(S \ H).card`. -/
theorem sum_card_fiber {S H : Finset Point2D} {lt : Point2D → Point2D → Prop}
    (φ : Downdraft S H lt) :
    ∑ q : {q // q ∈ S}, (φ.fiber q).card = (S \ H).card := by
  classical
  have hbi : (Finset.univ : Finset {q // q ∈ S}).biUnion (fun q ↦ φ.fiber q) = S \ H := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Downdraft.fiber, Finset.mem_filter]
    constructor
    · rintro ⟨_, hp, _, _⟩; exact hp
    · intro hp; exact ⟨φ.toFun ⟨p, hp⟩, hp, hp, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset {q // q ∈ S}) (fun q ↦ φ.fiber q) := by
    intro q₁ _ q₂ _ hne
    change Disjoint (φ.fiber q₁) (φ.fiber q₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Downdraft.fiber, Finset.mem_filter] at hp₁ hp₂
    rcases hp₁ with ⟨_, hp, h1⟩
    rcases hp₂ with ⟨_, _, h2⟩
    exact hne (h1.symm.trans h2)
  rw [← hbi, Finset.card_biUnion hdisj]

/-- **Single-element insertion lemma**: if `U ⊆ S` with `S = insert x U` (`x ∉ U`, `x ∉ H`) and
`U` is upward-closed under `lt` (no `u ∈ U \ H` satisfies `lt u x`), then every downdraft on `U`
extends to `S` in `∑ q ∈ T(x), ((ψ.fiber q).card + 1)` ways, where `T(x) = {q ∈ U | lt x q}`. -/
theorem card_orderedDowndraft_insert_eq {U H : Finset Point2D} {lt : Point2D → Point2D → Prop}
    {x : Point2D} [DecidablePred (lt x)] (hxU : x ∉ U) (hxH : x ∉ H) (hirrefl : ¬ lt x x)
    (hup : ∀ u ∈ U \ H, ¬ lt u x) :
    Fintype.card (OrderedDowndraft (insert x U) H lt) =
      ∑ ψ : Downdraft U H lt,
        (∏ q : {q // q ∈ U}, Nat.factorial (ψ.fiber q).card) *
        ∑ q : {q // q ∈ U}, if lt x q.1 then (ψ.fiber q).card + 1 else 0 := by
  classical
  rw [card_orderedDowndraft_eq_sum]
  -- Group Downdraft (insert x U) H lt by restriction to Downdraft U H lt and image of x!
  have hS_sdiff : insert x U \ H = insert x (U \ H) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hpU, hpH⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hpU, hpH⟩
    · rintro (rfl | ⟨hpU, hpH⟩)
      · exact ⟨Or.inl rfl, hxH⟩
      · exact ⟨Or.inr hpU, hpH⟩
  have hx_mem_sdiff : x ∈ insert x U \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self x U, hxH⟩
  let restrict : Downdraft (insert x U) H lt → Downdraft U H lt := fun φ ↦
    { toFun := fun u ↦
        have huS : u.1 ∈ insert x U \ H := by
          rw [hS_sdiff]; exact Finset.mem_insert_of_mem u.2
        let q := φ.toFun ⟨u.1, huS⟩
        have hqx : q.1 ≠ x := fun h ↦ hup u.1 u.2 (h ▸ φ.lt_apply ⟨u.1, huS⟩)
        ⟨q.1, (Finset.mem_insert.mp q.2).resolve_left hqx⟩
      lt_apply := fun u ↦ φ.lt_apply ⟨u.1, by rw [hS_sdiff]; exact Finset.mem_insert_of_mem u.2⟩ }
  let pairEquiv : Downdraft (insert x U) H lt ≃
      Downdraft U H lt × {q : {q // q ∈ U} // lt x q.1} :=
    { toFun := fun φ ↦
        let qx := φ.toFun ⟨x, hx_mem_sdiff⟩
        have hqne : qx.1 ≠ x := fun h ↦ hirrefl (by
          have := φ.lt_apply ⟨x, hx_mem_sdiff⟩
          simpa [qx, h] using this)
        (restrict φ, ⟨⟨qx.1, (Finset.mem_insert.mp qx.2).resolve_left hqne⟩,
          φ.lt_apply ⟨x, hx_mem_sdiff⟩⟩)
      invFun := fun ⟨ψ, ⟨t, ht⟩⟩ ↦
        { toFun := fun p ↦
            if hp : p.1 = x then ⟨t.1, Finset.mem_insert_of_mem t.2⟩
            else
              have hpU : p.1 ∈ U \ H := (Finset.mem_insert.mp (hS_sdiff ▸ p.2)).resolve_left hp
              ⟨(ψ.toFun ⟨p.1, hpU⟩).1, Finset.mem_insert_of_mem (ψ.toFun ⟨p.1, hpU⟩).2⟩
          lt_apply := fun p ↦ by
            split_ifs with hp
            · exact hp.symm ▸ ht
            · have hpU : p.1 ∈ U \ H := (Finset.mem_insert.mp (hS_sdiff ▸ p.2)).resolve_left hp
              exact ψ.lt_apply ⟨p.1, hpU⟩ }
      left_inv := fun φ ↦ by
        ext p
        dsimp only
        split_ifs with hp
        · have hp' : p = ⟨x, hx_mem_sdiff⟩ := Subtype.ext hp
          rw [hp']
        · rfl
      right_inv := fun ⟨ψ, ⟨t, ht⟩⟩ ↦ by
        apply Prod.ext
        · ext u
          have hux : u.1 ≠ x := fun h ↦ hxU (h ▸ (Finset.mem_sdiff.mp u.2).1)
          simp [restrict, hux]
        · apply Subtype.ext; apply Subtype.ext
          simp }
  trans (∑ p : Downdraft U H lt × {q : {q // q ∈ U} // lt x q.1},
      ∏ q : {q // q ∈ insert x U}, Nat.factorial ((pairEquiv.symm p).fiber q).card)
  · exact Fintype.sum_equiv pairEquiv _ _ (fun φ ↦ by simp)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  -- For fixed ψ and target t = ⟨q₀, hlt₀⟩, compute ∏ q ∈ insert x U, ((pairEquiv.symm (ψ, t)).fiber
  -- q).card !
  have hprod_eq : ∀ t : {q : {q // q ∈ U} // lt x q.1},
      (∏ q : {q // q ∈ insert x U}, Nat.factorial ((pairEquiv.symm (ψ, t)).fiber q).card) =
        (∏ q : {q // q ∈ U}, Nat.factorial (ψ.fiber q).card) * ((ψ.fiber t.1).card + 1) := by
    intro ⟨t, ht⟩
    let φ := pairEquiv.symm (ψ, ⟨t, ht⟩)
    -- Fiber at x is empty (since nobody maps to x), fiber at t is insert x (ψ.fiber t), other
    -- fibers unchanged!
    have hfx : φ.fiber ⟨x, Finset.mem_insert_self x U⟩ = ∅ := by
      ext p
      simp only [Downdraft.fiber, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and,
        not_exists]
      intro hpS hp hEq
      have hval := congrArg Subtype.val hEq
      dsimp only [φ, pairEquiv, Equiv.symm_mk, Equiv.coe_fn_mk] at hval
      split_ifs at hval with hpx
      · exact hxU (hval ▸ t.2)
      · exact hxU (hval ▸ (ψ.toFun _).2)
    have hfq : ∀ q : {q // q ∈ U},
        (φ.fiber ⟨q.1, Finset.mem_insert_of_mem q.2⟩).card =
          if q = t then (ψ.fiber q).card + 1 else (ψ.fiber q).card := by
      intro q
      split_ifs with hqt
      · subst hqt
        have hfeq : φ.fiber ⟨q.1, Finset.mem_insert_of_mem q.2⟩ = insert x (ψ.fiber q) := by
          ext p
          simp only [Downdraft.fiber, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨_, hp, hEq⟩
            by_cases hpx : p = x
            · exact Or.inl hpx
            · right
              have hpU : p ∈ U \ H := by
                rw [hS_sdiff, Finset.mem_insert] at hp; exact hp.resolve_left hpx
              refine ⟨hpU, hpU, ?_⟩
              have hval := congrArg Subtype.val hEq
              dsimp only [φ, pairEquiv, Equiv.symm_mk, Equiv.coe_fn_mk] at hval
              simp only [hpx, ↓reduceDIte] at hval
              exact Subtype.ext hval
          · rintro (rfl | ⟨hpU, _, hEq⟩)
            · refine ⟨hx_mem_sdiff, hx_mem_sdiff, ?_⟩
              apply Subtype.ext; simp [φ, pairEquiv]
            · have hpx : p ≠ x := fun h ↦ hxU (h ▸ (Finset.mem_sdiff.mp hpU).1)
              have hpS : p ∈ insert x U \ H := by
                rw [hS_sdiff]; exact Finset.mem_insert_of_mem hpU
              refine ⟨hpS, hpS, ?_⟩
              apply Subtype.ext; simp [φ, pairEquiv, hpx, hEq]
        have hx_not_fib : x ∉ ψ.fiber q := fun h ↦
          hxU (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
        rw [hfeq, Finset.card_insert_of_notMem hx_not_fib]
      · have hfeq : φ.fiber ⟨q.1, Finset.mem_insert_of_mem q.2⟩ = ψ.fiber q := by
          ext p
          simp only [Downdraft.fiber, Finset.mem_filter]
          constructor
          · rintro ⟨_, hp, hEq⟩
            have hpx : p ≠ x := by
              rintro rfl
              have hval := congrArg Subtype.val hEq
              dsimp only [φ, pairEquiv, Equiv.symm_mk, Equiv.coe_fn_mk] at hval
              simp only [↓reduceDIte] at hval
              exact hqt (Subtype.ext hval.symm)
            have hpU : p ∈ U \ H := by
              rw [hS_sdiff, Finset.mem_insert] at hp; exact hp.resolve_left hpx
            refine ⟨hpU, hpU, ?_⟩
            have hval := congrArg Subtype.val hEq
            dsimp only [φ, pairEquiv, Equiv.symm_mk, Equiv.coe_fn_mk] at hval
            simp only [hpx, ↓reduceDIte] at hval
            exact Subtype.ext hval
          · rintro ⟨hpU, _, hEq⟩
            have hpx : p ≠ x := fun h ↦ hxU (h ▸ (Finset.mem_sdiff.mp hpU).1)
            have hpS : p ∈ insert x U \ H := by
              rw [hS_sdiff]; exact Finset.mem_insert_of_mem hpU
            refine ⟨hpS, hpS, ?_⟩
            apply Subtype.ext; simp [φ, pairEquiv, hpx, hEq]
        rw [hfeq]
    -- Split product over insert x U into x and U!
    let emb : {q // q ∈ U} ↪ {q // q ∈ insert x U} :=
      ⟨fun q ↦ ⟨q.1, Finset.mem_insert_of_mem q.2⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have huniv : (Finset.univ : Finset {q // q ∈ insert x U}) =
        insert ⟨x, Finset.mem_insert_self x U⟩ (Finset.univ.map emb) := by
      ext ⟨q, hq⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff, emb]
      rcases Finset.mem_insert.mp hq with rfl | hqU
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨q, hqU⟩, rfl⟩
    have hnotmem : (⟨x, Finset.mem_insert_self x U⟩ : {q // q ∈ insert x U}) ∉
        Finset.univ.map emb := by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, emb, not_exists]
      intro q hEq
      have hv : q.1 = x := congrArg Subtype.val hEq
      exact hxU (hv ▸ q.2)
    rw [huniv, Finset.prod_insert hnotmem, hfx, Finset.card_empty, Nat.factorial_zero, one_mul,
      Finset.prod_map]
    have hprod2 : (∏ q : {q // q ∈ U}, Nat.factorial (φ.fiber (emb q)).card) =
        ∏ q : {q // q ∈ U},
          Nat.factorial (ψ.fiber q).card * (if q = t then (ψ.fiber q).card + 1 else 1) := by
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      change Nat.factorial (φ.fiber ⟨q.1, Finset.mem_insert_of_mem q.2⟩).card = _
      rw [hfq q]
      split_ifs with hqt
      · rw [Nat.factorial_succ, mul_comm]
      · rw [mul_one]
    rw [hprod2, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq' Finset.univ t (fun q ↦ (ψ.fiber q).card + 1)]
    simp only [Finset.mem_univ, ↓reduceIte]
  simp only [hprod_eq, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_nbij (fun i ↦ i.1) (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Clean single-element insertion upper bound: inserting `x` multiplies `|OD|` by at most
`2 * U.card + 1` (and even sharper: `(U \ H).card + U.card`, which is `≤ 2 * (insert x U).card`). -/
theorem card_orderedDowndraft_insert_le {U H : Finset Point2D} {lt : Point2D → Point2D → Prop}
    {x : Point2D} (hxU : x ∉ U) (hxH : x ∉ H) (hirrefl : ¬ lt x x)
    (hup : ∀ u ∈ U \ H, ¬ lt u x) :
    Fintype.card (OrderedDowndraft (insert x U) H lt) ≤
      ((U \ H).card + U.card) * Fintype.card (OrderedDowndraft U H lt) := by
  classical
  rw [card_orderedDowndraft_insert_eq hxU hxH hirrefl hup, card_orderedDowndraft_eq_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun ψ _ ↦ ?_
  rw [mul_comm]
  refine Nat.mul_le_mul_right _ ?_
  calc (∑ q : {q // q ∈ U}, if lt x q.1 then (ψ.fiber q).card + 1 else 0)
      ≤ ∑ q : {q // q ∈ U}, ((ψ.fiber q).card + 1) := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        split_ifs <;> omega
    _ = (∑ q : {q // q ∈ U}, (ψ.fiber q).card) + ∑ _q : {q // q ∈ U}, 1 :=
        Finset.sum_add_distrib
    _ = (U \ H).card + U.card := by
        rw [sum_card_fiber ψ, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
          mul_one]

/-- **Exact single-element extension formula** when every internal point of `U` maps into the
valid targets of `x`: `|OD(insert x U)| = ((U \ H).card + |{q ∈ U | lt x q}|) * |OD(U)|`.
Used directly to construct the concrete 11-point counterexample to the literal `|S|^|S*|` bound of
Lemma `lem:downdraft_split`. -/
theorem card_orderedDowndraft_insert_singleton {U H : Finset Point2D}
    {lt : Point2D → Point2D → Prop} {x : Point2D} [DecidablePred (lt x)]
    (hxU : x ∉ U) (hxH : x ∉ H) (hirrefl : ¬ lt x x)
    (hup : ∀ u ∈ U \ H, ¬ lt u x)
    (htarg : ∀ u ∈ U \ H, ∀ q ∈ U, lt u q → lt x q) :
    Fintype.card (OrderedDowndraft (insert x U) H lt) =
      ((U \ H).card + (U.filter (fun q ↦ lt x q)).card) *
        Fintype.card (OrderedDowndraft U H lt) := by
  classical
  rw [card_orderedDowndraft_insert_eq hxU hxH hirrefl hup, card_orderedDowndraft_eq_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  rw [mul_comm]
  congr 1
  have hzero : ∀ q : {q // q ∈ U}, ¬ lt x q.1 → (ψ.fiber q).card = 0 := by
    intro q hnot
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    simp only [Downdraft.fiber, Finset.mem_filter] at hp
    rcases hp with ⟨hpU, hp', hEq⟩
    exact hnot (htarg p hpU q.1 q.2 (hEq ▸ ψ.lt_apply ⟨p, hp'⟩))
  calc (∑ q : {q // q ∈ U}, if lt x q.1 then (ψ.fiber q).card + 1 else 0)
      = (∑ q : {q // q ∈ U}, (ψ.fiber q).card) +
        (∑ q : {q // q ∈ U}, if lt x q.1 then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs with h
        · rfl
        · rw [hzero q h, add_zero]
    _ = (U \ H).card + (U.filter (fun q ↦ lt x q)).card := by
        rw [sum_card_fiber ψ]
        congr 1
        rw [Finset.sum_boole, Nat.cast_id]
        rw [← Fintype.card_coe (Finset.univ.filter fun q : {q // q ∈ U} ↦ lt x q.1),
          ← Fintype.card_coe (U.filter fun q ↦ lt x q)]
        refine Fintype.card_congr ?_
        exact
          { toFun := fun ⟨⟨q, hqU⟩, hq⟩ ↦ ⟨q, Finset.mem_filter.mpr ⟨hqU, by simpa using hq⟩⟩
            invFun := fun ⟨q, hq⟩ ↦
              ⟨⟨q, (Finset.mem_filter.mp hq).1⟩, by simp [(Finset.mem_filter.mp hq).2]⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Inserting a hull point `x ∈ H` when `U` is upward-closed under `lt` preserves `|OD|` up to
factor `1` when no element maps to `x`? Actually inserting a point `x ∈ H` only adds a new target
`x` (if `U` is upward-closed, nobody in `U \ H` can map to `x`!), so it is an EXACT bijection! -/
theorem card_orderedDowndraft_insert_hull {U H : Finset Point2D} {lt : Point2D → Point2D → Prop}
    {x : Point2D} (hxU : x ∉ U) (hxH : x ∈ H) (hup : ∀ u ∈ U \ H, ¬ lt u x) :
    Fintype.card (OrderedDowndraft (insert x U) H lt) =
      Fintype.card (OrderedDowndraft U H lt) := by
  classical
  rw [card_orderedDowndraft_eq_sum, card_orderedDowndraft_eq_sum]
  have hsdiff : insert x U \ H = U \ H := by
    ext p; simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hpU, hpH⟩
      · exact absurd hxH hpH
      · exact ⟨hpU, hpH⟩
    · rintro ⟨hpU, hpH⟩; exact ⟨Or.inr hpU, hpH⟩
  let e : Downdraft (insert x U) H lt ≃ Downdraft U H lt :=
    { toFun := fun φ ↦
        { toFun := fun u ↦
            let q := φ.toFun ⟨u.1, hsdiff.symm ▸ u.2⟩
            have hqx : q.1 ≠ x := fun h ↦ hup u.1 u.2 (h ▸ φ.lt_apply ⟨u.1, hsdiff.symm ▸ u.2⟩)
            ⟨q.1, (Finset.mem_insert.mp q.2).resolve_left hqx⟩
          lt_apply := fun u ↦ φ.lt_apply ⟨u.1, hsdiff.symm ▸ u.2⟩ }
      invFun := fun ψ ↦
        { toFun := fun u ↦ ⟨(ψ.toFun ⟨u.1, hsdiff ▸ u.2⟩).1,
            Finset.mem_insert_of_mem (ψ.toFun ⟨u.1, hsdiff ▸ u.2⟩).2⟩
          lt_apply := fun u ↦ ψ.lt_apply ⟨u.1, hsdiff ▸ u.2⟩ }
      left_inv := fun φ ↦ by ext u; rfl
      right_inv := fun ψ ↦ by ext u; rfl }
  refine Fintype.sum_equiv e _ _ fun φ ↦ ?_
  let emb : {q // q ∈ U} ↪ {q // q ∈ insert x U} :=
    ⟨fun q ↦ ⟨q.1, Finset.mem_insert_of_mem q.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have huniv : (Finset.univ : Finset {q // q ∈ insert x U}) =
      insert ⟨x, Finset.mem_insert_self x U⟩ (Finset.univ.map emb) := by
    ext ⟨q, hq⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff, emb]
    rcases Finset.mem_insert.mp hq with rfl | hqU
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨q, hqU⟩, rfl⟩
  have hnotmem : (⟨x, Finset.mem_insert_self x U⟩ : {q // q ∈ insert x U}) ∉
      Finset.univ.map emb := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, emb, not_exists]
    intro q hEq
    have hval : q.1 = x := congrArg Subtype.val hEq
    exact hxU (hval ▸ q.2)
  have hfx : φ.fiber ⟨x, Finset.mem_insert_self x U⟩ = ∅ := by
    ext p
    simp only [Downdraft.fiber, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and,
      not_exists]
    intro hpS hp hEq
    have hval : (φ.toFun ⟨p, hp⟩).1 = x := congrArg Subtype.val hEq
    exact hup p (hsdiff ▸ hp) (hval ▸ φ.lt_apply ⟨p, hp⟩)
  rw [huniv, Finset.prod_insert hnotmem, hfx, Finset.card_empty, Nat.factorial_zero, one_mul,
    Finset.prod_map]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  congr 2
  ext p
  simp only [Downdraft.fiber, Finset.mem_filter, e, emb, Equiv.coe_fn_mk, hsdiff]
  constructor
  · rintro ⟨hp, hp', hEq⟩
    have hv : (φ.toFun ⟨p, hsdiff.symm ▸ hp⟩).1 = q.1 := congrArg Subtype.val hEq
    exact ⟨hp, hp, Subtype.ext hv⟩
  · rintro ⟨hp, hp', hEq⟩
    have hv : (φ.toFun ⟨p, hsdiff.symm ▸ hp⟩).1 = q.1 := congrArg Subtype.val hEq
    exact ⟨hp, hp, Subtype.ext hv⟩

private lemma exists_maximal_of_nonempty {α : Type*} {lt : α → α → Prop}
    (hirrefl : ∀ p, ¬ lt p p) (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    {T : Finset α} (hT : T.Nonempty) : ∃ x ∈ T, ∀ y ∈ T, ¬ lt x y := by
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨a, by simp, fun y hy ↦ by rw [Finset.mem_singleton.mp hy]; exact hirrefl a⟩
  | cons a s has hs ih =>
    rcases ih with ⟨M, hMs, hMmax⟩
    by_cases haM : lt M a
    · refine ⟨a, Finset.mem_cons_self a s, fun y hy ↦ ?_⟩
      rcases Finset.mem_cons.mp hy with hya | hys
      · rw [hya]; exact hirrefl a
      · exact fun hay ↦ hMmax y hys (htrans M a y haM hay)
    · refine ⟨M, Finset.mem_cons_of_mem hMs, fun y hy ↦ ?_⟩
      rcases Finset.mem_cons.mp hy with hya | hys
      · rw [hya]; exact haM
      · exact hMmax y hys

private lemma exists_minimal_of_nonempty {α : Type*} {lt : α → α → Prop}
    (hirrefl : ∀ p, ¬ lt p p) (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    {T : Finset α} (hT : T.Nonempty) : ∃ x ∈ T, ∀ y ∈ T, ¬ lt y x := by
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨a, by simp, fun y hy ↦ by rw [Finset.mem_singleton.mp hy]; exact hirrefl a⟩
  | cons a s has hs ih =>
    rcases ih with ⟨m, hms, hmmin⟩
    by_cases ham : lt a m
    · refine ⟨a, Finset.mem_cons_self a s, fun y hy ↦ ?_⟩
      rcases Finset.mem_cons.mp hy with hya | hys
      · rw [hya]; exact hirrefl a
      · exact fun hya' ↦ hmmin y hys (htrans y a m hya' ham)
    · refine ⟨m, Finset.mem_cons_of_mem hms, fun y hy ↦ ?_⟩
      rcases Finset.mem_cons.mp hy with hya | hys
      · rw [hya]; exact ham
      · exact hmmin y hys

/-- Iterative insertion of a set `D` disjoint from `U` into an upward-closed subset `U`
(under a strict partial order `lt`), giving the `(2 * S.card) ^ D.card` bound! -/
theorem card_orderedDowndraft_subset_le {S U H : Finset Point2D} {lt : Point2D → Point2D → Prop}
    (hirrefl : ∀ p, ¬ lt p p) (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (hUS : U ⊆ S) (hup : ∀ u ∈ U \ H, ∀ v ∈ S, lt u v → v ∈ U) :
    Fintype.card (OrderedDowndraft S H lt) ≤
      (2 * S.card) ^ (S \ U).card * Fintype.card (OrderedDowndraft U H lt) := by
  classical
  -- Induct on m = (S \ U).card, picking an `lt`-maximal element of `S \ U` so `insert x U` stays
  -- upward-closed!
  generalize hm : (S \ U).card = m
  induction m generalizing U with
  | zero =>
    have hSU : S = U := by
      have h0 : S \ U = ∅ := Finset.card_eq_zero.mp hm
      exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h0) hUS
    subst hSU
    simp
  | succ m ih =>
    have hne : (S \ U).Nonempty := Finset.card_pos.mp (by omega)
    rcases exists_maximal_of_nonempty hirrefl htrans hne with ⟨x, hxSU, hxmax⟩
    rcases Finset.mem_sdiff.mp hxSU with ⟨hxS, hxU⟩
    let U' := insert x U
    have hU'S : U' ⊆ S := Finset.insert_subset_iff.mpr ⟨hxS, hUS⟩
    have hcard' : (S \ U').card = m := by
      have hsdiff : S \ U' = (S \ U).erase x := by
        ext p; simp [U', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
      rw [hsdiff, Finset.card_erase_of_mem hxSU, hm]; omega
    have hup' : ∀ u ∈ U' \ H, ∀ v ∈ S, lt u v → v ∈ U' := by
      intro u hu v hvS huv
      rcases Finset.mem_sdiff.mp hu with ⟨huU', huH⟩
      rcases Finset.mem_insert.mp huU' with rfl | huU
      · by_cases hvU : v ∈ U
        · exact Finset.mem_insert_of_mem hvU
        · exact absurd huv (hxmax v (Finset.mem_sdiff.mpr ⟨hvS, hvU⟩))
      · exact Finset.mem_insert_of_mem (hup u (Finset.mem_sdiff.mpr ⟨huU, huH⟩) v hvS huv)
    have hstep1 := ih hU'S hup' hcard'
    have hup_x : ∀ u ∈ U \ H, ¬ lt u x := fun u hu hux ↦ hxU (hup u hu x hxS hux)
    have hstep2 : Fintype.card (OrderedDowndraft U' H lt) ≤
        (2 * S.card) * Fintype.card (OrderedDowndraft U H lt) := by
      by_cases hxH : x ∈ H
      · rw [card_orderedDowndraft_insert_hull hxU hxH hup_x]
        have hpos : 1 ≤ 2 * S.card := by
          have : 0 < S.card := Finset.card_pos.mpr ⟨x, hxS⟩
          omega
        exact Nat.le_mul_of_pos_left _ (by omega)
      · refine (card_orderedDowndraft_insert_le hxU hxH (hirrefl x) hup_x).trans ?_
        refine Nat.mul_le_mul_right _ ?_
        have h1 : (U \ H).card ≤ S.card :=
          (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_le_card hUS)
        have h2 : U.card ≤ S.card := Finset.card_le_card hUS
        omega
    calc Fintype.card (OrderedDowndraft S H lt)
        ≤ (2 * S.card) ^ m * Fintype.card (OrderedDowndraft U' H lt) := hstep1
      _ ≤ (2 * S.card) ^ m * ((2 * S.card) * Fintype.card (OrderedDowndraft U H lt)) :=
          Nat.mul_le_mul_left _ hstep2
      _ = (2 * S.card) ^ (m + 1) * Fintype.card (OrderedDowndraft U H lt) := by
          ring

/-- Disjoint union decomposition of `OrderedDowndraft` when `S₁, S₂` are disjoint and have no
cross-edges under `lt`. -/
theorem card_orderedDowndraft_disjoint_union {S₁ S₂ H₁ H₂ : Finset Point2D}
    {lt lt₁ lt₂ : Point2D → Point2D → Prop}
    (hdisj : Disjoint S₁ S₂)
    (hH₁ : H₁ ⊆ S₁) (hH₂ : H₂ ⊆ S₂)
    (hlt₁ : ∀ x ∈ S₁ \ H₁, ∀ y ∈ S₁, lt x y ↔ lt₁ x y)
    (hlt₂ : ∀ x ∈ S₂ \ H₂, ∀ y ∈ S₂, lt x y ↔ lt₂ x y)
    (hno12 : ∀ x ∈ S₁ \ H₁, ∀ y ∈ S₂, ¬ lt x y)
    (hno21 : ∀ x ∈ S₂ \ H₂, ∀ y ∈ S₁, ¬ lt x y) :
    Fintype.card (OrderedDowndraft (S₁ ∪ S₂) (H₁ ∪ H₂) lt) =
      Fintype.card (OrderedDowndraft S₁ H₁ lt₁) * Fintype.card (OrderedDowndraft S₂ H₂ lt₂) := by
  classical
  have hsdiff : (S₁ ∪ S₂) \ (H₁ ∪ H₂) = (S₁ \ H₁) ∪ (S₂ \ H₂) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    constructor
    · rintro ⟨hp1 | hp2, h1, h2⟩
      · exact Or.inl ⟨hp1, h1⟩
      · exact Or.inr ⟨hp2, h2⟩
    · rintro (⟨hp1, h1⟩ | ⟨hp2, h2⟩)
      · exact ⟨Or.inl hp1, h1, fun hpH2 ↦ Finset.disjoint_left.mp hdisj hp1 (hH₂ hpH2)⟩
      · exact ⟨Or.inr hp2, fun hpH1 ↦ Finset.disjoint_left.mp hdisj (hH₁ hpH1) hp2, h2⟩
  rw [card_orderedDowndraft_eq_sum, card_orderedDowndraft_eq_sum, card_orderedDowndraft_eq_sum,
    Finset.sum_mul_sum]
  let e : Downdraft (S₁ ∪ S₂) (H₁ ∪ H₂) lt ≃
      Downdraft S₁ H₁ lt₁ × Downdraft S₂ H₂ lt₂ :=
    { toFun := fun φ ↦
        ({ toFun := fun u ↦
            have hu : u.1 ∈ (S₁ ∪ S₂) \ (H₁ ∪ H₂) := by
              rw [hsdiff]; exact Finset.mem_union_left _ u.2
            let q := φ.toFun ⟨u.1, hu⟩
            have hq1 : q.1 ∈ S₁ := by
              rcases Finset.mem_union.mp q.2 with h1 | h2
              · exact h1
              · exact absurd (φ.lt_apply ⟨u.1, hu⟩) (hno12 u.1 u.2 q.1 h2)
            ⟨q.1, hq1⟩
           lt_apply := fun u ↦ by
            have hu : u.1 ∈ (S₁ ∪ S₂) \ (H₁ ∪ H₂) := by
              rw [hsdiff]; exact Finset.mem_union_left _ u.2
            have hq := φ.lt_apply ⟨u.1, hu⟩
            have hq1 : (φ.toFun ⟨u.1, hu⟩).1 ∈ S₁ := by
              rcases Finset.mem_union.mp (φ.toFun ⟨u.1, hu⟩).2 with h1 | h2
              · exact h1
              · exact absurd hq (hno12 u.1 u.2 _ h2)
            exact (hlt₁ u.1 u.2 _ hq1).mp hq },
         { toFun := fun u ↦
            have hu : u.1 ∈ (S₁ ∪ S₂) \ (H₁ ∪ H₂) := by
              rw [hsdiff]; exact Finset.mem_union_right _ u.2
            let q := φ.toFun ⟨u.1, hu⟩
            have hq2 : q.1 ∈ S₂ := by
              rcases Finset.mem_union.mp q.2 with h1 | h2
              · exact absurd (φ.lt_apply ⟨u.1, hu⟩) (hno21 u.1 u.2 q.1 h1)
              · exact h2
            ⟨q.1, hq2⟩
           lt_apply := fun u ↦ by
            have hu : u.1 ∈ (S₁ ∪ S₂) \ (H₁ ∪ H₂) := by
              rw [hsdiff]; exact Finset.mem_union_right _ u.2
            have hq := φ.lt_apply ⟨u.1, hu⟩
            have hq2 : (φ.toFun ⟨u.1, hu⟩).1 ∈ S₂ := by
              rcases Finset.mem_union.mp (φ.toFun ⟨u.1, hu⟩).2 with h1 | h2
              · exact absurd hq (hno21 u.1 u.2 _ h1)
              · exact h2
            exact (hlt₂ u.1 u.2 _ hq2).mp hq })
      invFun := fun ⟨φ₁, φ₂⟩ ↦
        { toFun := fun u ↦
            if h1 : u.1 ∈ S₁ \ H₁ then
              ⟨(φ₁.toFun ⟨u.1, h1⟩).1, Finset.mem_union_left _ (φ₁.toFun ⟨u.1, h1⟩).2⟩
            else
              have h2 : u.1 ∈ S₂ \ H₂ := (Finset.mem_union.mp (hsdiff ▸ u.2)).resolve_left h1
              ⟨(φ₂.toFun ⟨u.1, h2⟩).1, Finset.mem_union_right _ (φ₂.toFun ⟨u.1, h2⟩).2⟩
          lt_apply := fun u ↦ by
            split_ifs with h1
            · exact (hlt₁ u.1 h1 _ (φ₁.toFun ⟨u.1, h1⟩).2).mpr (φ₁.lt_apply ⟨u.1, h1⟩)
            · have h2 : u.1 ∈ S₂ \ H₂ := (Finset.mem_union.mp (hsdiff ▸ u.2)).resolve_left h1
              exact (hlt₂ u.1 h2 _ (φ₂.toFun ⟨u.1, h2⟩).2).mpr (φ₂.lt_apply ⟨u.1, h2⟩) }
      left_inv := fun φ ↦ by
        ext u; dsimp only
        split_ifs with h1 <;> rfl
      right_inv := fun ⟨φ₁, φ₂⟩ ↦ by
        apply Prod.ext
        · ext u; simp [u.2]
        · ext u
          have hnot1 : u.1 ∉ S₁ \ H₁ := fun h ↦
            Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp h).1 (Finset.mem_sdiff.mp u.2).1
          simp [hnot1] }
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun φ ↦ ?_
  -- Split product over S₁ ∪ S₂ into S₁ and S₂!
  let eqSum : {q // q ∈ S₁ ∪ S₂} ≃ {q // q ∈ S₁} ⊕ {q // q ∈ S₂} :=
    { toFun := fun q ↦
        if h1 : q.1 ∈ S₁ then Sum.inl ⟨q.1, h1⟩
        else Sum.inr ⟨q.1, (Finset.mem_union.mp q.2).resolve_left h1⟩
      invFun := fun s ↦ match s with
        | .inl q => ⟨q.1, Finset.mem_union_left _ q.2⟩
        | .inr q => ⟨q.1, Finset.mem_union_right _ q.2⟩
      left_inv := fun q ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        cases s with
        | inl q => simp [q.2]
        | inr q =>
          have hnot : q.1 ∉ S₁ := fun h ↦ Finset.disjoint_left.mp hdisj h q.2
          simp [hnot] }
  trans (∏ s : {q // q ∈ S₁} ⊕ {q // q ∈ S₂}, match s with
    | .inl q => Nat.factorial ((e φ).1.fiber q).card
    | .inr q => Nat.factorial ((e φ).2.fiber q).card)
  · refine Fintype.prod_equiv eqSum _ _ fun q ↦ ?_
    dsimp only [eqSum, Equiv.coe_fn_mk]
    split_ifs with h1
    · congr 2
      ext p
      simp only [Downdraft.fiber, Finset.mem_filter, e, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨hp, hp', hEq⟩
        have hv : (φ.toFun ⟨p, hp'⟩).1 = q.1 := congrArg Subtype.val hEq
        have hp1 : p ∈ S₁ \ H₁ := by
          rcases Finset.mem_union.mp (hsdiff ▸ hp) with h | h
          · exact h
          · exact absurd (hv ▸ φ.lt_apply ⟨p, hp'⟩) (hno21 p h q.1 h1)
        exact ⟨hp1, hp1, Subtype.ext hv⟩
      · rintro ⟨hp1, _, hEq⟩
        have hv := congrArg Subtype.val hEq
        have hp : p ∈ (S₁ ∪ S₂) \ (H₁ ∪ H₂) := hsdiff.symm ▸ Finset.mem_union_left _ hp1
        exact ⟨hp, hp, Subtype.ext hv⟩
    · congr 2
      ext p
      simp only [Downdraft.fiber, Finset.mem_filter, e, Equiv.coe_fn_mk]
      have h2 : q.1 ∈ S₂ := (Finset.mem_union.mp q.2).resolve_left h1
      constructor
      · rintro ⟨hp, hp', hEq⟩
        have hv : (φ.toFun ⟨p, hp'⟩).1 = q.1 := congrArg Subtype.val hEq
        have hp2 : p ∈ S₂ \ H₂ := by
          rcases Finset.mem_union.mp (hsdiff ▸ hp) with h | h
          · exact absurd (hv ▸ φ.lt_apply ⟨p, hp'⟩) (hno12 p h q.1 h2)
          · exact h
        exact ⟨hp2, hp2, Subtype.ext hv⟩
      · rintro ⟨hp2, _, hEq⟩
        have hv := congrArg Subtype.val hEq
        have hp : p ∈ (S₁ ∪ S₂) \ (H₁ ∪ H₂) := hsdiff.symm ▸ Finset.mem_union_right _ hp2
        exact ⟨hp, hp, Subtype.ext hv⟩
  · rw [Fintype.prod_sum_type]

/-- Universal double-factorial bound for any strict partial order:
`|OD(S, H, lt)| ≤ ∏_{j < n - 1} (2j + 1)`. -/
theorem card_orderedDowndraft_le_doubleFactorial {S H : Finset Point2D}
    {lt : Point2D → Point2D → Prop}
    (hirrefl : ∀ p, ¬ lt p p) (htrans : ∀ a b c, lt a b → lt b c → lt a c) :
    Fintype.card (OrderedDowndraft S H lt) ≤ ∏ j ∈ Finset.range (S.card - 1), (2 * j + 1) := by
  classical
  generalize hn : S.card = n
  induction n generalizing S with
  | zero =>
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hn
    subst hS0
    rw [card_orderedDowndraft_eq_sum]
    have hcard : Fintype.card (Downdraft ∅ H lt) = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨fun p ↦ absurd p.2 (by simp),
        fun p ↦ absurd p.2 (by simp)⟩, ?_⟩
      intro φ; ext p; exact absurd p.2 (by simp)
    simp [hcard]
  | succ m ih =>
    cases m with
    | zero =>
      -- S has 1 element: either it's in H (|OD| = 1) or not in H (|OD| = 0 since irrefl).
      rcases Finset.card_eq_one.mp hn with ⟨a, rfl⟩
      rw [show 0 + 1 - 1 = 0 by omega, Finset.range_zero, Finset.prod_empty]
      by_cases haH : a ∈ H
      · rw [card_orderedDowndraft_eq_sum]
        have hsdiff : ({a} : Finset Point2D) \ H = ∅ := by
          ext p
          simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty, iff_false,
            not_and, Decidable.not_not]
          rintro rfl; exact haH
        have h1 : Fintype.card (Downdraft {a} H lt) = 1 := by
          have hempty : ∀ p : {p // p ∈ ({a} : Finset Point2D) \ H}, False := fun p ↦
            (Finset.mem_sdiff.mp p.2).2
              (by rw [Finset.mem_singleton.mp (Finset.mem_sdiff.mp p.2).1]; exact haH)
          refine Fintype.card_eq_one_iff.mpr
            ⟨⟨fun p ↦ (hempty p).elim, fun p ↦ (hempty p).elim⟩, ?_⟩
          intro φ; ext p; exact (hempty p).elim
        have hprod : ∀ φ : Downdraft {a} H lt,
            ∏ q : {q // q ∈ ({a} : Finset Point2D)}, Nat.factorial (φ.fiber q).card = 1 := by
          intro φ
          refine Finset.prod_eq_one fun q _ ↦ ?_
          have hf0 : φ.fiber q = ∅ := by
            ext p; simp [Downdraft.fiber, hsdiff]
          simp [hf0]
        simp only [hprod, Finset.sum_const, Finset.card_univ, h1, smul_eq_mul, mul_one, le_refl]
      · have h0 : IsEmpty (Downdraft {a} H lt) := by
          refine ⟨fun φ ↦ ?_⟩
          have haS : a ∈ ({a} : Finset Point2D) \ H :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self a, haH⟩
          have hlt : lt a (φ.toFun ⟨a, haS⟩).1 := φ.lt_apply ⟨a, haS⟩
          have hqa : (φ.toFun ⟨a, haS⟩).1 = a := Finset.mem_singleton.mp (φ.toFun ⟨a, haS⟩).2
          rw [hqa] at hlt
          exact hirrefl a hlt
        rw [card_orderedDowndraft_eq_sum]
        simp
    | succ k =>
      -- S has size k + 2 ≥ 2! Pick an `lt`-minimal element x ∈ S!
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases exists_minimal_of_nonempty hirrefl htrans hne with ⟨x, hxS, hxmin⟩
      let U := S.erase x
      have hxU : x ∉ U := Finset.notMem_erase x S
      have hSU : insert x U = S := Finset.insert_erase hxS
      have hUcard : U.card = k + 1 := by rw [Finset.card_erase_of_mem hxS, hn]; omega
      have hup : ∀ u ∈ U \ H, ¬ lt u x := fun u hu ↦
        hxmin u (Finset.erase_subset x S (Finset.mem_sdiff.mp hu).1)
      have hih := ih hUcard
      have hprod_step : ∏ j ∈ Finset.range (k + 2 - 1), (2 * j + 1) =
          (2 * k + 1) * ∏ j ∈ Finset.range (k + 1 - 1), (2 * j + 1) := by
        rw [show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega,
          Finset.prod_range_succ, mul_comm]
      rw [hprod_step]
      rw [← hSU]
      by_cases hxH : x ∈ H
      · rw [card_orderedDowndraft_insert_hull hxU hxH hup]
        exact hih.trans (Nat.le_mul_of_pos_left _ (by omega))
      · -- Check whether U has an `lt`-maximal element in H; if not, OD(insert x U) is empty!
        have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
        rcases exists_maximal_of_nonempty hirrefl htrans hUne with ⟨m, hmU, hmmax⟩
        by_cases hmH : m ∈ H
        · have hUsdiff : (U \ H).card ≤ k := by
            have hsub : U \ H ⊆ U.erase m := by
              intro p hp
              rcases Finset.mem_sdiff.mp hp with ⟨hpU, hpH⟩
              exact Finset.mem_erase.mpr ⟨fun h ↦ hpH (h ▸ hmH), hpU⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hmU, hUcard] at hle
            omega
          calc Fintype.card (OrderedDowndraft (insert x U) H lt)
              ≤ ((U \ H).card + U.card) * Fintype.card (OrderedDowndraft U H lt) :=
                card_orderedDowndraft_insert_le hxU hxH (hirrefl x) hup
            _ ≤ (2 * k + 1) * ∏ j ∈ Finset.range (k + 1 - 1), (2 * j + 1) :=
                Nat.mul_le_mul (by omega) (by simpa [hUcard] using hih)
        · -- m ∈ U \ H has no valid target in insert x U, so OD is empty!
          have h0 : IsEmpty (Downdraft (insert x U) H lt) := by
            refine ⟨fun φ ↦ ?_⟩
            have hmS : m ∈ insert x U \ H :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hmU, hmH⟩
            have hlt := φ.lt_apply ⟨m, hmS⟩
            rcases Finset.mem_insert.mp (φ.toFun ⟨m, hmS⟩).2 with hq | hq
            · exact hxmin m (Finset.erase_subset x S hmU) (hq ▸ hlt)
            · exact hmmax _ hq hlt
          rw [card_orderedDowndraft_eq_sum]
          simp

/-- Universal upper bound $|\mathrm{OD}(S, H, \prec)| \le |S|^{|S|}$ for any strict partial order
(via AM–GM pairing `(2j+1)(2(n-2-j)+1) ≤ (n-1)^2 ≤ n^2`). -/
theorem card_orderedDowndraft_le_pow {S H : Finset Point2D} {lt : Point2D → Point2D → Prop}
    (hirrefl : ∀ p, ¬ lt p p) (htrans : ∀ a b c, lt a b → lt b c → lt a c) :
    Fintype.card (OrderedDowndraft S H lt) ≤ S.card ^ S.card := by
  refine (card_orderedDowndraft_le_doubleFactorial hirrefl htrans).trans ?_
  set n := S.card
  cases n with
  | zero => simp
  | succ m =>
    -- Show (∏ j ∈ range m, (2j + 1)) ^ 2 ≤ ((m + 1) ^ (m + 1)) ^ 2!
    have hsq : (∏ j ∈ Finset.range m, (2 * j + 1)) ^ 2 ≤ (m ^ m) ^ 2 := by
      rw [sq, sq]
      have hrev : ∏ j ∈ Finset.range m, (2 * j + 1) =
          ∏ j ∈ Finset.range m, (2 * (m - 1 - j) + 1) := by
        refine Finset.prod_bij (fun j _ ↦ m - 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj; rw [Finset.mem_range] at hj; congr 1; omega
      conv_lhs => rhs; rw [hrev]
      rw [← Finset.prod_mul_distrib]
      have hpow : m ^ m * m ^ m = ∏ _j ∈ Finset.range m, (m * m) := by
        rw [Finset.prod_const, Finset.card_range, mul_pow]
      rw [hpow]
      refine Finset.prod_le_prod fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      -- (2j + 1) + (2(m - 1 - j) + 1) = 2m, so (2j + 1) * (2(m - 1 - j) + 1) ≤ m * m!
      have ha : (2 * j + 1) + (2 * (m - 1 - j) + 1) = 2 * m := by omega
      have hdiff : (2 * j + 1) * (2 * (m - 1 - j) + 1) ≤ m * m := by
        zify [ha]
        nlinarith [sq_nonneg ((2 * (j : ℤ) + 1) - (m : ℤ))]
      exact hdiff
    have hle_m : ∏ j ∈ Finset.range m, (2 * j + 1) ≤ m ^ m := by
      by_contra h
      have hgt : m ^ m < ∏ j ∈ Finset.range m, (2 * j + 1) := Nat.lt_of_not_ge h
      have : (m ^ m) ^ 2 < (∏ j ∈ Finset.range m, (2 * j + 1)) ^ 2 :=
        Nat.pow_lt_pow_left hgt (by omega)
      omega
    have hm_le : m ^ m ≤ (m + 1) ^ (m + 1) := by
      calc m ^ m ≤ (m + 1) ^ m := Nat.pow_le_pow_left (Nat.le_succ m) m
        _ ≤ (m + 1) ^ (m + 1) := Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ m)
    exact hle_m.trans hm_le


end Papers.arxiv_2505_01194
