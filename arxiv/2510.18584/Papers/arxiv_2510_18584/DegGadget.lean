module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2510_18584.TreeGadget

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Section 3 Degree-10 Reduction Graph and Lemma 3 Leaf-Path Analysis

This module proves the sharp repair of the "Furthermore" clause of **Lemma 3** (`main.tex:848`)
when dangling vertices are independent, defines the Section 3 degree-10 reduction graph
`degGadgetGraph` (`main.tex:729-821`), and proves its maximum degree bound `≤ 10`.

## Main definitions

* `Papers.arxiv_2510_18584.danglingIndepOrder`: canonical treedepth decomposition for independent
  dangling vertices.
* `Papers.arxiv_2510_18584.DegGadgetVertex`, `Papers.arxiv_2510_18584.degGadgetGraph`,
  `Papers.arxiv_2510_18584.degGadgetWeight`, `Papers.arxiv_2510_18584.degBeta`,
  `Papers.arxiv_2510_18584.degAlpha`, `Papers.arxiv_2510_18584.degTarget`:
  the Section 3 weighted graph `(G', w, k')` (`main.tex:729-741`).

## Main results

* `Papers.arxiv_2510_18584.weightedTreedepth_danglingTree_eq_of_indep`:
  exact weighted treedepth of a dangling tree with independent dangling vertices (**Lemma 3**).
* `Papers.arxiv_2510_18584.danglingTree_leaf_pathWeight_ge_of_indep`:
  sharp repair of the "Furthermore" clause of **Lemma 3** (`main.tex:848`) when there are no edges
  between dangling vertices.
* `Papers.arxiv_2510_18584.degGadgetGraph_maxDegree_le_ten`:
  `maxDegree G ≤ 3 → maxDegree G' ≤ 10` (`main.tex:820-821`).

## References

* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2026).
-/

public section

namespace Papers.arxiv_2510_18584

open SimpleGraph

/-- Canonical treedepth decomposition attaching independent dangling vertices directly below
their respective leaves in `binTreeForestOrder h`. -/
@[expose] def danglingIndepOrder (h : ℕ) {D : Type*} (attach : D → Fin (2 ^ h)) :
    ForestOrder (BinNode h ⊕ D) where
  le u v :=
    match u, v with
    | .inl x, .inl y => binTreeOrderLe x y
    | .inl x, .inr d => binTreeOrderLe x (binLeaf (attach d))
    | .inr d₁, .inr d₂ => d₁ = d₂
    | .inr _, .inl _ => False
  lt u v :=
    (match u, v with
      | .inl x, .inl y => binTreeOrderLe x y
      | .inl x, .inr d => binTreeOrderLe x (binLeaf (attach d))
      | .inr d₁, .inr d₂ => d₁ = d₂
      | .inr _, .inl _ => False) ∧
    ¬(match v, u with
      | .inl x, .inl y => binTreeOrderLe x y
      | .inl x, .inr d => binTreeOrderLe x (binLeaf (attach d))
      | .inr d₁, .inr d₂ => d₁ = d₂
      | .inr _, .inl _ => False)
  le_refl u := by cases u with | inl x => exact binTreeOrderLe_refl x | inr _ => rfl
  le_trans u v z h1 h2 := by
    cases u with
    | inl x =>
      cases v with
      | inl y =>
        cases z with
        | inl w => exact binTreeOrderLe_trans h1 h2
        | inr d => exact binTreeOrderLe_trans h1 h2
      | inr d =>
        cases z with
        | inl _ => exact False.elim h2
        | inr d' => subst h2; exact h1
    | inr d =>
      cases v with
      | inl _ => exact False.elim h1
      | inr d' =>
        cases z with
        | inl _ => exact False.elim h2
        | inr d'' => exact h1.trans h2
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm u v h1 h2 := by
    cases u with
    | inl x =>
      cases v with
      | inl y => exact congrArg Sum.inl (binTreeOrderLe_antisymm h1 h2)
      | inr _ => exact False.elim h2
    | inr d =>
      cases v with
      | inl _ => exact False.elim h1
      | inr d' => exact congrArg Sum.inr h1
  le_total_of_le u z v h1 h2 := by
    cases u with
    | inl x =>
      cases z with
      | inl y =>
        cases v with
        | inl w => exact binTreeOrderLe_total_of_le h1 h2
        | inr d => exact binTreeOrderLe_total_of_le h1 h2
      | inr d =>
        cases v with
        | inl _ => exact False.elim h2
        | inr d' => subst h2; exact Or.inl h1
    | inr d =>
      cases v with
      | inl _ => exact False.elim h1
      | inr d' =>
        subst h1
        cases z with
        | inl _ => exact Or.inr h2
        | inr _ => subst h2; exact Or.inl rfl

theorem weightedTreedepth_danglingTree_eq_of_indep (base h : ℕ) {D : Type*} [Fintype D]
    (attach : D → Fin (2 ^ h)) (wD : D → ℕ) (hwD : ∀ d : D, wD d ≤ 2) :
    weightedTreedepth (danglingTreeGraph h attach ⊥) (danglingWeight base wD) =
      alphaSum base h + Finset.univ.sup wD := by
  classical
  apply le_antisymm
  · have hT : IsTreedepthDecomposition (danglingTreeGraph h attach ⊥)
        (danglingIndepOrder h attach) := by
      rw [isTreedepthDecomposition_iff]
      intro u v hadj
      cases u with
      | inl x =>
        cases v with
        | inl y =>
          exact (isTreedepthDecomposition_iff.mp
            (isTreedepthDecomposition_binTreeForestOrder h)) hadj
        | inr d =>
          change x = binLeaf (attach d) at hadj; subst hadj
          exact Or.inl (binTreeOrderLe_refl _)
      | inr d =>
        cases v with
        | inl y =>
          change y = binLeaf (attach d) at hadj; subst hadj
          exact Or.inr (binTreeOrderLe_refl _)
        | inr _ => exact False.elim hadj
    refine (weightedTreedepth_le_of_decomp hT).trans ?_
    rw [weightedDepth_le_iff]
    intro v
    cases v with
    | inl x =>
      have hset : (danglingIndepOrder h attach).closedAncestors (.inl x) =
          ((binTreeForestOrder h).closedAncestors x).image Sum.inl := by
        ext u; cases u with
        | inl y =>
          simp only [ForestOrder.mem_closedAncestors, Finset.mem_image, Sum.inl.injEq,
            exists_eq_right]
          rfl
        | inr d =>
          simp only [ForestOrder.mem_closedAncestors, Finset.mem_image, reduceCtorEq, and_false,
            exists_false]
          rfl
      rw [pathWeight_eq_sum, hset, Finset.sum_image (fun _ _ _ _ he => Sum.inl.inj he)]
      have hpw : ∑ y ∈ (binTreeForestOrder h).closedAncestors x, danglingWeight base wD (.inl y) =
          pathWeight (binTreeForestOrder h) (binWeight base) x := by
        rw [pathWeight_eq_sum]; rfl
      rw [hpw, pathWeight_binTreeForestOrder]
      have hle := Finset.sum_le_sum_of_subset
        (f := fun i => base + 3 * i) (Finset.range_mono (Nat.succ_le_succ (binDepth_le x)))
      exact hle.trans (Nat.le_add_right _ _)
    | inr d =>
      have hset : (danglingIndepOrder h attach).closedAncestors (.inr d) =
          insert (.inr d) (((binTreeForestOrder h).closedAncestors (binLeaf (attach d))).image
            Sum.inl) := by
        ext u; cases u with
        | inl y =>
          simp only [ForestOrder.mem_closedAncestors, Finset.mem_insert, reduceCtorEq,
            Finset.mem_image, Sum.inl.injEq, exists_eq_right, false_or]
          rfl
        | inr d' =>
          simp only [ForestOrder.mem_closedAncestors, Finset.mem_insert, Sum.inr.injEq,
            Finset.mem_image, reduceCtorEq, and_false, exists_false, or_false]
          rfl
      rw [pathWeight_eq_sum, hset, Finset.sum_insert (by simp),
        Finset.sum_image (fun _ _ _ _ he => Sum.inl.inj he)]
      have hpw : ∑ y ∈ (binTreeForestOrder h).closedAncestors (binLeaf (attach d)),
          danglingWeight base wD (.inl y) = alphaSum base h := by
        have : ∑ y ∈ (binTreeForestOrder h).closedAncestors (binLeaf (attach d)),
            danglingWeight base wD (.inl y) =
            pathWeight (binTreeForestOrder h) (binWeight base) (binLeaf (attach d)) := by
          rw [pathWeight_eq_sum]; rfl
        rw [this, pathWeight_binTreeForestOrder, binDepth_binLeaf]; rfl
      rw [hpw]
      have hsup : wD d ≤ Finset.univ.sup wD := Finset.le_sup (Finset.mem_univ d)
      rw [danglingWeight_inr]; omega
  · by_cases hempty : IsEmpty D
    · have hsup0 : Finset.univ.sup wD = 0 :=
        le_antisymm (Finset.sup_le fun d _ => False.elim (hempty.false d)) (Nat.zero_le _)
      rw [hsup0, Nat.add_zero]
      exact weightedTreedepth_danglingTree_ge_alpha base h attach ⊥ wD
    · rw [not_isEmpty_iff] at hempty
      obtain ⟨d, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset D) wD
        Finset.univ_nonempty
      have hsup : Finset.univ.sup wD ≤ wD d := Finset.sup_le fun x _ => hmax x (Finset.mem_univ x)
      exact (Nat.add_le_add_left hsup _).trans
        (weightedTreedepth_danglingTree_ge_of_mem base h attach ⊥ wD (hwD d))

/-- **Sharp repair of the "Furthermore" clause of Lemma 3** (`main.tex:848`):
When there are NO edges between dangling vertices (`adjD = ⊥`), in every treedepth decomposition
`T` of weighted depth strictly less than `alphaSum base h + 3` (in particular, in every optimal
treedepth decomposition, since `wtd = alphaSum base h + max_{d ∈ D} wD d ≤ alphaSum base h + 2`),
every root-to-leaf path (i.e. every `≤_T`-maximal vertex `x`) has weight at least
`alphaSum base h`. -/
theorem danglingTree_leaf_pathWeight_ge_of_indep :
    ∀ (h : ℕ) (base : ℕ) {D : Type} [Fintype D] (attach : D → Fin (2 ^ h)) (wD : D → ℕ)
      {T : ForestOrder (BinNode h ⊕ D)},
      IsTreedepthDecomposition (danglingTreeGraph h attach ⊥) T →
      weightedDepth T (danglingWeight base wD) < alphaSum base h + 3 →
      ∀ x : BinNode h ⊕ D, (∀ y, T.le x y → y = x) →
        alphaSum base h ≤ pathWeight T (danglingWeight base wD) x := by
  classical
  intro h
  induction h with
  | zero =>
    intro base D _ attach wD T hT hdep x hx_leaf
    -- Inner induction on `Fintype.card D`
    suffices hrec : ∀ (m : ℕ) {D' : Type} [Fintype D'] (att : D' → Fin (2 ^ 0)) (w' : D' → ℕ)
        {T' : ForestOrder (BinNode 0 ⊕ D')},
        Fintype.card D' = m →
        IsTreedepthDecomposition (danglingTreeGraph 0 att ⊥) T' →
        ∀ z : BinNode 0 ⊕ D', (∀ y, T'.le z y → y = z) →
          base ≤ pathWeight T' (danglingWeight base w') z by
      rw [alphaSum_zero]
      exact hrec (Fintype.card D) attach wD rfl hT x hx_leaf
    intro m
    induction m with
    | zero =>
      intro D' _ att w' T' hcard _ z _
      have : IsEmpty D' := Fintype.card_eq_zero_iff.mp hcard
      cases z with
      | inl a =>
        cases a
        simpa [danglingWeight_inl, binWeight_root] using
          weight_le_pathWeight T' (danglingWeight base w') (.inl .root)
      | inr d => exact IsEmpty.elim ‹_› d
    | succ m ihm =>
      intro D' _ att w' T' hcard hT' z hz_leaf
      have hconn_univ : ((danglingTreeGraph 0 att ⊥).induce Set.univ).Connected := by
        have : Nonempty (Set.univ : Set (BinNode 0 ⊕ D')) := ⟨⟨.inl .root, trivial⟩⟩
        exact SimpleGraph.Connected.mk fun a b => by
          obtain ⟨p⟩ := (danglingTreeGraph_connected 0 att ⊥) a.1 b.1
          let f : danglingTreeGraph 0 att ⊥ →g (danglingTreeGraph 0 att ⊥).induce Set.univ :=
            ⟨fun u => ⟨u, trivial⟩, fun hadj => hadj⟩
          exact ⟨p.map f⟩
      obtain ⟨r, ⟨-, hrmin⟩, -⟩ := obs_conn_decomposition hT' hconn_univ
      cases r with
      | inl a =>
        cases a
        have hle : T'.le (.inl .root) z := hrmin z trivial
        have hmem : .inl .root ∈ T'.closedAncestors z := ForestOrder.mem_closedAncestors.mpr hle
        rw [pathWeight_eq_sum]
        simpa [danglingWeight_inl, binWeight_root] using
          Finset.single_le_sum (f := danglingWeight base w') (fun _ _ => Nat.zero_le _) hmem
      | inr d =>
        have hzne : z ≠ .inr d := by
          intro hzd; subst hzd
          have := hz_leaf (.inl .root) (hrmin (.inl .root) trivial)
          cases this
        let e : BinNode 0 ⊕ {x : D' // x ≠ d} ↪ BinNode 0 ⊕ D' :=
          { toFun | .inl a => .inl a | .inr x => .inr x.1
            inj' := fun a b h1 => by
              cases a <;> cases b
              · exact congrArg Sum.inl (Sum.inl.inj h1)
              · cases h1
              · cases h1
              · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h1)) }
        have hTsub : IsTreedepthDecomposition
            (danglingTreeGraph 0 (fun x : {x : D' // x ≠ d} => att x.1) ⊥) (T'.comap e) := by
          rw [isTreedepthDecomposition_iff]
          intro a b hadj
          simp only [ForestOrder.comap_le]
          exact (isTreedepthDecomposition_iff.mp hT') (by cases a <;> cases b <;> exact hadj)
        have hcard_sub : Fintype.card {x : D' // x ≠ d} = m := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
        have hz_img : ∃ z₀ : BinNode 0 ⊕ {x : D' // x ≠ d}, e z₀ = z := by
          cases z with
          | inl a => exact ⟨.inl a, rfl⟩
          | inr d' => exact ⟨.inr ⟨d', fun h => hzne (congrArg Sum.inr h)⟩, rfl⟩
        obtain ⟨z₀, rfl⟩ := hz_img
        have hz0_leaf : ∀ y, (T'.comap e).le z₀ y → y = z₀ := fun y hy =>
          e.injective (hz_leaf (e y) ((ForestOrder.comap_le T' e).mp hy))
        have hsub_ge := ihm (fun x => att x.1) (fun x => w' x.1) hcard_sub hTsub z₀ hz0_leaf
        have hpw_le : pathWeight (T'.comap e) (danglingWeight base (fun x => w' x.1)) z₀ ≤
            pathWeight T' (danglingWeight base w') (e z₀) := by
          rw [pathWeight_eq_sum, pathWeight_eq_sum]
          have hsub_anc : ((T'.comap e).closedAncestors z₀).image e ⊆
              T'.closedAncestors (e z₀) := by
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
            exact ForestOrder.mem_closedAncestors.mpr
              ((ForestOrder.comap_le T' e).mp (ForestOrder.mem_closedAncestors.mp hv))
          have himg : ∑ u ∈ (T'.comap e).closedAncestors z₀,
              danglingWeight base (fun x => w' x.1) u =
              ∑ u ∈ ((T'.comap e).closedAncestors z₀).image e, danglingWeight base w' u := by
            rw [Finset.sum_image (fun _ _ _ _ he => e.injective he)]
            refine Finset.sum_congr rfl fun u _ => by cases u <;> rfl
          rw [himg]
          exact Finset.sum_le_sum_of_subset hsub_anc
        exact hsub_ge.trans hpw_le
  | succ h ih =>
    intro base D _ attach wD T hT hdep x hx_leaf
    suffices hrec : ∀ (m : ℕ) {D' : Type} [Fintype D'] (att : D' → Fin (2 ^ (h + 1))) (w' : D' → ℕ)
        {T' : ForestOrder (BinNode (h + 1) ⊕ D')},
        Fintype.card D' = m →
        IsTreedepthDecomposition (danglingTreeGraph (h + 1) att ⊥) T' →
        weightedDepth T' (danglingWeight base w') < alphaSum base (h + 1) + 3 →
        ∀ z : BinNode (h + 1) ⊕ D', (∀ y, T'.le z y → y = z) →
          alphaSum base (h + 1) ≤ pathWeight T' (danglingWeight base w') z by
      exact hrec (Fintype.card D) attach wD rfl hT hdep x hx_leaf
    intro m
    induction m with
    | zero =>
      intro D' _ att w' T' hcard hT' hdep' z hz_leaf
      have : IsEmpty D' := Fintype.card_eq_zero_iff.mp hcard
      have hconn_univ : ((danglingTreeGraph (h + 1) att ⊥).induce Set.univ).Connected := by
        have : Nonempty (Set.univ : Set (BinNode (h + 1) ⊕ D')) := ⟨⟨.inl .root, trivial⟩⟩
        exact SimpleGraph.Connected.mk fun a b => by
          obtain ⟨p⟩ := (danglingTreeGraph_connected (h + 1) att ⊥) a.1 b.1
          let f : danglingTreeGraph (h + 1) att ⊥ →g
              (danglingTreeGraph (h + 1) att ⊥).induce Set.univ :=
            ⟨fun u => ⟨u, trivial⟩, fun hadj => hadj⟩
          exact ⟨p.map f⟩
      obtain ⟨r, ⟨-, hrmin⟩, -⟩ := obs_conn_decomposition hT' hconn_univ
      cases r with
      | inr d => exact IsEmpty.elim ‹_› d
      | inl u =>
        have hu_root : u = .root := by
          by_contra hne
          have hnr := danglingTree_delete_nonroot_ge base h att ⊥ w' hne
          have hsub_le : weightedTreedepth
              ((danglingTreeGraph (h + 1) att ⊥).induce {y | y ≠ .inl u})
              (danglingWeight base w' ∘ Subtype.val) ≤
              weightedDepth (T'.comap (Function.Embedding.subtype (· ∈ {y | y ≠ .inl u})))
                (danglingWeight base w' ∘ Subtype.val) :=
            weightedTreedepth_le_of_decomp (IsTreedepthDecomposition.induce _ hT')
          have htot : danglingWeight base w' (.inl u) +
              weightedDepth (T'.comap (Function.Embedding.subtype (· ∈ {y | y ≠ .inl u})))
                (danglingWeight base w' ∘ Subtype.val) ≤
              weightedDepth T' (danglingWeight base w') := by
            by_cases hempty : IsEmpty {y : BinNode (h + 1) ⊕ D' // y ≠ .inl u}
            · exact False.elim (hempty.false ⟨.inl .root, fun h1 => hne (Sum.inl.inj h1).symm⟩)
            · rw [not_isEmpty_iff] at hempty
              set emb := Function.Embedding.subtype (· ∈ {y : BinNode (h + 1) ⊕ D' | y ≠ .inl u})
              obtain ⟨v, -, hvmax⟩ := Finset.exists_max_image Finset.univ
                (pathWeight (T'.comap emb) (danglingWeight base w' ∘ Subtype.val))
                Finset.univ_nonempty
              have hsup : weightedDepth (T'.comap emb) (danglingWeight base w' ∘ Subtype.val) ≤
                  pathWeight (T'.comap emb) (danglingWeight base w' ∘ Subtype.val) v :=
                weightedDepth_le_iff.mpr fun a => hvmax a (Finset.mem_univ a)
              have hpw : danglingWeight base w' (.inl u) +
                  pathWeight (T'.comap emb) (danglingWeight base w' ∘ Subtype.val) v ≤
                  pathWeight T' (danglingWeight base w') v.1 := by
                rw [pathWeight_eq_sum, pathWeight_eq_sum]
                have hnot : .inl u ∉ ((T'.comap emb).closedAncestors v).image Subtype.val := by
                  simp only [Finset.mem_image, not_exists, not_and]; intro a _ ha; exact a.2 ha
                have hsub : insert (.inl u) (((T'.comap emb).closedAncestors v).image Subtype.val) ⊆
                    T'.closedAncestors v.1 := by
                  intro a ha
                  rcases Finset.mem_insert.mp ha with rfl | ha'
                  · exact ForestOrder.mem_closedAncestors.mpr (hrmin v.1 trivial)
                  · rcases Finset.mem_image.mp ha' with ⟨b, hb, rfl⟩
                    exact ForestOrder.mem_closedAncestors.mpr
                      ((ForestOrder.comap_le T' emb).mp (ForestOrder.mem_closedAncestors.mp hb))
                calc danglingWeight base w' (.inl u) +
                      ∑ a ∈ (T'.comap emb).closedAncestors v,
                        (danglingWeight base w' ∘ Subtype.val) a
                    = ∑ a ∈ insert (.inl u) (((T'.comap emb).closedAncestors v).image Subtype.val),
                        danglingWeight base w' a := by
                      rw [Finset.sum_insert hnot,
                        Finset.sum_image (fun _ _ _ _ h1 => Subtype.ext h1)]; rfl
                  _ ≤ ∑ a ∈ T'.closedAncestors v.1, danglingWeight base w' a :=
                      Finset.sum_le_sum_of_subset hsub
              exact (Nat.add_le_add_left hsup _).trans
                (hpw.trans (pathWeight_le_weightedDepth _ _ _))
          omega
        subst hu_root
        have hzne : z ≠ .inl .root := by
          intro hzr; subst hzr
          have := hz_leaf (.inl (.left .root)) (hrmin (.inl (.left .root)) trivial)
          cases this
        cases z with
        | inr d => exact IsEmpty.elim ‹_› d
        | inl zv =>
          cases zv with
          | root => exact False.elim (hzne rfl)
          | left zv' =>
            let eL : BinNode h ⊕ Empty ↪ BinNode (h + 1) ⊕ D' :=
              { toFun | .inl a => .inl (.left a) | .inr e => Empty.elim e
                inj' := fun a b h1 => by
                  cases a with
                  | inl x =>
                    cases b with
                    | inl y => exact congrArg Sum.inl (BinNode.left.inj (Sum.inl.inj h1))
                    | inr e => exact Empty.elim e
                  | inr e => exact Empty.elim e }
            have hTL : IsTreedepthDecomposition
                (danglingTreeGraph h (fun e : Empty => Empty.elim e) ⊥) (T'.comap eL) := by
              rw [isTreedepthDecomposition_iff]; intro a b hadj
              cases a with
              | inr e => exact Empty.elim e
              | inl a' =>
                cases b with
                | inr e => exact Empty.elim e
                | inl b' =>
                  simp only [ForestOrder.comap_le]
                  exact (isTreedepthDecomposition_iff.mp hT') hadj
            have hpw_add : ∀ y : BinNode h ⊕ Empty,
                base + pathWeight (T'.comap eL)
                  (danglingWeight (base + 3) (fun e : Empty => Empty.elim e)) y ≤
                pathWeight T' (danglingWeight base w') (eL y) := by
              intro y
              rw [pathWeight_eq_sum, pathWeight_eq_sum]
              have hnot : .inl .root ∉ ((T'.comap eL).closedAncestors y).image eL := by
                simp only [Finset.mem_image, not_exists, not_and]
                intro a _ ha; cases a with | inl _ => cases ha | inr e => exact Empty.elim e
              have hsub : insert (.inl .root) (((T'.comap eL).closedAncestors y).image eL) ⊆
                  T'.closedAncestors (eL y) := by
                intro a ha
                rcases Finset.mem_insert.mp ha with rfl | ha'
                · exact ForestOrder.mem_closedAncestors.mpr (hrmin (eL y) trivial)
                · rcases Finset.mem_image.mp ha' with ⟨b, hb, rfl⟩
                  exact ForestOrder.mem_closedAncestors.mpr
                    ((ForestOrder.comap_le T' eL).mp (ForestOrder.mem_closedAncestors.mp hb))
              calc base + ∑ a ∈ (T'.comap eL).closedAncestors y,
                    danglingWeight (base + 3) (fun e : Empty => Empty.elim e) a
                  = ∑ a ∈ insert (.inl .root) (((T'.comap eL).closedAncestors y).image eL),
                      danglingWeight base w' a := by
                    rw [Finset.sum_insert hnot,
                      Finset.sum_image (fun _ _ _ _ h1 => eL.injective h1)]
                    simp only [danglingWeight_inl, binWeight_root]
                    congr 1; refine Finset.sum_congr rfl fun a _ => by
                      cases a with
                      | inl x => exact (binWeight_left base x).symm
                      | inr e => exact Empty.elim e
                _ ≤ ∑ a ∈ T'.closedAncestors (eL y), danglingWeight base w' a :=
                    Finset.sum_le_sum_of_subset hsub
            have hdepL : weightedDepth (T'.comap eL)
                (danglingWeight (base + 3) (fun e : Empty => Empty.elim e)) <
                alphaSum (base + 3) h + 3 := by
              have hle : base + weightedDepth (T'.comap eL)
                  (danglingWeight (base + 3) (fun e : Empty => Empty.elim e)) ≤
                  weightedDepth T' (danglingWeight base w') := by
                obtain ⟨y, -, hymax⟩ := Finset.exists_max_image Finset.univ
                  (pathWeight (T'.comap eL)
                    (danglingWeight (base + 3) (fun e : Empty => Empty.elim e)))
                  (⟨.inl .root, Finset.mem_univ _⟩)
                have hsup : weightedDepth (T'.comap eL)
                    (danglingWeight (base + 3) (fun e : Empty => Empty.elim e)) ≤
                    pathWeight (T'.comap eL)
                      (danglingWeight (base + 3) (fun e : Empty => Empty.elim e)) y :=
                  weightedDepth_le_iff.mpr fun a => hymax a (Finset.mem_univ a)
                exact (Nat.add_le_add_left hsup base).trans
                  ((hpw_add y).trans (pathWeight_le_weightedDepth _ _ _))
              rw [alphaSum_succ] at hdep'; omega
            have hleafL : ∀ y, (T'.comap eL).le (.inl zv') y → y = .inl zv' := fun y hy =>
              eL.injective (hz_leaf (eL y) ((ForestOrder.comap_le T' eL).mp hy))
            have hih := ih (base + 3) (fun e : Empty => Empty.elim e)
              (fun e : Empty => Empty.elim e) hTL hdepL (.inl zv') hleafL
            rw [alphaSum_succ]
            exact (Nat.add_le_add_left hih base).trans (hpw_add (.inl zv'))
          | right zv' =>
            let eR : BinNode h ⊕ Empty ↪ BinNode (h + 1) ⊕ D' :=
              { toFun | .inl a => .inl (.right a) | .inr e => Empty.elim e
                inj' := fun a b h1 => by
                  cases a with
                  | inl x =>
                    cases b with
                    | inl y => exact congrArg Sum.inl (BinNode.right.inj (Sum.inl.inj h1))
                    | inr e => exact Empty.elim e
                  | inr e => exact Empty.elim e }
            have hTR : IsTreedepthDecomposition
                (danglingTreeGraph h (fun e : Empty => Empty.elim e) ⊥) (T'.comap eR) := by
              rw [isTreedepthDecomposition_iff]; intro a b hadj
              cases a with
              | inr e => exact Empty.elim e
              | inl a' =>
                cases b with
                | inr e => exact Empty.elim e
                | inl b' =>
                  simp only [ForestOrder.comap_le]
                  exact (isTreedepthDecomposition_iff.mp hT') hadj
            have hpw_add : ∀ y : BinNode h ⊕ Empty,
                base + pathWeight (T'.comap eR)
                  (danglingWeight (base + 3) (fun e : Empty => Empty.elim e)) y ≤
                pathWeight T' (danglingWeight base w') (eR y) := by
              intro y
              rw [pathWeight_eq_sum, pathWeight_eq_sum]
              have hnot : .inl .root ∉ ((T'.comap eR).closedAncestors y).image eR := by
                simp only [Finset.mem_image, not_exists, not_and]
                intro a _ ha; cases a with | inl _ => cases ha | inr e => exact Empty.elim e
              have hsub : insert (.inl .root) (((T'.comap eR).closedAncestors y).image eR) ⊆
                  T'.closedAncestors (eR y) := by
                intro a ha
                rcases Finset.mem_insert.mp ha with rfl | ha'
                · exact ForestOrder.mem_closedAncestors.mpr (hrmin (eR y) trivial)
                · rcases Finset.mem_image.mp ha' with ⟨b, hb, rfl⟩
                  exact ForestOrder.mem_closedAncestors.mpr
                    ((ForestOrder.comap_le T' eR).mp (ForestOrder.mem_closedAncestors.mp hb))
              calc base + ∑ a ∈ (T'.comap eR).closedAncestors y,
                    danglingWeight (base + 3) (fun e : Empty => Empty.elim e) a
                  = ∑ a ∈ insert (.inl .root) (((T'.comap eR).closedAncestors y).image eR),
                      danglingWeight base w' a := by
                    rw [Finset.sum_insert hnot,
                      Finset.sum_image (fun _ _ _ _ h1 => eR.injective h1)]
                    simp only [danglingWeight_inl, binWeight_root]
                    congr 1; refine Finset.sum_congr rfl fun a _ => by
                      cases a with
                      | inl x => exact (binWeight_right base x).symm
                      | inr e => exact Empty.elim e
                _ ≤ ∑ a ∈ T'.closedAncestors (eR y), danglingWeight base w' a :=
                    Finset.sum_le_sum_of_subset hsub
            have hdepR : weightedDepth (T'.comap eR)
                (danglingWeight (base + 3) (fun e : Empty => Empty.elim e)) <
                alphaSum (base + 3) h + 3 := by
              have hle : base + weightedDepth (T'.comap eR)
                  (danglingWeight (base + 3) (fun e : Empty => Empty.elim e)) ≤
                  weightedDepth T' (danglingWeight base w') := by
                obtain ⟨y, -, hymax⟩ := Finset.exists_max_image Finset.univ
                  (pathWeight (T'.comap eR)
                    (danglingWeight (base + 3) (fun e : Empty => Empty.elim e)))
                  (⟨.inl .root, Finset.mem_univ _⟩)
                have hsup : weightedDepth (T'.comap eR)
                    (danglingWeight (base + 3) (fun e : Empty => Empty.elim e)) ≤
                    pathWeight (T'.comap eR)
                      (danglingWeight (base + 3) (fun e : Empty => Empty.elim e)) y :=
                  weightedDepth_le_iff.mpr fun a => hymax a (Finset.mem_univ a)
                exact (Nat.add_le_add_left hsup base).trans
                  ((hpw_add y).trans (pathWeight_le_weightedDepth _ _ _))
              rw [alphaSum_succ] at hdep'; omega
            have hleafR : ∀ y, (T'.comap eR).le (.inl zv') y → y = .inl zv' := fun y hy =>
              eR.injective (hz_leaf (eR y) ((ForestOrder.comap_le T' eR).mp hy))
            have hih := ih (base + 3) (fun e : Empty => Empty.elim e)
              (fun e : Empty => Empty.elim e) hTR hdepR (.inl zv') hleafR
            rw [alphaSum_succ]
            exact (Nat.add_le_add_left hih base).trans (hpw_add (.inl zv'))
    | succ m ihm =>
      intro D' _ att w' T' hcard hT' hdep' z hz_leaf
      have hconn_univ : ((danglingTreeGraph (h + 1) att ⊥).induce Set.univ).Connected := by
        have : Nonempty (Set.univ : Set (BinNode (h + 1) ⊕ D')) := ⟨⟨.inl .root, trivial⟩⟩
        exact SimpleGraph.Connected.mk fun a b => by
          obtain ⟨p⟩ := (danglingTreeGraph_connected (h + 1) att ⊥) a.1 b.1
          let f : danglingTreeGraph (h + 1) att ⊥ →g
              (danglingTreeGraph (h + 1) att ⊥).induce Set.univ :=
            ⟨fun u => ⟨u, trivial⟩, fun hadj => hadj⟩
          exact ⟨p.map f⟩
      obtain ⟨r, ⟨-, hrmin⟩, -⟩ := obs_conn_decomposition hT' hconn_univ
      cases r with
      | inr d =>
        have hzne : z ≠ .inr d := by
          intro hzd; subst hzd
          have := hz_leaf (.inl .root) (hrmin (.inl .root) trivial)
          cases this
        let e : BinNode (h + 1) ⊕ {a : D' // a ≠ d} ↪ BinNode (h + 1) ⊕ D' :=
          { toFun | .inl a => .inl a | .inr a => .inr a.1
            inj' := fun a b h1 => by
              cases a <;> cases b
              · exact congrArg Sum.inl (Sum.inl.inj h1)
              · cases h1
              · cases h1
              · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h1)) }
        have hTsub : IsTreedepthDecomposition
            (danglingTreeGraph (h + 1) (fun a : {a : D' // a ≠ d} => att a.1) ⊥) (T'.comap e) := by
          rw [isTreedepthDecomposition_iff]; intro a b hadj
          simp only [ForestOrder.comap_le]
          exact (isTreedepthDecomposition_iff.mp hT') (by cases a <;> cases b <;> exact hadj)
        have hpw_le : ∀ y : BinNode (h + 1) ⊕ {a : D' // a ≠ d},
            pathWeight (T'.comap e) (danglingWeight base (fun a => w' a.1)) y ≤
              pathWeight T' (danglingWeight base w') (e y) := by
          intro y; rw [pathWeight_eq_sum, pathWeight_eq_sum]
          have hsub_anc : ((T'.comap e).closedAncestors y).image e ⊆
              T'.closedAncestors (e y) := by
            intro u hu; rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
            exact ForestOrder.mem_closedAncestors.mpr
              ((ForestOrder.comap_le T' e).mp (ForestOrder.mem_closedAncestors.mp hv))
          have himg : ∑ u ∈ (T'.comap e).closedAncestors y,
              danglingWeight base (fun a => w' a.1) u =
              ∑ u ∈ ((T'.comap e).closedAncestors y).image e, danglingWeight base w' u := by
            rw [Finset.sum_image (fun _ _ _ _ he => e.injective he)]
            refine Finset.sum_congr rfl fun u _ => by cases u <;> rfl
          rw [himg]; exact Finset.sum_le_sum_of_subset hsub_anc
        have hdep_sub : weightedDepth (T'.comap e) (danglingWeight base (fun a => w' a.1)) <
            alphaSum base (h + 1) + 3 := by
          have hle : weightedDepth (T'.comap e) (danglingWeight base (fun a => w' a.1)) ≤
              weightedDepth T' (danglingWeight base w') := by
            rw [weightedDepth_le_iff]; intro y
            exact (hpw_le y).trans (pathWeight_le_weightedDepth _ _ _)
          omega
        have hcard_sub : Fintype.card {a : D' // a ≠ d} = m := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
        obtain ⟨z₀, rfl⟩ : ∃ z₀, e z₀ = z := by
          cases z with
          | inl a => exact ⟨.inl a, rfl⟩
          | inr d' => exact ⟨.inr ⟨d', fun h1 => hzne (congrArg Sum.inr h1)⟩, rfl⟩
        have hz0_leaf : ∀ y, (T'.comap e).le z₀ y → y = z₀ := fun y hy =>
          e.injective (hz_leaf (e y) ((ForestOrder.comap_le T' e).mp hy))
        exact (ihm (fun a => att a.1) (fun a => w' a.1) hcard_sub hTsub hdep_sub z₀ hz0_leaf).trans
          (hpw_le z₀)
      | inl u =>
        have hu_root : u = .root := by
          by_contra hne
          have hnr := danglingTree_delete_nonroot_ge base h att ⊥ w' hne
          have hsub_le : weightedTreedepth
              ((danglingTreeGraph (h + 1) att ⊥).induce {y | y ≠ .inl u})
              (danglingWeight base w' ∘ Subtype.val) ≤
              weightedDepth (T'.comap (Function.Embedding.subtype (· ∈ {y | y ≠ .inl u})))
                (danglingWeight base w' ∘ Subtype.val) :=
            weightedTreedepth_le_of_decomp (IsTreedepthDecomposition.induce _ hT')
          have htot : danglingWeight base w' (.inl u) +
              weightedDepth (T'.comap (Function.Embedding.subtype (· ∈ {y | y ≠ .inl u})))
                (danglingWeight base w' ∘ Subtype.val) ≤
              weightedDepth T' (danglingWeight base w') := by
            set emb := Function.Embedding.subtype (· ∈ {y : BinNode (h + 1) ⊕ D' | y ≠ .inl u})
            obtain ⟨v, -, hvmax⟩ := Finset.exists_max_image Finset.univ
              (pathWeight (T'.comap emb) (danglingWeight base w' ∘ Subtype.val))
              (⟨⟨.inl .root, fun h1 => hne (Sum.inl.inj h1).symm⟩, Finset.mem_univ _⟩)
            have hsup : weightedDepth (T'.comap emb) (danglingWeight base w' ∘ Subtype.val) ≤
                pathWeight (T'.comap emb) (danglingWeight base w' ∘ Subtype.val) v :=
              weightedDepth_le_iff.mpr fun a => hvmax a (Finset.mem_univ a)
            have hpw : danglingWeight base w' (.inl u) +
                pathWeight (T'.comap emb) (danglingWeight base w' ∘ Subtype.val) v ≤
                pathWeight T' (danglingWeight base w') v.1 := by
              rw [pathWeight_eq_sum, pathWeight_eq_sum]
              have hnot : .inl u ∉ ((T'.comap emb).closedAncestors v).image Subtype.val := by
                simp only [Finset.mem_image, not_exists, not_and]; intro a _ ha; exact a.2 ha
              have hsub : insert (.inl u) (((T'.comap emb).closedAncestors v).image Subtype.val) ⊆
                  T'.closedAncestors v.1 := by
                intro a ha
                rcases Finset.mem_insert.mp ha with rfl | ha'
                · exact ForestOrder.mem_closedAncestors.mpr (hrmin v.1 trivial)
                · rcases Finset.mem_image.mp ha' with ⟨b, hb, rfl⟩
                  exact ForestOrder.mem_closedAncestors.mpr
                    ((ForestOrder.comap_le T' emb).mp (ForestOrder.mem_closedAncestors.mp hb))
              calc danglingWeight base w' (.inl u) +
                    ∑ a ∈ (T'.comap emb).closedAncestors v, (danglingWeight base w' ∘ Subtype.val) a
                  = ∑ a ∈ insert (.inl u) (((T'.comap emb).closedAncestors v).image Subtype.val),
                      danglingWeight base w' a := by
                    rw [Finset.sum_insert hnot,
                      Finset.sum_image (fun _ _ _ _ h1 => Subtype.ext h1)]; rfl
                _ ≤ ∑ a ∈ T'.closedAncestors v.1, danglingWeight base w' a :=
                    Finset.sum_le_sum_of_subset hsub
            exact (Nat.add_le_add_left hsup _).trans (hpw.trans (pathWeight_le_weightedDepth _ _ _))
          omega
        subst hu_root
        have hzne : z ≠ .inl .root := by
          intro hzr; subst hzr
          have := hz_leaf (.inl (.left .root)) (hrmin (.inl (.left .root)) trivial)
          cases this
        -- Split `D'` into left-attached `DL` and right-attached `DR`
        let DL := {d : D' // (att d).1 < 2 ^ h}
        let DR := {d : D' // ¬ (att d).1 < 2 ^ h}
        let attL : DL → Fin (2 ^ h) := fun d => ⟨(att d.1).1, d.2⟩
        let attR : DR → Fin (2 ^ h) := fun d =>
          ⟨(att d.1).1 - 2 ^ h, by
            have h2 : (att d.1).1 < 2 ^ h * 2 := by simpa [Nat.pow_succ] using (att d.1).2
            have := d.2; omega⟩
        let eL : BinNode h ⊕ DL ↪ BinNode (h + 1) ⊕ D' :=
          { toFun | .inl a => .inl (.left a) | .inr d => .inr d.1
            inj' := fun a b h1 => by
              cases a <;> cases b
              · exact congrArg Sum.inl (BinNode.left.inj (Sum.inl.inj h1))
              · cases h1
              · cases h1
              · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h1)) }
        let eR : BinNode h ⊕ DR ↪ BinNode (h + 1) ⊕ D' :=
          { toFun | .inl a => .inl (.right a) | .inr d => .inr d.1
            inj' := fun a b h1 => by
              cases a <;> cases b
              · exact congrArg Sum.inl (BinNode.right.inj (Sum.inl.inj h1))
              · cases h1
              · cases h1
              · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h1)) }
        have hLeftCase : ∀ zL : BinNode h ⊕ DL, eL zL = z →
            alphaSum base (h + 1) ≤ pathWeight T' (danglingWeight base w') z := by
          rintro zL rfl
          have hTL : IsTreedepthDecomposition (danglingTreeGraph h attL ⊥) (T'.comap eL) := by
            rw [isTreedepthDecomposition_iff]; intro a b hadj
            simp only [ForestOrder.comap_le]
            refine (isTreedepthDecomposition_iff.mp hT') ?_
            cases a with
            | inl a' =>
              cases b with
              | inl b' => exact hadj
              | inr d =>
                change a' = binLeaf (attL d) at hadj
                change BinNode.left a' = binLeaf (att d.1)
                rw [binLeaf_succ_of_lt d.2]; exact congrArg BinNode.left hadj
            | inr d =>
              cases b with
              | inl b' =>
                change b' = binLeaf (attL d) at hadj
                change BinNode.left b' = binLeaf (att d.1)
                rw [binLeaf_succ_of_lt d.2]; exact congrArg BinNode.left hadj
              | inr _ => exact False.elim hadj
          have hpw_add : ∀ y : BinNode h ⊕ DL,
              base + pathWeight (T'.comap eL) (danglingWeight (base + 3) (fun d => w' d.1)) y ≤
              pathWeight T' (danglingWeight base w') (eL y) := by
            intro y; rw [pathWeight_eq_sum, pathWeight_eq_sum]
            have hnot : .inl .root ∉ ((T'.comap eL).closedAncestors y).image eL := by
              simp only [Finset.mem_image, not_exists, not_and]
              intro a _ ha; cases a <;> cases ha
            have hsub : insert (.inl .root) (((T'.comap eL).closedAncestors y).image eL) ⊆
                T'.closedAncestors (eL y) := by
              intro a ha
              rcases Finset.mem_insert.mp ha with rfl | ha'
              · exact ForestOrder.mem_closedAncestors.mpr (hrmin (eL y) trivial)
              · rcases Finset.mem_image.mp ha' with ⟨b, hb, rfl⟩
                exact ForestOrder.mem_closedAncestors.mpr
                  ((ForestOrder.comap_le T' eL).mp (ForestOrder.mem_closedAncestors.mp hb))
            calc base + ∑ a ∈ (T'.comap eL).closedAncestors y,
                  danglingWeight (base + 3) (fun d => w' d.1) a
                = ∑ a ∈ insert (.inl .root) (((T'.comap eL).closedAncestors y).image eL),
                    danglingWeight base w' a := by
                  rw [Finset.sum_insert hnot, Finset.sum_image (fun _ _ _ _ h1 => eL.injective h1)]
                  simp only [danglingWeight_inl, binWeight_root]
                  congr 1; refine Finset.sum_congr rfl fun a _ => by
                    cases a with | inl x => exact (binWeight_left base x).symm | inr _ => rfl
              _ ≤ ∑ a ∈ T'.closedAncestors (eL y), danglingWeight base w' a :=
                  Finset.sum_le_sum_of_subset hsub
          have hdepL : weightedDepth (T'.comap eL) (danglingWeight (base + 3) (fun d => w' d.1)) <
              alphaSum (base + 3) h + 3 := by
            obtain ⟨y, -, hymax⟩ := Finset.exists_max_image Finset.univ
              (pathWeight (T'.comap eL) (danglingWeight (base + 3) (fun d => w' d.1)))
              (⟨.inl .root, Finset.mem_univ _⟩)
            have hsup : weightedDepth (T'.comap eL) (danglingWeight (base + 3) (fun d => w' d.1)) ≤
                pathWeight (T'.comap eL) (danglingWeight (base + 3) (fun d => w' d.1)) y :=
              weightedDepth_le_iff.mpr fun a => hymax a (Finset.mem_univ a)
            have hle := (Nat.add_le_add_left hsup base).trans
              ((hpw_add y).trans (pathWeight_le_weightedDepth _ _ _))
            rw [alphaSum_succ] at hdep'; omega
          have hleafL : ∀ y, (T'.comap eL).le zL y → y = zL := fun y hy =>
            eL.injective (hz_leaf (eL y) ((ForestOrder.comap_le T' eL).mp hy))
          have hih := ih (base + 3) attL (fun d => w' d.1) hTL hdepL zL hleafL
          rw [alphaSum_succ]
          exact (Nat.add_le_add_left hih base).trans (hpw_add zL)
        have hRightCase : ∀ zR : BinNode h ⊕ DR, eR zR = z →
            alphaSum base (h + 1) ≤ pathWeight T' (danglingWeight base w') z := by
          rintro zR rfl
          have hTR : IsTreedepthDecomposition (danglingTreeGraph h attR ⊥) (T'.comap eR) := by
            rw [isTreedepthDecomposition_iff]; intro a b hadj
            simp only [ForestOrder.comap_le]
            refine (isTreedepthDecomposition_iff.mp hT') ?_
            cases a with
            | inl a' =>
              cases b with
              | inl b' => exact hadj
              | inr d =>
                change a' = binLeaf (attR d) at hadj
                change BinNode.right a' = binLeaf (att d.1)
                rw [binLeaf_succ_of_not_lt d.2]; exact congrArg BinNode.right hadj
            | inr d =>
              cases b with
              | inl b' =>
                change b' = binLeaf (attR d) at hadj
                change BinNode.right b' = binLeaf (att d.1)
                rw [binLeaf_succ_of_not_lt d.2]; exact congrArg BinNode.right hadj
              | inr _ => exact False.elim hadj
          have hpw_add : ∀ y : BinNode h ⊕ DR,
              base + pathWeight (T'.comap eR) (danglingWeight (base + 3) (fun d => w' d.1)) y ≤
              pathWeight T' (danglingWeight base w') (eR y) := by
            intro y; rw [pathWeight_eq_sum, pathWeight_eq_sum]
            have hnot : .inl .root ∉ ((T'.comap eR).closedAncestors y).image eR := by
              simp only [Finset.mem_image, not_exists, not_and]
              intro a _ ha; cases a <;> cases ha
            have hsub : insert (.inl .root) (((T'.comap eR).closedAncestors y).image eR) ⊆
                T'.closedAncestors (eR y) := by
              intro a ha
              rcases Finset.mem_insert.mp ha with rfl | ha'
              · exact ForestOrder.mem_closedAncestors.mpr (hrmin (eR y) trivial)
              · rcases Finset.mem_image.mp ha' with ⟨b, hb, rfl⟩
                exact ForestOrder.mem_closedAncestors.mpr
                  ((ForestOrder.comap_le T' eR).mp (ForestOrder.mem_closedAncestors.mp hb))
            calc base + ∑ a ∈ (T'.comap eR).closedAncestors y,
                  danglingWeight (base + 3) (fun d => w' d.1) a
                = ∑ a ∈ insert (.inl .root) (((T'.comap eR).closedAncestors y).image eR),
                    danglingWeight base w' a := by
                  rw [Finset.sum_insert hnot, Finset.sum_image (fun _ _ _ _ h1 => eR.injective h1)]
                  simp only [danglingWeight_inl, binWeight_root]
                  congr 1; refine Finset.sum_congr rfl fun a _ => by
                    cases a with | inl x => exact (binWeight_right base x).symm | inr _ => rfl
              _ ≤ ∑ a ∈ T'.closedAncestors (eR y), danglingWeight base w' a :=
                  Finset.sum_le_sum_of_subset hsub
          have hdepR : weightedDepth (T'.comap eR) (danglingWeight (base + 3) (fun d => w' d.1)) <
              alphaSum (base + 3) h + 3 := by
            obtain ⟨y, -, hymax⟩ := Finset.exists_max_image Finset.univ
              (pathWeight (T'.comap eR) (danglingWeight (base + 3) (fun d => w' d.1)))
              (⟨.inl .root, Finset.mem_univ _⟩)
            have hsup : weightedDepth (T'.comap eR) (danglingWeight (base + 3) (fun d => w' d.1)) ≤
                pathWeight (T'.comap eR) (danglingWeight (base + 3) (fun d => w' d.1)) y :=
              weightedDepth_le_iff.mpr fun a => hymax a (Finset.mem_univ a)
            have hle := (Nat.add_le_add_left hsup base).trans
              ((hpw_add y).trans (pathWeight_le_weightedDepth _ _ _))
            rw [alphaSum_succ] at hdep'; omega
          have hleafR : ∀ y, (T'.comap eR).le zR y → y = zR := fun y hy =>
            eR.injective (hz_leaf (eR y) ((ForestOrder.comap_le T' eR).mp hy))
          have hih := ih (base + 3) attR (fun d => w' d.1) hTR hdepR zR hleafR
          rw [alphaSum_succ]
          exact (Nat.add_le_add_left hih base).trans (hpw_add zR)
        cases z with
        | inl zv =>
          cases zv with
          | root => exact False.elim (hzne rfl)
          | left zv' => exact hLeftCase (.inl zv') rfl
          | right zv' => exact hRightCase (.inl zv') rfl
        | inr d =>
          by_cases hdL : (att d).1 < 2 ^ h
          · exact hLeftCase (.inr ⟨d, hdL⟩) rfl
          · exact hRightCase (.inr ⟨d, hdL⟩) rfl

/-! ### Section 3 reduction graph `degGadgetGraph` and degree bound `≤ 10` -/

/-- Root weight `β = 3 * 2^d + k + 3` (`main.tex:739`). -/
@[expose] def degBeta (d k : ℕ) : ℕ :=
  3 * 2 ^ d + k + 3

theorem degBeta_eq (d k : ℕ) : degBeta d k = 3 * 2 ^ d + k + 3 := rfl

/-- Root-to-leaf path weight `α = ∑_{i=0}^{d} (β + 3i)` in each `T_j` (`main.tex:740`). -/
@[expose] def degAlpha (d k : ℕ) : ℕ :=
  alphaSum (degBeta d k) d

theorem degAlpha_eq (d k : ℕ) : degAlpha d k = alphaSum (degBeta d k) d := rfl

/-- Target weighted treedepth `k' = 3 * 2^d + k + α + 2` (`main.tex:740`). -/
@[expose] def degTarget (d k : ℕ) : ℕ :=
  3 * 2 ^ d + k + degAlpha d k + 2

theorem degTarget_eq (d k : ℕ) : degTarget d k = 3 * 2 ^ d + k + degAlpha d k + 2 := rfl

/-- Vertices of the Section 3 reduced graph `G'` for a graph `G` on `Fin (2 ^ d)`
(`main.tex:733-738`): two copies `v_1, v_2`, three middle vertices `v_{g_1}, v_{g_2}, v_{g_3}`,
and three complete binary trees `T_1, T_2, T_3` of height `d` (indexed by `j : Fin 3`). -/
inductive DegGadgetVertex (d : ℕ) where
  | copy1 (v : Fin (2 ^ d))
  | copy2 (v : Fin (2 ^ d))
  | mid (j : Fin 3) (v : Fin (2 ^ d))
  | tree (j : Fin 3) (u : BinNode d)
  deriving DecidableEq

/-- Equivalence packaging `DegGadgetVertex d` as a finite sum. -/
def degGadgetVertexEquiv (d : ℕ) :
    DegGadgetVertex d ≃
      Fin (2 ^ d) ⊕ Fin (2 ^ d) ⊕ (Fin 3 × Fin (2 ^ d)) ⊕ (Fin 3 × BinNode d) where
  toFun
    | .copy1 v => Sum.inl v
    | .copy2 v => Sum.inr (Sum.inl v)
    | .mid j v => Sum.inr (Sum.inr (Sum.inl (j, v)))
    | .tree j u => Sum.inr (Sum.inr (Sum.inr (j, u)))
  invFun
    | Sum.inl v => .copy1 v
    | Sum.inr (Sum.inl v) => .copy2 v
    | Sum.inr (Sum.inr (Sum.inl (j, v))) => .mid j v
    | Sum.inr (Sum.inr (Sum.inr (j, u))) => .tree j u
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with v | v | ⟨j, v⟩ | ⟨j, u⟩ <;> rfl

instance instFintypeDegGadgetVertex (d : ℕ) : Fintype (DegGadgetVertex d) :=
  Fintype.ofEquiv _ (degGadgetVertexEquiv d).symm

theorem card_degGadgetVertex (d : ℕ) :
    Fintype.card (DegGadgetVertex d) = 11 * 2 ^ d - 3 := by
  have heq := Fintype.card_congr (degGadgetVertexEquiv d)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_binNode] at heq
  have hpos : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  rw [Nat.pow_succ] at heq
  omega

/-- Vertex weights of `G'` (`main.tex:734-739`). -/
@[expose] def degGadgetWeight (d k : ℕ) : DegGadgetVertex d → ℕ
  | .copy1 _ => 2
  | .copy2 _ => 2
  | .mid _ _ => 1
  | .tree _ u => binWeight (degBeta d k) u

theorem degGadgetWeight_copy1 (d k : ℕ) (v : Fin (2 ^ d)) :
    degGadgetWeight d k (.copy1 v) = 2 := rfl

theorem degGadgetWeight_copy2 (d k : ℕ) (v : Fin (2 ^ d)) :
    degGadgetWeight d k (.copy2 v) = 2 := rfl

theorem degGadgetWeight_mid (d k : ℕ) (j : Fin 3) (v : Fin (2 ^ d)) :
    degGadgetWeight d k (.mid j v) = 1 := rfl

theorem degGadgetWeight_tree (d k : ℕ) (j : Fin 3) (u : BinNode d) :
    degGadgetWeight d k (.tree j u) = binWeight (degBeta d k) u := rfl

theorem degGadgetWeight_pos (d k : ℕ) (x : DegGadgetVertex d) :
    0 < degGadgetWeight d k x := by
  cases x with
  | copy1 _ | copy2 _ | mid _ _ => simp [degGadgetWeight]
  | tree _ u => rw [degGadgetWeight_tree, binWeight_apply, degBeta_eq]; omega

/-- The Section 3 reduced graph `G'` (`main.tex:733-738`). -/
@[expose] def degGadgetGraph {d : ℕ} (G : SimpleGraph (Fin (2 ^ d))) :
    SimpleGraph (DegGadgetVertex d) where
  Adj x y :=
    match x, y with
    | .copy1 u, .copy1 v => G.Adj u v
    | .copy2 u, .copy2 v => G.Adj u v
    | .copy1 u, .copy2 v => G.Adj u v
    | .copy2 u, .copy1 v => G.Adj u v
    | .copy1 u, .mid _ v => u = v
    | .mid _ u, .copy1 v => u = v
    | .copy2 u, .mid _ v => u = v
    | .mid _ u, .copy2 v => u = v
    | .copy1 u, .tree j w => j = 0 ∧ w = binLeaf u
    | .tree j w, .copy1 u => j = 0 ∧ w = binLeaf u
    | .copy2 u, .tree j w => j = 1 ∧ w = binLeaf u
    | .tree j w, .copy2 u => j = 1 ∧ w = binLeaf u
    | .mid j u, .tree j' w => j = j' ∧ w = binLeaf u
    | .tree j' w, .mid j u => j = j' ∧ w = binLeaf u
    | .tree j w₁, .tree j' w₂ => j = j' ∧ (binTreeGraph d).Adj w₁ w₂
    | _, _ => False
  symm := ⟨fun x y h => by
    cases x <;> cases y
    all_goals try exact False.elim h
    all_goals try exact SimpleGraph.Adj.symm h
    all_goals try exact h.symm
    all_goals try exact h
    · exact ⟨h.1.symm, SimpleGraph.Adj.symm h.2⟩⟩
  loopless := ⟨fun x h => by
    cases x with
    | copy1 u | copy2 u => exact G.ne_of_adj h rfl
    | mid _ _ => exact h
    | tree _ u => exact (binTreeGraph d).ne_of_adj h.2 rfl⟩

instance instDecidableRelDegGadgetGraphAdj {d : ℕ} (G : SimpleGraph (Fin (2 ^ d)))
    [DecidableRel G.Adj] : DecidableRel (degGadgetGraph G).Adj := by
  intro x y
  cases x <;> cases y
  all_goals first
    | exact isFalse id
    | exact inferInstanceAs (Decidable (G.Adj _ _))
    | exact inferInstanceAs (Decidable (_ = _))
    | exact inferInstanceAs (Decidable (_ = _ ∧ _ = _))
    | exact inferInstanceAs (Decidable (_ = _ ∧ (binTreeGraph d).Adj _ _))

theorem degGadgetGraph_adj_copy1_copy1 {d : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {u v : Fin (2 ^ d)} : (degGadgetGraph G).Adj (.copy1 u) (.copy1 v) ↔ G.Adj u v := Iff.rfl

theorem degGadgetGraph_adj_copy2_copy2 {d : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {u v : Fin (2 ^ d)} : (degGadgetGraph G).Adj (.copy2 u) (.copy2 v) ↔ G.Adj u v := Iff.rfl

theorem degGadgetGraph_adj_copy1_copy2 {d : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {u v : Fin (2 ^ d)} : (degGadgetGraph G).Adj (.copy1 u) (.copy2 v) ↔ G.Adj u v := Iff.rfl

theorem degGadgetGraph_adj_copy2_copy1 {d : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {u v : Fin (2 ^ d)} : (degGadgetGraph G).Adj (.copy2 u) (.copy1 v) ↔ G.Adj u v := Iff.rfl

theorem degGadgetGraph_adj_copy1_mid {d : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {u v : Fin (2 ^ d)} {j : Fin 3} :
    (degGadgetGraph G).Adj (.copy1 u) (.mid j v) ↔ u = v := Iff.rfl

theorem degGadgetGraph_adj_mid_copy1 {d : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {u v : Fin (2 ^ d)} {j : Fin 3} :
    (degGadgetGraph G).Adj (.mid j u) (.copy1 v) ↔ u = v := Iff.rfl

theorem degGadgetGraph_adj_copy2_mid {d : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {u v : Fin (2 ^ d)} {j : Fin 3} :
    (degGadgetGraph G).Adj (.copy2 u) (.mid j v) ↔ u = v := Iff.rfl

theorem degGadgetGraph_adj_mid_copy2 {d : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {u v : Fin (2 ^ d)} {j : Fin 3} :
    (degGadgetGraph G).Adj (.mid j u) (.copy2 v) ↔ u = v := Iff.rfl

theorem degGadgetGraph_adj_mid_mid {d : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {j j' : Fin 3} {u v : Fin (2 ^ d)} :
    (degGadgetGraph G).Adj (.mid j u) (.mid j' v) ↔ False := Iff.rfl

theorem degGadgetGraph_adj_copy1_tree {d : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {u : Fin (2 ^ d)} {j : Fin 3} {w : BinNode d} :
    (degGadgetGraph G).Adj (.copy1 u) (.tree j w) ↔ j = 0 ∧ w = binLeaf u := Iff.rfl

theorem degGadgetGraph_adj_tree_copy1 {d : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {j : Fin 3} {w : BinNode d} {u : Fin (2 ^ d)} :
    (degGadgetGraph G).Adj (.tree j w) (.copy1 u) ↔ j = 0 ∧ w = binLeaf u := Iff.rfl

theorem degGadgetGraph_adj_copy2_tree {d : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {u : Fin (2 ^ d)} {j : Fin 3} {w : BinNode d} :
    (degGadgetGraph G).Adj (.copy2 u) (.tree j w) ↔ j = 1 ∧ w = binLeaf u := Iff.rfl

theorem degGadgetGraph_adj_tree_copy2 {d : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {j : Fin 3} {w : BinNode d} {u : Fin (2 ^ d)} :
    (degGadgetGraph G).Adj (.tree j w) (.copy2 u) ↔ j = 1 ∧ w = binLeaf u := Iff.rfl

theorem degGadgetGraph_adj_mid_tree {d : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {j j' : Fin 3} {u : Fin (2 ^ d)} {w : BinNode d} :
    (degGadgetGraph G).Adj (.mid j u) (.tree j' w) ↔ j = j' ∧ w = binLeaf u := Iff.rfl

theorem degGadgetGraph_adj_tree_mid {d : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {j j' : Fin 3} {w : BinNode d} {u : Fin (2 ^ d)} :
    (degGadgetGraph G).Adj (.tree j' w) (.mid j u) ↔ j = j' ∧ w = binLeaf u := Iff.rfl

theorem degGadgetGraph_adj_tree_tree {d : ℕ} {G : SimpleGraph (Fin (2 ^ d))}
    {j j' : Fin 3} {w₁ w₂ : BinNode d} :
    (degGadgetGraph G).Adj (.tree j w₁) (.tree j' w₂) ↔
      j = j' ∧ (binTreeGraph d).Adj w₁ w₂ := Iff.rfl

/-- Helper: every vertex in `binTreeGraph h` has degree `≤ 2` if it is `.root`, `≤ 3` in general,
and `≤ 1` if it is a leaf (when `h ≥ 1`, `0` when `h = 0`). -/
private theorem binTreeGraph_degree_le :
    ∀ (h : ℕ) (u : BinNode h) [DecidableRel (binTreeGraph h).Adj],
      (binTreeGraph h).degree u ≤ if binDepth u = h then 1 else 3 := by
  intro h
  induction h with
  | zero =>
    intro u _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    cases u
    have : (binTreeGraph 0).neighborFinset .root = ∅ := by
      ext x; cases x; simp
    rw [this, Finset.card_empty, binDepth_root]; simp
  | succ h ih =>
    intro u _
    classical
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    cases u with
    | root =>
      have hsub : (binTreeGraph (h + 1)).neighborFinset .root ⊆ {.left .root, .right .root} := by
        intro x hx
        rw [SimpleGraph.mem_neighborFinset] at hx
        cases x with
        | root => exact False.elim hx
        | left a => cases a with | root => simp | left _ | right _ => cases hx
        | right a => cases a with | root => simp | left _ | right _ => cases hx
      have hne : binDepth (BinNode.root : BinNode (h + 1)) ≠ h + 1 := by
        rw [binDepth_root]; omega
      simp only [hne, ↓reduceIte]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by decide : 2 ≤ 3))
    | left u' =>
      have hsub : (binTreeGraph (h + 1)).neighborFinset (.left u') ⊆
          (if u' = .root then {.root} else ∅) ∪
            ((binTreeGraph h).neighborFinset u').image BinNode.left := by
        intro x hx
        rw [SimpleGraph.mem_neighborFinset] at hx
        cases x with
        | root =>
          cases u' with
          | root => simp
          | left _ | right _ => cases hx
        | left x' =>
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨x', ((binTreeGraph h).mem_neighborFinset _ _).mpr hx, rfl⟩)
        | right _ => exact False.elim hx
      have hih := ih u'
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hih
      have hdepth_iff : binDepth (.left u') = h + 1 ↔ binDepth u' = h := by
        rw [binDepth_left]; omega
      cases u' with
      | root =>
        have hcard : ((binTreeGraph (h + 1)).neighborFinset (.left .root)).card ≤
            1 + ((binTreeGraph h).neighborFinset .root).card := by
          refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
          simp [Finset.card_image_of_injective _ (fun _ _ he => BinNode.left.inj he)]
        cases h with
        | zero =>
          have h0 : ((binTreeGraph 0).neighborFinset .root).card = 0 := by
            have : (binTreeGraph 0).neighborFinset .root = ∅ := by
              ext x; cases x; simp
            rw [this]; rfl
          rw [h0] at hcard
          rw [binDepth_left, binDepth_root]
          simp only [↓reduceIte]; omega
        | succ h' =>
          have hsub0 : (binTreeGraph (h' + 1)).neighborFinset .root ⊆
              {.left .root, .right .root} := by
            intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
            cases x with
            | root => exact False.elim hx
            | left a => cases a with | root => simp | left _ | right _ => cases hx
            | right a => cases a with | root => simp | left _ | right _ => cases hx
          have hle2 : ((binTreeGraph (h' + 1)).neighborFinset .root).card ≤ 2 :=
            (Finset.card_le_card hsub0).trans Finset.card_le_two
          have hne : binDepth (BinNode.left (.root : BinNode (h' + 1))) ≠ h' + 2 := by
            rw [binDepth_left, binDepth_root]; omega
          simp only [hne, ↓reduceIte]; omega
      | left a =>
        have hsub' : (binTreeGraph _).neighborFinset (.left (.left a)) ⊆
            ((binTreeGraph _).neighborFinset (.left a)).image BinNode.left := by
          simpa using hsub
        have hle := (Finset.card_le_card hsub').trans
          (le_of_eq (Finset.card_image_of_injective _ (fun _ _ he => BinNode.left.inj he)))
        simpa [hdepth_iff] using hle.trans hih
      | right a =>
        have hsub' : (binTreeGraph _).neighborFinset (.left (.right a)) ⊆
            ((binTreeGraph _).neighborFinset (.right a)).image BinNode.left := by
          simpa using hsub
        have hle := (Finset.card_le_card hsub').trans
          (le_of_eq (Finset.card_image_of_injective _ (fun _ _ he => BinNode.left.inj he)))
        simpa [hdepth_iff] using hle.trans hih
    | right u' =>
      have hsub : (binTreeGraph (h + 1)).neighborFinset (.right u') ⊆
          (if u' = .root then {.root} else ∅) ∪
            ((binTreeGraph h).neighborFinset u').image BinNode.right := by
        intro x hx
        rw [SimpleGraph.mem_neighborFinset] at hx
        cases x with
        | root =>
          cases u' with
          | root => simp
          | left _ | right _ => cases hx
        | left _ => exact False.elim hx
        | right x' =>
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨x', ((binTreeGraph h).mem_neighborFinset _ _).mpr hx, rfl⟩)
      have hih := ih u'
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hih
      have hdepth_iff : binDepth (.right u') = h + 1 ↔ binDepth u' = h := by
        rw [binDepth_right]; omega
      cases u' with
      | root =>
        have hcard : ((binTreeGraph (h + 1)).neighborFinset (.right .root)).card ≤
            1 + ((binTreeGraph h).neighborFinset .root).card := by
          refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
          simp [Finset.card_image_of_injective _ (fun _ _ he => BinNode.right.inj he)]
        cases h with
        | zero =>
          have h0 : ((binTreeGraph 0).neighborFinset .root).card = 0 := by
            have : (binTreeGraph 0).neighborFinset .root = ∅ := by
              ext x; cases x; simp
            rw [this]; rfl
          rw [h0] at hcard
          rw [binDepth_right, binDepth_root]
          simp only [↓reduceIte]; omega
        | succ h' =>
          have hsub0 : (binTreeGraph (h' + 1)).neighborFinset .root ⊆
              {.left .root, .right .root} := by
            intro x hx; rw [SimpleGraph.mem_neighborFinset] at hx
            cases x with
            | root => exact False.elim hx
            | left a => cases a with | root => simp | left _ | right _ => cases hx
            | right a => cases a with | root => simp | left _ | right _ => cases hx
          have hle2 : ((binTreeGraph (h' + 1)).neighborFinset .root).card ≤ 2 :=
            (Finset.card_le_card hsub0).trans Finset.card_le_two
          have hne : binDepth (BinNode.right (.root : BinNode (h' + 1))) ≠ h' + 2 := by
            rw [binDepth_right, binDepth_root]; omega
          simp only [hne, ↓reduceIte]; omega
      | left a =>
        have hsub' : (binTreeGraph _).neighborFinset (.right (.left a)) ⊆
            ((binTreeGraph _).neighborFinset (.left a)).image BinNode.right := by
          simpa using hsub
        have hle := (Finset.card_le_card hsub').trans
          (le_of_eq (Finset.card_image_of_injective _ (fun _ _ he => BinNode.right.inj he)))
        simpa [hdepth_iff] using hle.trans hih
      | right a =>
        have hsub' : (binTreeGraph _).neighborFinset (.right (.right a)) ⊆
            ((binTreeGraph _).neighborFinset (.right a)).image BinNode.right := by
          simpa using hsub
        have hle := (Finset.card_le_card hsub').trans
          (le_of_eq (Finset.card_image_of_injective _ (fun _ _ he => BinNode.right.inj he)))
        simpa [hdepth_iff] using hle.trans hih

/-- **Maximum degree bound (`main.tex:820-821`)**: if `G` has maximum degree at most `3`, then
`degGadgetGraph G` has maximum degree at most `10`. -/
theorem degGadgetGraph_maxDegree_le_ten {d : ℕ} (G : SimpleGraph (Fin (2 ^ d)))
    [DecidableRel G.Adj] [DecidableRel (degGadgetGraph G).Adj]
    (hdeg : G.maxDegree ≤ 3) : (degGadgetGraph G).maxDegree ≤ 10 := by
  classical
  refine (degGadgetGraph G).maxDegree_le_of_forall_degree_le 10 fun x => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases x with
  | copy1 v =>
    have hdv : (G.neighborFinset v).card ≤ 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact (G.degree_le_maxDegree v).trans hdeg
    have hsub : (degGadgetGraph G).neighborFinset (.copy1 v) ⊆
        (G.neighborFinset v).image DegGadgetVertex.copy1 ∪
        (G.neighborFinset v).image DegGadgetVertex.copy2 ∪
        {.mid 0 v, .mid 1 v, .mid 2 v, .tree 0 (binLeaf v)} := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      cases y with
      | copy1 u =>
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨u, (G.mem_neighborFinset _ _).mpr hy, rfl⟩))
      | copy2 u =>
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨u, (G.mem_neighborFinset _ _).mpr hy, rfl⟩))
      | mid j u =>
        change v = u at hy; subst hy
        fin_cases j <;> simp
      | tree j w =>
        rcases hy with ⟨rfl, rfl⟩; simp
    have hc1 := Finset.card_union_le
      ((G.neighborFinset v).image DegGadgetVertex.copy1 ∪
        (G.neighborFinset v).image DegGadgetVertex.copy2)
      {.mid 0 v, .mid 1 v, .mid 2 v, .tree 0 (binLeaf v)}
    have hc2 := Finset.card_union_le
      ((G.neighborFinset v).image DegGadgetVertex.copy1)
      ((G.neighborFinset v).image DegGadgetVertex.copy2)
    have hi1 : ((G.neighborFinset v).image DegGadgetVertex.copy1).card ≤ 3 :=
      Finset.card_image_le.trans hdv
    have hi2 : ((G.neighborFinset v).image DegGadgetVertex.copy2).card ≤ 3 :=
      Finset.card_image_le.trans hdv
    have hi3 : ({DegGadgetVertex.mid 0 v, .mid 1 v, .mid 2 v,
        .tree 0 (binLeaf v)} : Finset (DegGadgetVertex d)).card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1)
    exact (Finset.card_le_card hsub).trans (hc1.trans (by omega))
  | copy2 v =>
    have hdv : (G.neighborFinset v).card ≤ 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact (G.degree_le_maxDegree v).trans hdeg
    have hsub : (degGadgetGraph G).neighborFinset (.copy2 v) ⊆
        (G.neighborFinset v).image DegGadgetVertex.copy1 ∪
        (G.neighborFinset v).image DegGadgetVertex.copy2 ∪
        {.mid 0 v, .mid 1 v, .mid 2 v, .tree 1 (binLeaf v)} := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      cases y with
      | copy1 u =>
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨u, (G.mem_neighborFinset _ _).mpr hy, rfl⟩))
      | copy2 u =>
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨u, (G.mem_neighborFinset _ _).mpr hy, rfl⟩))
      | mid j u =>
        change v = u at hy; subst hy
        fin_cases j <;> simp
      | tree j w =>
        rcases hy with ⟨rfl, rfl⟩; simp
    have hc1 := Finset.card_union_le
      ((G.neighborFinset v).image DegGadgetVertex.copy1 ∪
        (G.neighborFinset v).image DegGadgetVertex.copy2)
      {.mid 0 v, .mid 1 v, .mid 2 v, .tree 1 (binLeaf v)}
    have hc2 := Finset.card_union_le
      ((G.neighborFinset v).image DegGadgetVertex.copy1)
      ((G.neighborFinset v).image DegGadgetVertex.copy2)
    have hi1 : ((G.neighborFinset v).image DegGadgetVertex.copy1).card ≤ 3 :=
      Finset.card_image_le.trans hdv
    have hi2 : ((G.neighborFinset v).image DegGadgetVertex.copy2).card ≤ 3 :=
      Finset.card_image_le.trans hdv
    have hi3 : ({DegGadgetVertex.mid 0 v, .mid 1 v, .mid 2 v,
        .tree 1 (binLeaf v)} : Finset (DegGadgetVertex d)).card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1)
    exact (Finset.card_le_card hsub).trans (hc1.trans (by omega))
  | mid j v =>
    have hsub : (degGadgetGraph G).neighborFinset (.mid j v) ⊆
        {.copy1 v, .copy2 v, .tree j (binLeaf v)} := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      cases y with
      | copy1 u => change v = u at hy; subst hy; simp
      | copy2 u => change v = u at hy; subst hy; simp
      | mid _ _ => exact False.elim hy
      | tree j' w => rcases hy with ⟨rfl, rfl⟩; simp
    have hi : ({DegGadgetVertex.copy1 v, .copy2 v,
        .tree j (binLeaf v)} : Finset (DegGadgetVertex d)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
    exact (Finset.card_le_card hsub).trans (hi.trans (by decide))
  | tree j u =>
    have hdt := binTreeGraph_degree_le d u
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdt
    by_cases hleaf : ∃ v : Fin (2 ^ d), binLeaf v = u
    · obtain ⟨v, rfl⟩ := hleaf
      have hdep : binDepth (binLeaf v) = d := binDepth_binLeaf v
      simp only [hdep, ↓reduceIte] at hdt
      have hsub : (degGadgetGraph G).neighborFinset (.tree j (binLeaf v)) ⊆
          ((binTreeGraph d).neighborFinset (binLeaf v)).image (DegGadgetVertex.tree j) ∪
          {.copy1 v, .copy2 v, .mid j v} := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        cases y with
        | copy1 v' =>
          have hv : v' = v := binLeaf_injective hy.2.symm
          subst hv; simp
        | copy2 v' =>
          have hv : v' = v := binLeaf_injective hy.2.symm
          subst hv; simp
        | mid j' v' =>
          rcases hy with ⟨rfl, h2⟩
          have hv : v' = v := binLeaf_injective h2.symm
          subst hv; simp
        | tree j' w =>
          rcases hy with ⟨rfl, hadj⟩
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨w, ((binTreeGraph d).mem_neighborFinset _ _).mpr hadj, rfl⟩)
      have hc := Finset.card_union_le
        (((binTreeGraph d).neighborFinset (binLeaf v)).image (DegGadgetVertex.tree j))
        {.copy1 v, .copy2 v, .mid j v}
      have hi1 : (((binTreeGraph d).neighborFinset (binLeaf v)).image
          (DegGadgetVertex.tree j)).card ≤ 1 := Finset.card_image_le.trans hdt
      have hi2 : ({DegGadgetVertex.copy1 v, .copy2 v,
          .mid j v} : Finset (DegGadgetVertex d)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
      exact (Finset.card_le_card hsub).trans (hc.trans (by omega))
    · push Not at hleaf
      have hsub : (degGadgetGraph G).neighborFinset (.tree j u) ⊆
          ((binTreeGraph d).neighborFinset u).image (DegGadgetVertex.tree j) := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        cases y with
        | copy1 v' => exact False.elim (hleaf v' hy.2.symm)
        | copy2 v' => exact False.elim (hleaf v' hy.2.symm)
        | mid _ v' => exact False.elim (hleaf v' hy.2.symm)
        | tree j' w =>
          rcases hy with ⟨rfl, hadj⟩
          exact Finset.mem_image.mpr ⟨w, ((binTreeGraph d).mem_neighborFinset _ _).mpr hadj, rfl⟩
      have hle3 : ((binTreeGraph d).neighborFinset u).card ≤ 3 := by
        split_ifs at hdt <;> omega
      exact (Finset.card_le_card hsub).trans ((Finset.card_image_le.trans hle3).trans (by decide))

end Papers.arxiv_2510_18584
