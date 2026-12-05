module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Cipriani, Ekaterina Fokina,
   Matthew Harrison-Trainor, Liling Ko, Dino Rossegger, "Dichotomy results for classes of
   countable graphs", arXiv:2512.09832 (v2), https://arxiv.org/abs/2512.09832. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09832.DecompositionTree
public import Papers.arxiv_2512_09832.ComputableFunctors
public import Mathlib.Data.Nat.Nth

/-!
# Model-Theoretic Bi-Interpretation of Cographs and Cotrees, and Non-Universality of Cographs

This module formalizes **Theorem 4.10** (`theorem:cotreescographsBBF`) and **Theorem 4.11**
(`theorem:cotreesnotuniversal`) of arXiv:2512.09832:

1. **Borel measurability of finitary first-order truth** (`measurableSet_realize_boundedFormula`)
   and **Borel `Nat.nth` enumeration** (`measurable_nthSat`).
2. **Cotree relational language (`Language.cotree`) and `CotreeClass`**: the Borel
   isomorphism-invariant class of densely labeled ramified meet-trees on `ℕ`.
3. **Theorem 4.10 (`theorem:cotreescographsBBF`)**:
   - Explicit uniform finitary first-order bi-interpretation formulas between cographs and their
     decomposition trees (`treeEquivFormula`, `treeLeFormula`, `treeLab0Formula`,
     `treeLab1Formula`, `treeLab2Formula`, `graphDomFormula`, `graphAdjFormula`, plus both
     composite isomorphism defining formulas), proved correct on every cograph and every cotree.
   - Explicit Borel pseudo-inverse functors establishing **BBF-equivalence** between
     `FreeClass (pathGraph 4)` and `CotreeClass` (`bbfReducible_free_pathGraph_four_cotreeClass`
     and `bbfReducible_cotreeClass_free_pathGraph_four`).
4. **Theorem 4.11 (`theorem:cotreesnotuniversal`)**:
   - Concrete countable directed graph `Z3Digraph` whose automorphism group is `≃* Multiplicative
     (ZMod 3)`, combined with `BBFReducible.exists_autGroup_iso` and
     `not_autGroup_iso_zmod3_of_isCograph` to prove `not_onTopBBF_free_pathGraph_four` and
     `not_onTopCBF_free_pathGraph_four`.
-/

public section

open FirstOrder FirstOrder.Language MeasureTheory SimpleGraph TauCeti
open TauCeti.RelationalConfiguration
open scoped Pointwise

namespace Papers.arxiv_2512_09832

/-! ### 1. Borel measurability of finitary FO truth and `Nat.nth` enumeration -/

section BorelFO

/-- Every term in a relational language is a variable, so its realization is independent of the
structure on `ℕ`. -/
theorem term_realize_relational {L : Language.{0, 0}} [L.IsRelational] {α : Type*}
    (t : L.Term α) (v : α → ℕ) :
    ∃ a : ℕ, ∀ (S : L.Structure ℕ), @Term.realize L ℕ S α v t = a := by
  cases t with
  | var x => exact ⟨v x, fun _ => rfl⟩
  | func f _ => exact (IsEmpty.false f).elim

/-- For any relational language `L` and any finitary first-order `BoundedFormula`, the set of
configurations on `ℕ` satisfying the formula at a fixed assignment is Borel measurable. -/
theorem measurableSet_realize_boundedFormula {L : Language.{0, 0}} [L.IsRelational] {α : Type*} :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n) (v : α → ℕ) (xs : Fin n → ℕ),
      MeasurableSet {c : RelationalConfiguration L ℕ |
        @BoundedFormula.Realize L ℕ c.toStructure α n φ v xs}
  | _, .falsum, _, _ => by
    exact MeasurableSet.empty
  | _, .equal t₁ t₂, v, xs => by
    obtain ⟨a₁, ha₁⟩ := term_realize_relational t₁ (Sum.elim v xs)
    obtain ⟨a₂, ha₂⟩ := term_realize_relational t₂ (Sum.elim v xs)
    have hEq : {c : RelationalConfiguration L ℕ |
        @BoundedFormula.Realize L ℕ c.toStructure _ _ (.equal t₁ t₂) v xs} =
        {c : RelationalConfiguration L ℕ | a₁ = a₂} := by
      ext c
      change (@Term.realize L ℕ c.toStructure _ (Sum.elim v xs) t₁ =
        @Term.realize L ℕ c.toStructure _ (Sum.elim v xs) t₂) ↔ a₁ = a₂
      rw [ha₁ c.toStructure, ha₂ c.toStructure]
    rw [hEq]
    by_cases h : a₁ = a₂
    · simp [h]
    · simp [h]
  | _, .rel R ts, v, xs => by
    have hts : ∀ i, ∃ a : ℕ, ∀ (S : L.Structure ℕ),
        @Term.realize L ℕ S _ (Sum.elim v xs) (ts i) = a :=
      fun i => term_realize_relational (ts i) (Sum.elim v xs)
    choose a ha using hts
    have hEq : {c : RelationalConfiguration L ℕ |
        @BoundedFormula.Realize L ℕ c.toStructure _ _ (.rel R ts) v xs} =
        {c : RelationalConfiguration L ℕ | c.eval (atom R a) = true} := by
      ext c
      change (@Structure.RelMap L ℕ c.toStructure _ R
        (fun i => @Term.realize L ℕ c.toStructure _ (Sum.elim v xs) (ts i))) ↔
        c.eval (atom R a) = true
      have hfun : (fun i => @Term.realize L ℕ c.toStructure _ (Sum.elim v xs) (ts i)) = a :=
        funext fun i => ha i c.toStructure
      rw [hfun, ← toStructure_relMap]
    rw [hEq]
    exact measurableSet_setOf_eval (atom R a) true
  | _, .imp φ₁ φ₂, v, xs => by
    have h1 := measurableSet_realize_boundedFormula φ₁ v xs
    have h2 := measurableSet_realize_boundedFormula φ₂ v xs
    have hEq : {c : RelationalConfiguration L ℕ |
        @BoundedFormula.Realize L ℕ c.toStructure _ _ (.imp φ₁ φ₂) v xs} =
        {c : RelationalConfiguration L ℕ |
          @BoundedFormula.Realize L ℕ c.toStructure _ _ φ₁ v xs}ᶜ ∪
        {c : RelationalConfiguration L ℕ |
          @BoundedFormula.Realize L ℕ c.toStructure _ _ φ₂ v xs} := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, BoundedFormula.realize_imp,
        imp_iff_not_or]
    rw [hEq]
    exact h1.compl.union h2
  | _, .all φ, v, xs => by
    have hEq : {c : RelationalConfiguration L ℕ |
        @BoundedFormula.Realize L ℕ c.toStructure _ _ (.all φ) v xs} =
        ⋂ a : ℕ, {c : RelationalConfiguration L ℕ |
          @BoundedFormula.Realize L ℕ c.toStructure _ _ φ v (Fin.snoc xs a)} := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, BoundedFormula.realize_all]
    rw [hEq]
    exact MeasurableSet.iInter fun a => measurableSet_realize_boundedFormula φ v (Fin.snoc xs a)

/-- Borel enumeration of the `n`-th natural number satisfying `P ω`, defaulting to `0` when
`{k | P ω k}` is finite. -/
@[expose] noncomputable def nthSat {Ω : Type*} (P : Ω → ℕ → Prop) (ω : Ω) (n : ℕ) : ℕ :=
  let _ := Classical.dec
  if {k | P ω k}.Infinite then Nat.nth (P ω) n else 0

theorem nthSat_of_infinite {Ω : Type*} {P : Ω → ℕ → Prop} {ω : Ω}
    (h : {k | P ω k}.Infinite) (n : ℕ) :
    nthSat P ω n = Nat.nth (P ω) n := by
  simp [nthSat, h]

/-- If `{ω | P ω k}` is measurable for every `k`, then `{ω | {k | P ω k}.Infinite}` is
measurable. -/
theorem measurableSet_infinite_sat {Ω : Type*} [MeasurableSpace Ω] {P : Ω → ℕ → Prop}
    (hP : ∀ k, MeasurableSet {ω | P ω k}) :
    MeasurableSet {ω | {k | P ω k}.Infinite} := by
  have hEq : {ω | {k | P ω k}.Infinite} = ⋂ N : ℕ, ⋃ k : ℕ, {ω | N ≤ k ∧ P ω k} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.infinite_iff_exists_gt]
    constructor
    · intro h N
      obtain ⟨k, hkP, hkgt⟩ := h N
      exact ⟨k, le_of_lt hkgt, hkP⟩
    · intro h N
      obtain ⟨k, hkge, hkP⟩ := h (N + 1)
      exact ⟨k, hkP, by omega⟩
  rw [hEq]
  refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun k => ?_
  by_cases hNk : N ≤ k
  · simpa [hNk] using hP k
  · simp [hNk]

/-- If `{ω | P ω k}` is measurable for every `k`, then `ω ↦ nthSat P ω n` is measurable for every
`n`. -/
theorem measurable_nthSat {Ω : Type*} [MeasurableSpace Ω] {P : Ω → ℕ → Prop}
    (hP : ∀ k, MeasurableSet {ω | P ω k}) (n : ℕ) :
    Measurable (fun ω => nthSat P ω n) := by
  classical
  have hinf : MeasurableSet {ω | {k | P ω k}.Infinite} := measurableSet_infinite_sat hP
  have hcount : ∀ k m : ℕ, MeasurableSet {ω | Nat.count (P ω) k = m} := by
    intro k m
    have hEq : {ω | Nat.count (P ω) k = m} =
        ⋃ s ∈ (Finset.univ.filter (fun s : Finset (Fin k) => s.card = m)),
          ⋂ j : Fin k, if j ∈ s then {ω | P ω j.1} else {ω | P ω j.1}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_iInter]
      constructor
      · intro hcnt
        let s : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => P ω j.1)
        refine ⟨s, ?_, fun j => ?_⟩
        · have hcard : s.card = Nat.count (P ω) k := by
            rw [Nat.count_eq_card_filter_range]
            refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
            · intro j hj
              simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, hj⟩
            · intro j₁ _ j₂ _ heq; exact Fin.ext heq
            · intro b hb
              obtain ⟨hbr, hbP⟩ := Finset.mem_filter.mp hb
              exact ⟨⟨b, Finset.mem_range.mp hbr⟩, by simp [s, hbP], rfl⟩
          exact hcard.trans hcnt
        · by_cases hj : j ∈ s
          · simp only [hj, ↓reduceIte]
            exact (Finset.mem_filter.mp hj).2
          · simp only [hj, ↓reduceIte]
            intro hPj
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hPj⟩)
      · rintro ⟨s, hscard, hs⟩
        rw [Nat.count_eq_card_filter_range]
        symm
        rw [← hscard]
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          have hspec := hs j
          simp only [hj, ↓reduceIte] at hspec
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, hspec⟩
        · intro j₁ _ j₂ _ heq; exact Fin.ext heq
        · intro b hb
          obtain ⟨hbr, hbP⟩ := Finset.mem_filter.mp hb
          let j : Fin k := ⟨b, Finset.mem_range.mp hbr⟩
          refine ⟨j, ?_, rfl⟩
          by_contra hns
          have hspec := hs j
          simp only [hns, ↓reduceIte] at hspec
          exact hspec hbP
    rw [hEq]
    refine MeasurableSet.biUnion (Set.to_countable _) fun s _ =>
      MeasurableSet.iInter fun j => ?_
    split_ifs
    · exact hP j.1
    · exact (hP j.1).compl
  have hnth_eq : ∀ k : ℕ, MeasurableSet {ω | {j | P ω j}.Infinite ∧ Nat.nth (P ω) n = k} := by
    intro k
    have hEq : {ω | {j | P ω j}.Infinite ∧ Nat.nth (P ω) n = k} =
        {ω | {j | P ω j}.Infinite} ∩ {ω | P ω k} ∩ {ω | Nat.count (P ω) k = n} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨hωinf, rfl⟩
        exact ⟨⟨hωinf, Nat.nth_mem_of_infinite hωinf n⟩, Nat.count_nth_of_infinite hωinf n⟩
      · rintro ⟨⟨hωinf, hkP⟩, hcnt⟩
        refine ⟨hωinf, ?_⟩
        rw [← hcnt, Nat.nth_count hkP]
    rw [hEq]
    exact (hinf.inter (hP k)).inter (hcount k n)
  refine measurable_nat_of_singleton fun k => ?_
  by_cases hk : k = 0
  · subst hk
    have hEq : (fun ω => nthSat P ω n) ⁻¹' {0} =
        {ω | {j | P ω j}.Infinite}ᶜ ∪ {ω | {j | P ω j}.Infinite ∧ Nat.nth (P ω) n = 0} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff,
        Set.mem_ofPred_eq, nthSat]
      split_ifs with hω
      · simp [hω]
      · simp [hω]
    rw [hEq]
    exact hinf.compl.union (hnth_eq 0)
  · have hEq : (fun ω => nthSat P ω n) ⁻¹' {k} =
        {ω | {j | P ω j}.Infinite ∧ Nat.nth (P ω) n = k} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, nthSat]
      split_ifs with hω
      · simp [hω]
      · simp [hω, Ne.symm hk]
    rw [hEq]
    exact hnth_eq k

end BorelFO

/-! ### 2. Relational language of cotrees and `CotreeClass` -/

section CotreeLanguage

/-- Relation symbols of the language of cotrees: binary partial order `≤` (`le`) and three unary
label predicates `lab0`, `lab1`, `lab2`. -/
inductive CotreeRel : ℕ → Type
  | le : CotreeRel 2
  | lab0 : CotreeRel 1
  | lab1 : CotreeRel 1
  | lab2 : CotreeRel 1
  deriving DecidableEq

/-- The relational first-order language `Language.cotree` of labeled meet-trees. -/
@[expose] def Language.cotree : Language.{0, 0} where
  Functions _ := Empty
  Relations := CotreeRel

instance : Language.cotree.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

instance instCountableCotreeRel (n : ℕ) : Countable (Language.cotree.Relations n) := by
  refine ⟨⟨fun r => match r with | .le => 0 | .lab0 => 1 | .lab1 => 2 | .lab2 => 3, ?_⟩⟩
  intro r₁ r₂ h
  cases r₁ <;> cases r₂ <;> first | rfl | simp_all

/-- Interpret a `Cotree ℕ` as a `Language.cotree.Structure ℕ`. -/
@[instance_reducible] def Cotree.toStructure (T : Cotree ℕ) : Language.cotree.Structure ℕ where
  funMap := fun {_} (f : Empty) => Empty.elim f
  RelMap := fun {_} R x =>
    match R with
    | .le => T.order.le (x 0) (x 1)
    | .lab0 => T.label (x 0) = 0
    | .lab1 => T.label (x 0) = 1
    | .lab2 => T.label (x 0) = 2

/-- Encode a `Cotree ℕ` as a `RelationalConfiguration Language.cotree ℕ`. -/
noncomputable def Cotree.toConfig (T : Cotree ℕ) : RelationalConfiguration Language.cotree ℕ :=
  @ofStructure Language.cotree ℕ T.toStructure

@[simp]
theorem eval_cotree_toConfig_le (T : Cotree ℕ) (x : Fin 2 → ℕ) :
    T.toConfig.eval (atom CotreeRel.le x) = true ↔ T.order.le (x 0) (x 1) := by
  classical
  rw [Cotree.toConfig, @eval_ofStructure Language.cotree ℕ T.toStructure _ CotreeRel.le x]
  simp; rfl

@[simp]
theorem eval_cotree_toConfig_lab0 (T : Cotree ℕ) (x : Fin 1 → ℕ) :
    T.toConfig.eval (atom CotreeRel.lab0 x) = true ↔ T.label (x 0) = 0 := by
  classical
  rw [Cotree.toConfig, @eval_ofStructure Language.cotree ℕ T.toStructure _ CotreeRel.lab0 x]
  simp; rfl

@[simp]
theorem eval_cotree_toConfig_lab1 (T : Cotree ℕ) (x : Fin 1 → ℕ) :
    T.toConfig.eval (atom CotreeRel.lab1 x) = true ↔ T.label (x 0) = 1 := by
  classical
  rw [Cotree.toConfig, @eval_ofStructure Language.cotree ℕ T.toStructure _ CotreeRel.lab1 x]
  simp; rfl

@[simp]
theorem eval_cotree_toConfig_lab2 (T : Cotree ℕ) (x : Fin 1 → ℕ) :
    T.toConfig.eval (atom CotreeRel.lab2 x) = true ↔ T.label (x 0) = 2 := by
  classical
  rw [Cotree.toConfig, @eval_ofStructure Language.cotree ℕ T.toStructure _ CotreeRel.lab2 x]
  simp; rfl

/-- The class `CotreeClass` of countably infinite cotrees (densely labeled ramified meet-trees on
`ℕ`) as a subset of `RelationalConfiguration Language.cotree ℕ`. -/
@[expose] def CotreeClass : Set (RelationalConfiguration Language.cotree ℕ) :=
  {c | ∃ T : Cotree ℕ, T.toConfig = c}

/-- Every `Cotree ℕ` has infinitely many leaves (nodes of label `2`). -/
theorem infinite_leaves_of_cotree_nat (T : Cotree ℕ) :
    {x : ℕ | T.label x = 2}.Infinite := by
  classical
  intro hfin
  have hprod : ({x : ℕ | T.label x = 2} ×ˢ {x : ℕ | T.label x = 2}).Finite := hfin.prod hfin
  have himg : ((fun p : ℕ × ℕ => T.order.inf p.1 p.2) ''
      ({x : ℕ | T.label x = 2} ×ˢ {x : ℕ | T.label x = 2})).Finite := hprod.image _
  have huniv : Set.univ ⊆ (fun p : ℕ × ℕ => T.order.inf p.1 p.2) ''
      ({x : ℕ | T.label x = 2} ×ˢ {x : ℕ | T.label x = 2}) := by
    intro x _
    by_cases hx : T.label x = 2
    · exact ⟨(x, x), ⟨hx, hx⟩, @inf_idem ℕ T.order x⟩
    · obtain ⟨u, v, hu, hv, huv⟩ := T.ramified x hx
      exact ⟨(u, v), ⟨hu, hv⟩, huv⟩
  exact Set.infinite_univ (himg.subset huniv)

/-- Transport a `Cotree α` along a bijection `e : α ≃ β`. -/
@[expose] def Cotree.mapEquiv {α β : Type*} (T : Cotree α) (e : α ≃ β) : Cotree β where
  order :=
    { le := fun x y => T.order.le (e.symm x) (e.symm y)
      lt := fun x y => T.order.lt (e.symm x) (e.symm y)
      le_refl := fun x => T.order.le_refl (e.symm x)
      le_trans := fun x y z => T.order.le_trans (e.symm x) (e.symm y) (e.symm z)
      lt_iff_le_not_ge := fun x y => T.order.lt_iff_le_not_ge (e.symm x) (e.symm y)
      le_antisymm := fun x y h1 h2 => e.symm.injective (T.order.le_antisymm _ _ h1 h2)
      inf := fun x y => e (T.order.inf (e.symm x) (e.symm y))
      inf_le_left := fun x y => by simp [T.order.inf_le_left]
      inf_le_right := fun x y => by simp [T.order.inf_le_right]
      le_inf := fun x y z h1 h2 => by simpa using T.order.le_inf _ _ _ h1 h2 }
  label := fun x => T.label (e.symm x)
  tree_order := fun x y z hy hz => T.tree_order (e.symm x) (e.symm y) (e.symm z) hy hz
  leaf_iff := fun x => by
    constructor
    · intro hx y hy
      exact e.symm.injective ((T.leaf_iff (e.symm x)).mp hx (e.symm y) hy)
    · intro hmax
      exact (T.leaf_iff (e.symm x)).mpr fun y hy => by
        have h1 : T.order.le (e.symm x) (e.symm (e y)) := by simpa using hy
        have h2 := hmax (e y) h1
        exact e.injective (h2.trans (e.apply_symm_apply x).symm)
  ramified := fun x hx => by
    obtain ⟨u, v, hu, hv, hinf⟩ := T.ramified (e.symm x) hx
    refine ⟨e u, e v, by simpa using hu, by simpa using hv, ?_⟩
    simp [hinf]
  dense := fun x y hlt hx2 hy2 hlab => by
    obtain ⟨z, hz1, hz2, hz2', hzlab⟩ := T.dense (e.symm x) (e.symm y) hlt hx2 hy2 hlab
    refine ⟨e z, ?_, ?_, by simpa using hz2', by simpa using hzlab⟩
    · change T.order.lt (e.symm x) (e.symm (e z))
      simpa using hz1
    · change T.order.lt (e.symm (e z)) (e.symm y)
      simpa using hz2

theorem Cotree.mapEquiv_label {α β : Type*} (T : Cotree α) (e : α ≃ β) (x : β) :
    (T.mapEquiv e).label x = T.label (e.symm x) := rfl

theorem Cotree.mapEquiv_le_iff {α β : Type*} (T : Cotree α) (e : α ≃ β) (x y : β) :
    (T.mapEquiv e).order.le x y ↔ T.order.le (e.symm x) (e.symm y) := Iff.rfl

theorem Cotree.mapEquiv_inf {α β : Type*} (T : Cotree α) (e : α ≃ β) (x y : β) :
    (T.mapEquiv e).order.inf x y = e (T.order.inf (e.symm x) (e.symm y)) := rfl

@[simp]
theorem Cotree.toConfig_mapEquiv (T : Cotree ℕ) (f : Equiv.Perm ℕ) :
    (T.mapEquiv f).toConfig = f • T.toConfig := by
  ext a
  induction a using Atom.induction_atom with
  | h R x =>
    rw [eval_perm_smul, Atom.map_atom, Bool.eq_iff_iff]
    cases R with
    | le => simp [Cotree.mapEquiv]; rfl
    | lab0 => simp [Cotree.mapEquiv]
    | lab1 => simp [Cotree.mapEquiv]
    | lab2 => simp [Cotree.mapEquiv]

/-- `CotreeClass` is closed under isomorphism. -/
theorem isomorphismInvariant_cotreeClass : IsomorphismInvariant CotreeClass := by
  rw [isomorphismInvariant_iff]
  rintro c d hcd ⟨T, rfl⟩
  obtain ⟨f, rfl⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hcd
  exact ⟨T.mapEquiv f, T.toConfig_mapEquiv f⟩

/-- `CotreeClass` is a Borel subset of `RelationalConfiguration Language.cotree ℕ`. -/
theorem measurableSet_cotreeClass : MeasurableSet CotreeClass := by
  -- Express `c ∈ CotreeClass` explicitly as a countable boolean combination of atom evaluations.
  let Rle (c : RelationalConfiguration Language.cotree ℕ) (x y : ℕ) : Prop :=
    c.eval (atom CotreeRel.le ![x, y]) = true
  let Rlt (c : RelationalConfiguration Language.cotree ℕ) (x y : ℕ) : Prop :=
    Rle c x y ∧ ¬ Rle c y x
  let L0 (c : RelationalConfiguration Language.cotree ℕ) (x : ℕ) : Prop :=
    c.eval (atom CotreeRel.lab0 ![x]) = true
  let L1 (c : RelationalConfiguration Language.cotree ℕ) (x : ℕ) : Prop :=
    c.eval (atom CotreeRel.lab1 ![x]) = true
  let L2 (c : RelationalConfiguration Language.cotree ℕ) (x : ℕ) : Prop :=
    c.eval (atom CotreeRel.lab2 ![x]) = true
  let IsMeet (c : RelationalConfiguration Language.cotree ℕ) (x y m : ℕ) : Prop :=
    Rle c m x ∧ Rle c m y ∧ ∀ z, Rle c z x → Rle c z y → Rle c z m
  have hEq : CotreeClass =
      {c | (∀ x, Rle c x x) ∧
           (∀ x y z, Rle c x y → Rle c y z → Rle c x z) ∧
           (∀ x y, Rle c x y → Rle c y x → x = y) ∧
           (∀ x y, ∃ m, IsMeet c x y m) ∧
           (∀ x y z, Rle c y x → Rle c z x → Rle c y z ∨ Rle c z y) ∧
           (∀ x, (L0 c x ∧ ¬ L1 c x ∧ ¬ L2 c x) ∨
                 (¬ L0 c x ∧ L1 c x ∧ ¬ L2 c x) ∨
                 (¬ L0 c x ∧ ¬ L1 c x ∧ L2 c x)) ∧
           (∀ x, L2 c x ↔ ∀ y, Rle c x y → y = x) ∧
           (∀ x, ¬ L2 c x → ∃ u v, L2 c u ∧ L2 c v ∧ IsMeet c u v x) ∧
           (∀ x y, Rlt c x y → ((L0 c x ∧ L0 c y) ∨ (L1 c x ∧ L1 c y)) →
             ∃ z, Rlt c x z ∧ Rlt c z y ∧ ((L0 c x ∧ L1 c z) ∨ (L1 c x ∧ L0 c z)))} := by
    ext c
    simp only [CotreeClass, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨T, rfl⟩
      have hle : ∀ x y, Rle T.toConfig x y ↔ T.order.le x y := fun x y => by
        simp [Rle]
      have hlt : ∀ x y, Rlt T.toConfig x y ↔ T.order.lt x y := fun x y => by
        simp [Rlt, hle, T.order.lt_iff_le_not_ge]
      have h0 : ∀ x, L0 T.toConfig x ↔ T.label x = 0 := fun x => by simp [L0]
      have h1 : ∀ x, L1 T.toConfig x ↔ T.label x = 1 := fun x => by simp [L1]
      have h2 : ∀ x, L2 T.toConfig x ↔ T.label x = 2 := fun x => by simp [L2]
      have hm : ∀ x y m, IsMeet T.toConfig x y m ↔ m = T.order.inf x y := fun x y m => by
        simp only [IsMeet, hle]
        constructor
        · rintro ⟨hmx, hmy, hmax⟩
          exact T.order.le_antisymm _ _ (T.order.le_inf _ _ _ hmx hmy)
            (hmax (T.order.inf x y) (T.order.inf_le_left x y) (T.order.inf_le_right x y))
        · rintro rfl
          exact ⟨T.order.inf_le_left x y, T.order.inf_le_right x y,
            fun z hzx hzy => T.order.le_inf z x y hzx hzy⟩
      refine ⟨fun x => (hle x x).mpr (T.order.le_refl x),
        fun x y z h1 h2 =>
          (hle x z).mpr (T.order.le_trans _ _ _ ((hle x y).mp h1) ((hle y z).mp h2)),
        fun x y h1 h2 => T.order.le_antisymm _ _ ((hle x y).mp h1) ((hle y x).mp h2),
        fun x y => ⟨T.order.inf x y, (hm x y (T.order.inf x y)).mpr rfl⟩,
        fun x y z hy hz => by
          rcases T.tree_order x y z ((hle y x).mp hy) ((hle z x).mp hz) with h | h
          · exact .inl ((hle y z).mpr h)
          · exact .inr ((hle z y).mpr h),
        fun x => by
          match h : T.label x with
          | 0 => simp [h0, h1, h2, h]
          | 1 => simp [h0, h1, h2, h]
          | 2 => simp [h0, h1, h2, h],
        fun x => by
          rw [h2, T.leaf_iff]
          exact forall_congr' fun y => imp_congr_left (hle x y).symm,
        fun x hx => by
          obtain ⟨u, v, hu, hv, hinf⟩ := T.ramified x (by simpa [h2] using hx)
          exact ⟨u, v, (h2 u).mpr hu, (h2 v).mpr hv, (hm u v x).mpr hinf.symm⟩,
        fun x y hxy hlab => by
          have hxy' : T.order.lt x y := (hlt x y).mp hxy
          have hx2 : T.label x ≠ 2 := by
            rcases hlab with ⟨hx0, _⟩ | ⟨hx1, _⟩
            · rw [(h0 x).mp hx0]; decide
            · rw [(h1 x).mp hx1]; decide
          have hy2 : T.label y ≠ 2 := by
            rcases hlab with ⟨_, hy0⟩ | ⟨_, hy1⟩
            · rw [(h0 y).mp hy0]; decide
            · rw [(h1 y).mp hy1]; decide
          have hlab' : T.label x = T.label y := by
            rcases hlab with ⟨hx0, hy0⟩ | ⟨hx1, hy1⟩
            · rw [(h0 x).mp hx0, (h0 y).mp hy0]
            · rw [(h1 x).mp hx1, (h1 y).mp hy1]
          obtain ⟨z, hxz, hzy, hz2, hzlab⟩ := T.dense x y hxy' hx2 hy2 hlab'
          refine ⟨z, (hlt x z).mpr hxz, (hlt z y).mpr hzy, ?_⟩
          rcases hlab with ⟨hx0, _⟩ | ⟨hx1, _⟩
          · left
            refine ⟨hx0, (h1 z).mpr ?_⟩
            have hx0' := (h0 x).mp hx0
            match h : T.label z with
            | 0 => exact absurd (h.trans hx0'.symm) hzlab
            | 1 => rfl
            | 2 => exact absurd h hz2
          · right
            refine ⟨hx1, (h0 z).mpr ?_⟩
            have hx1' := (h1 x).mp hx1
            match h : T.label z with
            | 0 => rfl
            | 1 => exact absurd (h.trans hx1'.symm) hzlab
            | 2 => exact absurd h hz2⟩
    · rintro ⟨hrefl, htrans, hanti, hmeet, hlin, hpart, hleaf, hram, hdens⟩
      classical
      choose infFn hinfFn using hmeet
      let labFn : ℕ → Fin 3 := fun x => if L0 c x then 0 else if L1 c x then 1 else 2
      have hlab0 : ∀ x, labFn x = 0 ↔ L0 c x := fun x => by
        dsimp only [labFn]
        rcases hpart x with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp [h0, h1]
      have hlab1 : ∀ x, labFn x = 1 ↔ L1 c x := fun x => by
        dsimp only [labFn]
        rcases hpart x with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp [h0, h1]
      have hlab2 : ∀ x, labFn x = 2 ↔ L2 c x := fun x => by
        dsimp only [labFn]
        rcases hpart x with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp [h0, h1, h2]
      let T : Cotree ℕ :=
        { order :=
            { le := Rle c
              lt := Rlt c
              le_refl := hrefl
              le_trans := htrans
              lt_iff_le_not_ge := fun _ _ => Iff.rfl
              le_antisymm := hanti
              inf := infFn
              inf_le_left := fun x y => (hinfFn x y).1
              inf_le_right := fun x y => (hinfFn x y).2.1
              le_inf := fun x y z h1 h2 => (hinfFn y z).2.2 x h1 h2 }
          label := labFn
          tree_order := hlin
          leaf_iff := fun x => by rw [hlab2]; exact hleaf x
          ramified := fun x hx => by
            obtain ⟨u, v, hu, hv, hm⟩ := hram x (by rwa [← hlab2])
            refine ⟨u, v, (hlab2 u).mpr hu, (hlab2 v).mpr hv, ?_⟩
            exact hanti (infFn u v) x (hm.2.2 (infFn u v) (hinfFn u v).1 (hinfFn u v).2.1)
              ((hinfFn u v).2.2 x hm.1 hm.2.1)
          dense := fun x y hxy hx2 _ hlab => by
            have hcases : (L0 c x ∧ L0 c y) ∨ (L1 c x ∧ L1 c y) := by
              rcases hpart x with ⟨h0, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2⟩
              · exact .inl ⟨h0, (hlab0 y).mp (hlab.symm.trans ((hlab0 x).mpr h0))⟩
              · exact .inr ⟨h1, (hlab1 y).mp (hlab.symm.trans ((hlab1 x).mpr h1))⟩
              · exact absurd ((hlab2 x).mpr h2) hx2
            obtain ⟨z, hxz, hzy, hz⟩ := hdens x y hxy hcases
            refine ⟨z, hxz, hzy, ?_, ?_⟩
            · rcases hz with ⟨_, hz1⟩ | ⟨_, hz0⟩
              · rw [(hlab1 z).mpr hz1]; decide
              · rw [(hlab0 z).mpr hz0]; decide
            · rcases hz with ⟨hx0, hz1⟩ | ⟨hx1, hz0⟩
              · rw [(hlab0 x).mpr hx0, (hlab1 z).mpr hz1]; decide
              · rw [(hlab1 x).mpr hx1, (hlab0 z).mpr hz0]; decide }
      refine ⟨T, ?_⟩
      ext a
      induction a using Atom.induction_atom with
      | h R x =>
        have hx1 : ∀ (y : Fin 1 → ℕ), y = ![y 0] := fun y => by ext i; fin_cases i; rfl
        have hx2 : ∀ (y : Fin 2 → ℕ), y = ![y 0, y 1] := fun y => by ext i; fin_cases i <;> rfl
        cases R with
        | le =>
          rw [hx2 x, Bool.eq_iff_iff, eval_cotree_toConfig_le]
          rfl
        | lab0 =>
          rw [hx1 x, Bool.eq_iff_iff, eval_cotree_toConfig_lab0]
          exact hlab0 (x 0)
        | lab1 =>
          rw [hx1 x, Bool.eq_iff_iff, eval_cotree_toConfig_lab1]
          exact hlab1 (x 0)
        | lab2 =>
          rw [hx1 x, Bool.eq_iff_iff, eval_cotree_toConfig_lab2]
          exact hlab2 (x 0)
  rw [hEq]
  have hmLe : ∀ x y, MeasurableSet {c | Rle c x y} := fun x y =>
    measurableSet_setOf_eval (L := Language.cotree)
      (atom (L := Language.cotree) CotreeRel.le ![x, y]) true
  have hmLt : ∀ x y, MeasurableSet {c | Rlt c x y} := fun x y =>
    (hmLe x y).inter (hmLe y x).compl
  have hmL0 : ∀ x, MeasurableSet {c | L0 c x} := fun x =>
    measurableSet_setOf_eval (L := Language.cotree)
      (atom (L := Language.cotree) CotreeRel.lab0 ![x]) true
  have hmL1 : ∀ x, MeasurableSet {c | L1 c x} := fun x =>
    measurableSet_setOf_eval (L := Language.cotree)
      (atom (L := Language.cotree) CotreeRel.lab1 ![x]) true
  have hmL2 : ∀ x, MeasurableSet {c | L2 c x} := fun x =>
    measurableSet_setOf_eval (L := Language.cotree)
      (atom (L := Language.cotree) CotreeRel.lab2 ![x]) true
  have hmAnd : ∀ {P Q : RelationalConfiguration Language.cotree ℕ → Prop},
      MeasurableSet {c | P c} → MeasurableSet {c | Q c} → MeasurableSet {c | P c ∧ Q c} :=
    fun hP hQ => hP.inter hQ
  have hmOr : ∀ {P Q : RelationalConfiguration Language.cotree ℕ → Prop},
      MeasurableSet {c | P c} → MeasurableSet {c | Q c} → MeasurableSet {c | P c ∨ Q c} :=
    fun hP hQ => hP.union hQ
  have hmImp : ∀ {P Q : RelationalConfiguration Language.cotree ℕ → Prop},
      MeasurableSet {c | P c} → MeasurableSet {c | Q c} → MeasurableSet {c | P c → Q c} := by
    intro P Q hP hQ
    have h : {c | P c → Q c} = {c | P c}ᶜ ∪ {c | Q c} := by
      ext c; simp [imp_iff_not_or]
    rw [h]; exact hP.compl.union hQ
  have hmIff : ∀ {P Q : RelationalConfiguration Language.cotree ℕ → Prop},
      MeasurableSet {c | P c} → MeasurableSet {c | Q c} → MeasurableSet {c | P c ↔ Q c} := by
    intro P Q hP hQ
    have h : {c | P c ↔ Q c} = {c | P c → Q c} ∩ {c | Q c → P c} := by
      ext c; simp [iff_iff_implies_and_implies]
    rw [h]; exact (hmImp hP hQ).inter (hmImp hQ hP)
  have hmForall : ∀ {P : ℕ → RelationalConfiguration Language.cotree ℕ → Prop},
      (∀ x, MeasurableSet {c | P x c}) → MeasurableSet {c | ∀ x, P x c} := by
    intro P hP
    have h : {c | ∀ x, P x c} = ⋂ x, {c | P x c} := by ext c; simp
    rw [h]; exact MeasurableSet.iInter hP
  have hmExists : ∀ {P : ℕ → RelationalConfiguration Language.cotree ℕ → Prop},
      (∀ x, MeasurableSet {c | P x c}) → MeasurableSet {c | ∃ x, P x c} := by
    intro P hP
    have h : {c | ∃ x, P x c} = ⋃ x, {c | P x c} := by ext c; simp
    rw [h]; exact MeasurableSet.iUnion hP
  have hmMeet : ∀ x y m, MeasurableSet {c | IsMeet c x y m} := fun x y m =>
    hmAnd (hmLe m x) (hmAnd (hmLe m y)
      (hmForall fun z => hmImp (hmLe z x) (hmImp (hmLe z y) (hmLe z m))))
  have hmConst : ∀ (p : Prop),
      MeasurableSet {c : RelationalConfiguration Language.cotree ℕ | p} := by
    intro p; by_cases hp : p <;> simp [hp]
  refine hmAnd (hmForall fun x => hmLe x x)
    (hmAnd (hmForall fun x => hmForall fun y => hmForall fun z =>
      hmImp (hmLe x y) (hmImp (hmLe y z) (hmLe x z)))
    (hmAnd (hmForall fun x => hmForall fun y =>
      hmImp (hmLe x y) (hmImp (hmLe y x) (hmConst _)))
    (hmAnd (hmForall fun x => hmForall fun y => hmExists fun m => hmMeet x y m)
    (hmAnd (hmForall fun x => hmForall fun y => hmForall fun z =>
      hmImp (hmLe y x) (hmImp (hmLe z x) (hmOr (hmLe y z) (hmLe z y))))
    (hmAnd (hmForall fun x =>
      hmOr (hmAnd (hmL0 x) (hmAnd (hmL1 x).compl (hmL2 x).compl))
        (hmOr (hmAnd (hmL0 x).compl (hmAnd (hmL1 x) (hmL2 x).compl))
          (hmAnd (hmL0 x).compl (hmAnd (hmL1 x).compl (hmL2 x)))))
    (hmAnd (hmForall fun x =>
      hmIff (hmL2 x) (hmForall fun y => hmImp (hmLe x y) (hmConst _)))
    (hmAnd (hmForall fun x =>
      hmImp (hmL2 x).compl (hmExists fun u => hmExists fun v =>
        hmAnd (hmL2 u) (hmAnd (hmL2 v) (hmMeet u v x))))
    (hmForall fun x => hmForall fun y =>
      hmImp (hmLt x y) (hmImp
        (hmOr (hmAnd (hmL0 x) (hmL0 y)) (hmAnd (hmL1 x) (hmL1 y)))
        (hmExists fun z => hmAnd (hmLt x z) (hmAnd (hmLt z y)
          (hmOr (hmAnd (hmL0 x) (hmL1 z)) (hmAnd (hmL1 x) (hmL0 z))))))))))))))

end CotreeLanguage

/-! ### 3. Theorem 4.10: Uniform finitary FO bi-interpretation of cographs and cotrees -/

section Theorem410FO

/-- Simpler 3-term substitution helper for `leastStrongModuleFormula` in `Formula (Fin k)`. -/
def strongModAt {k : ℕ} (i j w : Fin k) : Language.graph.Formula (Fin k) :=
  Formula.relabel (fun t : Fin 3 => match t with | 0 => i | 1 => j | 2 => w)
    leastStrongModuleFormula

/-- Formula in `Language.graph` expressing `(u, v) ~ (u', v')` (equivalence of pairs representing
nodes of the decomposition tree): either `u = v ∧ u' = v' ∧ u = u'`, or `u ≠ v ∧ u' ≠ v' ∧ ∀ w,
w ∈ S(u, v) ↔ w ∈ S(u', v')`. -/
def treeEquivFormula : Language.graph.Formula (Fin 4) :=
  let u : Language.graph.Term (Fin 4 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let v : Language.graph.Term (Fin 4 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let u' : Language.graph.Term (Fin 4 ⊕ Fin 0) := Term.var (Sum.inl 2)
  let v' : Language.graph.Term (Fin 4 ⊕ Fin 0) := Term.var (Sum.inl 3)
  let sUV : Language.graph.BoundedFormula (Fin 4) 1 :=
    BoundedFormula.relabel (fun t : Fin 3 =>
      match t with | 0 => Sum.inl (0 : Fin 4) | 1 => Sum.inl 1 | 2 => Sum.inr (0 : Fin 1))
      leastStrongModuleFormula
  let sUV' : Language.graph.BoundedFormula (Fin 4) 1 :=
    BoundedFormula.relabel (fun t : Fin 3 =>
      match t with | 0 => Sum.inl (2 : Fin 4) | 1 => Sum.inl 3 | 2 => Sum.inr (0 : Fin 1))
      leastStrongModuleFormula
  ((u =' v) ⊓ (u' =' v') ⊓ (u =' u')) ⊔
    ((∼ (u =' v)) ⊓ (∼ (u' =' v')) ⊓ (BoundedFormula.all (sUV ⇔ sUV')))

/-- Formula in `Language.graph` expressing `(u, v) ⪯ (u', v')` in the decomposition tree. -/
def treeLeFormula : Language.graph.Formula (Fin 4) :=
  let u : Language.graph.Term (Fin 4 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let v : Language.graph.Term (Fin 4 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let u' : Language.graph.Term (Fin 4 ⊕ Fin 0) := Term.var (Sum.inl 2)
  let v' : Language.graph.Term (Fin 4 ⊕ Fin 0) := Term.var (Sum.inl 3)
  let u'InSUV : Language.graph.Formula (Fin 4) := strongModAt 0 1 2
  let sUV : Language.graph.BoundedFormula (Fin 4) 1 :=
    BoundedFormula.relabel (fun t : Fin 3 =>
      match t with | 0 => Sum.inl (0 : Fin 4) | 1 => Sum.inl 1 | 2 => Sum.inr (0 : Fin 1))
      leastStrongModuleFormula
  let sUV' : Language.graph.BoundedFormula (Fin 4) 1 :=
    BoundedFormula.relabel (fun t : Fin 3 =>
      match t with | 0 => Sum.inl (2 : Fin 4) | 1 => Sum.inl 3 | 2 => Sum.inr (0 : Fin 1))
      leastStrongModuleFormula
  treeEquivFormula ⊔
    ((∼ (u =' v)) ⊓ (u' =' v') ⊓ u'InSUV) ⊔
    ((∼ (u =' v)) ⊓ (∼ (u' =' v')) ⊓ (BoundedFormula.all (sUV' ⟹ sUV)))

/-- Quantifier-free formula expressing that `(u, v)` has label `0` (`u ≠ v ∧ ¬ Adj u v`). -/
def treeLab0Formula : Language.graph.Formula (Fin 2) :=
  let u : Language.graph.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let v : Language.graph.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
  (∼ (u =' v)) ⊓ (∼ (Relations.boundedFormula₂ Language.adj u v))

/-- Quantifier-free formula expressing that `(u, v)` has label `1` (`u ≠ v ∧ Adj u v`). -/
def treeLab1Formula : Language.graph.Formula (Fin 2) :=
  let u : Language.graph.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let v : Language.graph.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
  (∼ (u =' v)) ⊓ (Relations.boundedFormula₂ Language.adj u v)

/-- Quantifier-free formula expressing that `(u, v)` has label `2` (`u = v`). -/
def treeLab2Formula : Language.graph.Formula (Fin 2) :=
  (Term.var (Sum.inl (0 : Fin 2))) =' (Term.var (Sum.inl (1 : Fin 2)))

/-- Finitary FO formula in `Language.cotree` expressing `w = u ⊓ v` (`w` is the meet of `u` and
`v`). -/
def cotreeMeetFormula : Language.cotree.Formula (Fin 3) :=
  let u : Language.cotree.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let v : Language.cotree.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let w : Language.cotree.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 2)
  let u' : Language.cotree.Term (Fin 3 ⊕ Fin 1) := Term.var (Sum.inl 0)
  let v' : Language.cotree.Term (Fin 3 ⊕ Fin 1) := Term.var (Sum.inl 1)
  let w' : Language.cotree.Term (Fin 3 ⊕ Fin 1) := Term.var (Sum.inl 2)
  let z : Language.cotree.Term (Fin 3 ⊕ Fin 1) := Term.var (Sum.inr 0)
  (Relations.boundedFormula₂ CotreeRel.le w u) ⊓
    (Relations.boundedFormula₂ CotreeRel.le w v) ⊓
    BoundedFormula.all
      (((Relations.boundedFormula₂ CotreeRel.le z u') ⊓
        (Relations.boundedFormula₂ CotreeRel.le z v')) ⟹
        (Relations.boundedFormula₂ CotreeRel.le z w'))

/-- Finitary FO formula in `Language.cotree` defining the domain of the interpreted cograph
(the leaves, i.e., `lab2 x`). -/
def graphDomFormula : Language.cotree.Formula (Fin 1) :=
  Relations.boundedFormula₁ CotreeRel.lab2 (Term.var (Sum.inl 0))

/-- Finitary FO formula in `Language.cotree` defining the adjacency relation of the interpreted
cograph (`u ≠ v ∧ ∃ w, w = u ⊓ v ∧ lab1 w`). -/
def graphAdjFormula : Language.cotree.Formula (Fin 2) :=
  let u : Language.cotree.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let v : Language.cotree.Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let meetUV : Language.cotree.BoundedFormula (Fin 2) 1 :=
    BoundedFormula.relabel (fun t : Fin 3 =>
      match t with | 0 => Sum.inl (0 : Fin 2) | 1 => Sum.inl 1 | 2 => Sum.inr (0 : Fin 1))
      cotreeMeetFormula
  let lab1W : Language.cotree.BoundedFormula (Fin 2) 1 :=
    Relations.boundedFormula₁ CotreeRel.lab1 (Term.var (Sum.inr 0))
  (∼ (u =' v)) ⊓ BoundedFormula.ex (meetUV ⊓ lab1W)

/-- Finitary FO formula in `Language.graph` defining the composite isomorphism `G ≃ G(T(G))`
sending `u ↦ (u, u)`. -/
def cographBiInterpIsoFormula : Language.graph.Formula (Fin 3) :=
  let u : Language.graph.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let a : Language.graph.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let b : Language.graph.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 2)
  (a =' u) ⊓ (b =' u)

/-- Finitary FO formula in `Language.cotree` defining the composite isomorphism `T ≃ T(G(T))`
sending `w ↦ (u, v)/~` when either `lab2 w ∧ u = w ∧ v = w` or `¬ lab2 w ∧ lab2 u ∧ lab2 v ∧
u ≠ v ∧ w = u ⊓ v`. -/
def cotreeBiInterpIsoFormula : Language.cotree.Formula (Fin 3) :=
  let w : Language.cotree.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let u : Language.cotree.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 1)
  let v : Language.cotree.Term (Fin 3 ⊕ Fin 0) := Term.var (Sum.inl 2)
  let lab2W := Relations.boundedFormula₁ CotreeRel.lab2 w
  let lab2U := Relations.boundedFormula₁ CotreeRel.lab2 u
  let lab2V := Relations.boundedFormula₁ CotreeRel.lab2 v
  let meetUV : Language.cotree.Formula (Fin 3) :=
    Formula.relabel (fun t : Fin 3 => match t with | 0 => 1 | 1 => 2 | 2 => 0) cotreeMeetFormula
  (lab2W ⊓ (u =' w) ⊓ (v =' w)) ⊔ ((∼ lab2W) ⊓ lab2U ⊓ lab2V ⊓ (∼ (u =' v)) ⊓ meetUV)

/-- Helper: map a pair `(u, v) : V × V` to the robust module it represents in `decompTree G hG`:
`{u}` if `u = v`, and `leastStrongModule G u v` if `u ≠ v`. -/
@[expose] noncomputable def pairToRobustModule {V : Type*} (G : SimpleGraph V) (u v : V) :
    RobustModule G := by
  classical
  exact if h : u = v then
    ⟨{u}, .inl ⟨u, rfl⟩⟩
  else
    ⟨leastStrongModule G u v, .inr ⟨u, v, h, rfl⟩⟩

theorem pairToRobustModule_val_self {V : Type*} (G : SimpleGraph V) (u : V) :
    (pairToRobustModule G u u).val = {u} := by
  simp [pairToRobustModule]

theorem pairToRobustModule_val_of_ne {V : Type*} (G : SimpleGraph V) {u v : V} (h : u ≠ v) :
    (pairToRobustModule G u v).val = leastStrongModule G u v := by
  simp [pairToRobustModule, h]

theorem pairToRobustModule_val {V : Type*} (G : SimpleGraph V) (u v : V) :
    (pairToRobustModule G u v).val =
      let _ := Classical.dec
      if u = v then {u} else leastStrongModule G u v := by
  by_cases h : u = v <;> simp [pairToRobustModule, h]

/-- **Theorem 4.10 (FO interpretation of `decompTree G hG` in `G`)**:
On any cograph `G` (equipped with `SimpleGraph.structure`), the finitary FO formulas
`treeEquivFormula`, `treeLeFormula`, `treeLab0Formula`, `treeLab1Formula`, `treeLab2Formula`
define the exact quotient equivalence, tree order, and labels of `decompTree G hG` via
`pairToRobustModule G`. -/
theorem decompTree_fo_interpretation {V : Type*} (G : SimpleGraph V)
    (hG : IsEmpty (pathGraph 4 ↪g G)) :
    let _ : Language.graph.Structure V := G.structure
    (∀ u v u' v' : V,
      treeEquivFormula.Realize ![u, v, u', v'] ↔
        pairToRobustModule G u v = pairToRobustModule G u' v') ∧
    (∀ u v u' v' : V,
      treeLeFormula.Realize ![u, v, u', v'] ↔
        (decompTree G hG).order.le (pairToRobustModule G u v) (pairToRobustModule G u' v')) ∧
    (∀ u v : V,
      treeLab0Formula.Realize ![u, v] ↔ (decompTree G hG).label (pairToRobustModule G u v) = 0) ∧
    (∀ u v : V,
      treeLab1Formula.Realize ![u, v] ↔ (decompTree G hG).label (pairToRobustModule G u v) = 1) ∧
    (∀ u v : V,
      treeLab2Formula.Realize ![u, v] ↔
        (decompTree G hG).label (pairToRobustModule G u v) = 2) := by
  classical
  let _ : Language.graph.Structure V := G.structure
  have hS : ∀ (a b w : V), a ≠ b →
      (leastStrongModuleFormula.Realize ![a, b, w] ↔ w ∈ leastStrongModule G a b) := by
    intro a b w hab
    exact leastStrongModuleFormula_realize_iff hG hab w
  have hEq_iff : ∀ u v u' v' : V,
      treeEquivFormula.Realize ![u, v, u', v'] ↔
        pairToRobustModule G u v = pairToRobustModule G u' v' := by
    intro u v u' v'
    simp only [treeEquivFormula, Formula.Realize, BoundedFormula.realize_sup,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_relabel,
      Term.realize_var, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have h1 : ∀ (ys : Fin 1 → V) (xs : Fin 0 → V),
        (BoundedFormula.Realize leastStrongModuleFormula
          (Sum.elim ![u, v, u', v'] ys ∘
            fun t : Fin 3 => match t with | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0)
          xs) ↔
        leastStrongModuleFormula.Realize ![u, v, ys 0] := fun ys xs => by
      have ha : (Sum.elim ![u, v, u', v'] ys ∘
            fun t : Fin 3 => match t with | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0) =
          ![u, v, ys 0] := by ext i; fin_cases i <;> rfl
      rw [ha, Subsingleton.elim xs _]; rfl
    have h2 : ∀ (ys : Fin 1 → V) (xs : Fin 0 → V),
        (BoundedFormula.Realize leastStrongModuleFormula
          (Sum.elim ![u, v, u', v'] ys ∘
            fun t : Fin 3 => match t with | 0 => Sum.inl 2 | 1 => Sum.inl 3 | 2 => Sum.inr 0)
          xs) ↔
        leastStrongModuleFormula.Realize ![u', v', ys 0] := fun ys xs => by
      have ha : (Sum.elim ![u, v, u', v'] ys ∘
            fun t : Fin 3 => match t with | 0 => Sum.inl 2 | 1 => Sum.inl 3 | 2 => Sum.inr 0) =
          ![u', v', ys 0] := by ext i; fin_cases i <;> rfl
      rw [ha, Subsingleton.elim xs _]; rfl
    simp only [h1, h2, Function.comp_apply, Fin.castAdd_zero, Fin.cast_refl, Fin.snoc_zero]
    have hrm_eq : ∀ A B : RobustModule G, A = B ↔ A.val = B.val :=
      fun _ _ => ⟨congrArg Subtype.val, Subtype.ext⟩
    rw [hrm_eq]
    by_cases huv : u = v <;> by_cases hu'v' : u' = v'
    · simp only [huv, hu'v', pairToRobustModule, ↓reduceDIte,
        Set.singleton_eq_singleton_iff, true_and, not_true_eq_false, false_and, or_false]
    · simp only [huv, hu'v', pairToRobustModule, ↓reduceDIte, and_false, false_and,
        not_true_eq_false, or_false, false_iff]
      intro heq
      have h1' : u' ∈ ({v} : Set V) := heq ▸ fun _ hS => hS.2.1
      have h2' : v' ∈ ({v} : Set V) := heq ▸ fun _ hS => hS.2.2
      exact hu'v' ((Set.mem_singleton_iff.mp h1').trans (Set.mem_singleton_iff.mp h2').symm)
    · simp only [huv, hu'v', pairToRobustModule, ↓reduceDIte, false_and, not_true_eq_false,
        and_false, or_false, false_iff]
      intro heq
      have h1' : u ∈ ({v'} : Set V) := heq.symm ▸ fun _ hS => hS.2.1
      have h2' : v ∈ ({v'} : Set V) := heq.symm ▸ fun _ hS => hS.2.2
      exact huv ((Set.mem_singleton_iff.mp h1').trans (Set.mem_singleton_iff.mp h2').symm)
    · simp only [huv, hu'v', pairToRobustModule, ↓reduceDIte, false_and, not_false_eq_true,
        true_and, false_or]
      constructor
      · intro hall
        ext w
        rw [← hS u v w huv, ← hS u' v' w hu'v']
        exact hall w
      · intro heq w
        rw [hS u v w huv, hS u' v' w hu'v', heq]
  refine ⟨hEq_iff, ?_, ?_, ?_, ?_⟩
  · intro u v u' v'
    rw [decompTree_order_le]
    simp only [treeLeFormula, Formula.Realize, BoundedFormula.realize_sup,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_relabel,
      strongModAt, Term.realize_var, Sum.elim_inl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hEq' : ∀ (xs : Fin 0 → V), BoundedFormula.Realize treeEquivFormula ![u, v, u', v'] xs ↔
        pairToRobustModule G u v = pairToRobustModule G u' v' := fun xs => by
      rw [Subsingleton.elim xs (@default (Fin 0 → V) Unique.instInhabited)]
      exact hEq_iff u v u' v'
    have h0 : ∀ (xs : Fin 0 → V), BoundedFormula.Realize
        (Formula.relabel (fun t : Fin 3 => match t with | 0 => 0 | 1 => 1 | 2 => 2)
          leastStrongModuleFormula) ![u, v, u', v'] xs ↔
        leastStrongModuleFormula.Realize ![u, v, u'] := fun xs => by
      rw [Subsingleton.elim xs (@default (Fin 0 → V) Unique.instInhabited)]
      have hr := @Formula.realize_relabel Language.graph V G.structure (Fin 3) (Fin 4)
        leastStrongModuleFormula (fun t : Fin 3 => match t with | 0 => 0 | 1 => 1 | 2 => 2)
        ![u, v, u', v']
      have ha : (![u, v, u', v'] ∘ fun t : Fin 3 => match t with | 0 => 0 | 1 => 1 | 2 => 2) =
          ![u, v, u'] := by ext i; fin_cases i <;> rfl
      rw [ha] at hr
      exact hr
    have h1 : ∀ (ys : Fin 1 → V) (xs : Fin 0 → V),
        (BoundedFormula.Realize leastStrongModuleFormula
          (Sum.elim ![u, v, u', v'] ys ∘
            fun t : Fin 3 => match t with | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0)
          xs) ↔
        leastStrongModuleFormula.Realize ![u, v, ys 0] := fun ys xs => by
      have ha : (Sum.elim ![u, v, u', v'] ys ∘
            fun t : Fin 3 => match t with | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0) =
          ![u, v, ys 0] := by ext i; fin_cases i <;> rfl
      rw [ha, Subsingleton.elim xs _]; rfl
    have h2 : ∀ (ys : Fin 1 → V) (xs : Fin 0 → V),
        (BoundedFormula.Realize leastStrongModuleFormula
          (Sum.elim ![u, v, u', v'] ys ∘
            fun t : Fin 3 => match t with | 0 => Sum.inl 2 | 1 => Sum.inl 3 | 2 => Sum.inr 0)
          xs) ↔
        leastStrongModuleFormula.Realize ![u', v', ys 0] := fun ys xs => by
      have ha : (Sum.elim ![u, v, u', v'] ys ∘
            fun t : Fin 3 => match t with | 0 => Sum.inl 2 | 1 => Sum.inl 3 | 2 => Sum.inr 0) =
          ![u', v', ys 0] := by ext i; fin_cases i <;> rfl
      rw [ha, Subsingleton.elim xs _]; rfl
    have hrm_eq : ∀ A B : RobustModule G, A = B ↔ A.val = B.val :=
      fun _ _ => ⟨congrArg Subtype.val, Subtype.ext⟩
    simp only [hEq', h0, h1, h2, hrm_eq, Function.comp_apply, Fin.castAdd_zero, Fin.cast_refl,
      Fin.snoc_zero]
    by_cases huv : u = v <;> by_cases hu'v' : u' = v'
    · simp only [huv, hu'v', pairToRobustModule, ↓reduceDIte,
        Set.singleton_eq_singleton_iff, not_true_eq_false, false_and, or_false,
        Set.singleton_subset_iff, Set.mem_singleton_iff, eq_comm]
    · simp only [huv, hu'v', pairToRobustModule, ↓reduceDIte, not_true_eq_false, false_and,
        or_false]
      constructor
      · intro hEq; rw [hEq]
      · intro hsub
        have h1' : u' ∈ ({v} : Set V) := hsub (fun _ hS => hS.2.1)
        have h2' : v' ∈ ({v} : Set V) := hsub (fun _ hS => hS.2.2)
        exact absurd ((Set.mem_singleton_iff.mp h1').trans (Set.mem_singleton_iff.mp h2').symm)
          hu'v'
    · simp only [huv, hu'v', pairToRobustModule, ↓reduceDIte, not_false_eq_true, true_and,
        not_true_eq_false, false_and, or_false, Set.singleton_subset_iff]
      rw [hS u v v' huv]
      constructor
      · rintro (heq | hmem)
        · exact heq ▸ Set.mem_singleton v'
        · exact hmem
      · intro hmem; exact .inr hmem
    · simp only [huv, hu'v', pairToRobustModule, ↓reduceDIte, not_false_eq_true, true_and,
        false_and, or_false]
      constructor
      · rintro (heq | hall)
        · rw [heq]
        · intro w hw
          exact (hS u v w huv).mp (hall w ((hS u' v' w hu'v').mpr hw))
      · intro hsub
        right
        intro w hw
        exact (hS u v w huv).mpr (hsub ((hS u' v' w hu'v').mp hw))
  · intro u v
    simp only [treeLab0Formula, Formula.Realize, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      Relations.boundedFormula₂, BoundedFormula.realize_rel, Term.realize_var, Sum.elim_inl,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hadj_iff : @Structure.RelMap Language.graph V G.structure 2 Language.adj
        (fun i : Fin 2 => @Term.realize Language.graph V G.structure _
          (Sum.elim ![u, v] (default : Fin 0 → V))
          (![Term.var (Sum.inl 0), Term.var (Sum.inl 1)] i)) ↔ G.Adj u v := by
      have ha : (fun i : Fin 2 => @Term.realize Language.graph V G.structure _
          (Sum.elim ![u, v] (default : Fin 0 → V))
          (![Term.var (Sum.inl 0), Term.var (Sum.inl 1)] i)) = ![u, v] := by
        ext i; fin_cases i <;> rfl
      rw [ha]; rfl
    rw [hadj_iff]
    by_cases huv : u = v
    · simp only [huv, pairToRobustModule, ↓reduceDIte, decompTree_label_singleton,
        not_true_eq_false, false_and, false_iff]
      decide
    · simp only [huv, pairToRobustModule, ↓reduceDIte, not_false_eq_true, true_and]
      by_cases hadj : G.Adj u v
      · simp [hadj, decompTree_label_pair_eq_one G hG huv hadj]
      · simp [hadj, decompTree_label_pair_eq_zero G hG huv hadj]
  · intro u v
    simp only [treeLab1Formula, Formula.Realize, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      Relations.boundedFormula₂, BoundedFormula.realize_rel, Term.realize_var, Sum.elim_inl,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hadj_iff : @Structure.RelMap Language.graph V G.structure 2 Language.adj
        (fun i : Fin 2 => @Term.realize Language.graph V G.structure _
          (Sum.elim ![u, v] (default : Fin 0 → V))
          (![Term.var (Sum.inl 0), Term.var (Sum.inl 1)] i)) ↔ G.Adj u v := by
      have ha : (fun i : Fin 2 => @Term.realize Language.graph V G.structure _
          (Sum.elim ![u, v] (default : Fin 0 → V))
          (![Term.var (Sum.inl 0), Term.var (Sum.inl 1)] i)) = ![u, v] := by
        ext i; fin_cases i <;> rfl
      rw [ha]; rfl
    rw [hadj_iff]
    by_cases huv : u = v
    · simp only [huv, pairToRobustModule, ↓reduceDIte, decompTree_label_singleton,
        not_true_eq_false, false_and, false_iff]
      decide
    · simp only [huv, pairToRobustModule, ↓reduceDIte, not_false_eq_true, true_and]
      by_cases hadj : G.Adj u v
      · simp [hadj, decompTree_label_pair_eq_one G hG huv hadj]
      · simp [hadj, decompTree_label_pair_eq_zero G hG huv hadj]
  · intro u v
    simp only [treeLab2Formula, Formula.Realize, BoundedFormula.realize_bdEqual,
      Term.realize_var, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases huv : u = v
    · simp only [huv, pairToRobustModule, ↓reduceDIte, decompTree_label_singleton]
    · simp only [huv, pairToRobustModule, ↓reduceDIte, false_iff]
      by_cases hadj : G.Adj u v
      · rw [decompTree_label_pair_eq_one G hG huv hadj]; decide
      · rw [decompTree_label_pair_eq_zero G hG huv hadj]; decide

/-- **Theorem 4.10 (FO interpretation of `graphOfCotree T` in `T` and bi-interpretation
isomorphisms)**: On any cotree `T : Cotree ℕ`, the finitary FO formulas `graphDomFormula`,
`graphAdjFormula`, and `cotreeBiInterpIsoFormula` define the exact leaf domain, adjacency relation
of `graphOfCotree T`, and composite tree isomorphism `T ≃ T(G(T))`. -/
theorem cotree_fo_interpretation (T : Cotree ℕ) :
    let _ : Language.cotree.Structure ℕ := T.toConfig.toStructure
    (∀ u v w : ℕ, cotreeMeetFormula.Realize ![u, v, w] ↔ w = T.order.inf u v) ∧
    (∀ x : ℕ, graphDomFormula.Realize ![x] ↔ T.label x = 2) ∧
    (∀ u v : {x : ℕ // T.label x = 2},
      graphAdjFormula.Realize ![u.1, v.1] ↔ (graphOfCotree T).Adj u v) ∧
    (∀ w u v : ℕ,
      cotreeBiInterpIsoFormula.Realize ![w, u, v] ↔
        (T.label w = 2 ∧ u = w ∧ v = w) ∨
        (T.label w ≠ 2 ∧ T.label u = 2 ∧ T.label v = 2 ∧ u ≠ v ∧ w = T.order.inf u v)) := by
  have hle : ∀ x y : ℕ,
      @Structure.RelMap Language.cotree ℕ T.toConfig.toStructure 2
        (CotreeRel.le : Language.cotree.Relations 2) ![x, y] ↔ T.order.le x y := fun x y =>
    (toStructure_relMap T.toConfig (CotreeRel.le : Language.cotree.Relations 2) ![x, y]).trans
      (eval_cotree_toConfig_le T ![x, y])
  have hl1 : ∀ x : ℕ,
      @Structure.RelMap Language.cotree ℕ T.toConfig.toStructure 1
        (CotreeRel.lab1 : Language.cotree.Relations 1) ![x] ↔ T.label x = 1 := fun x =>
    (toStructure_relMap T.toConfig (CotreeRel.lab1 : Language.cotree.Relations 1) ![x]).trans
      (eval_cotree_toConfig_lab1 T ![x])
  have hl2 : ∀ x : ℕ,
      @Structure.RelMap Language.cotree ℕ T.toConfig.toStructure 1
        (CotreeRel.lab2 : Language.cotree.Relations 1) ![x] ↔ T.label x = 2 := fun x =>
    (toStructure_relMap T.toConfig (CotreeRel.lab2 : Language.cotree.Relations 1) ![x]).trans
      (eval_cotree_toConfig_lab2 T ![x])
  have hrel2 : ∀ {α : Type} {n : ℕ} (v : α → ℕ) (xs : Fin n → ℕ)
      (t₁ t₂ : Language.cotree.Term (α ⊕ Fin n)),
      @BoundedFormula.Realize Language.cotree ℕ T.toConfig.toStructure α n
        (Relations.boundedFormula₂ (L := Language.cotree)
          (CotreeRel.le : Language.cotree.Relations 2) t₁ t₂) v xs ↔
        T.order.le (@Term.realize Language.cotree ℕ T.toConfig.toStructure _ (Sum.elim v xs) t₁)
          (@Term.realize Language.cotree ℕ T.toConfig.toStructure _ (Sum.elim v xs) t₂) := by
    intro α n v xs t₁ t₂
    change @Structure.RelMap Language.cotree ℕ T.toConfig.toStructure 2
      (CotreeRel.le : Language.cotree.Relations 2)
      (fun i : Fin 2 =>
        @Term.realize Language.cotree ℕ T.toConfig.toStructure _ (Sum.elim v xs) (![t₁, t₂] i)) ↔ _
    have ha : (fun i : Fin 2 =>
          @Term.realize Language.cotree ℕ T.toConfig.toStructure _ (Sum.elim v xs) (![t₁, t₂] i)) =
        ![@Term.realize Language.cotree ℕ T.toConfig.toStructure _ (Sum.elim v xs) t₁,
          @Term.realize Language.cotree ℕ T.toConfig.toStructure _ (Sum.elim v xs) t₂] := by
      ext i; fin_cases i <;> rfl
    rw [ha]
    exact hle _ _
  have hrel1_1 : ∀ {α : Type} {n : ℕ} (v : α → ℕ) (xs : Fin n → ℕ)
      (t : Language.cotree.Term (α ⊕ Fin n)),
      @BoundedFormula.Realize Language.cotree ℕ T.toConfig.toStructure α n
        (Relations.boundedFormula₁ (L := Language.cotree)
          (CotreeRel.lab1 : Language.cotree.Relations 1) t) v xs ↔
        T.label (@Term.realize Language.cotree ℕ T.toConfig.toStructure _
          (Sum.elim v xs) t) = 1 := by
    intro α n v xs t
    change @Structure.RelMap Language.cotree ℕ T.toConfig.toStructure 1
      (CotreeRel.lab1 : Language.cotree.Relations 1)
      (fun i : Fin 1 =>
        @Term.realize Language.cotree ℕ T.toConfig.toStructure _ (Sum.elim v xs) (![t] i)) ↔ _
    have ha : (fun i : Fin 1 =>
          @Term.realize Language.cotree ℕ T.toConfig.toStructure _ (Sum.elim v xs) (![t] i)) =
        ![@Term.realize Language.cotree ℕ T.toConfig.toStructure _ (Sum.elim v xs) t] := by
      ext i; fin_cases i; rfl
    rw [ha]
    exact hl1 _
  have hrel1_2 : ∀ {α : Type} {n : ℕ} (v : α → ℕ) (xs : Fin n → ℕ)
      (t : Language.cotree.Term (α ⊕ Fin n)),
      @BoundedFormula.Realize Language.cotree ℕ T.toConfig.toStructure α n
        (Relations.boundedFormula₁ (L := Language.cotree)
          (CotreeRel.lab2 : Language.cotree.Relations 1) t) v xs ↔
        T.label (@Term.realize Language.cotree ℕ T.toConfig.toStructure _
          (Sum.elim v xs) t) = 2 := by
    intro α n v xs t
    change @Structure.RelMap Language.cotree ℕ T.toConfig.toStructure 1
      (CotreeRel.lab2 : Language.cotree.Relations 1)
      (fun i : Fin 1 =>
        @Term.realize Language.cotree ℕ T.toConfig.toStructure _ (Sum.elim v xs) (![t] i)) ↔ _
    have ha : (fun i : Fin 1 =>
          @Term.realize Language.cotree ℕ T.toConfig.toStructure _ (Sum.elim v xs) (![t] i)) =
        ![@Term.realize Language.cotree ℕ T.toConfig.toStructure _ (Sum.elim v xs) t] := by
      ext i; fin_cases i; rfl
    rw [ha]
    exact hl2 _
  have hmeet : ∀ u v w : ℕ,
      @Formula.Realize Language.cotree ℕ T.toConfig.toStructure _ cotreeMeetFormula ![u, v, w] ↔
        w = T.order.inf u v := by
    intro u v w
    simp only [cotreeMeetFormula, Formula.Realize, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, hrel2,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    constructor
    · rintro ⟨⟨hwu, hwv⟩, hmax⟩
      exact T.order.le_antisymm _ _ (T.order.le_inf _ _ _ hwu hwv)
        (hmax (T.order.inf u v) ⟨T.order.inf_le_left u v, T.order.inf_le_right u v⟩)
    · rintro rfl
      exact ⟨⟨T.order.inf_le_left u v, T.order.inf_le_right u v⟩,
        fun z ⟨hzu, hzv⟩ => T.order.le_inf z u v hzu hzv⟩
  refine ⟨hmeet, fun x => ?_, fun u v => ?_, fun w u v => ?_⟩
  · simp only [graphDomFormula, Formula.Realize, hrel1_2,
      Term.realize_var, Sum.elim_inl, Matrix.cons_val_zero]
  · simp only [graphAdjFormula, Formula.Realize, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, BoundedFormula.realize_ex,
      BoundedFormula.realize_relabel, hrel1_1, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hm : ∀ (ys : Fin 1 → ℕ) (xs : Fin 0 → ℕ),
        (@BoundedFormula.Realize Language.cotree ℕ T.toConfig.toStructure _ _ cotreeMeetFormula
          (Sum.elim ![u.1, v.1] ys ∘
            fun t : Fin 3 => match t with | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0)
          xs) ↔
        ys 0 = T.order.inf u.1 v.1 := fun ys xs => by
      have harg : (Sum.elim ![u.1, v.1] ys ∘
            fun t : Fin 3 => match t with | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0) =
          ![u.1, v.1, ys 0] := by ext i; fin_cases i <;> rfl
      rw [harg, Subsingleton.elim xs (@default (Fin 0 → ℕ) Unique.instInhabited)]
      exact hmeet u.1 v.1 (ys 0)
    simp only [hm, graphOfCotree_adj, Function.comp_apply, Fin.castAdd_zero, Fin.cast_refl,
      Fin.snoc_zero]
    constructor
    · rintro ⟨hne, w, rfl, hw1⟩
      exact ⟨fun h => hne (congrArg Subtype.val h), hw1⟩
    · rintro ⟨hne, h1⟩
      exact ⟨fun h => hne (Subtype.ext h), T.order.inf u.1 v.1, rfl, h1⟩
  · simp only [cotreeBiInterpIsoFormula, Formula.Realize, BoundedFormula.realize_sup,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      hrel1_2, Term.realize_var, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hm : ∀ (xs : Fin 0 → ℕ),
        @BoundedFormula.Realize Language.cotree ℕ T.toConfig.toStructure (Fin 3) 0
          (Formula.relabel (fun t : Fin 3 => match t with | 0 => 1 | 1 => 2 | 2 => 0)
            cotreeMeetFormula) ![w, u, v] xs ↔
        w = T.order.inf u v := fun xs => by
      rw [Subsingleton.elim xs (@default (Fin 0 → ℕ) Unique.instInhabited)]
      have h1 := @Formula.realize_relabel Language.cotree ℕ T.toConfig.toStructure (Fin 3) (Fin 3)
        cotreeMeetFormula (fun t : Fin 3 => match t with | 0 => 1 | 1 => 2 | 2 => 0) ![w, u, v]
      have harg : (![w, u, v] ∘ fun t : Fin 3 => match t with | 0 => 1 | 1 => 2 | 2 => 0) =
          ![u, v, w] := by ext i; fin_cases i <;> rfl
      rw [harg] at h1
      exact h1.trans (hmeet u v w)
    simp only [hm, and_assoc]

end Theorem410FO

end Papers.arxiv_2512_09832
