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

public import Papers.arxiv_2512_09832.CotreeFormulas

/-!
# Borel Functors Between Cographs and Cotrees (Theorem 4.10)

This module constructs the Borel functors `cographToCotreeFunctor` and `cotreeToCographFunctor`
between `FreeClass (pathGraph 4)` and `CotreeClass` realizing the uniform first-order
bi-interpretation of Theorem 4.10.
-/

public section

open FirstOrder FirstOrder.Language MeasureTheory SimpleGraph TauCeti
open TauCeti.RelationalConfiguration
open scoped Pointwise

namespace Papers.arxiv_2512_09832

/-! ### 4. Theorem 4.10 (BBF-equivalence between `FreeClass (pathGraph 4)` and `CotreeClass`) -/

section Theorem410BBF

/-- Helper: a `Bool`-valued map is measurable if its `{true}` preimage is measurable. -/
theorem measurable_bool_of_true {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Bool}
    (h : MeasurableSet (f ⁻¹' {true})) : Measurable f := by
  classical
  intro s _
  have hEq : f ⁻¹' s =
      (if true ∈ s then f ⁻¹' {true} else ∅) ∪
      (if false ∈ s then (f ⁻¹' {true})ᶜ else ∅) := by
    ext ω
    cases hω : f ω <;> simp [hω]
  rw [hEq]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact h
    · exact MeasurableSet.empty
  · split_ifs
    · exact h.compl
    · exact MeasurableSet.empty

/-- For a simple-graph configuration `c`, its `RelationalConfiguration.toStructure` coincides with
`(c.toSimpleGraph hc).structure`. -/
theorem cotree_toStructure_eq_toSimpleGraph_structure {c : RelationalConfiguration Language.graph ℕ}
    (hc : IsSimpleGraph c) : c.toStructure = (c.toSimpleGraph hc).structure := by
  refine Structure.ext (funext fun _ => funext fun (f : Empty) => f.elim)
    (funext fun _ => funext fun R => ?_)
  cases R
  funext x
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx]
  apply propext
  change @Structure.RelMap Language.graph ℕ c.toStructure 2 Language.adj ![x 0, x 1] ↔
    (c.toSimpleGraph hc).Adj (x 0) (x 1)
  rw [toStructure_relMap, toSimpleGraph_adj, eval_atom_adj_eq_adjAtom_of_isSimpleGraph hc]

/-- Predicate on `ℕ` identifying minimal code representatives `k = Nat.pair u v` of robust modules
in a graph configuration `c`: `k` is minimal iff no `k' < k` satisfies `treeEquivFormula`. -/
@[expose] def isMinTreeNode (c : RelationalConfiguration Language.graph ℕ) (k : ℕ) : Prop :=
  let _ : Language.graph.Structure ℕ := c.toStructure
  ∀ k' < k, ¬ treeEquivFormula.Realize ![k'.unpair.1, k'.unpair.2, k.unpair.1, k.unpair.2]

theorem measurableSet_isMinTreeNode (k : ℕ) :
    MeasurableSet {c : RelationalConfiguration Language.graph ℕ | isMinTreeNode c k} := by
  have hEq : {c : RelationalConfiguration Language.graph ℕ | isMinTreeNode c k} =
      ⋂ k' : Fin k,
        {c : RelationalConfiguration Language.graph ℕ |
          @BoundedFormula.Realize Language.graph ℕ c.toStructure (Fin 4) 0 treeEquivFormula
            ![k'.1.unpair.1, k'.1.unpair.2, k.unpair.1, k.unpair.2] ![]}ᶜ := by
    ext c
    simp only [Set.mem_ofPred_eq, isMinTreeNode, Set.mem_iInter, Set.mem_compl_iff]
    refine ⟨fun h ⟨k', hk'⟩ => ?_, fun h k' hk' => ?_⟩
    · rw [Subsingleton.elim (![] : Fin 0 → ℕ) (@default (Fin 0 → ℕ) Unique.instInhabited)]
      exact h k' hk'
    · have := h ⟨k', hk'⟩
      rw [Subsingleton.elim (![] : Fin 0 → ℕ) (@default (Fin 0 → ℕ) Unique.instInhabited)] at this
      exact this
  rw [hEq]
  exact MeasurableSet.iInter fun k' =>
    (measurableSet_realize_boundedFormula treeEquivFormula
      ![k'.1.unpair.1, k'.1.unpair.2, k.unpair.1, k.unpair.2] ![]).compl

/-- For every cograph configuration `c ∈ FreeClass (pathGraph 4)`, there are infinitely many
minimal node codes (`Nat.pair u u` for each `u : ℕ` represents a distinct leaf `{u}`). -/
theorem infinite_isMinTreeNode {c : RelationalConfiguration Language.graph ℕ}
    (hc : c ∈ FreeClass (pathGraph 4)) :
    {k : ℕ | isMinTreeNode c k}.Infinite := by
  classical
  have hsg : IsSimpleGraph c := (mem_freeClass_iff.mp hc).1
  have hfree : IsEmpty (pathGraph 4 ↪g c.toSimpleGraph hsg) := (mem_freeClass_iff.mp hc).2
  have hstr : c.toStructure = (c.toSimpleGraph hsg).structure :=
    cotree_toStructure_eq_toSimpleGraph_structure hsg
  have heq_iff : ∀ k₁ k₂ : ℕ,
      (@Formula.Realize Language.graph ℕ c.toStructure _ treeEquivFormula
        ![k₁.unpair.1, k₁.unpair.2, k₂.unpair.1, k₂.unpair.2]) ↔
      pairToRobustModule (c.toSimpleGraph hsg) k₁.unpair.1 k₁.unpair.2 =
        pairToRobustModule (c.toSimpleGraph hsg) k₂.unpair.1 k₂.unpair.2 := by
    intro k₁ k₂
    rw [hstr]
    exact (decompTree_fo_interpretation (c.toSimpleGraph hsg) hfree).1 _ _ _ _
  have hdiag : ∀ u : ℕ, isMinTreeNode c (Nat.pair u u) := by
    intro u k' hk' hrel
    rw [heq_iff] at hrel
    have hval := congrArg Subtype.val hrel
    rw [Nat.unpair_pair, pairToRobustModule_val_self] at hval
    by_cases h1 : k'.unpair.1 = k'.unpair.2
    · rw [← h1, pairToRobustModule_val_self, Set.singleton_eq_singleton_iff] at hval
      have : k' = Nat.pair u u := by
        rw [← Nat.pair_unpair k', ← h1, hval]
      omega
    · rw [pairToRobustModule_val_of_ne _ h1] at hval
      have ha : k'.unpair.1 ∈ ({u} : Set ℕ) := hval ▸ fun _ hS => hS.2.1
      have hb : k'.unpair.2 ∈ ({u} : Set ℕ) := hval ▸ fun _ hS => hS.2.2
      exact h1 ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)
  refine Set.infinite_of_injective_forall_mem (f := fun u => Nat.pair u u) ?_ hdiag
  intro u v huv
  have := congrArg (fun n => n.unpair.1) huv
  simpa using this

/-- Canonical Borel bijection `ℕ ≃ RobustModule (c.toSimpleGraph ...)` for a cograph `c`, sending
`n` to the robust module represented by `nthSat isMinTreeNode c n`. -/
@[expose] noncomputable def cographNodeEquiv {c : RelationalConfiguration Language.graph ℕ}
    (hc : c ∈ FreeClass (pathGraph 4)) :
    ℕ ≃ RobustModule (c.toSimpleGraph (mem_freeClass_iff.mp hc).1) := by
  classical
  have hsg : IsSimpleGraph c := (mem_freeClass_iff.mp hc).1
  have hfree : IsEmpty (pathGraph 4 ↪g c.toSimpleGraph hsg) := (mem_freeClass_iff.mp hc).2
  have hinf := infinite_isMinTreeNode hc
  have hstr : c.toStructure = (c.toSimpleGraph hsg).structure :=
    cotree_toStructure_eq_toSimpleGraph_structure hsg
  have heq_iff : ∀ k₁ k₂ : ℕ,
      (@Formula.Realize Language.graph ℕ c.toStructure _ treeEquivFormula
        ![k₁.unpair.1, k₁.unpair.2, k₂.unpair.1, k₂.unpair.2]) ↔
      pairToRobustModule (c.toSimpleGraph hsg) k₁.unpair.1 k₁.unpair.2 =
        pairToRobustModule (c.toSimpleGraph hsg) k₂.unpair.1 k₂.unpair.2 := by
    intro k₁ k₂
    rw [hstr]
    exact (decompTree_fo_interpretation (c.toSimpleGraph hsg) hfree).1 _ _ _ _
  let toM : ℕ → RobustModule (c.toSimpleGraph hsg) := fun n =>
    let k := nthSat isMinTreeNode c n
    pairToRobustModule (c.toSimpleGraph hsg) k.unpair.1 k.unpair.2
  have hinj : Function.Injective toM := by
    intro m n hmn
    have hm : isMinTreeNode c (Nat.nth (isMinTreeNode c) m) := Nat.nth_mem_of_infinite hinf m
    have hn : isMinTreeNode c (Nat.nth (isMinTreeNode c) n) := Nat.nth_mem_of_infinite hinf n
    dsimp only [toM] at hmn
    rw [nthSat_of_infinite hinf, nthSat_of_infinite hinf] at hmn
    have heq_k : Nat.nth (isMinTreeNode c) m = Nat.nth (isMinTreeNode c) n := by
      rcases lt_trichotomy (Nat.nth (isMinTreeNode c) m) (Nat.nth (isMinTreeNode c) n) with
        hlt | heq | hgt
      · exact absurd ((heq_iff _ _).mpr hmn) (hn _ hlt)
      · exact heq
      · exact absurd ((heq_iff _ _).mpr hmn.symm) (hm _ hgt)
    exact (Nat.nth_strictMono hinf).injective heq_k
  have hsurj : Function.Surjective toM := by
    intro M
    have hex : ∃ k : ℕ, pairToRobustModule (c.toSimpleGraph hsg) k.unpair.1 k.unpair.2 = M := by
      rcases M with ⟨S, ⟨u, rfl⟩ | ⟨u, v, huv, rfl⟩⟩
      · exact ⟨Nat.pair u u, Subtype.ext (by rw [Nat.unpair_pair, pairToRobustModule_val_self])⟩
      · exact ⟨Nat.pair u v,
          Subtype.ext (by rw [Nat.unpair_pair, pairToRobustModule_val_of_ne _ huv])⟩
    let k := Nat.find hex
    have hk : pairToRobustModule (c.toSimpleGraph hsg) k.unpair.1 k.unpair.2 = M :=
      Nat.find_spec hex
    have hkmin : isMinTreeNode c k := fun k' hk' hrel =>
      Nat.find_min hex hk' (((heq_iff k' k).mp hrel).trans hk)
    refine ⟨Nat.count (isMinTreeNode c) k, ?_⟩
    dsimp only [toM]
    rw [nthSat_of_infinite hinf, Nat.nth_count hkmin, hk]
  exact Equiv.ofBijective toM ⟨hinj, hsurj⟩

/-- The `Language.cotree` structure defined on `ℕ` from a graph configuration `c` via the FO
interpretation formulas. -/
@[instance_reducible] noncomputable def cographToCotreeStructure
    (c : RelationalConfiguration Language.graph ℕ) : Language.cotree.Structure ℕ where
  funMap := fun {_} (f : Empty) => Empty.elim f
  RelMap := fun {_} R x =>
    let _ : Language.graph.Structure ℕ := c.toStructure
    let node := nthSat isMinTreeNode c
    match R with
    | .le =>
      let k₀ := node (x 0)
      let k₁ := node (x 1)
      treeLeFormula.Realize ![k₀.unpair.1, k₀.unpair.2, k₁.unpair.1, k₁.unpair.2]
    | .lab0 =>
      let k₀ := node (x 0)
      treeLab0Formula.Realize ![k₀.unpair.1, k₀.unpair.2]
    | .lab1 =>
      let k₀ := node (x 0)
      treeLab1Formula.Realize ![k₀.unpair.1, k₀.unpair.2]
    | .lab2 =>
      let k₀ := node (x 0)
      treeLab2Formula.Realize ![k₀.unpair.1, k₀.unpair.2]

/-- The Borel object map `cographToCotreeObj : RelationalConfiguration Language.graph ℕ →
RelationalConfiguration Language.cotree ℕ`. -/
noncomputable def cographToCotreeObj (c : RelationalConfiguration Language.graph ℕ) :
    RelationalConfiguration Language.cotree ℕ :=
  @ofStructure Language.cotree ℕ (cographToCotreeStructure c)

@[simp]
theorem eval_cographToCotreeObj_le (c : RelationalConfiguration Language.graph ℕ) (x : Fin 2 → ℕ) :
    (cographToCotreeObj c).eval (atom CotreeRel.le x) = true ↔
      @Formula.Realize Language.graph ℕ c.toStructure _ treeLeFormula
        ![(nthSat isMinTreeNode c (x 0)).unpair.1, (nthSat isMinTreeNode c (x 0)).unpair.2,
          (nthSat isMinTreeNode c (x 1)).unpair.1, (nthSat isMinTreeNode c (x 1)).unpair.2] := by
  classical
  rw [cographToCotreeObj, @eval_ofStructure Language.cotree ℕ (cographToCotreeStructure c) _
    CotreeRel.le x]
  simp; rfl

@[simp]
theorem eval_cographToCotreeObj_lab0 (c : RelationalConfiguration Language.graph ℕ)
    (x : Fin 1 → ℕ) :
    (cographToCotreeObj c).eval (atom CotreeRel.lab0 x) = true ↔
      @Formula.Realize Language.graph ℕ c.toStructure _ treeLab0Formula
        ![(nthSat isMinTreeNode c (x 0)).unpair.1, (nthSat isMinTreeNode c (x 0)).unpair.2] := by
  classical
  rw [cographToCotreeObj, @eval_ofStructure Language.cotree ℕ (cographToCotreeStructure c) _
    CotreeRel.lab0 x]
  simp; rfl

@[simp]
theorem eval_cographToCotreeObj_lab1 (c : RelationalConfiguration Language.graph ℕ)
    (x : Fin 1 → ℕ) :
    (cographToCotreeObj c).eval (atom CotreeRel.lab1 x) = true ↔
      @Formula.Realize Language.graph ℕ c.toStructure _ treeLab1Formula
        ![(nthSat isMinTreeNode c (x 0)).unpair.1, (nthSat isMinTreeNode c (x 0)).unpair.2] := by
  classical
  rw [cographToCotreeObj, @eval_ofStructure Language.cotree ℕ (cographToCotreeStructure c) _
    CotreeRel.lab1 x]
  simp; rfl

@[simp]
theorem eval_cographToCotreeObj_lab2 (c : RelationalConfiguration Language.graph ℕ)
    (x : Fin 1 → ℕ) :
    (cographToCotreeObj c).eval (atom CotreeRel.lab2 x) = true ↔
      @Formula.Realize Language.graph ℕ c.toStructure _ treeLab2Formula
        ![(nthSat isMinTreeNode c (x 0)).unpair.1, (nthSat isMinTreeNode c (x 0)).unpair.2] := by
  classical
  rw [cographToCotreeObj, @eval_ofStructure Language.cotree ℕ (cographToCotreeStructure c) _
    CotreeRel.lab2 x]
  simp; rfl

theorem measurable_cographToCotreeObj : Measurable cographToCotreeObj := by
  classical
  rw [RelationalConfiguration.measurable_iff]
  intro a
  have hnth : ∀ n, Measurable (fun c => nthSat isMinTreeNode c n) :=
    fun n => measurable_nthSat measurableSet_isMinTreeNode n
  induction a using Atom.induction_atom with
  | h R x =>
    refine measurable_bool_of_true ?_
    cases R with
    | le =>
      have hEq : (fun c => (cographToCotreeObj c).eval (atom CotreeRel.le x)) ⁻¹' {true} =
          ⋃ k₀ : ℕ, ⋃ k₁ : ℕ,
            ((fun c => nthSat isMinTreeNode c (x 0)) ⁻¹' {k₀}) ∩
            ((fun c => nthSat isMinTreeNode c (x 1)) ⁻¹' {k₁}) ∩
            {c | @BoundedFormula.Realize Language.graph ℕ c.toStructure (Fin 4) 0 treeLeFormula
              ![k₀.unpair.1, k₀.unpair.2, k₁.unpair.1, k₁.unpair.2] ![]} := by
        ext c
        simp only [Set.mem_preimage, Set.mem_singleton_iff, eval_cographToCotreeObj_le,
          Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro h
          refine ⟨nthSat isMinTreeNode c (x 0), nthSat isMinTreeNode c (x 1), ⟨rfl, rfl⟩, ?_⟩
          rwa [Subsingleton.elim (![] : Fin 0 → ℕ) (@default (Fin 0 → ℕ) Unique.instInhabited)]
        · rintro ⟨k₀, k₁, ⟨rfl, rfl⟩, h⟩
          rwa [Subsingleton.elim (![] : Fin 0 → ℕ) (@default (Fin 0 → ℕ) Unique.instInhabited)] at h
      rw [hEq]
      exact MeasurableSet.iUnion fun k₀ => MeasurableSet.iUnion fun k₁ =>
        (((hnth (x 0)) (measurableSet_singleton k₀)).inter
          ((hnth (x 1)) (measurableSet_singleton k₁))).inter
          (measurableSet_realize_boundedFormula treeLeFormula _ ![])
    | lab0 =>
      have hEq : (fun c => (cographToCotreeObj c).eval (atom CotreeRel.lab0 x)) ⁻¹' {true} =
          ⋃ k₀ : ℕ, ((fun c => nthSat isMinTreeNode c (x 0)) ⁻¹' {k₀}) ∩
            {c | @BoundedFormula.Realize Language.graph ℕ c.toStructure (Fin 2) 0 treeLab0Formula
              ![k₀.unpair.1, k₀.unpair.2] ![]} := by
        ext c
        simp only [Set.mem_preimage, Set.mem_singleton_iff, eval_cographToCotreeObj_lab0,
          Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro h
          refine ⟨nthSat isMinTreeNode c (x 0), rfl, ?_⟩
          rwa [Subsingleton.elim (![] : Fin 0 → ℕ) (@default (Fin 0 → ℕ) Unique.instInhabited)]
        · rintro ⟨k₀, rfl, h⟩
          rwa [Subsingleton.elim (![] : Fin 0 → ℕ) (@default (Fin 0 → ℕ) Unique.instInhabited)] at h
      rw [hEq]
      exact MeasurableSet.iUnion fun k₀ =>
        ((hnth (x 0)) (measurableSet_singleton k₀)).inter
          (measurableSet_realize_boundedFormula treeLab0Formula _ ![])
    | lab1 =>
      have hEq : (fun c => (cographToCotreeObj c).eval (atom CotreeRel.lab1 x)) ⁻¹' {true} =
          ⋃ k₀ : ℕ, ((fun c => nthSat isMinTreeNode c (x 0)) ⁻¹' {k₀}) ∩
            {c | @BoundedFormula.Realize Language.graph ℕ c.toStructure (Fin 2) 0 treeLab1Formula
              ![k₀.unpair.1, k₀.unpair.2] ![]} := by
        ext c
        simp only [Set.mem_preimage, Set.mem_singleton_iff, eval_cographToCotreeObj_lab1,
          Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro h
          refine ⟨nthSat isMinTreeNode c (x 0), rfl, ?_⟩
          rwa [Subsingleton.elim (![] : Fin 0 → ℕ) (@default (Fin 0 → ℕ) Unique.instInhabited)]
        · rintro ⟨k₀, rfl, h⟩
          rwa [Subsingleton.elim (![] : Fin 0 → ℕ) (@default (Fin 0 → ℕ) Unique.instInhabited)] at h
      rw [hEq]
      exact MeasurableSet.iUnion fun k₀ =>
        ((hnth (x 0)) (measurableSet_singleton k₀)).inter
          (measurableSet_realize_boundedFormula treeLab1Formula _ ![])
    | lab2 =>
      have hEq : (fun c => (cographToCotreeObj c).eval (atom CotreeRel.lab2 x)) ⁻¹' {true} =
          ⋃ k₀ : ℕ, ((fun c => nthSat isMinTreeNode c (x 0)) ⁻¹' {k₀}) ∩
            {c | @BoundedFormula.Realize Language.graph ℕ c.toStructure (Fin 2) 0 treeLab2Formula
              ![k₀.unpair.1, k₀.unpair.2] ![]} := by
        ext c
        simp only [Set.mem_preimage, Set.mem_singleton_iff, eval_cographToCotreeObj_lab2,
          Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro h
          refine ⟨nthSat isMinTreeNode c (x 0), rfl, ?_⟩
          rwa [Subsingleton.elim (![] : Fin 0 → ℕ) (@default (Fin 0 → ℕ) Unique.instInhabited)]
        · rintro ⟨k₀, rfl, h⟩
          rwa [Subsingleton.elim (![] : Fin 0 → ℕ) (@default (Fin 0 → ℕ) Unique.instInhabited)] at h
      rw [hEq]
      exact MeasurableSet.iUnion fun k₀ =>
        ((hnth (x 0)) (measurableSet_singleton k₀)).inter
          (measurableSet_realize_boundedFormula treeLab2Formula _ ![])

/-- On every cograph `c ∈ FreeClass (pathGraph 4)`, `cographToCotreeObj c` equals the transport of
`decompTree (c.toSimpleGraph ...) ...` along `(cographNodeEquiv hc).symm`, hence lies in
`CotreeClass`. -/
theorem cographToCotreeObj_eq {c : RelationalConfiguration Language.graph ℕ}
    (hc : c ∈ FreeClass (pathGraph 4)) :
    cographToCotreeObj c =
      ((decompTree (c.toSimpleGraph (mem_freeClass_iff.mp hc).1)
        (mem_freeClass_iff.mp hc).2).mapEquiv (cographNodeEquiv hc).symm).toConfig := by
  classical
  have hsg : IsSimpleGraph c := (mem_freeClass_iff.mp hc).1
  have hfree : IsEmpty (pathGraph 4 ↪g c.toSimpleGraph hsg) := (mem_freeClass_iff.mp hc).2
  have hstr : c.toStructure = (c.toSimpleGraph hsg).structure :=
    cotree_toStructure_eq_toSimpleGraph_structure hsg
  have hfo := decompTree_fo_interpretation (c.toSimpleGraph hsg) hfree
  ext a
  induction a using Atom.induction_atom with
  | h R x =>
    rw [Bool.eq_iff_iff]
    cases R with
    | le =>
      rw [eval_cographToCotreeObj_le, eval_cotree_toConfig_le]
      rw [hstr, hfo.2.1]
      rfl
    | lab0 =>
      rw [eval_cographToCotreeObj_lab0, eval_cotree_toConfig_lab0]
      rw [hstr, hfo.2.2.1]
      simp only [Cotree.mapEquiv_label, Equiv.symm_symm]
      rfl
    | lab1 =>
      rw [eval_cographToCotreeObj_lab1, eval_cotree_toConfig_lab1]
      rw [hstr, hfo.2.2.2.1]
      simp only [Cotree.mapEquiv_label, Equiv.symm_symm]
      rfl
    | lab2 =>
      rw [eval_cographToCotreeObj_lab2, eval_cotree_toConfig_lab2]
      rw [hstr, hfo.2.2.2.2]
      simp only [Cotree.mapEquiv_label, Equiv.symm_symm]
      rfl

theorem cographToCotreeObj_mem {c : RelationalConfiguration Language.graph ℕ}
    (hc : c ∈ FreeClass (pathGraph 4)) : cographToCotreeObj c ∈ CotreeClass :=
  ⟨_, (cographToCotreeObj_eq hc).symm⟩

/-- A graph isomorphism `g : G ≃g H` preserves least strong modules. -/
theorem iso_image_leastStrongModule {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (g : G ≃g H) (u v : V) :
    g '' leastStrongModule G u v = leastStrongModule H (g u) (g v) := by
  have himg_mod : ∀ S : Set V, IsModule G S ↔ IsModule H (g '' S) := fun S => by
    constructor
    · rintro hS _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ w hw
      have hwg : g.symm w ∉ S := fun h => hw ⟨g.symm w, h, g.apply_symm_apply w⟩
      have hiff := hS a ha b hb (g.symm w) hwg
      rw [← g.apply_symm_apply w, g.map_adj_iff, g.map_adj_iff]
      exact hiff
    · intro hS a ha b hb w hw
      have hwg : g w ∉ g '' S := fun ⟨z, hz, hzw⟩ => hw (g.injective hzw ▸ hz)
      have hiff := hS (g a) ⟨a, ha, rfl⟩ (g b) ⟨b, hb, rfl⟩ (g w) hwg
      rw [← g.map_adj_iff, ← g.map_adj_iff]
      exact hiff
  have himg_str : ∀ S : Set V, IsStrongModule G S ↔ IsStrongModule H (g '' S) := fun S => by
    refine ⟨fun ⟨hM, hO⟩ => ⟨(himg_mod S).mp hM, fun B hB hOv => ?_⟩,
      fun ⟨hM, hO⟩ => ⟨(himg_mod S).mpr hM, fun B hB hOv => ?_⟩⟩
    · have hB' : IsModule G (g.symm '' B) := by
        rw [himg_mod]
        have heq : g '' (g.symm '' B) = B := by ext y; simp [g.apply_symm_apply]
        rwa [heq]
      refine hO (g.symm '' B) hB' ⟨?_, ?_, ?_⟩
      · obtain ⟨y, ⟨x, hx, rfl⟩, hy2⟩ := hOv.1
        exact ⟨x, hx, ⟨g x, hy2, g.symm_apply_apply x⟩⟩
      · obtain ⟨y, ⟨x, hx, rfl⟩, hy2⟩ := Set.not_subset.mp hOv.2.1
        exact Set.not_subset.mpr ⟨x, hx, fun ⟨z, hz, hzx⟩ =>
          hy2 (by rw [← hzx, g.apply_symm_apply]; exact hz)⟩
      · obtain ⟨y, hy1, hy2⟩ := Set.not_subset.mp hOv.2.2
        exact Set.not_subset.mpr ⟨g.symm y, ⟨y, hy1, rfl⟩,
          fun hx => hy2 ⟨g.symm y, hx, g.apply_symm_apply y⟩⟩
    · refine hO (g '' B) ((himg_mod B).mp hB) ⟨?_, ?_, ?_⟩
      · obtain ⟨x, hx1, hx2⟩ := hOv.1
        exact ⟨g x, ⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩
      · obtain ⟨x, hx1, hx2⟩ := Set.not_subset.mp hOv.2.1
        exact Set.not_subset.mpr ⟨g x, ⟨x, hx1, rfl⟩,
          fun ⟨z, hz, hzx⟩ => hx2 (g.injective hzx ▸ hz)⟩
      · obtain ⟨x, hx1, hx2⟩ := Set.not_subset.mp hOv.2.2
        exact Set.not_subset.mpr ⟨g x, ⟨x, hx1, rfl⟩,
          fun ⟨z, hz, hzx⟩ => hx2 (g.injective hzx ▸ hz)⟩
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩ S ⟨hS, hgu, hgv⟩
    have hS' : IsStrongModule G (g.symm '' S) := by
      rw [himg_str]
      have : g '' (g.symm '' S) = S := by ext z; simp [g.apply_symm_apply]
      rwa [this]
    obtain ⟨z, hz, hzw⟩ := hw (g.symm '' S)
      ⟨hS', ⟨g u, hgu, g.symm_apply_apply u⟩, ⟨g v, hgv, g.symm_apply_apply v⟩⟩
    rwa [← hzw, g.apply_symm_apply]
  · intro hy
    refine ⟨g.symm y, fun S ⟨hS, hu, hv⟩ => ?_, g.apply_symm_apply y⟩
    obtain ⟨w, hw, hEq⟩ := hy (g '' S) ⟨(himg_str S).mp hS, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    rwa [← hEq, g.symm_apply_apply]

/-- Action of a graph isomorphism `f : c ≅ d` on robust modules. -/
def permRobustModule {c d : RelationalConfiguration Language.graph ℕ}
    (hc : IsSimpleGraph c) (hd : IsSimpleGraph d) (f : Equiv.Perm ℕ) (hf : f • c = d) :
    RobustModule (c.toSimpleGraph hc) ≃ RobustModule (d.toSimpleGraph hd) := by
  let g : c.toSimpleGraph hc ≃g d.toSimpleGraph hd :=
    { toEquiv := f
      map_rel_iff' := fun {u v} => by
        rw [toSimpleGraph_adj, toSimpleGraph_adj,
          ← eval_atom_adj_eq_adjAtom_of_isSimpleGraph hc,
          ← eval_atom_adj_eq_adjAtom_of_isSimpleGraph hd]
        have hev := congrArg (fun e : RelationalConfiguration Language.graph ℕ =>
          e.eval (atom Language.adj ![f u, f v])) hf
        simp only [eval_perm_smul, Atom.map_atom] at hev
        have hcomp : (⇑(Equiv.symm f) ∘ ![f u, f v]) = ![u, v] := by
          ext i; fin_cases i <;> simp
        rw [hcomp] at hev
        exact (Bool.eq_iff_iff.mp hev).symm }
  have himg_lsm : ∀ u v : ℕ, g '' leastStrongModule (c.toSimpleGraph hc) u v =
      leastStrongModule (d.toSimpleGraph hd) (g u) (g v) := iso_image_leastStrongModule g
  have himg_rob : ∀ S : Set ℕ,
      ((∃ u, S = {u}) ∨
        ∃ u v, u ≠ v ∧ S = leastStrongModule (c.toSimpleGraph hc) u v) ↔
      ((∃ u, g '' S = {u}) ∨
        ∃ u v, u ≠ v ∧ g '' S = leastStrongModule (d.toSimpleGraph hd) u v) := by
    intro S
    constructor
    · rintro (⟨u, rfl⟩ | ⟨u, v, huv, rfl⟩)
      · exact .inl ⟨g u, Set.image_singleton⟩
      · exact .inr ⟨g u, g v, g.injective.ne huv, himg_lsm u v⟩
    · rintro (⟨u, hu⟩ | ⟨u, v, huv, hEq⟩)
      · left
        refine ⟨g.symm u, ?_⟩
        ext x
        have : g x ∈ g '' S ↔ x ∈ S := g.injective.mem_set_image
        rw [← this, hu, Set.mem_singleton_iff, Set.mem_singleton_iff]
        exact ⟨fun h => by rw [← h, g.symm_apply_apply], fun h => by rw [h, g.apply_symm_apply]⟩
      · right
        refine ⟨g.symm u, g.symm v, g.symm.injective.ne huv, ?_⟩
        have h1 : g '' leastStrongModule (c.toSimpleGraph hc) (g.symm u) (g.symm v) = g '' S := by
          rw [himg_lsm, g.apply_symm_apply, g.apply_symm_apply, hEq]
        ext x
        have h2 := Set.ext_iff.mp h1 (g x)
        simpa [g.injective.mem_set_image] using h2.symm
  exact
    { toFun := fun M => ⟨g '' M.val, (himg_rob M.val).mp M.property⟩
      invFun := fun N => ⟨g.symm '' N.val, (himg_rob (g.symm '' N.val)).mpr (by
        have heq : g '' (g.symm '' N.val) = N.val := by ext y; simp [g.apply_symm_apply]
        rw [heq]; exact N.property)⟩
      left_inv := fun M => Subtype.ext (by ext x; simp [g.symm_apply_apply])
      right_inv := fun N => Subtype.ext (by ext y; simp [g.apply_symm_apply]) }

theorem permRobustModule_pair {c d : RelationalConfiguration Language.graph ℕ}
    (hc : IsSimpleGraph c) (hd : IsSimpleGraph d) (f : Equiv.Perm ℕ) (hf : f • c = d) (u v : ℕ) :
    permRobustModule hc hd f hf (pairToRobustModule (c.toSimpleGraph hc) u v) =
      pairToRobustModule (d.toSimpleGraph hd) (f u) (f v) := by
  apply Subtype.ext
  change f '' (pairToRobustModule (c.toSimpleGraph hc) u v).val = _
  by_cases huv : u = v
  · subst huv
    rw [pairToRobustModule_val_self, pairToRobustModule_val_self, Set.image_singleton]
  · have hfv : f u ≠ f v := f.injective.ne huv
    rw [pairToRobustModule_val_of_ne _ huv, pairToRobustModule_val_of_ne _ hfv]
    let g : c.toSimpleGraph hc ≃g d.toSimpleGraph hd :=
      { toEquiv := f
        map_rel_iff' := fun {a b} => by
          rw [toSimpleGraph_adj, toSimpleGraph_adj,
            ← eval_atom_adj_eq_adjAtom_of_isSimpleGraph hc,
            ← eval_atom_adj_eq_adjAtom_of_isSimpleGraph hd]
          have hev := congrArg (fun e : RelationalConfiguration Language.graph ℕ =>
            e.eval (atom Language.adj ![f a, f b])) hf
          simp only [eval_perm_smul, Atom.map_atom] at hev
          have hcomp : (⇑(Equiv.symm f) ∘ ![f a, f b]) = ![a, b] := by
            ext i; fin_cases i <;> simp
          rw [hcomp] at hev
          exact (Bool.eq_iff_iff.mp hev).symm }
    exact iso_image_leastStrongModule g u v

/-- Forward Borel functor `FreeClass (pathGraph 4) → CotreeClass`. -/
@[expose] noncomputable def cographToCotreeFunctor :
    BorelFunctor (FreeClass (pathGraph 4)) CotreeClass where
  obj := cographToCotreeObj
  map c d f :=
    let _ := Classical.dec
    if h : c ∈ FreeClass (pathGraph 4) ∧ d ∈ FreeClass (pathGraph 4) ∧ f • c = d then
      let e := permRobustModule (mem_freeClass_iff.mp h.1).1 (mem_freeClass_iff.mp h.2.1).1 f h.2.2
      ((cographNodeEquiv h.1).trans e).trans (cographNodeEquiv h.2.1).symm
    else 1
  obj_mem _ hc := cographToCotreeObj_mem hc
  map_iso c hc d hd f hf := by
    have hsg_c := (mem_freeClass_iff.mp hc).1
    have hfree_c := (mem_freeClass_iff.mp hc).2
    have hsg_d := (mem_freeClass_iff.mp hd).1
    have hfree_d := (mem_freeClass_iff.mp hd).2
    have hcond : c ∈ FreeClass (pathGraph 4) ∧ d ∈ FreeClass (pathGraph 4) ∧ f • c = d :=
      ⟨hc, hd, hf⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    rw [cographToCotreeObj_eq hc, cographToCotreeObj_eq hd]
    rw [← Cotree.toConfig_mapEquiv]
    ext a
    induction a using Atom.induction_atom with
    | h R x =>
      let e : RobustModule (c.toSimpleGraph hsg_c) ≃ RobustModule (d.toSimpleGraph hsg_d) :=
        permRobustModule hsg_c hsg_d f hf
      have he_symm : ∀ n : ℕ,
          (cographNodeEquiv hc)
            ((((cographNodeEquiv hc).trans e).trans (cographNodeEquiv hd).symm).symm n) =
          e.symm ((cographNodeEquiv hd) n) := fun n => by
        simp
      have he_sub : ∀ M₁ M₂ : RobustModule (c.toSimpleGraph hsg_c),
          (e M₂).val ⊆ (e M₁).val ↔ M₂.val ⊆ M₁.val := fun M₁ M₂ =>
        Set.image_subset_image_iff f.injective
      have he_lab : ∀ M : RobustModule (c.toSimpleGraph hsg_c),
          (decompTree (d.toSimpleGraph hsg_d) hfree_d).label (e M) =
          (decompTree (c.toSimpleGraph hsg_c) hfree_c).label M := by
        intro M
        have hstr_f : ∀ u v : ℕ, (c.toSimpleGraph hsg_c).Adj u v ↔
            (d.toSimpleGraph hsg_d).Adj (f u) (f v) := fun u v => by
          rw [toSimpleGraph_adj, toSimpleGraph_adj,
            ← eval_atom_adj_eq_adjAtom_of_isSimpleGraph hsg_c,
            ← eval_atom_adj_eq_adjAtom_of_isSimpleGraph hsg_d]
          have hev := congrArg (fun q : RelationalConfiguration Language.graph ℕ =>
            q.eval (atom Language.adj ![f u, f v])) hf
          simp only [eval_perm_smul, Atom.map_atom] at hev
          have hcomp : (⇑(Equiv.symm f) ∘ ![f u, f v]) = ![u, v] := by
            ext i; fin_cases i <;> simp
          rw [hcomp] at hev
          exact Bool.eq_iff_iff.mp hev
        rcases M with ⟨S, ⟨u, rfl⟩ | ⟨u, v, huv, rfl⟩⟩
        · have heq1 : e ⟨{u}, .inl ⟨u, rfl⟩⟩ = ⟨{f u}, .inl ⟨f u, rfl⟩⟩ :=
            Subtype.ext Set.image_singleton
          rw [heq1, decompTree_label_singleton, decompTree_label_singleton]
        · have hfv : f u ≠ f v := f.injective.ne huv
          have heqM : e ⟨leastStrongModule (c.toSimpleGraph hsg_c) u v, .inr ⟨u, v, huv, rfl⟩⟩ =
              ⟨leastStrongModule (d.toSimpleGraph hsg_d) (f u) (f v),
                .inr ⟨f u, f v, hfv, rfl⟩⟩ := by
            have hp := permRobustModule_pair hsg_c hsg_d f hf u v
            have hl : pairToRobustModule (c.toSimpleGraph hsg_c) u v =
                ⟨leastStrongModule (c.toSimpleGraph hsg_c) u v, .inr ⟨u, v, huv, rfl⟩⟩ :=
              Subtype.ext (pairToRobustModule_val_of_ne _ huv)
            have hr : pairToRobustModule (d.toSimpleGraph hsg_d) (f u) (f v) =
                ⟨leastStrongModule (d.toSimpleGraph hsg_d) (f u) (f v),
                  .inr ⟨f u, f v, hfv, rfl⟩⟩ :=
              Subtype.ext (pairToRobustModule_val_of_ne _ hfv)
            rwa [hl, hr] at hp
          rw [heqM]
          by_cases hadj : (c.toSimpleGraph hsg_c).Adj u v
          · have hadj' := (hstr_f u v).mp hadj
            rw [decompTree_label_pair_eq_one _ hfree_c huv hadj,
              decompTree_label_pair_eq_one _ hfree_d hfv hadj']
          · have hadj' : ¬ (d.toSimpleGraph hsg_d).Adj (f u) (f v) :=
              fun h => hadj ((hstr_f u v).mpr h)
            rw [decompTree_label_pair_eq_zero _ hfree_c huv hadj,
              decompTree_label_pair_eq_zero _ hfree_d hfv hadj']
      rw [Bool.eq_iff_iff]
      cases R with
      | le =>
        rw [eval_cotree_toConfig_le, eval_cotree_toConfig_le]
        change (decompTree (c.toSimpleGraph hsg_c) hfree_c).order.le _ _ ↔
          (decompTree (d.toSimpleGraph hsg_d) hfree_d).order.le _ _
        rw [decompTree_order_le, decompTree_order_le]
        simp only [Equiv.symm_symm]
        rw [he_symm, he_symm, ← he_sub, e.apply_symm_apply, e.apply_symm_apply]
      | lab0 =>
        rw [eval_cotree_toConfig_lab0, eval_cotree_toConfig_lab0]
        simp only [Cotree.mapEquiv_label, Equiv.symm_symm]
        rw [he_symm, ← he_lab, e.apply_symm_apply]
      | lab1 =>
        rw [eval_cotree_toConfig_lab1, eval_cotree_toConfig_lab1]
        simp only [Cotree.mapEquiv_label, Equiv.symm_symm]
        rw [he_symm, ← he_lab, e.apply_symm_apply]
      | lab2 =>
        rw [eval_cotree_toConfig_lab2, eval_cotree_toConfig_lab2]
        simp only [Cotree.mapEquiv_label, Equiv.symm_symm]
        rw [he_symm, ← he_lab, e.apply_symm_apply]
  map_id c hc := by
    have hsg_c := (mem_freeClass_iff.mp hc).1
    have hcond : c ∈ FreeClass (pathGraph 4) ∧ c ∈ FreeClass (pathGraph 4) ∧
        (1 : Equiv.Perm ℕ) • c = c := ⟨hc, hc, one_smul _ _⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    ext n
    simp only [Equiv.trans_apply, Equiv.Perm.coe_one, id_eq]
    have hpm : permRobustModule hsg_c hsg_c 1 (one_smul _ _) (cographNodeEquiv hc n) =
        cographNodeEquiv hc n := Subtype.ext (by
      ext x
      change x ∈ (1 : Equiv.Perm ℕ) '' (cographNodeEquiv hc n).val ↔
        x ∈ (cographNodeEquiv hc n).val
      simp)
    rw [hpm, Equiv.symm_apply_apply]
  map_comp c hc d hd e he f g hf hg := by
    have h1 : c ∈ FreeClass (pathGraph 4) ∧ e ∈ FreeClass (pathGraph 4) ∧ (g * f) • c = e :=
      ⟨hc, he, by rw [mul_smul, hf, hg]⟩
    have h2 : d ∈ FreeClass (pathGraph 4) ∧ e ∈ FreeClass (pathGraph 4) ∧ g • d = e := ⟨hd, he, hg⟩
    have h3 : c ∈ FreeClass (pathGraph 4) ∧ d ∈ FreeClass (pathGraph 4) ∧ f • c = d := ⟨hc, hd, hf⟩
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2),
      dite_eq_left_of_eq_true (eq_true h3)]
    ext n
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
    congr 1
    apply Subtype.ext
    ext y
    change y ∈ (g * f) '' (cographNodeEquiv hc n).val ↔
      y ∈ g '' (f '' (cographNodeEquiv hc n).val)
    rw [← Set.image_comp]
    rfl
  obj_borel := ⟨cographToCotreeObj, measurable_cographToCotreeObj, fun _ _ => rfl⟩
  map_borel := by
    classical
    let P : (RelationalConfiguration Language.graph ℕ × (ℕ → ℕ) ×
        RelationalConfiguration Language.graph ℕ) → ℕ → ℕ → Prop :=
      fun p n m =>
        let k := nthSat isMinTreeNode p.1 n
        let k' := nthSat isMinTreeNode p.2.2 m
        @Formula.Realize Language.graph ℕ p.2.2.toStructure _ treeEquivFormula
          ![p.2.1 k.unpair.1, p.2.1 k.unpair.2, k'.unpair.1, k'.unpair.2]
    let Φs : (RelationalConfiguration Language.graph ℕ × (ℕ → ℕ) ×
        RelationalConfiguration Language.graph ℕ) → (ℕ → ℕ) :=
      fun p n => if h : ∃ m, P p n m then Nat.find h else 0
    have hPmeas : ∀ n m, MeasurableSet {p | P p n m} := by
      intro n m
      have hnth1 : Measurable (fun p : RelationalConfiguration Language.graph ℕ × (ℕ → ℕ) ×
          RelationalConfiguration Language.graph ℕ => nthSat isMinTreeNode p.1 n) :=
        (measurable_nthSat measurableSet_isMinTreeNode n).comp measurable_fst
      have hnth2 : Measurable (fun p : RelationalConfiguration Language.graph ℕ × (ℕ → ℕ) ×
          RelationalConfiguration Language.graph ℕ => nthSat isMinTreeNode p.2.2 m) :=
        (measurable_nthSat measurableSet_isMinTreeNode m).comp (measurable_snd.comp measurable_snd)
      have hEq : {p | P p n m} = ⋃ k : ℕ, ⋃ k' : ℕ, ⋃ a : ℕ, ⋃ b : ℕ,
          ((fun p => nthSat isMinTreeNode p.1 n) ⁻¹' {k}) ∩
          ((fun p => nthSat isMinTreeNode p.2.2 m) ⁻¹' {k'}) ∩
          ((fun p => p.2.1 k.unpair.1) ⁻¹' {a}) ∩
          ((fun p => p.2.1 k.unpair.2) ⁻¹' {b}) ∩
          ((fun p => p.2.2) ⁻¹'
            {d | @BoundedFormula.Realize Language.graph ℕ d.toStructure (Fin 4) 0 treeEquivFormula
              ![a, b, k'.unpair.1, k'.unpair.2] ![]}) := by
        ext p
        simp only [Set.mem_ofPred_eq, P, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff]
        constructor
        · intro h
          refine ⟨nthSat isMinTreeNode p.1 n, nthSat isMinTreeNode p.2.2 m,
            p.2.1 (nthSat isMinTreeNode p.1 n).unpair.1,
            p.2.1 (nthSat isMinTreeNode p.1 n).unpair.2, ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ?_⟩⟩
          rwa [Subsingleton.elim (![] : Fin 0 → ℕ) (@default (Fin 0 → ℕ) Unique.instInhabited)]
        · rintro ⟨k, k', a, b, ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h⟩⟩
          rwa [Subsingleton.elim (![] : Fin 0 → ℕ) (@default (Fin 0 → ℕ) Unique.instInhabited)] at h
      rw [hEq]
      refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun k' =>
        MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_
      have h1 := hnth1 (measurableSet_singleton k)
      have h2 := hnth2 (measurableSet_singleton k')
      have h3 : MeasurableSet ((fun p : RelationalConfiguration Language.graph ℕ × (ℕ → ℕ) ×
          RelationalConfiguration Language.graph ℕ => p.2.1 k.unpair.1) ⁻¹' {a}) :=
        ((measurable_pi_apply k.unpair.1).comp
          (measurable_fst.comp measurable_snd)) (measurableSet_singleton a)
      have h4 : MeasurableSet ((fun p : RelationalConfiguration Language.graph ℕ × (ℕ → ℕ) ×
          RelationalConfiguration Language.graph ℕ => p.2.1 k.unpair.2) ⁻¹' {b}) :=
        ((measurable_pi_apply k.unpair.2).comp
          (measurable_fst.comp measurable_snd)) (measurableSet_singleton b)
      exact (((h1.inter h2).inter h3).inter h4).inter
        ((measurableSet_realize_boundedFormula treeEquivFormula
          ![a, b, k'.unpair.1, k'.unpair.2] ![]).preimage (measurable_snd.comp measurable_snd))
    have hΦsm : Measurable Φs := by
      refine measurable_pi_iff.mpr fun n => measurable_nat_of_singleton fun m => ?_
      have hmin : ∀ r : ℕ, MeasurableSet {p | P p n r ∧ ∀ j < r, ¬ P p n j} := fun r =>
        (hPmeas n r).inter (by
          have hI : {p | ∀ j < r, ¬ P p n j} = ⋂ j : Fin r, {p | P p n j.1}ᶜ := by
            ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
            exact ⟨fun h ⟨j, hj⟩ => h j hj, fun h j hj => h ⟨j, hj⟩⟩
          change MeasurableSet {p | ∀ j < r, ¬ P p n j}
          rw [hI]
          exact MeasurableSet.iInter fun j => (hPmeas n j.1).compl)
      by_cases hm : m = 0
      · subst hm
        have hEq : (fun p => Φs p n) ⁻¹' {0} =
            (⋃ r : ℕ, {p | P p n r})ᶜ ∪ {p | P p n 0 ∧ ∀ j < 0, ¬ P p n j} := by
          ext p
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff,
            Set.mem_iUnion, Set.mem_ofPred_eq, Φs]
          split_ifs with h
          · simp [h, Nat.find_eq_zero]
          · simp [h]
        rw [hEq]
        exact (MeasurableSet.iUnion fun r => hPmeas n r).compl.union (hmin 0)
      · have hEq : (fun p => Φs p n) ⁻¹' {m} = {p | P p n m ∧ ∀ j < m, ¬ P p n j} := by
          ext p
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Φs]
          split_ifs with h
          · rw [Nat.find_eq_iff h]
          · constructor
            · intro h0; exact absurd h0.symm hm
            · rintro ⟨hp, _⟩; exact absurd ⟨m, hp⟩ h
        rw [hEq]
        exact hmin m
    refine ⟨Φs, hΦsm, fun c hc d hd f hf => funext fun n => ?_⟩
    have hsg_c := (mem_freeClass_iff.mp hc).1
    have hsg_d := (mem_freeClass_iff.mp hd).1
    have hfree_d := (mem_freeClass_iff.mp hd).2
    have hcond : c ∈ FreeClass (pathGraph 4) ∧ d ∈ FreeClass (pathGraph 4) ∧ f • c = d :=
      ⟨hc, hd, hf⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hstr_d : d.toStructure = (d.toSimpleGraph hsg_d).structure :=
      cotree_toStructure_eq_toSimpleGraph_structure hsg_d
    let m₀ : ℕ := (((cographNodeEquiv hc).trans (permRobustModule hsg_c hsg_d f hf)).trans
      (cographNodeEquiv hd).symm) n
    have hPiff : ∀ m : ℕ, P (c, ⇑f, d) n m ↔ m = m₀ := by
      intro m
      dsimp only [P]
      rw [hstr_d, (decompTree_fo_interpretation (d.toSimpleGraph hsg_d) hfree_d).1]
      rw [← permRobustModule_pair hsg_c hsg_d f hf]
      change permRobustModule hsg_c hsg_d f hf (cographNodeEquiv hc n) = cographNodeEquiv hd m ↔
        m = m₀
      constructor
      · intro h
        exact (cographNodeEquiv hd).injective (by simp [m₀, h])
      · rintro rfl
        simp [m₀]
    have hex : ∃ m, P (c, ⇑f, d) n m := ⟨m₀, (hPiff m₀).mpr rfl⟩
    simp only [Φs, hex, ↓reduceDIte]
    exact (Nat.find_eq_iff hex).mpr ⟨(hPiff m₀).mpr rfl, fun j hj hPj =>
      Nat.ne_of_lt hj ((hPiff j).mp hPj)⟩

theorem cographToCotreeFunctor_obj (c : RelationalConfiguration Language.graph ℕ) :
    cographToCotreeFunctor.obj c = cographToCotreeObj c := rfl

theorem cographToCotreeFunctor_map {c d : RelationalConfiguration Language.graph ℕ}
    (hc : c ∈ FreeClass (pathGraph 4)) (hd : d ∈ FreeClass (pathGraph 4))
    {f : Equiv.Perm ℕ} (hf : f • c = d) :
    cographToCotreeFunctor.map c d f =
      ((cographNodeEquiv hc).trans
        (permRobustModule (mem_freeClass_iff.mp hc).1 (mem_freeClass_iff.mp hd).1 f hf)).trans
        (cographNodeEquiv hd).symm := by
  have hcond : c ∈ FreeClass (pathGraph 4) ∧ d ∈ FreeClass (pathGraph 4) ∧ f • c = d :=
    ⟨hc, hd, hf⟩
  change (let _ := Classical.dec
    if h : c ∈ FreeClass (pathGraph 4) ∧ d ∈ FreeClass (pathGraph 4) ∧ f • c = d then
      ((cographNodeEquiv h.1).trans
        (permRobustModule (mem_freeClass_iff.mp h.1).1
          (mem_freeClass_iff.mp h.2.1).1 f h.2.2)).trans
        (cographNodeEquiv h.2.1).symm
    else 1) = _
  rw [dite_eq_left_of_eq_true (eq_true hcond)]

/-- Predicate identifying leaves (`lab2 x`) of a cotree configuration `t`. -/
@[expose] def isCotreeLeaf (t : RelationalConfiguration Language.cotree ℕ) (x : ℕ) : Prop :=
  t.eval (atom CotreeRel.lab2 ![x]) = true

theorem isCotreeLeaf_iff (t : RelationalConfiguration Language.cotree ℕ) (x : ℕ) :
    isCotreeLeaf t x ↔ t.eval (atom CotreeRel.lab2 ![x]) = true := Iff.rfl

theorem measurableSet_isCotreeLeaf (x : ℕ) :
    MeasurableSet {t : RelationalConfiguration Language.cotree ℕ | isCotreeLeaf t x} :=
  measurableSet_setOf_eval (L := Language.cotree)
    (atom (L := Language.cotree) CotreeRel.lab2 ![x]) true

theorem infinite_isCotreeLeaf {t : RelationalConfiguration Language.cotree ℕ}
    (ht : t ∈ CotreeClass) : {x : ℕ | isCotreeLeaf t x}.Infinite := by
  obtain ⟨T, rfl⟩ := ht
  have hEq : {x : ℕ | isCotreeLeaf T.toConfig x} = {x : ℕ | T.label x = 2} := by
    ext x; simp [isCotreeLeaf]
  rw [hEq]
  exact infinite_leaves_of_cotree_nat T

/-- Transport of `isCotreeLeaf` along a permutation isomorphism of cotree configurations. -/
theorem isCotreeLeaf_of_perm_smul {t₁ t₂ : RelationalConfiguration Language.cotree ℕ}
    {g : Equiv.Perm ℕ} (h : g • t₁ = t₂) (x : ℕ) :
    isCotreeLeaf t₁ x ↔ isCotreeLeaf t₂ (g x) := by
  have hev := congrArg (fun e : RelationalConfiguration Language.cotree ℕ =>
    e.eval (atom (L := Language.cotree) (R := (CotreeRel.lab2 : Language.cotree.Relations 1))
      ![g x])) h
  rw [eval_perm_smul] at hev
  have harg : (⇑(Equiv.symm g) ∘ ![g x]) = ![x] := by ext i; fin_cases i; simp
  have hmap : Atom.map (⇑(Equiv.symm g))
      (atom (L := Language.cotree) (R := (CotreeRel.lab2 : Language.cotree.Relations 1)) ![g x]) =
      atom (L := Language.cotree) (R := (CotreeRel.lab2 : Language.cotree.Relations 1)) ![x] :=
    (Atom.map_atom (L := Language.cotree) (⇑(Equiv.symm g))
      (CotreeRel.lab2 : Language.cotree.Relations 1) ![g x]).trans
      (congrArg (atom (L := Language.cotree) (R := (CotreeRel.lab2 : Language.cotree.Relations 1)))
        harg)
  rw [hmap] at hev
  exact Bool.eq_iff_iff.mp hev

/-- Canonical Borel bijection `ℕ ≃ {x : ℕ // T.label x = 2}` for `t = T.toConfig`. -/
@[expose] noncomputable def cotreeLeafEquiv (T : Cotree ℕ) : ℕ ≃ {x : ℕ // T.label x = 2} := by
  classical
  have hinf : {x : ℕ | isCotreeLeaf T.toConfig x}.Infinite := infinite_isCotreeLeaf ⟨T, rfl⟩
  have hlab : ∀ x, isCotreeLeaf T.toConfig x ↔ T.label x = 2 := fun x => by
    simp [isCotreeLeaf]
  refine Equiv.ofBijective (fun n => ⟨nthSat isCotreeLeaf T.toConfig n, by
    rw [nthSat_of_infinite hinf]
    exact (hlab _).mp (Nat.nth_mem_of_infinite hinf n)⟩) ⟨?_, ?_⟩
  · intro m n hmn
    have hv := congrArg Subtype.val hmn
    dsimp only at hv
    rw [nthSat_of_infinite hinf, nthSat_of_infinite hinf] at hv
    exact (Nat.nth_strictMono hinf).injective hv
  · rintro ⟨x, hx⟩
    refine ⟨Nat.count (isCotreeLeaf T.toConfig) x, Subtype.ext ?_⟩
    dsimp only
    rw [nthSat_of_infinite hinf, Nat.nth_count ((hlab x).mpr hx)]

/-- The `Language.graph` structure defined on `ℕ` from a cotree configuration `t` via
`graphAdjFormula` on its leaf enumeration. -/
@[instance_reducible] noncomputable def cotreeToCographStructure
    (t : RelationalConfiguration Language.cotree ℕ) : Language.graph.Structure ℕ where
  funMap := fun f => f.elim
  RelMap := fun {n} _ x =>
    match n, x with
    | 2, x =>
      let _ : Language.cotree.Structure ℕ := t.toStructure
      let leaf := nthSat isCotreeLeaf t
      graphAdjFormula.Realize ![leaf (x 0), leaf (x 1)]
    | _, _ => False

/-- The Borel object map `cotreeToCographObj : RelationalConfiguration Language.cotree ℕ →
RelationalConfiguration Language.graph ℕ`. -/
noncomputable def cotreeToCographObj (t : RelationalConfiguration Language.cotree ℕ) :
    RelationalConfiguration Language.graph ℕ :=
  @ofStructure Language.graph ℕ (cotreeToCographStructure t)

@[simp]
theorem eval_cotreeToCographObj_adj (t : RelationalConfiguration Language.cotree ℕ)
    (x : Fin 2 → ℕ) :
    (cotreeToCographObj t).eval (atom Language.adj x) = true ↔
      @Formula.Realize Language.cotree ℕ t.toStructure _ graphAdjFormula
        ![nthSat isCotreeLeaf t (x 0), nthSat isCotreeLeaf t (x 1)] := by
  classical
  rw [cotreeToCographObj, @eval_ofStructure Language.graph ℕ (cotreeToCographStructure t) _
    Language.adj x]
  simp; rfl

theorem measurable_cotreeToCographObj : Measurable cotreeToCographObj := by
  classical
  rw [RelationalConfiguration.measurable_iff]
  intro a
  have hnth : ∀ n, Measurable (fun t => nthSat isCotreeLeaf t n) :=
    fun n => measurable_nthSat measurableSet_isCotreeLeaf n
  induction a using Atom.induction_atom with
  | h R x =>
    cases R
    refine measurable_bool_of_true ?_
    have hEq : (fun t => (cotreeToCographObj t).eval (atom Language.adj x)) ⁻¹' {true} =
        ⋃ u : ℕ, ⋃ v : ℕ,
          ((fun t => nthSat isCotreeLeaf t (x 0)) ⁻¹' {u}) ∩
          ((fun t => nthSat isCotreeLeaf t (x 1)) ⁻¹' {v}) ∩
          {t | @BoundedFormula.Realize Language.cotree ℕ t.toStructure (Fin 2) 0
            graphAdjFormula ![u, v] ![]} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, eval_cotreeToCographObj_adj,
        Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨nthSat isCotreeLeaf t (x 0), nthSat isCotreeLeaf t (x 1), ⟨rfl, rfl⟩, ?_⟩
        rwa [Subsingleton.elim (![] : Fin 0 → ℕ) (@default (Fin 0 → ℕ) Unique.instInhabited)]
      · rintro ⟨u, v, ⟨rfl, rfl⟩, h⟩
        rwa [Subsingleton.elim (![] : Fin 0 → ℕ) (@default (Fin 0 → ℕ) Unique.instInhabited)] at h
    change MeasurableSet ((fun t => (cotreeToCographObj t).eval (atom Language.adj x)) ⁻¹' {true})
    rw [hEq]
    exact MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v =>
      (((hnth (x 0)) (measurableSet_singleton u)).inter
        ((hnth (x 1)) (measurableSet_singleton v))).inter
        (measurableSet_realize_boundedFormula graphAdjFormula ![u, v] ![])

/-- On `T.toConfig`, `cotreeToCographObj` produces the simple graph obtained by transporting
`graphOfCotree T` along `(cotreeLeafEquiv T).symm`. -/
theorem cotreeToCographObj_eq (T : Cotree ℕ) :
    cotreeToCographObj T.toConfig =
      ((graphOfCotree T).comap (cotreeLeafEquiv T)).toRelationalConfiguration := by
  classical
  have hfo := (cotree_fo_interpretation T).2.2.1
  ext a
  induction a using Atom.induction_atom with
  | h R x =>
    cases R
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx]
    change (cotreeToCographObj T.toConfig).eval (atom Language.adj ![x 0, x 1]) =
      ((graphOfCotree T).comap (cotreeLeafEquiv T)).toRelationalConfiguration.eval
        (atom Language.adj ![x 0, x 1])
    rw [eval_atom_adj_eq_adjAtom_of_isSimpleGraph
      (SimpleGraph.isSimpleGraph_toRelationalConfiguration _), Bool.eq_iff_iff,
      eval_cotreeToCographObj_adj, SimpleGraph.eval_toRelationalConfiguration_adjAtom,
      decide_eq_true_eq, SimpleGraph.comap_adj]
    exact hfo (cotreeLeafEquiv T (x 0)) (cotreeLeafEquiv T (x 1))

theorem cotreeToCographObj_mem {t : RelationalConfiguration Language.cotree ℕ}
    (ht : t ∈ CotreeClass) : cotreeToCographObj t ∈ FreeClass (pathGraph 4) := by
  obtain ⟨T, rfl⟩ := ht
  rw [cotreeToCographObj_eq T, toRelationalConfiguration_mem_freeClass_iff, mem_freeGraphClass_iff]
  refine ⟨fun e => (isCograph_graphOfCotree T).false ?_⟩
  exact
    { toFun := fun v => cotreeLeafEquiv T (e v)
      inj' := (cotreeLeafEquiv T).injective.comp e.injective
      map_rel_iff' := fun {a b} => e.map_rel_iff }

/-- Backward Borel functor `CotreeClass → FreeClass (pathGraph 4)`. -/
@[expose] noncomputable def cotreeToCographFunctor :
    BorelFunctor CotreeClass (FreeClass (pathGraph 4)) where
  obj := cotreeToCographObj
  map t₁ t₂ g :=
    let _ := Classical.dec
    if h : t₁ ∈ CotreeClass ∧ t₂ ∈ CotreeClass ∧ g • t₁ = t₂ then
      let h1 := infinite_isCotreeLeaf h.1
      let h2 := infinite_isCotreeLeaf h.2.1
      { toFun := fun n => Nat.count (isCotreeLeaf t₂) (g (nthSat isCotreeLeaf t₁ n))
        invFun := fun m => Nat.count (isCotreeLeaf t₁) (g⁻¹ (nthSat isCotreeLeaf t₂ m))
        left_inv := fun n => by
          dsimp only
          have hmem1 : isCotreeLeaf t₁ (nthSat isCotreeLeaf t₁ n) := by
            rw [nthSat_of_infinite h1]; exact Nat.nth_mem_of_infinite h1 n
          have hmem2 : isCotreeLeaf t₂ (g (nthSat isCotreeLeaf t₁ n)) :=
            (isCotreeLeaf_of_perm_smul h.2.2 _).mp hmem1
          rw [nthSat_of_infinite h2, Nat.nth_count hmem2, Equiv.Perm.inv_def,
            Equiv.symm_apply_apply, nthSat_of_infinite h1, Nat.count_nth_of_infinite h1 n]
        right_inv := fun m => by
          dsimp only
          have hmem2 : isCotreeLeaf t₂ (nthSat isCotreeLeaf t₂ m) := by
            rw [nthSat_of_infinite h2]; exact Nat.nth_mem_of_infinite h2 m
          have hmem1 : isCotreeLeaf t₁ (g⁻¹ (nthSat isCotreeLeaf t₂ m)) :=
            (isCotreeLeaf_of_perm_smul h.2.2 _).mpr (by simpa using hmem2)
          rw [nthSat_of_infinite h1, Nat.nth_count hmem1, Equiv.Perm.inv_def,
            Equiv.apply_symm_apply, nthSat_of_infinite h2, Nat.count_nth_of_infinite h2 m] }
    else 1
  obj_mem _ ht := cotreeToCographObj_mem ht
  map_iso t₁ ht₁ t₂ ht₂ g hg := by
    classical
    have hcond : t₁ ∈ CotreeClass ∧ t₂ ∈ CotreeClass ∧ g • t₁ = t₂ := ⟨ht₁, ht₂, hg⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    obtain ⟨T₁, rfl⟩ := ht₁
    have hT2 : t₂ = (T₁.mapEquiv g).toConfig := by rw [← hg, T₁.toConfig_mapEquiv]
    subst hT2
    rw [cotreeToCographObj_eq T₁, cotreeToCographObj_eq (T₁.mapEquiv g)]
    have h1 := infinite_isCotreeLeaf (⟨T₁, rfl⟩ : T₁.toConfig ∈ CotreeClass)
    have h2 := infinite_isCotreeLeaf (⟨T₁.mapEquiv g, rfl⟩ : (T₁.mapEquiv g).toConfig ∈ CotreeClass)
    have hmap_leaf : ∀ x, isCotreeLeaf (T₁.mapEquiv g).toConfig x ↔
        isCotreeLeaf T₁.toConfig (g⁻¹ x) := fun x => by
      rw [isCotreeLeaf, isCotreeLeaf, eval_cotree_toConfig_lab2, eval_cotree_toConfig_lab2,
        Matrix.cons_val_zero, Matrix.cons_val_zero, Cotree.mapEquiv_label]
      rfl
    have hleaf_eq : ∀ m, (cotreeLeafEquiv (T₁.mapEquiv g) m).1 =
        g (cotreeLeafEquiv T₁ (Nat.count (isCotreeLeaf T₁.toConfig)
          (g⁻¹ (nthSat isCotreeLeaf (T₁.mapEquiv g).toConfig m)))).1 := fun m => by
      have hm2 : isCotreeLeaf (T₁.mapEquiv g).toConfig
          (nthSat isCotreeLeaf (T₁.mapEquiv g).toConfig m) := by
        rw [nthSat_of_infinite h2]; exact Nat.nth_mem_of_infinite h2 m
      have hm1 : isCotreeLeaf T₁.toConfig
          (g⁻¹ (nthSat isCotreeLeaf (T₁.mapEquiv g).toConfig m)) := (hmap_leaf _).mp hm2
      change nthSat isCotreeLeaf (T₁.mapEquiv g).toConfig m =
        g (nthSat isCotreeLeaf T₁.toConfig (Nat.count (isCotreeLeaf T₁.toConfig)
          (g⁻¹ (nthSat isCotreeLeaf (T₁.mapEquiv g).toConfig m))))
      rw [nthSat_of_infinite h1, Nat.nth_count hm1, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    ext a
    induction a using Atom.induction_atom with
    | h R x =>
      cases R
      have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
      rw [hx]
      let p : Equiv.Perm ℕ :=
        { toFun := fun n => Nat.count (isCotreeLeaf (T₁.mapEquiv g).toConfig)
            (g (nthSat isCotreeLeaf T₁.toConfig n))
          invFun := fun m => Nat.count (isCotreeLeaf T₁.toConfig)
            (g⁻¹ (nthSat isCotreeLeaf (T₁.mapEquiv g).toConfig m))
          left_inv := fun n => by
            dsimp only
            have hmem1 : isCotreeLeaf T₁.toConfig (nthSat isCotreeLeaf T₁.toConfig n) := by
              rw [nthSat_of_infinite h1]; exact Nat.nth_mem_of_infinite h1 n
            have hmem2 : isCotreeLeaf (T₁.mapEquiv g).toConfig
                (g (nthSat isCotreeLeaf T₁.toConfig n)) :=
              (hmap_leaf _).mpr (by simpa using hmem1)
            rw [nthSat_of_infinite h2, Nat.nth_count hmem2, Equiv.Perm.inv_def,
              Equiv.symm_apply_apply, nthSat_of_infinite h1, Nat.count_nth_of_infinite h1 n]
          right_inv := fun m => by
            dsimp only
            have hmem2 : isCotreeLeaf (T₁.mapEquiv g).toConfig
                (nthSat isCotreeLeaf (T₁.mapEquiv g).toConfig m) := by
              rw [nthSat_of_infinite h2]; exact Nat.nth_mem_of_infinite h2 m
            have hmem1 : isCotreeLeaf T₁.toConfig
                (g⁻¹ (nthSat isCotreeLeaf (T₁.mapEquiv g).toConfig m)) := (hmap_leaf _).mp hmem2
            rw [nthSat_of_infinite h1, Nat.nth_count hmem1, Equiv.Perm.inv_def,
              Equiv.apply_symm_apply, nthSat_of_infinite h2, Nat.count_nth_of_infinite h2 m] }
      change (p • ((graphOfCotree T₁).comap (cotreeLeafEquiv T₁)).toRelationalConfiguration).eval
          (atom Language.adj ![x 0, x 1]) =
        ((graphOfCotree (T₁.mapEquiv g)).comap
          (cotreeLeafEquiv (T₁.mapEquiv g))).toRelationalConfiguration.eval
          (atom Language.adj ![x 0, x 1])
      rw [eval_perm_smul, Atom.map_atom]
      have harg : (⇑(Equiv.symm p) ∘ ![x 0, x 1]) = ![p.symm (x 0), p.symm (x 1)] := by
        ext i; fin_cases i <;> rfl
      rw [harg,
        eval_atom_adj_eq_adjAtom_of_isSimpleGraph
          (SimpleGraph.isSimpleGraph_toRelationalConfiguration _),
        eval_atom_adj_eq_adjAtom_of_isSimpleGraph
          (SimpleGraph.isSimpleGraph_toRelationalConfiguration _),
        Bool.eq_iff_iff, SimpleGraph.eval_toRelationalConfiguration_adjAtom,
        SimpleGraph.eval_toRelationalConfiguration_adjAtom,
        decide_eq_true_eq, decide_eq_true_eq,
        SimpleGraph.comap_adj, SimpleGraph.comap_adj]
      have h0 : (cotreeLeafEquiv (T₁.mapEquiv g) (x 0)).1 =
          g (cotreeLeafEquiv T₁ (p.symm (x 0))).1 := hleaf_eq (x 0)
      have h1' : (cotreeLeafEquiv (T₁.mapEquiv g) (x 1)).1 =
          g (cotreeLeafEquiv T₁ (p.symm (x 1))).1 := hleaf_eq (x 1)
      change (cotreeLeafEquiv T₁ (p.symm (x 0)) ≠ cotreeLeafEquiv T₁ (p.symm (x 1)) ∧
          T₁.label (T₁.order.inf (cotreeLeafEquiv T₁ (p.symm (x 0))).1
            (cotreeLeafEquiv T₁ (p.symm (x 1))).1) = 1) ↔
        (cotreeLeafEquiv (T₁.mapEquiv g) (x 0) ≠ cotreeLeafEquiv (T₁.mapEquiv g) (x 1) ∧
          (T₁.mapEquiv g).label ((T₁.mapEquiv g).order.inf
            (cotreeLeafEquiv (T₁.mapEquiv g) (x 0)).1
            (cotreeLeafEquiv (T₁.mapEquiv g) (x 1)).1) = 1)
      rw [ne_eq, ne_eq, Subtype.ext_iff, Subtype.ext_iff, h0, h1']
      have hinf_g : ∀ a b, (T₁.mapEquiv g).order.inf (g a) (g b) = g (T₁.order.inf a b) :=
        fun a b => by
          change g (T₁.order.inf (g.symm (g a)) (g.symm (g b))) = _
          simp only [Equiv.symm_apply_apply]
      rw [hinf_g]
      simp only [g.injective.eq_iff, Cotree.mapEquiv_label, Equiv.symm_apply_apply]
  map_id t ht := by
    classical
    have hcond : t ∈ CotreeClass ∧ t ∈ CotreeClass ∧ (1 : Equiv.Perm ℕ) • t = t :=
      ⟨ht, ht, one_smul _ _⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hinf := infinite_isCotreeLeaf ht
    ext n
    change Nat.count (isCotreeLeaf t) (nthSat isCotreeLeaf t n) = n
    rw [nthSat_of_infinite hinf, Nat.count_nth_of_infinite hinf n]
  map_comp t₁ ht₁ t₂ ht₂ t₃ ht₃ f g hf hg := by
    classical
    have h1 : t₁ ∈ CotreeClass ∧ t₃ ∈ CotreeClass ∧ (g * f) • t₁ = t₃ :=
      ⟨ht₁, ht₃, by rw [mul_smul, hf, hg]⟩
    have h2 : t₂ ∈ CotreeClass ∧ t₃ ∈ CotreeClass ∧ g • t₂ = t₃ := ⟨ht₂, ht₃, hg⟩
    have h3 : t₁ ∈ CotreeClass ∧ t₂ ∈ CotreeClass ∧ f • t₁ = t₂ := ⟨ht₁, ht₂, hf⟩
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2),
      dite_eq_left_of_eq_true (eq_true h3)]
    have hinf1 := infinite_isCotreeLeaf ht₁
    have hinf2 := infinite_isCotreeLeaf ht₂
    ext n
    change Nat.count (isCotreeLeaf t₃) (g (f (nthSat isCotreeLeaf t₁ n))) =
      Nat.count (isCotreeLeaf t₃)
        (g (nthSat isCotreeLeaf t₂ (Nat.count (isCotreeLeaf t₂) (f (nthSat isCotreeLeaf t₁ n)))))
    have hmem1 : isCotreeLeaf t₁ (nthSat isCotreeLeaf t₁ n) := by
      rw [nthSat_of_infinite hinf1]; exact Nat.nth_mem_of_infinite hinf1 n
    have hmem2 : isCotreeLeaf t₂ (f (nthSat isCotreeLeaf t₁ n)) :=
      (isCotreeLeaf_of_perm_smul hf _).mp hmem1
    rw [nthSat_of_infinite hinf2, Nat.nth_count hmem2]
  obj_borel := ⟨cotreeToCographObj, measurable_cotreeToCographObj, fun _ _ => rfl⟩
  map_borel := by
    classical
    let Φs : (RelationalConfiguration Language.cotree ℕ × (ℕ → ℕ) ×
        RelationalConfiguration Language.cotree ℕ) → (ℕ → ℕ) :=
      fun p n => Nat.count (isCotreeLeaf p.2.2) (p.2.1 (nthSat isCotreeLeaf p.1 n))
    have hcnt : ∀ k m : ℕ, MeasurableSet {t : RelationalConfiguration Language.cotree ℕ |
        Nat.count (isCotreeLeaf t) k = m} := by
      intro k m
      have hEq : {t : RelationalConfiguration Language.cotree ℕ |
          Nat.count (isCotreeLeaf t) k = m} =
          ⋃ s ∈ (Finset.univ.filter (fun s : Finset (Fin k) => s.card = m)),
            ⋂ j : Fin k, if j ∈ s then {t | isCotreeLeaf t j.1} else {t | isCotreeLeaf t j.1}ᶜ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_iInter]
        constructor
        · intro hcnt'
          let s : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => isCotreeLeaf t j.1)
          refine ⟨s, ?_, fun j => ?_⟩
          · have hcard : s.card = Nat.count (isCotreeLeaf t) k := by
              rw [Nat.count_eq_card_filter_range]
              refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
              · intro j hj
                exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, (Finset.mem_filter.mp hj).2⟩
              · intro j₁ _ j₂ _ heq; exact Fin.ext heq
              · intro b hb
                obtain ⟨hbr, hbP⟩ := Finset.mem_filter.mp hb
                exact ⟨⟨b, Finset.mem_range.mp hbr⟩, by simp [s, hbP], rfl⟩
            exact hcard.trans hcnt'
          · by_cases hj : j ∈ s
            · simp only [hj, ↓reduceIte]; exact (Finset.mem_filter.mp hj).2
            · simp only [hj, ↓reduceIte]
              intro hP; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hP⟩)
        · rintro ⟨s, hscard, hs⟩
          rw [Nat.count_eq_card_filter_range]
          symm
          rw [← hscard]
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj
            have hspec := hs j; simp only [hj, ↓reduceIte] at hspec
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, hspec⟩
          · intro j₁ _ j₂ _ heq; exact Fin.ext heq
          · intro b hb
            obtain ⟨hbr, hbP⟩ := Finset.mem_filter.mp hb
            let j : Fin k := ⟨b, Finset.mem_range.mp hbr⟩
            refine ⟨j, ?_, rfl⟩
            by_contra hns
            have hspec := hs j; simp only [hns, ↓reduceIte] at hspec; exact hspec hbP
      rw [hEq]
      refine MeasurableSet.biUnion (Set.to_countable _) fun s _ =>
        MeasurableSet.iInter fun j => ?_
      split_ifs
      · exact measurableSet_isCotreeLeaf j.1
      · exact (measurableSet_isCotreeLeaf j.1).compl
    have hΦsm : Measurable Φs := by
      refine measurable_pi_iff.mpr fun n => measurable_nat_of_singleton fun m => ?_
      have hnth1 : Measurable (fun p : RelationalConfiguration Language.cotree ℕ × (ℕ → ℕ) ×
          RelationalConfiguration Language.cotree ℕ => nthSat isCotreeLeaf p.1 n) :=
        (measurable_nthSat measurableSet_isCotreeLeaf n).comp measurable_fst
      have hEq : (fun p => Φs p n) ⁻¹' {m} = ⋃ u : ℕ, ⋃ v : ℕ,
          ((fun p => nthSat isCotreeLeaf p.1 n) ⁻¹' {u}) ∩
          ((fun p => p.2.1 u) ⁻¹' {v}) ∩
          ((fun p => p.2.2) ⁻¹' {t | Nat.count (isCotreeLeaf t) v = m}) := by
        ext p; simp [Φs]
      rw [hEq]
      refine MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v => ?_
      have hv : MeasurableSet ((fun p : RelationalConfiguration Language.cotree ℕ × (ℕ → ℕ) ×
          RelationalConfiguration Language.cotree ℕ => p.2.1 u) ⁻¹' {v}) :=
        ((measurable_pi_apply u).comp (measurable_fst.comp measurable_snd))
          (measurableSet_singleton v)
      exact ((hnth1 (measurableSet_singleton u)).inter hv).inter
        ((hcnt v m).preimage (measurable_snd.comp measurable_snd))
    refine ⟨Φs, hΦsm, fun t₁ ht₁ t₂ ht₂ g hg => funext fun n => ?_⟩
    have hcond : t₁ ∈ CotreeClass ∧ t₂ ∈ CotreeClass ∧ g • t₁ = t₂ := ⟨ht₁, ht₂, hg⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    rfl

theorem cotreeToCographFunctor_obj (t : RelationalConfiguration Language.cotree ℕ) :
    cotreeToCographFunctor.obj t = cotreeToCographObj t := rfl

theorem cotreeToCographFunctor_map_apply {t₁ t₂ : RelationalConfiguration Language.cotree ℕ}
    (ht₁ : t₁ ∈ CotreeClass) (ht₂ : t₂ ∈ CotreeClass)
    {g : Equiv.Perm ℕ} (hg : g • t₁ = t₂) (n : ℕ) :
    let _ := Classical.dec
    cotreeToCographFunctor.map t₁ t₂ g n =
      Nat.count (isCotreeLeaf t₂) (g (nthSat isCotreeLeaf t₁ n)) := by
  let _ := Classical.dec
  have hcond : t₁ ∈ CotreeClass ∧ t₂ ∈ CotreeClass ∧ g • t₁ = t₂ := ⟨ht₁, ht₂, hg⟩
  dsimp only [cotreeToCographFunctor]
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  rfl

end Theorem410BBF

end Papers.arxiv_2512_09832
