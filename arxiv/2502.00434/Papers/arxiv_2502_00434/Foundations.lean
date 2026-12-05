module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Papers.arxiv_2502_00434.NiceTreeDecomp

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Foundations: Constraint Systems, CNF Formulas, and Vtrees

Foundational definitions and structural theorems corresponding to Section 2 of
Alexis de Colnet, Stefan Szeider, and Tianwei Zhang,
*Compilation and Fast Model Counting beyond CNF*
(`arXiv:2502.00434`, `main.tex`):

1. **Constraint systems, incidence/dual graphs, and incidence vs. dual treewidth**:
   `ConstraintSystem`, `satisfies`, `modelSet`, `modelCount`, `incidenceGraph`, `dualGraph`,
   `incidenceTreewidth`, `dualTreewidth`, `incidenceTreewidth_le_dualTreewidth_add_one`, and
   `exists_isNice_incidenceGraph`.
2. **CNF formulas**: `BoolLit`, `BoolClause`, and `CNFFormula`, with `toConstraintSystem`,
   `satisfies`, `eval`, and `incidenceGraph`.
3. **Variable trees (vtrees)**: `Vtree`, `vars`, `varSet`, `varFinset`, `IsValid`, `IsOver`,
   `IsFullOver`, `subtreeAt`, `ValidPos`, `validPosList`, `posVars`, `isLeafPos`, `isInternalPos`,
   `IsRightLinear`, `ofList`, and `toGraph` (with `isTree_toGraph`).
4. **Concrete nontrivial witnesses**: constraint systems (including a triangle dual graph and model
   count `3`), CNF formulas, and balanced vs. right-linear vtrees.

## Source correspondence

Corresponds to `main.tex` §2 (`\label{section:A preliminaries $x$}`)
and §4.1 (`\label{lemma:tw_at_most_k}` incidence vs. dual treewidth bound).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_00434

/-! ### 1. Constraint Systems, Incidence Graph, Dual Graph, and `tw_i ≤ tw_d + 1` -/

section ConstraintSystems

/-- A system of Boolean constraints indexed by `I` over variables `V`, where each constraint
`c : I` has a finite scope `scope c` and an evaluation function `eval c` depending only on the
assignment values inside `scope c`. -/
@[ext]
structure ConstraintSystem (V I : Type*) where
  /-- Variables occurring in each constraint. -/
  scope : I → Finset V
  /-- Boolean evaluation of each constraint on a variable assignment. -/
  eval : I → (V → Bool) → Bool
  /-- Evaluation of constraint `c` depends only on variables in `scope c`. -/
  depends_on_scope : ∀ c α β, (∀ v ∈ scope c, α v = β v) → eval c α = eval c β

namespace ConstraintSystem

section Basic

variable {V I : Type*} (F : ConstraintSystem V I)

/-- An assignment `α : V → Bool` satisfies `F` if every constraint evaluates to `true`. -/
@[expose] def satisfies (α : V → Bool) : Prop :=
  ∀ c : I, F.eval c α = true

/-- Definitional expansion of `ConstraintSystem.satisfies`. -/
lemma satisfies_def (α : V → Bool) :
    F.satisfies α = (∀ c : I, F.eval c α = true) := by rfl

@[simp, grind =]
lemma satisfies_iff {α : V → Bool} :
    F.satisfies α ↔ ∀ c : I, F.eval c α = true := by rfl

/-- The set of satisfying assignments (models) of `F`. -/
@[expose] def modelSet : Set (V → Bool) :=
  {α | F.satisfies α}

/-- Definitional expansion of `ConstraintSystem.modelSet`. -/
lemma modelSet_def : F.modelSet = {α | F.satisfies α} := by rfl

@[simp, grind =]
lemma mem_modelSet_iff {α : V → Bool} : α ∈ F.modelSet ↔ F.satisfies α := by rfl

/-- Number of satisfying assignments of `F` over finite variable and constraint index types. -/
@[expose] noncomputable def modelCount : ℕ :=
  Nat.card {α : V → Bool // F.satisfies α}

/-- Definitional expansion of `ConstraintSystem.modelCount`. -/
lemma modelCount_def :
    F.modelCount = Nat.card {α : V → Bool // F.satisfies α} := by rfl

/-- Characterization of `ConstraintSystem.modelCount` as the cardinality of the filtered `Finset`
of all assignments when `V` has decidable equality. -/
theorem modelCount_eq_card_filter [Fintype V] [Fintype I] [DecidableEq V] :
    F.modelCount =
      (Finset.univ.filter fun α : V → Bool ↦ ∀ c : I, F.eval c α = true).card := by
  let _ : DecidablePred F.satisfies :=
    fun α ↦ decidable_of_iff (∀ c : I, F.eval c α = true) F.satisfies_iff.symm
  rw [modelCount_def, Nat.card_eq_fintype_card]
  exact Fintype.card_of_subtype
    (Finset.univ.filter fun α : V → Bool ↦ ∀ c : I, F.eval c α = true)
    fun α ↦ by simp [satisfies_iff]

/-- The bipartite incidence graph of `F` on `V ⊕ I`, joining `inl v` and `inr c` iff
`v ∈ F.scope c`. -/
@[expose] def incidenceGraph : SimpleGraph (V ⊕ I) where
  Adj
    | .inl v, .inr c => v ∈ F.scope c
    | .inr c, .inl v => v ∈ F.scope c
    | _, _ => False
  symm := ⟨by rintro (u | u) (v | v) h <;> exact h⟩
  loopless := ⟨by rintro (u | u) h <;> exact h⟩

/-- Definitional expansion of `ConstraintSystem.incidenceGraph`. -/
lemma incidenceGraph_def (x y : V ⊕ I) :
    F.incidenceGraph.Adj x y = match x, y with
      | .inl v, .inr c => v ∈ F.scope c
      | .inr c, .inl v => v ∈ F.scope c
      | _, _ => False := by rfl

@[simp, grind =]
lemma incidenceGraph_adj_inl_inr (v : V) (c : I) :
    F.incidenceGraph.Adj (.inl v) (.inr c) ↔ v ∈ F.scope c := by rfl

@[simp, grind =]
lemma incidenceGraph_adj_inr_inl (c : I) (v : V) :
    F.incidenceGraph.Adj (.inr c) (.inl v) ↔ v ∈ F.scope c := by rfl

@[simp]
lemma incidenceGraph_adj_inl_inl (v w : V) :
    ¬ F.incidenceGraph.Adj (.inl v) (.inl w) := by
  simp [incidenceGraph_def]

@[simp]
lemma incidenceGraph_adj_inr_inr (c₁ c₂ : I) :
    ¬ F.incidenceGraph.Adj (.inr c₁) (.inr c₂) := by
  simp [incidenceGraph_def]

/-- The dual graph of `F` on `I`, joining distinct constraints whose scopes intersect. -/
@[expose] def dualGraph : SimpleGraph I where
  Adj c₁ c₂ := c₁ ≠ c₂ ∧ ∃ v, v ∈ F.scope c₁ ∧ v ∈ F.scope c₂
  symm := ⟨fun _ _ ⟨hne, v, h₁, h₂⟩ ↦ ⟨hne.symm, v, h₂, h₁⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `ConstraintSystem.dualGraph`. -/
lemma dualGraph_def (c₁ c₂ : I) :
    F.dualGraph.Adj c₁ c₂ = (c₁ ≠ c₂ ∧ ∃ v, v ∈ F.scope c₁ ∧ v ∈ F.scope c₂) := by rfl

@[simp, grind =]
lemma dualGraph_adj {c₁ c₂ : I} :
    F.dualGraph.Adj c₁ c₂ ↔ c₁ ≠ c₂ ∧ ∃ v, v ∈ F.scope c₁ ∧ v ∈ F.scope c₂ := by rfl

/-- The incidence treewidth of `F`, defined as the treewidth of `F.incidenceGraph`. -/
@[expose] noncomputable def incidenceTreewidth [Finite V] [Finite I] : ℕ :=
  F.incidenceGraph.treewidth

/-- Definitional expansion of `ConstraintSystem.incidenceTreewidth`. -/
lemma incidenceTreewidth_def [Finite V] [Finite I] :
    F.incidenceTreewidth = F.incidenceGraph.treewidth := by rfl

/-- The dual treewidth of `F`, defined as the treewidth of `F.dualGraph`. -/
@[expose] noncomputable def dualTreewidth [Finite I] : ℕ :=
  F.dualGraph.treewidth

/-- Definitional expansion of `ConstraintSystem.dualTreewidth`. -/
lemma dualTreewidth_def [Finite I] :
    F.dualTreewidth = F.dualGraph.treewidth := by rfl

end Basic

section IncidenceTreewidthBound

variable {V I : Type*}

private def attachVarLeaves (T : SimpleGraph I) (tOf : V → I) :
    SimpleGraph (I ⊕ V) where
  Adj
    | .inl t₁, .inl t₂ => T.Adj t₁ t₂
    | .inl t, .inr v => t = tOf v
    | .inr v, .inl t => t = tOf v
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (x | x) (y | y) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (x | x) h
    · exact T.loopless.irrefl x h
    · exact h⟩

private lemma isTree_attachVarLeaves {T : SimpleGraph I} (hT : T.IsTree)
    (tOf : V → I) : (attachVarLeaves T tOf).IsTree := by
  classical
  let G := attachVarLeaves T tOf
  obtain ⟨t₀⟩ := hT.connected.nonempty
  have hconn : G.Connected := by
    refine (SimpleGraph.connected_iff _).mpr ⟨?_, ⟨.inl t₀⟩⟩
    have to_t₀ : ∀ z : I ⊕ V, G.Reachable (.inl t₀) z
      | .inl t => (hT.connected t₀ t).map ⟨Sum.inl, fun h ↦ h⟩
      | .inr v => ((hT.connected t₀ (tOf v)).map ⟨Sum.inl, fun h ↦ h⟩).trans
          (SimpleGraph.Adj.reachable (rfl : G.Adj (.inl (tOf v)) (.inr v)))
    exact fun a b ↦ (to_t₀ a).symm.trans (to_t₀ b)
  refine ⟨hconn, fun a c hc ↦ ?_⟩
  by_cases hleaf : ∃ v : V, Sum.inr v ∈ c.support
  · obtain ⟨v, hv⟩ := hleaf
    have hc' := hc.rotate hv
    let cr := c.rotate (.inr v) hv
    have hadj1 : G.Adj (.inr v) cr.snd := cr.adj_snd hc'.not_nil
    have hadj2 : G.Adj (.inr v) cr.penultimate := (cr.adj_penultimate hc'.not_nil).symm
    have hsnd : cr.snd = .inl (tOf v) := by
      rcases hs : cr.snd with t | w <;> rw [hs] at hadj1
      · exact congrArg Sum.inl hadj1.symm
      · exact False.elim hadj1
    have hpen : cr.penultimate = .inl (tOf v) := by
      rcases hp : cr.penultimate with t | w <;> rw [hp] at hadj2
      · exact congrArg Sum.inl hadj2.symm
      · exact False.elim hadj2
    exact hc'.snd_ne_penultimate (hsnd.trans hpen.symm)
  · push Not at hleaf
    let S : Set (I ⊕ V) := Set.range Sum.inl
    have hsub : ∀ z ∈ c.support, z ∈ S := fun z hz ↦ by
      cases z with
      | inl t => exact ⟨t, rfl⟩
      | inr v => exact (hleaf v hz).elim
    let cS := c.induce S hsub
    have hcS : cS.IsCycle :=
      SimpleGraph.Walk.IsCycle.of_map ((SimpleGraph.Walk.map_induce c hsub).symm ▸ hc)
    let f : G.induce S →g T :=
      { toFun := fun z ↦ match z with
          | ⟨.inl t, _⟩ => t
          | ⟨.inr _, h⟩ => absurd h (by simp [S])
        map_rel' := by
          rintro ⟨_ | _, h₁⟩ ⟨_ | _, h₂⟩ hadj
          · exact hadj
          · exact absurd h₂ (by simp [S])
          · exact absurd h₁ (by simp [S])
          · exact absurd h₁ (by simp [S]) }
    have hfinj : Function.Injective f := by
      rintro ⟨_ | _, h₁⟩ ⟨_ | _, h₂⟩ heq
      · exact Subtype.ext (congrArg Sum.inl heq)
      · exact absurd h₂ (by simp [S])
      · exact absurd h₁ (by simp [S])
      · exact absurd h₁ (by simp [S])
    exact hT.isAcyclic (cS.map f) (hcS.map hfinj)

/-- The incidence treewidth of a finite constraint system is at most its dual treewidth plus one. -/
theorem incidenceTreewidth_le_dualTreewidth_add_one [Finite V] [Finite I]
    (F : ConstraintSystem V I) :
    F.incidenceGraph.treewidth ≤ F.dualGraph.treewidth + 1 := by
  classical
  obtain ⟨m, T, X, hTD, hbags⟩ := F.dualGraph.hasTreewidthLe_treewidth
  have hexBag : ∀ v : V, ∃ t : Fin m, ∀ c : I, v ∈ F.scope c → c ∈ X t := by
    intro v
    have hcl : F.dualGraph.IsClique {c : I | v ∈ F.scope c} := fun c₁ hc₁ c₂ hc₂ hne ↦
      ⟨hne, v, hc₁, hc₂⟩
    exact hTD.exists_subset_bag_of_isClique (Set.toFinite _) hcl
  let tOf : V → Fin m := fun v ↦ Classical.choose (hexBag v)
  have htOf : ∀ v : V, ∀ c : I, v ∈ F.scope c → c ∈ X (tOf v) :=
    fun v ↦ Classical.choose_spec (hexBag v)
  let T' : SimpleGraph (Fin m ⊕ V) := attachVarLeaves T tOf
  let Y : Fin m ⊕ V → Set (V ⊕ I) := fun
    | .inl t => Sum.inr '' X t
    | .inr v => insert (.inl v) (Sum.inr '' X (tOf v))
  have hT' : T'.IsTree := isTree_attachVarLeaves hTD.isTree tOf
  have hcov : (⋃ z, Y z) = Set.univ := by
    ext (v | c) <;> simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    · exact ⟨.inr v, Set.mem_insert _ _⟩
    · obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex c
      exact ⟨.inl t, Set.mem_image_of_mem _ ht⟩
  have hedge : ∀ ⦃a b : V ⊕ I⦄, F.incidenceGraph.Adj a b → ∃ z, a ∈ Y z ∧ b ∈ Y z := by
    rintro (v | c) (w | d) hadj
    · exact (F.incidenceGraph_adj_inl_inl v w hadj).elim
    · exact ⟨.inr v, Set.mem_insert _ _, Set.mem_insert_of_mem _ ⟨d, htOf v d hadj, rfl⟩⟩
    · exact ⟨.inr w, Set.mem_insert_of_mem _ ⟨c, htOf w c hadj, rfl⟩, Set.mem_insert _ _⟩
    · exact (F.incidenceGraph_adj_inr_inr c d hadj).elim
  have hfib : ∀ x : V ⊕ I, (T'.induce {z : Fin m ⊕ V | x ∈ Y z}).Preconnected := by
    rintro (v | c)
    · have hsub : {z : Fin m ⊕ V | Sum.inl v ∈ Y z} = {.inr v} := by
        ext (t | w) <;> simp [Y, eq_comm]
      rw [hsub]
      exact SimpleGraph.Preconnected.of_subsingleton
    · let Fset := {z : Fin m ⊕ V | Sum.inr c ∈ Y z}
      have hmem_inl : ∀ {t : Fin m}, c ∈ X t → Sum.inl t ∈ Fset := fun ht ↦ ⟨c, ht, rfl⟩
      have lift_inl : ∀ {t₁ t₂ : Fin m} (ht₁ : Sum.inl t₁ ∈ Fset) (ht₂ : Sum.inl t₂ ∈ Fset),
          (T'.induce Fset).Reachable ⟨.inl t₁, ht₁⟩ ⟨.inl t₂, ht₂⟩ := by
        intro t₁ t₂ ht₁ ht₂
        rcases ht₁ with ⟨c₁, hc₁, h1⟩
        have hc₁' : c ∈ X t₁ := Sum.inr.inj h1 ▸ hc₁
        rcases ht₂ with ⟨c₂, hc₂, h2⟩
        have hc₂' : c ∈ X t₂ := Sum.inr.inj h2 ▸ hc₂
        obtain ⟨p⟩ := hTD.preconnected_fiber c ⟨t₁, hc₁'⟩ ⟨t₂, hc₂'⟩
        let φ : T.induce {t | c ∈ X t} →g T'.induce Fset :=
          { toFun := fun z ↦ ⟨.inl z.1, hmem_inl z.2⟩
            map_rel' := fun hadj ↦ hadj }
        exact ⟨p.map φ⟩
      rintro ⟨t₁ | v₁, hz₁⟩ ⟨t₂ | v₂, hz₂⟩
      · exact lift_inl hz₁ hz₂
      · have hcv₂ : c ∈ X (tOf v₂) := by
          rcases hz₂ with h | ⟨_, h, heq⟩
          · cases h
          · exact Sum.inr.inj heq ▸ h
        have hadj : (T'.induce Fset).Adj ⟨.inl (tOf v₂), hmem_inl hcv₂⟩ ⟨.inr v₂, hz₂⟩ := by rfl
        exact (lift_inl hz₁ (hmem_inl hcv₂)).trans hadj.reachable
      · have hcv₁ : c ∈ X (tOf v₁) := by
          rcases hz₁ with h | ⟨_, h, heq⟩
          · cases h
          · exact Sum.inr.inj heq ▸ h
        have hadj : (T'.induce Fset).Adj ⟨.inr v₁, hz₁⟩ ⟨.inl (tOf v₁), hmem_inl hcv₁⟩ := by rfl
        exact hadj.reachable.trans (lift_inl (hmem_inl hcv₁) hz₂)
      · have hcv₁ : c ∈ X (tOf v₁) := by
          rcases hz₁ with h | ⟨_, h, heq⟩
          · cases h
          · exact Sum.inr.inj heq ▸ h
        have hcv₂ : c ∈ X (tOf v₂) := by
          rcases hz₂ with h | ⟨_, h, heq⟩
          · cases h
          · exact Sum.inr.inj heq ▸ h
        have h1 : (T'.induce Fset).Adj ⟨.inr v₁, hz₁⟩ ⟨.inl (tOf v₁), hmem_inl hcv₁⟩ := by rfl
        have h2 : (T'.induce Fset).Adj ⟨.inl (tOf v₂), hmem_inl hcv₂⟩ ⟨.inr v₂, hz₂⟩ := by rfl
        exact h1.reachable.trans ((lift_inl (hmem_inl hcv₁) (hmem_inl hcv₂)).trans h2.reachable)
  have hwidth : ∀ z : Fin m ⊕ V, (Y z).Finite ∧ (Y z).ncard ≤ (F.dualGraph.treewidth + 1) + 1 := by
    rintro (t | v)
    · refine ⟨(hbags t).1.image _, ?_⟩
      dsimp only [Y]
      rw [Set.ncard_image_of_injective _ Sum.inr_injective]
      exact (hbags t).2.trans (Nat.le_succ _)
    · refine ⟨((hbags (tOf v)).1.image _).insert _, ?_⟩
      dsimp only [Y]
      have hle := Set.ncard_insert_le (.inl v : V ⊕ I) (Sum.inr '' X (tOf v))
      rw [Set.ncard_image_of_injective _ Sum.inr_injective] at hle
      have hb := (hbags (tOf v)).2
      omega
  have hTD' : F.incidenceGraph.IsTreeDecompositionOfWidthLe T' Y (F.dualGraph.treewidth + 1) :=
    ⟨⟨hT', hcov, hedge, hfib⟩, hwidth⟩
  exact SimpleGraph.treewidth_le_iff.mpr (SimpleGraph.HasTreewidthLe.of_finite hTD')

/-- Every finite constraint system admits a nice tree decomposition of its incidence graph of width
at most `F.dualGraph.treewidth + 1`. -/
theorem exists_isNice_incidenceGraph [Finite V] [Finite I] (F : ConstraintSystem V I) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set (V ⊕ I)) (r : Fin n),
      IsNiceTreeDecomposition F.incidenceGraph T X r ∧
      F.incidenceGraph.IsTreeDecompositionOfWidthLe T X (F.dualGraph.treewidth + 1) :=
  exists_isNice_of_hasTreewidthLe
    (SimpleGraph.treewidth_le_iff.mp F.incidenceTreewidth_le_dualTreewidth_add_one)

end IncidenceTreewidthBound

end ConstraintSystem

end ConstraintSystems

/-! ### 2. CNF Formulas -/

section CNFFormulas

/-- A Boolean literal over variable type `V`, with variable `var` and polarity `pos` (`true` for a
positive literal, `false` for a negated literal). -/
@[ext]
structure BoolLit (V : Type*) where
  /-- Underlying variable of the literal. -/
  var : V
  /-- Polarity (`true` for positive, `false` for negative). -/
  pos : Bool
deriving DecidableEq

namespace BoolLit

variable {V : Type*}

/-- Evaluate literal `ℓ` under assignment `α : V → Bool`. -/
@[expose] def eval (ℓ : BoolLit V) (α : V → Bool) : Bool :=
  if ℓ.pos then α ℓ.var else !(α ℓ.var)

/-- Definitional expansion of `BoolLit.eval`. -/
lemma eval_def (ℓ : BoolLit V) (α : V → Bool) :
    ℓ.eval α = if ℓ.pos then α ℓ.var else !(α ℓ.var) := by rfl

@[simp, grind =]
lemma eval_mk (v : V) (pos : Bool) (α : V → Bool) :
    (BoolLit.mk v pos).eval α = if pos then α v else !(α v) := by rfl

/-- Negate the polarity of a literal. -/
@[expose] def negate (ℓ : BoolLit V) : BoolLit V :=
  ⟨ℓ.var, !ℓ.pos⟩

/-- Definitional expansion of `BoolLit.negate`. -/
lemma negate_def (ℓ : BoolLit V) : ℓ.negate = ⟨ℓ.var, !ℓ.pos⟩ := by rfl

@[simp, grind =]
lemma var_negate (ℓ : BoolLit V) : ℓ.negate.var = ℓ.var := by rfl

@[simp, grind =]
lemma pos_negate (ℓ : BoolLit V) : ℓ.negate.pos = !ℓ.pos := by rfl

@[simp]
lemma negate_negate (ℓ : BoolLit V) : ℓ.negate.negate = ℓ := by
  ext <;> simp [negate_def]

@[simp, grind =]
lemma eval_negate (ℓ : BoolLit V) (α : V → Bool) :
    ℓ.negate.eval α = !(ℓ.eval α) := by
  cases hpos : ℓ.pos <;> simp [eval_def, negate_def, hpos]

end BoolLit

/-- A disjunctive Boolean clause over `V`, represented as a finite set of literals. -/
abbrev BoolClause (V : Type*) := Finset (BoolLit V)

namespace BoolClause

variable {V : Type*}

/-- Evaluate a clause as the disjunction of its literals under assignment `α`. -/
@[expose] def evalClause (C : BoolClause V) (α : V → Bool) : Bool :=
  @Finset.fold _ _ (· || ·) ⟨Bool.or_comm⟩ ⟨Bool.or_assoc⟩ false (fun ℓ ↦ ℓ.eval α) C

/-- Definitional expansion of `BoolClause.evalClause`. -/
lemma evalClause_def (C : BoolClause V) (α : V → Bool) :
    C.evalClause α =
      @Finset.fold _ _ (· || ·) ⟨Bool.or_comm⟩ ⟨Bool.or_assoc⟩ false (fun ℓ ↦ ℓ.eval α) C := by rfl

@[simp, grind =]
lemma evalClause_eq_true_iff {C : BoolClause V} {α : V → Bool} :
    C.evalClause α = true ↔ ∃ ℓ ∈ C, ℓ.eval α = true := by
  classical
  induction C using Finset.induction_on with
  | empty => simp [evalClause_def]
  | insert ℓ C hℓ ih =>
    rw [evalClause_def, Finset.fold_insert (hc := ⟨Bool.or_comm⟩) (ha := ⟨Bool.or_assoc⟩) hℓ]
    change (ℓ.eval α || evalClause C α) = true ↔ _
    rw [Bool.or_eq_true, ih]
    simp

@[simp]
lemma evalClause_empty (α : V → Bool) : (∅ : BoolClause V).evalClause α = false := by
  simp [evalClause_def]

@[simp]
lemma evalClause_singleton (ℓ : BoolLit V) (α : V → Bool) :
    ({ℓ} : BoolClause V).evalClause α = ℓ.eval α := by
  simp [evalClause_def]

/-- The finite set of variables occurring in clause `C`. -/
@[expose] def clauseVars [DecidableEq V] (C : BoolClause V) : Finset V :=
  C.image BoolLit.var

/-- Definitional expansion of `BoolClause.clauseVars`. -/
lemma clauseVars_def [DecidableEq V] (C : BoolClause V) :
    C.clauseVars = C.image BoolLit.var := by rfl

@[simp, grind =]
lemma mem_clauseVars_iff [DecidableEq V] {C : BoolClause V} {v : V} :
    v ∈ C.clauseVars ↔ ∃ ℓ ∈ C, ℓ.var = v := by
  simp [clauseVars_def]

/-- Clause evaluation depends only on the variables occurring in the clause. -/
theorem evalClause_congr [DecidableEq V] (C : BoolClause V) {α β : V → Bool}
    (h : ∀ v ∈ C.clauseVars, α v = β v) : C.evalClause α = C.evalClause β := by
  have heq : ∀ ℓ ∈ C, ℓ.eval α = ℓ.eval β := fun ℓ hℓ ↦ by
    have hv : α ℓ.var = β ℓ.var := h ℓ.var (mem_clauseVars_iff.mpr ⟨ℓ, hℓ, rfl⟩)
    simp [BoolLit.eval_def, hv]
  exact Bool.eq_iff_iff.mpr (by
    simp only [evalClause_eq_true_iff]
    exact ⟨fun ⟨ℓ, hℓ, he⟩ ↦ ⟨ℓ, hℓ, heq ℓ hℓ ▸ he⟩,
      fun ⟨ℓ, hℓ, he⟩ ↦ ⟨ℓ, hℓ, heq ℓ hℓ ▸ he⟩⟩)

end BoolClause

/-- A CNF formula indexed by `I` over variables `V`, mapping each index to a clause. -/
@[ext]
structure CNFFormula (V I : Type*) where
  /-- Family of disjunctive clauses comprising the CNF formula. -/
  clauses : I → BoolClause V

namespace CNFFormula

variable {V I : Type*}

/-- View a CNF formula as a constraint system whose scopes are `clauseVars`. -/
@[expose] def toConstraintSystem [DecidableEq V] (F : CNFFormula V I) : ConstraintSystem V I where
  scope i := (F.clauses i).clauseVars
  eval i α := (F.clauses i).evalClause α
  depends_on_scope i _ _ h := (F.clauses i).evalClause_congr h

/-- Definitional expansion of `CNFFormula.toConstraintSystem`. -/
lemma toConstraintSystem_def [DecidableEq V] (F : CNFFormula V I) :
    F.toConstraintSystem =
      { scope := fun i ↦ (F.clauses i).clauseVars
        eval := fun i α ↦ (F.clauses i).evalClause α
        depends_on_scope := fun i _ _ h ↦ (F.clauses i).evalClause_congr h } := by rfl

@[simp, grind =]
lemma toConstraintSystem_scope [DecidableEq V] (F : CNFFormula V I) (i : I) :
    F.toConstraintSystem.scope i = (F.clauses i).clauseVars := by rfl

@[simp, grind =]
lemma toConstraintSystem_eval [DecidableEq V] (F : CNFFormula V I) (i : I) (α : V → Bool) :
    F.toConstraintSystem.eval i α = (F.clauses i).evalClause α := by rfl

/-- An assignment `α` satisfies a CNF formula `F` if it satisfies every clause of `F`. -/
@[expose] def satisfies (F : CNFFormula V I) (α : V → Bool) : Prop :=
  ∀ i : I, (F.clauses i).evalClause α = true

/-- Definitional expansion of `CNFFormula.satisfies`. -/
lemma satisfies_def (F : CNFFormula V I) (α : V → Bool) :
    F.satisfies α = ∀ i : I, (F.clauses i).evalClause α = true := by rfl

@[simp, grind =]
lemma satisfies_iff {F : CNFFormula V I} {α : V → Bool} :
    F.satisfies α ↔ ∀ i : I, (F.clauses i).evalClause α = true := by rfl

@[grind =]
lemma satisfies_toConstraintSystem [DecidableEq V] (F : CNFFormula V I) (α : V → Bool) :
    F.toConstraintSystem.satisfies α ↔ F.satisfies α := by rfl

/-- Boolean evaluation of a finite-clause CNF formula `F` under assignment `α`. -/
@[expose] def eval [Fintype I] (F : CNFFormula V I) (α : V → Bool) : Bool :=
  @Finset.fold _ _ (· && ·) ⟨Bool.and_comm⟩ ⟨Bool.and_assoc⟩ true
    (fun i : I ↦ (F.clauses i).evalClause α) Finset.univ

/-- Definitional expansion of `CNFFormula.eval`. -/
lemma eval_def [Fintype I] (F : CNFFormula V I) (α : V → Bool) :
    F.eval α = @Finset.fold _ _ (· && ·) ⟨Bool.and_comm⟩ ⟨Bool.and_assoc⟩ true
      (fun i : I ↦ (F.clauses i).evalClause α) Finset.univ := by rfl

private lemma fold_and_eq_true_iff {α : Type*} (s : Finset α) (f : α → Bool) :
    @Finset.fold _ _ (· && ·) ⟨Bool.and_comm⟩ ⟨Bool.and_assoc⟩ true f s = true ↔
      ∀ x ∈ s, f x = true := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert (hc := ⟨Bool.and_comm⟩) (ha := ⟨Bool.and_assoc⟩) ha]
    change (f a && @Finset.fold _ _ (· && ·) ⟨Bool.and_comm⟩ ⟨Bool.and_assoc⟩ true f s) = true ↔ _
    rw [Bool.and_eq_true, ih]
    simp

@[simp, grind =]
lemma eval_eq_true_iff [Fintype I] {F : CNFFormula V I} {α : V → Bool} :
    F.eval α = true ↔ F.satisfies α := by
  rw [eval_def, fold_and_eq_true_iff, satisfies_iff]
  simp

/-- The bipartite incidence graph of a CNF formula `F` on `V ⊕ I`. -/
@[expose] def incidenceGraph (F : CNFFormula V I) : SimpleGraph (V ⊕ I) where
  Adj
    | .inl v, .inr i => ∃ ℓ ∈ F.clauses i, ℓ.var = v
    | .inr i, .inl v => ∃ ℓ ∈ F.clauses i, ℓ.var = v
    | _, _ => False
  symm := ⟨by rintro (x | x) (y | y) h <;> exact h⟩
  loopless := ⟨by rintro (x | x) h <;> exact h⟩

/-- Definitional expansion of `CNFFormula.incidenceGraph`. -/
lemma incidenceGraph_def (F : CNFFormula V I) (x y : V ⊕ I) :
    F.incidenceGraph.Adj x y = match x, y with
      | .inl v, .inr i => ∃ ℓ ∈ F.clauses i, ℓ.var = v
      | .inr i, .inl v => ∃ ℓ ∈ F.clauses i, ℓ.var = v
      | _, _ => False := by rfl

@[simp, grind =]
lemma incidenceGraph_adj_inl_inr (F : CNFFormula V I) (v : V) (i : I) :
    F.incidenceGraph.Adj (.inl v) (.inr i) ↔ ∃ ℓ ∈ F.clauses i, ℓ.var = v := by rfl

@[simp, grind =]
lemma incidenceGraph_adj_inr_inl (F : CNFFormula V I) (i : I) (v : V) :
    F.incidenceGraph.Adj (.inr i) (.inl v) ↔ ∃ ℓ ∈ F.clauses i, ℓ.var = v := by rfl

@[simp]
lemma incidenceGraph_adj_inl_inl (F : CNFFormula V I) (v w : V) :
    ¬ F.incidenceGraph.Adj (.inl v) (.inl w) := by
  simp [incidenceGraph_def]

@[simp]
lemma incidenceGraph_adj_inr_inr (F : CNFFormula V I) (i j : I) :
    ¬ F.incidenceGraph.Adj (.inr i) (.inr j) := by
  simp [incidenceGraph_def]

/-- Compatibility between `CNFFormula.incidenceGraph` and `ConstraintSystem.incidenceGraph`. -/
theorem incidenceGraph_eq_toConstraintSystem [DecidableEq V] (F : CNFFormula V I) :
    F.incidenceGraph = F.toConstraintSystem.incidenceGraph := by
  ext (x | x) (y | y) <;> simp

end CNFFormula

end CNFFormulas

/-! ### 3. Vtrees -/

section Vtrees

/-- A rooted full binary variable tree (vtree) whose leaves carry variable labels from `V`. -/
inductive Vtree (V : Type*) where
  /-- Leaf labeled by a single variable `v`. -/
  | leaf (v : V)
  /-- Internal binary node with left and right subtrees. -/
  | node (left right : Vtree V)
deriving DecidableEq

namespace Vtree

variable {V : Type*}

/-- Left-to-right list of leaf variable labels in `τ`. -/
@[expose] def vars : Vtree V → List V
  | .leaf v => [v]
  | .node l r => l.vars ++ r.vars

@[simp, grind =]
lemma vars_leaf (v : V) : (Vtree.leaf v).vars = [v] := by rfl

@[simp, grind =]
lemma vars_node (l r : Vtree V) : (Vtree.node l r).vars = l.vars ++ r.vars := by rfl

/-- The set of variables appearing on leaves of `τ`. -/
@[expose] def varSet (τ : Vtree V) : Set V :=
  {v | v ∈ τ.vars}

/-- Definitional expansion of `Vtree.varSet`. -/
lemma varSet_def (τ : Vtree V) : τ.varSet = {v | v ∈ τ.vars} := by rfl

@[simp, grind =]
lemma mem_varSet_iff {τ : Vtree V} {v : V} : v ∈ τ.varSet ↔ v ∈ τ.vars := by rfl

/-- The finite set of variables appearing on leaves of `τ`. -/
@[expose] def varFinset [DecidableEq V] (τ : Vtree V) : Finset V :=
  τ.vars.toFinset

/-- Definitional expansion of `Vtree.varFinset`. -/
lemma varFinset_def [DecidableEq V] (τ : Vtree V) : τ.varFinset = τ.vars.toFinset := by rfl

@[simp, grind =]
lemma mem_varFinset_iff [DecidableEq V] {τ : Vtree V} {v : V} :
    v ∈ τ.varFinset ↔ v ∈ τ.vars := List.mem_toFinset

/-- A vtree `τ` is valid if no variable appears at more than one leaf. -/
@[expose] def IsValid (τ : Vtree V) : Prop :=
  τ.vars.Nodup

/-- Definitional expansion of `Vtree.IsValid`. -/
lemma isValid_def (τ : Vtree V) : τ.IsValid = τ.vars.Nodup := by rfl

@[simp, grind =]
lemma isValid_iff {τ : Vtree V} : τ.IsValid ↔ τ.vars.Nodup := by rfl

/-- A vtree `τ` is over a variable set `X` if it is valid and its leaf variables equal `X`. -/
@[expose] def IsOver (τ : Vtree V) (X : Set V) : Prop :=
  τ.vars.Nodup ∧ τ.varSet = X

/-- Definitional expansion of `Vtree.IsOver`. -/
lemma isOver_def (τ : Vtree V) (X : Set V) :
    τ.IsOver X = (τ.vars.Nodup ∧ τ.varSet = X) := by rfl

@[simp, grind =]
lemma isOver_iff {τ : Vtree V} {X : Set V} :
    τ.IsOver X ↔ τ.vars.Nodup ∧ τ.varSet = X := by rfl

/-- A vtree `τ` is a full vtree over a variable type `V` if every `v : V` occurs at a unique leaf
of `τ`. -/
@[expose] def IsFullOver (τ : Vtree V) : Prop :=
  τ.vars.Nodup ∧ ∀ v : V, v ∈ τ.vars

/-- Definitional expansion of `Vtree.IsFullOver`. -/
lemma isFullOver_def (τ : Vtree V) :
    τ.IsFullOver = (τ.vars.Nodup ∧ ∀ v : V, v ∈ τ.vars) := by rfl

@[simp, grind =]
lemma isFullOver_iff {τ : Vtree V} :
    τ.IsFullOver ↔ τ.vars.Nodup ∧ ∀ v : V, v ∈ τ.vars := by rfl

theorem IsFullOver.isOver_univ {τ : Vtree V} (h : τ.IsFullOver) :
    τ.IsOver Set.univ :=
  ⟨h.1, Set.eq_univ_iff_forall.mpr h.2⟩

/-- Follow a path `p : List Bool` from the root of `τ` (`false` = left, `true` = right). -/
@[expose] def subtreeAt : Vtree V → List Bool → Option (Vtree V)
  | τ, [] => some τ
  | .leaf _, _ :: _ => none
  | .node l _, false :: p => l.subtreeAt p
  | .node _ r, true :: p => r.subtreeAt p

@[simp, grind =]
lemma subtreeAt_nil (τ : Vtree V) : τ.subtreeAt [] = some τ := by
  cases τ <;> rfl

@[simp, grind =]
lemma subtreeAt_leaf_cons (v : V) (b : Bool) (p : List Bool) :
    (Vtree.leaf v).subtreeAt (b :: p) = none := by rfl

@[simp, grind =]
lemma subtreeAt_node_false (l r : Vtree V) (p : List Bool) :
    (Vtree.node l r).subtreeAt (false :: p) = l.subtreeAt p := by rfl

@[simp, grind =]
lemma subtreeAt_node_true (l r : Vtree V) (p : List Bool) :
    (Vtree.node l r).subtreeAt (true :: p) = r.subtreeAt p := by rfl

/-- Concatenating paths composes `subtreeAt` via `Option.bind`. -/
theorem subtreeAt_append (τ : Vtree V) (p q : List Bool) :
    τ.subtreeAt (p ++ q) = (τ.subtreeAt p).bind (fun σ ↦ σ.subtreeAt q) := by
  induction p generalizing τ with
  | nil => simp
  | cons b p ih =>
    cases τ with
    | leaf v => simp
    | node l r => cases b <;> simp [ih]

/-- Validity of a vtree is inherited by every subtree. -/
theorem IsValid.subtreeAt {τ σ : Vtree V} {p : List Bool} (hτ : τ.IsValid)
    (hp : τ.subtreeAt p = some σ) : σ.IsValid := by
  induction p generalizing τ with
  | nil => simp only [subtreeAt_nil, Option.some.injEq] at hp; exact hp ▸ hτ
  | cons b p ih =>
    cases τ with
    | leaf v => simp at hp
    | node l r =>
      rw [isValid_iff, vars_node, List.nodup_append] at hτ
      cases b
      · exact ih hτ.1 hp
      · exact ih hτ.2.1 hp

private lemma vars_subset_of_subtreeAt :
    ∀ {σ σ' : Vtree V} {p : List Bool},
      σ.subtreeAt p = some σ' → ∀ v ∈ σ'.vars, v ∈ σ.vars
  | σ, σ', [], hp, v, hv => by
    simp only [subtreeAt_nil, Option.some.injEq] at hp; exact hp ▸ hv
  | .leaf _, _, _ :: _, hp, _, _ => by simp at hp
  | .node l r, σ', false :: p, hp, v, hv => by
    simp only [subtreeAt_node_false] at hp
    exact List.mem_append_left _ (vars_subset_of_subtreeAt hp v hv)
  | .node l r, σ', true :: p, hp, v, hv => by
    simp only [subtreeAt_node_true] at hp
    exact List.mem_append_right _ (vars_subset_of_subtreeAt hp v hv)

/-- The set of valid node positions in `τ`. -/
@[expose] def ValidPos (τ : Vtree V) : Set (List Bool) :=
  {p | (τ.subtreeAt p).isSome}

/-- Definitional expansion of `Vtree.ValidPos`. -/
lemma validPos_def (τ : Vtree V) : τ.ValidPos = {p | (τ.subtreeAt p).isSome} := by rfl

@[simp, grind =]
lemma mem_validPos_iff {τ : Vtree V} {p : List Bool} :
    p ∈ τ.ValidPos ↔ (τ.subtreeAt p).isSome := by rfl

lemma nil_mem_validPos (τ : Vtree V) : [] ∈ τ.ValidPos := by
  simp [validPos_def]

/-- Any prefix of a valid position is a valid position. -/
theorem mem_validPos_of_prefix {τ : Vtree V} {p q : List Bool} (hpq : p <+: q)
    (hq : q ∈ τ.ValidPos) : p ∈ τ.ValidPos := by
  obtain ⟨r, rfl⟩ := hpq
  rw [mem_validPos_iff, subtreeAt_append] at hq
  rw [mem_validPos_iff]
  cases h : τ.subtreeAt p <;> simp_all

/-- Explicit list enumerating all valid positions of `τ`. -/
@[expose] def validPosList : Vtree V → List (List Bool)
  | .leaf _ => [[]]
  | .node l r => [] :: (l.validPosList.map (false :: ·) ++ r.validPosList.map (true :: ·))

@[simp]
lemma validPosList_leaf (v : V) : (Vtree.leaf v).validPosList = [[]] := by rfl

lemma validPosList_node (l r : Vtree V) :
    (Vtree.node l r).validPosList =
      [] :: (l.validPosList.map (false :: ·) ++ r.validPosList.map (true :: ·)) := by rfl

@[simp, grind =]
theorem mem_validPosList_iff {τ : Vtree V} {p : List Bool} :
    p ∈ τ.validPosList ↔ p ∈ τ.ValidPos := by
  induction τ generalizing p with
  | leaf v =>
    cases p with
    | nil => simp
    | cons b p => simp [validPos_def]
  | node l r ihl ihr =>
    cases p with
    | nil => simp [validPosList_node]
    | cons b p =>
      cases b <;> simp [validPosList_node, ihl, ihr, validPos_def]

/-- The list `τ.validPosList` has no duplicates. -/
theorem nodup_validPosList (τ : Vtree V) : τ.validPosList.Nodup := by
  induction τ with
  | leaf v => simp
  | node l r ihl ihr =>
    rw [validPosList_node, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp
    · rw [List.nodup_append]
      refine ⟨ihl.map (List.cons_injective), ihr.map (List.cons_injective), ?_⟩
      intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
      cases hxy

/-- Canonical computable `Fintype` instance on the valid positions of a vtree `τ`. -/
instance instFintypeValidPos (τ : Vtree V) : Fintype {p : List Bool // p ∈ τ.ValidPos} where
  elems := ⟨(τ.validPosList.pmap (fun p hp ↦ ⟨p, (τ.mem_validPosList_iff).mp hp⟩)
    (fun _ hp ↦ hp) : List {p : List Bool // p ∈ τ.ValidPos}), by
      refine List.Nodup.of_map Subtype.val ?_
      simpa using τ.nodup_validPosList⟩
  complete := fun ⟨p, hp⟩ ↦ by
    simp only [Finset.mem_mk, Multiset.mem_coe, List.mem_pmap]
    exact ⟨p, τ.mem_validPosList_iff.mpr hp, rfl⟩

/-- Variables appearing below position `p` in `τ` (empty if `p` is invalid). -/
@[expose] def posVars (τ : Vtree V) (p : List Bool) : Set V :=
  match τ.subtreeAt p with
  | none => ∅
  | some σ => σ.varSet

/-- Definitional expansion of `Vtree.posVars`. -/
lemma posVars_def (τ : Vtree V) (p : List Bool) :
    τ.posVars p = match τ.subtreeAt p with | none => ∅ | some σ => σ.varSet := by rfl

@[simp]
lemma posVars_nil (τ : Vtree V) : τ.posVars [] = τ.varSet := by
  simp [posVars_def]

theorem posVars_of_subtreeAt {τ σ : Vtree V} {p : List Bool}
    (hp : τ.subtreeAt p = some σ) : τ.posVars p = σ.varSet := by
  simp [posVars_def, hp]

/-- Variables below a descendant position `q` are a subset of those below an ancestor `p`. -/
theorem posVars_subset_of_prefix {τ : Vtree V} {p q : List Bool} (hpq : p <+: q) :
    τ.posVars q ⊆ τ.posVars p := by
  obtain ⟨r, rfl⟩ := hpq
  intro v hv
  rw [posVars_def, subtreeAt_append] at hv
  cases hp : τ.subtreeAt p with
  | none => simp [hp] at hv
  | some σ =>
    rw [hp] at hv
    dsimp only [Option.bind] at hv
    cases hq : σ.subtreeAt r with
    | none => simp [hq] at hv
    | some σ' =>
      rw [hq] at hv
      exact (posVars_of_subtreeAt hp) ▸ vars_subset_of_subtreeAt hq v hv

/-- Position `p` in `τ` addresses a leaf node. -/
@[expose] def isLeafPos (τ : Vtree V) (p : List Bool) : Prop :=
  ∃ v, τ.subtreeAt p = some (.leaf v)

/-- Definitional expansion of `Vtree.isLeafPos`. -/
lemma isLeafPos_def (τ : Vtree V) (p : List Bool) :
    τ.isLeafPos p = (∃ v, τ.subtreeAt p = some (.leaf v)) := by rfl

@[simp, grind =]
lemma isLeafPos_iff {τ : Vtree V} {p : List Bool} :
    τ.isLeafPos p ↔ ∃ v, τ.subtreeAt p = some (.leaf v) := by rfl

/-- Position `p` in `τ` addresses an internal binary node. -/
@[expose] def isInternalPos (τ : Vtree V) (p : List Bool) : Prop :=
  ∃ l r, τ.subtreeAt p = some (.node l r)

/-- Definitional expansion of `Vtree.isInternalPos`. -/
lemma isInternalPos_def (τ : Vtree V) (p : List Bool) :
    τ.isInternalPos p = (∃ l r, τ.subtreeAt p = some (.node l r)) := by rfl

@[simp, grind =]
lemma isInternalPos_iff {τ : Vtree V} {p : List Bool} :
    τ.isInternalPos p ↔ ∃ l r, τ.subtreeAt p = some (.node l r) := by rfl

/-- In a valid vtree, positions below the left and right children of an internal node have disjoint
variable sets. -/
theorem disjoint_posVars_of_fork {τ : Vtree V} (hτ : τ.IsValid) {p q₁ q₂ : List Bool}
    (hp : τ.isInternalPos p) (h₁ : p ++ [false] <+: q₁) (h₂ : p ++ [true] <+: q₂) :
    Disjoint (τ.posVars q₁) (τ.posVars q₂) := by
  obtain ⟨l, r, hsub⟩ := hp
  have hvalid : (Vtree.node l r).IsValid := hτ.subtreeAt hsub
  rw [isValid_iff, vars_node, List.nodup_append] at hvalid
  have hsub₁ : τ.posVars q₁ ⊆ l.varSet := by
    refine (posVars_subset_of_prefix h₁).trans ?_
    rw [posVars_def, subtreeAt_append, hsub]
    simp
  have hsub₂ : τ.posVars q₂ ⊆ r.varSet := by
    refine (posVars_subset_of_prefix h₂).trans ?_
    rw [posVars_def, subtreeAt_append, hsub]
    simp
  exact Set.disjoint_left.mpr fun x hv₁ hv₂ ↦ hvalid.2.2 x (hsub₁ hv₁) x (hsub₂ hv₂) rfl

/-- A vtree is right-linear if every internal node has a leaf as its left child. -/
@[expose] def IsRightLinear : Vtree V → Prop
  | .leaf _ => True
  | .node (.leaf _) r => r.IsRightLinear
  | .node (.node _ _) _ => False

@[simp]
lemma isRightLinear_leaf (v : V) : (Vtree.leaf v).IsRightLinear := trivial

@[simp, grind =]
lemma isRightLinear_node_leaf (v : V) (r : Vtree V) :
    (Vtree.node (.leaf v) r).IsRightLinear ↔ r.IsRightLinear := by rfl

@[simp]
lemma not_isRightLinear_node_node (l₁ l₂ r : Vtree V) :
    ¬ (Vtree.node (.node l₁ l₂) r).IsRightLinear := not_false

/-- Construct a right-linear vtree from a nonempty list of variables. -/
@[expose] def ofList : (l : List V) → l ≠ [] → Vtree V
  | [v], _ => .leaf v
  | v :: a :: rest, _ => .node (.leaf v) (ofList (a :: rest) (List.cons_ne_nil a rest))

@[simp]
lemma ofList_singleton (v : V) :
    ofList [v] (List.cons_ne_nil v []) = .leaf v := by rfl

lemma ofList_cons_cons (v a : V) (rest : List V) :
    ofList (v :: a :: rest) (List.cons_ne_nil v (a :: rest)) =
      .node (.leaf v) (ofList (a :: rest) (List.cons_ne_nil a rest)) := by rfl

/-- The variable list of `Vtree.ofList l hl` equals `l`. -/
@[simp]
theorem vars_ofList (l : List V) (hl : l ≠ []) : (ofList l hl).vars = l := by
  match l with
  | [] => exact (hl rfl).elim
  | [v] => rfl
  | v :: a :: rest =>
    rw [ofList_cons_cons, vars_node, vars_leaf, vars_ofList (a :: rest) (List.cons_ne_nil a rest)]
    rfl

/-- Every vtree built via `Vtree.ofList` is right-linear. -/
theorem isRightLinear_ofList (l : List V) (hl : l ≠ []) : (ofList l hl).IsRightLinear := by
  match l with
  | [] => exact (hl rfl).elim
  | [v] => simp
  | v :: a :: rest =>
    rw [ofList_cons_cons, isRightLinear_node_leaf]
    exact isRightLinear_ofList (a :: rest) (List.cons_ne_nil a rest)

/-- `Vtree.ofList l hl` is valid whenever `l` has no duplicate variables. -/
theorem isValid_ofList {l : List V} (hl : l ≠ []) (hnodup : l.Nodup) :
    (ofList l hl).IsValid := by
  rwa [isValid_iff, vars_ofList]

/-- The underlying undirected tree graph on the valid positions of `τ`. -/
@[expose] def toGraph (τ : Vtree V) : SimpleGraph {p : List Bool // p ∈ τ.ValidPos} where
  Adj p q :=
    q.1 = p.1 ++ [false] ∨ q.1 = p.1 ++ [true] ∨ p.1 = q.1 ++ [false] ∨ p.1 = q.1 ++ [true]
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun p h ↦ by
    have hlen : p.1.length = p.1.length + 1 := by
      rcases h with h | h | h | h
      · simpa using congrArg List.length h.symm
      · simpa using congrArg List.length h.symm
      · simpa using congrArg List.length h
      · simpa using congrArg List.length h
    omega⟩

/-- Definitional expansion of `Vtree.toGraph`. -/
lemma toGraph_def (τ : Vtree V) (p q : {p : List Bool // p ∈ τ.ValidPos}) :
    τ.toGraph.Adj p q = (q.1 = p.1 ++ [false] ∨ q.1 = p.1 ++ [true] ∨
      p.1 = q.1 ++ [false] ∨ p.1 = q.1 ++ [true]) := by rfl

@[simp, grind =]
lemma toGraph_adj {τ : Vtree V} {p q : {p : List Bool // p ∈ τ.ValidPos}} :
    τ.toGraph.Adj p q ↔ q.1 = p.1 ++ [false] ∨ q.1 = p.1 ++ [true] ∨
      p.1 = q.1 ++ [false] ∨ p.1 = q.1 ++ [true] := by rfl

/-- The position graph `τ.toGraph` of any vtree `τ` is a tree. -/
theorem isTree_toGraph (τ : Vtree V) : τ.toGraph.IsTree := by
  let root : {p : List Bool // p ∈ τ.ValidPos} := ⟨[], τ.nil_mem_validPos⟩
  have hreach : ∀ n : ℕ, ∀ p : {p : List Bool // p ∈ τ.ValidPos},
      p.1.length = n → τ.toGraph.Reachable root p := by
    intro n
    induction n with
    | zero =>
      intro p hp
      have hnil : p = root := Subtype.ext (List.length_eq_zero_iff.mp hp)
      rw [hnil]
    | succ n ih =>
      intro p hp
      have hne : p.1 ≠ [] := fun h ↦ by simp [h] at hp
      let q : List Bool := p.1.dropLast
      let b : Bool := p.1.getLast hne
      have hqp : q ++ [b] = p.1 := List.dropLast_append_getLast hne
      have hpref : q <+: p.1 := ⟨[b], hqp⟩
      have hqvalid : q ∈ τ.ValidPos := mem_validPos_of_prefix hpref p.2
      have hqlen : q.length = n := by
        have := congrArg List.length hqp
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hadj : τ.toGraph.Adj ⟨q, hqvalid⟩ p := by
        cases hb : b
        · exact .inl (by rw [← hqp, hb])
        · exact .inr (.inl (by rw [← hqp, hb]))
      exact (ih ⟨q, hqvalid⟩ hqlen).trans hadj.reachable
  have hconn : τ.toGraph.Connected :=
    (SimpleGraph.connected_iff _).mpr
      ⟨fun a b ↦ (hreach _ a rfl).symm.trans (hreach _ b rfl), ⟨root⟩⟩
  have hacyc : τ.toGraph.IsAcyclic := by
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq
      (fun p : {p : List Bool // p ∈ τ.ValidPos} ↦ p.1.length) ?_
    intro v u w hvu hvw hu hv
    have drop_eq : ∀ {x : {p : List Bool // p ∈ τ.ValidPos}},
        τ.toGraph.Adj v x → x.1.length ≤ v.1.length → x.1 = v.1.dropLast := by
      intro x hax hxlen
      rcases hax with h | h | h | h
      · have := congrArg List.length h; simp at this; omega
      · have := congrArg List.length h; simp at this; omega
      · rw [h, List.dropLast_concat]
      · rw [h, List.dropLast_concat]
    exact Subtype.ext ((drop_eq hvu hu).trans (drop_eq hvw hv).symm)
  exact ⟨hconn, hacyc⟩

end Vtree

end Vtrees

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Concrete 3-variable, 2-constraint witness `(x₀ ⊕ x₁ = 1) ∧ (x₁ ∨ x₂)`. -/
def xorOrSystem : ConstraintSystem (Fin 3) (Fin 2) where
  scope
    | 0 => {0, 1}
    | 1 => {1, 2}
  eval
    | 0, α => xor (α 0) (α 1)
    | 1, α => α 1 || α 2
  depends_on_scope := by
    intro c α β h
    fin_cases c
    · simp [h 0 (by simp), h 1 (by simp)]
    · simp [h 1 (by simp), h 2 (by simp)]

/-- Positive constraint-system witness: `xorOrSystem` has `3` models, adjacent constraints in
`dualGraph`, and incidence treewidth bounded by `dualTreewidth + 1`. -/
theorem xorOrSystem_witness :
    xorOrSystem.modelCount = 3 ∧
    xorOrSystem.dualGraph.Adj 0 1 ∧
    xorOrSystem.incidenceGraph.Adj (.inl 0) (.inr 0) ∧
    ¬ xorOrSystem.incidenceGraph.Adj (.inl 0) (.inr 1) ∧
    xorOrSystem.incidenceTreewidth ≤ xorOrSystem.dualTreewidth + 1 := by
  refine ⟨?_, ?_, ?_, ?_, xorOrSystem.incidenceTreewidth_le_dualTreewidth_add_one⟩
  · rw [ConstraintSystem.modelCount_eq_card_filter]
    decide
  · exact ⟨by decide, 1, by simp [xorOrSystem], by simp [xorOrSystem]⟩
  · simp [xorOrSystem]
  · simp [xorOrSystem]

/-- Concrete 3-constraint triangle system over `Fin 3`. -/
def triangleSystem : ConstraintSystem (Fin 3) (Fin 3) where
  scope
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {0, 2}
  eval
    | 0, α => xor (α 0) (α 1)
    | 1, α => xor (α 1) (α 2)
    | 2, α => α 0 && α 2
  depends_on_scope := by
    intro c α β h
    fin_cases c
    · simp [h 0 (by simp), h 1 (by simp)]
    · simp [h 1 (by simp), h 2 (by simp)]
    · simp [h 0 (by simp), h 2 (by simp)]

/-- Positive witness for a triangle dual graph: `triangleSystem.dualGraph` is `K₃` of treewidth `2`,
so `triangleSystem.incidenceTreewidth ≤ 3`. -/
theorem triangleSystem_dualGraph_eq_top :
    triangleSystem.dualGraph = SimpleGraph.completeGraph (Fin 3) ∧
    triangleSystem.dualTreewidth = 2 ∧
    triangleSystem.incidenceTreewidth ≤ 3 := by
  have hdual : triangleSystem.dualGraph = SimpleGraph.completeGraph (Fin 3) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [triangleSystem]
  have htw : triangleSystem.dualTreewidth = 2 := by
    rw [ConstraintSystem.dualTreewidth_def, hdual, SimpleGraph.treewidth_completeGraph_fin]
  refine ⟨hdual, htw, ?_⟩
  have hbound := triangleSystem.incidenceTreewidth_le_dualTreewidth_add_one
  rw [← ConstraintSystem.incidenceTreewidth_def, ← ConstraintSystem.dualTreewidth_def,
    htw] at hbound
  exact hbound

/-- Concrete 2-clause CNF formula `(x₀ ∨ ¬ x₁) ∧ (x₁ ∨ x₂)` over `Fin 3`. -/
def sampleCNF : CNFFormula (Fin 3) (Fin 2) where
  clauses
    | 0 => {⟨0, true⟩, ⟨1, false⟩}
    | 1 => {⟨1, true⟩, ⟨2, true⟩}

/-- CNF formula witness: `sampleCNF` is satisfied on `(true, true, false)` and falsified on
`(false, true, false)`, with matching incidence-graph adjacencies. -/
theorem sampleCNF_witness :
    sampleCNF.eval ![true, true, false] = true ∧
    sampleCNF.eval ![false, true, false] = false ∧
    sampleCNF.incidenceGraph.Adj (.inl 1) (.inr 0) ∧
    ¬ sampleCNF.incidenceGraph.Adj (.inl 2) (.inr 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · exact ⟨⟨1, false⟩, by simp [sampleCNF], rfl⟩
  · simp [sampleCNF]

/-- Balanced 4-leaf vtree over `Fin 4`. -/
@[expose] def balancedVtree4 : Vtree (Fin 4) :=
  .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))

/-- Invalid 3-leaf vtree with repeated variable `0`. -/
def badVtree3 : Vtree (Fin 3) :=
  .node (.leaf 0) (.node (.leaf 0) (.leaf 1))

/-- Positive and negative vtree witnesses: `Vtree.ofList [0, 1, 2]` is valid, full over `Fin 3`,
and right-linear with a tree graph; `balancedVtree4` is valid and full over `Fin 4` but not
right-linear; `badVtree3` fails validity due to repeated variable `0`. -/
theorem vtree_witness :
    let τlin := Vtree.ofList ([0, 1, 2] : List (Fin 3)) (by simp)
    τlin.IsValid ∧ τlin.IsFullOver ∧ τlin.IsRightLinear ∧ τlin.toGraph.IsTree ∧
    balancedVtree4.IsValid ∧ balancedVtree4.IsFullOver ∧ ¬ balancedVtree4.IsRightLinear ∧
    ¬ badVtree3.IsValid := by
  intro τlin
  refine ⟨Vtree.isValid_ofList (by simp) (by decide),
    ⟨by simp [τlin], fun v ↦ by fin_cases v <;> simp [τlin]⟩,
    Vtree.isRightLinear_ofList _ _, τlin.isTree_toGraph, ?_,
    ⟨?_, fun v ↦ by fin_cases v <;> simp [balancedVtree4]⟩, ?_, ?_⟩
  · rw [Vtree.isValid_iff]; decide
  · decide
  · exact Vtree.not_isRightLinear_node_node _ _ _
  · rw [Vtree.isValid_iff]; decide

end Witnesses

end Papers.arxiv_2502_00434
