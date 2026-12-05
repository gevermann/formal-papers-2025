module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zalán Molnár, "Notes on ultrafilter
   extensions of almost bounded structures", arXiv:2502.09451, https://arxiv.org/abs/2502.09451.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09451.ElementaryExtensions

import Mathlib.Tactic.FinCases

/-!
# Translation and Reindexing of Decomposed Structures

Auxiliary definitions and realization lemmas supporting Section 2.4 of Zalán Molnár,
*"Notes on ultrafilter extensions of almost bounded structures"* (`arXiv:2502.09451`):
- `hasDistinctNeighborsFormula` and `infDegreeNodesEquivOfElementary`: canonical bijection between
  `infDegreeNodes R₀` and `infDegreeNodes R₁` induced by any elementary embedding
  $\mathcal{A}_0 \preceq \mathcal{A}_1$ between almost bounded structures.
- `reindexDecomposedStructure`, `mapDecomposedTerm`, `mapDecomposedBoundedFormula`,
  `mapDecomposedFormula`: reindexing `decomposedLang` structures and formulas along an equivalence
  `eInf : I₀ ≃ I₁`.
- `circToGraphTerm`, `circToGraphBoundedFormula`, and `circElementaryEmbedding`: syntactic
  translation from `decomposedLang (infDegreeNodes R)` into `Language.graph` with parameters for
  the infinite-degree vertices, lifting $\mathcal{A}_0 \preceq \mathcal{A}_1$ to
  $\mathcal{A}_0^\circ \preceq (\mathcal{A}_1^\circ)^{e_{\mathrm{Inf}}}$.
-/


@[expose] public section

namespace Papers.arxiv_2502_09451

universe u v

open Cardinal Filter FirstOrder FirstOrder.Language

/-! ### Infinite-Degree Node Bijection from Elementary Embeddings -/

section InfDegreeNodesEquiv

/-- First-order graph formula $\exists y_0 \dots y_{k-1},\ (\bigwedge_{i < j} y_i \ne y_j) \wedge
(\bigwedge_i (R(x_0, y_i) \vee R(y_i, x_0)))$ expressing that $x_0$ has at least $k$ distinct
$R$-neighbors. -/
noncomputable def hasDistinctNeighborsFormula (k : ℕ) : Language.graph.Formula (Fin 1) :=
  BoundedFormula.exs
    ((BoundedFormula.iInf fun p : Fin k × Fin k ↦
      if p.1 < p.2 then
        ∼(BoundedFormula.equal (Term.var (Sum.inr p.1)) (Term.var (Sum.inr p.2)))
      else ⊤) ⊓
     (BoundedFormula.iInf fun i : Fin k ↦
      BoundedFormula.rel Language.graphRel.adj
        ![Term.var (Sum.inl (0 : Fin 1)), Term.var (Sum.inr i)] ⊔
      BoundedFormula.rel Language.graphRel.adj
        ![Term.var (Sum.inr i), Term.var (Sum.inl (0 : Fin 1))]))

/-- Realization of `hasDistinctNeighborsFormula k` at `a` in `R.toGraphStructure` holds if and
only if the neighborhood $R.\mathrm{pred}\,\{a\} \cup R.\mathrm{succ}\,a$ has at least $k$
elements. -/
theorem realize_hasDistinctNeighborsFormula_iff {A : Type*} (R : SetRel A A) (k : ℕ) (a : A) :
    @Formula.Realize Language.graph A R.toGraphStructure (Fin 1)
      (hasDistinctNeighborsFormula k) ![a] ↔
      ∃ f : Fin k → A, Function.Injective f ∧
        ∀ i : Fin k, (a, f i) ∈ R ∨ (f i, a) ∈ R := by
  let _ : Language.graph.Structure A := R.toGraphStructure
  constructor
  · intro h
    obtain ⟨f, hf⟩ := BoundedFormula.realize_exs.mp h
    obtain ⟨h_inj, h_adj⟩ := BoundedFormula.realize_inf.mp hf
    refine ⟨f, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · by_contra hne
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have h1 := BoundedFormula.realize_iInf.mp h_inj (i, j)
        simp only [hlt, ↓reduceIte, BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] at h1
        exact h1 hij
      · exact hne rfl
      · have h1 := BoundedFormula.realize_iInf.mp h_inj (j, i)
        simp only [hgt, ↓reduceIte, BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] at h1
        exact h1 hij.symm
    · have h1 := BoundedFormula.realize_iInf.mp h_adj i
      rw [BoundedFormula.realize_sup] at h1
      exact h1
  · rintro ⟨f, hf_inj, hf_adj⟩
    refine BoundedFormula.realize_exs.mpr ⟨f, BoundedFormula.realize_inf.mpr ⟨?_, ?_⟩⟩
    · refine BoundedFormula.realize_iInf.mpr fun p ↦ ?_
      split_ifs with hlt
      · simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr]
        exact fun heq ↦ ne_of_lt hlt (hf_inj heq)
      · exact BoundedFormula.realize_top.mpr trivial
    · refine BoundedFormula.realize_iInf.mpr fun i ↦ ?_
      rw [BoundedFormula.realize_sup]
      exact hf_adj i

/-- In an almost bounded structure with bound `d`, `x ∈ infDegreeNodes R` if and only if
`hasDistinctNeighborsFormula (2 * d + 1)` holds at `x`. -/
theorem mem_infDegreeNodes_iff_realize {A : Type*} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) (x : A) :
    x ∈ infDegreeNodes R ↔
      @Formula.Realize Language.graph A R.toGraphStructure (Fin 1)
        (hasDistinctNeighborsFormula (2 * d + 1)) ![x] := by
  rw [realize_hasDistinctNeighborsFormula_iff]
  constructor
  · intro hx
    have hinf : (R.pred {x} ∪ R.succ x).Infinite := Set.infinite_union.mpr hx
    obtain ⟨t, ht_sub, ht_card⟩ := hinf.exists_subset_card_eq (2 * d + 1)
    have ht_card' : Fintype.card t = 2 * d + 1 := (Fintype.card_coe t).trans ht_card
    let e : Fin (2 * d + 1) ≃ t := (Fintype.equivFinOfCardEq ht_card').symm
    refine ⟨fun i ↦ (e i).1, fun i j h ↦ e.injective (Subtype.ext h), fun i ↦ ?_⟩
    rcases ht_sub (e i).2 with hpred | hsucc
    · obtain ⟨y, hy, hyx⟩ := hpred
      rw [Set.mem_singleton_iff] at hy; subst hy
      exact Or.inr hyx
    · exact Or.inl hsucc
  · rintro ⟨f, hf_inj, hf_adj⟩
    change (R.pred {x}).Infinite ∨ (R.succ x).Infinite
    rw [← Set.infinite_union]
    intro hfin
    have hsub : Set.range f ⊆ R.pred {x} ∪ R.succ x := by
      rintro _ ⟨i, rfl⟩
      rcases hf_adj i with h1 | h2
      · exact Or.inr h1
      · exact Or.inl ⟨x, rfl, h2⟩
    have hle := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_range_of_injective hf_inj, Nat.card_fin] at hle
    by_cases hx : x ∈ infDegreeNodes R
    · exact Set.infinite_union.mpr hx hfin
    · obtain ⟨hfin_pred, hcard_pred, hfin_succ, hcard_succ⟩ := hR.2 x hx
      have hunion : (R.pred {x} ∪ R.succ x).ncard ≤ (R.pred {x}).ncard + (R.succ x).ncard :=
        Set.ncard_union_le _ _
      omega

/-- Any elementary embedding $\mathcal{A}_0 \preceq \mathcal{A}_1$ between almost bounded
structures restricts to a bijection between `infDegreeNodes R₀` and `infDegreeNodes R₁`. -/
noncomputable def infDegreeNodesEquivOfElementary {A₀ : Type u} {A₁ : Type v}
    {R₀ : SetRel A₀ A₀} {R₁ : SetRel A₁ A₁} {d₀ d₁ : ℕ}
    (hR₀ : IsAlmostBoundedWith R₀ d₀) (hR₁ : IsAlmostBoundedWith R₁ d₁)
    [Finite (infDegreeNodes R₀)] [Finite (infDegreeNodes R₁)]
    (e : @Language.ElementaryEmbedding Language.graph A₀ A₁
      R₀.toGraphStructure R₁.toGraphStructure) :
    infDegreeNodes R₀ ≃ infDegreeNodes R₁ := by
  classical
  let _ : Language.graph.Structure A₀ := R₀.toGraphStructure
  let _ : Language.graph.Structure A₁ := R₁.toGraphStructure
  let d := max d₀ d₁
  have hR₀' : IsAlmostBoundedWith R₀ d := hR₀.mono (Nat.le_max_left d₀ d₁)
  have hR₁' : IsAlmostBoundedWith R₁ d := hR₁.mono (Nat.le_max_right d₀ d₁)
  have hmap_mem : ∀ x : A₀, x ∈ infDegreeNodes R₀ ↔ e x ∈ infDegreeNodes R₁ := by
    intro x
    rw [mem_infDegreeNodes_iff_realize hR₀' x, mem_infDegreeNodes_iff_realize hR₁' (e x)]
    have hvec : (e ∘ (![x] : Fin 1 → A₀)) = ![e x] := by ext j; fin_cases j; rfl
    have h := (e.map_formula (hasDistinctNeighborsFormula (2 * d + 1)) ![x]).symm
    rwa [hvec] at h
  let f : infDegreeNodes R₀ → infDegreeNodes R₁ := fun w ↦ ⟨e w.1, (hmap_mem w.1).mp w.2⟩
  have hf_inj : Function.Injective f := fun w₁ w₂ h ↦
    Subtype.ext (e.injective (congrArg Subtype.val h))
  let _ : Fintype (infDegreeNodes R₀) := Fintype.ofFinite _
  let _ : Fintype (infDegreeNodes R₁) := Fintype.ofFinite _
  have hsurj : Function.Surjective f := by
    let n₀ := Fintype.card (infDegreeNodes R₀)
    let e₀ := Fintype.equivFin (infDegreeNodes R₀)
    let ψ_inf : Language.graph.Formula (Fin 1) := hasDistinctNeighborsFormula (2 * d + 1)
    let allInfSent : Language.graph.Sentence :=
      BoundedFormula.exs
        ((BoundedFormula.iInf fun p : Fin n₀ × Fin n₀ ↦
          if p.1 < p.2 then
            ∼(BoundedFormula.equal (Term.var (Sum.inr p.1)) (Term.var (Sum.inr p.2)))
          else ⊤) ⊓
         BoundedFormula.all
          (BoundedFormula.imp
            (BoundedFormula.relabel (fun _ : Fin 1 ↦ Sum.inr (Fin.last n₀)) ψ_inf)
            (BoundedFormula.iSup fun i : Fin n₀ ↦
              BoundedFormula.equal (Term.var (Sum.inr (Fin.last n₀)))
                (Term.var (Sum.inr i.castSucc)))))
    have hsent₀ : @Sentence.Realize Language.graph A₀ R₀.toGraphStructure allInfSent := by
      refine BoundedFormula.realize_exs.mpr ⟨fun i ↦ (e₀.symm i).1,
        BoundedFormula.realize_inf.mpr ⟨?_, ?_⟩⟩
      · refine BoundedFormula.realize_iInf.mpr fun p ↦ ?_
        split_ifs with hlt
        · simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr]
          exact fun heq ↦ ne_of_lt hlt (e₀.symm.injective (Subtype.ext heq))
        · exact BoundedFormula.realize_top.mpr trivial
      · refine BoundedFormula.realize_all.mpr fun a ↦ BoundedFormula.realize_imp.mpr fun ha ↦ ?_
        rw [BoundedFormula.realize_relabel] at ha
        have ha' : @Formula.Realize Language.graph A₀ R₀.toGraphStructure (Fin 1)
            ψ_inf ![a] := by
          refine Eq.mp ?_ ha
          congr 1
          · ext j; fin_cases j; simp
          · ext (j : Fin 0); exact Fin.elim0 j
        have ha_mem : a ∈ infDegreeNodes R₀ := (mem_infDegreeNodes_iff_realize hR₀' a).mpr ha'
        refine BoundedFormula.realize_iSup.mpr ⟨e₀ ⟨a, ha_mem⟩, ?_⟩
        simp [BoundedFormula.Realize]
    have hsent₁ : @Sentence.Realize Language.graph A₁ R₁.toGraphStructure allInfSent :=
      (e.map_sentence allInfSent).mp hsent₀
    obtain ⟨g₁, hg₁⟩ := BoundedFormula.realize_exs.mp hsent₁
    obtain ⟨_, hg₁_all⟩ := BoundedFormula.realize_inf.mp hg₁
    intro y₁
    have hy₁_real : @Formula.Realize Language.graph A₁ R₁.toGraphStructure (Fin 1)
        ψ_inf ![y₁.1] := (mem_infDegreeNodes_iff_realize hR₁' y₁.1).mp y₁.2
    have hy₁_rel : (BoundedFormula.relabel (fun _ : Fin 1 ↦ Sum.inr (Fin.last n₀)) ψ_inf).Realize
        (default : Empty → A₁) (Fin.snoc g₁ y₁.1) := by
      rw [BoundedFormula.realize_relabel]
      change BoundedFormula.Realize ψ_inf ![y₁.1] default at hy₁_real
      refine Eq.mp ?_ hy₁_real
      congr 1
      · funext j; fin_cases j; simp
      · funext (j : Fin 0); exact Fin.elim0 j
    obtain ⟨i, hi⟩ := BoundedFormula.realize_iSup.mp
      (BoundedFormula.realize_imp.mp (BoundedFormula.realize_all.mp hg₁_all y₁.1) hy₁_rel)
    simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc] at hi
    have hrange_eq : Set.range (fun j : Fin n₀ ↦ (f (e₀.symm j)).1) = Set.range g₁ := by
      have hsub_range : Set.range (fun j : Fin n₀ ↦ (f (e₀.symm j)).1) ⊆ Set.range g₁ := by
        rintro _ ⟨j, rfl⟩
        have hj_real : @Formula.Realize Language.graph A₁ R₁.toGraphStructure (Fin 1)
            ψ_inf ![(f (e₀.symm j)).1] :=
          (mem_infDegreeNodes_iff_realize hR₁' _).mp (f (e₀.symm j)).2
        have hj_rel : (BoundedFormula.relabel (fun _ : Fin 1 ↦ Sum.inr (Fin.last n₀)) ψ_inf).Realize
            (default : Empty → A₁) (Fin.snoc g₁ (f (e₀.symm j)).1) := by
          rw [BoundedFormula.realize_relabel]
          change BoundedFormula.Realize ψ_inf ![(f (e₀.symm j)).1] default at hj_real
          refine Eq.mp ?_ hj_real
          congr 1
          · funext k; fin_cases k; simp
          · funext (k : Fin 0); exact Fin.elim0 k
        obtain ⟨k, hk⟩ := BoundedFormula.realize_iSup.mp
          (BoundedFormula.realize_imp.mp
            (BoundedFormula.realize_all.mp hg₁_all (f (e₀.symm j)).1) hj_rel)
        simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr,
          Fin.snoc_last, Fin.snoc_castSucc] at hk
        exact ⟨k, hk.symm⟩
      have hcard_dom : (Set.range (fun j : Fin n₀ ↦ (f (e₀.symm j)).1)).ncard = n₀ := by
        rw [Set.ncard_range_of_injective, Nat.card_fin]
        intro j₁ j₂ h
        exact e₀.symm.injective (hf_inj (Subtype.ext h))
      have hcard_cod : (Set.range g₁).ncard ≤ n₀ := by
        calc (Set.range g₁).ncard = (g₁ '' Set.univ).ncard := by rw [Set.image_univ]
          _ ≤ (Set.univ : Set (Fin n₀)).ncard := Set.ncard_image_le (Set.toFinite _)
          _ = n₀ := by simp
      exact Set.eq_of_subset_of_ncard_le hsub_range (by omega) (Set.finite_range g₁)
    have hy₁_mem : y₁.1 ∈ Set.range (fun j : Fin n₀ ↦ (f (e₀.symm j)).1) := by
      rw [hrange_eq]; exact ⟨i, hi.symm⟩
    obtain ⟨j, hj⟩ := hy₁_mem
    exact ⟨e₀.symm j, Subtype.ext hj⟩
  exact Equiv.ofBijective f ⟨hf_inj, hsurj⟩

@[simp]
theorem infDegreeNodesEquivOfElementary_apply {A₀ : Type u} {A₁ : Type v}
    {R₀ : SetRel A₀ A₀} {R₁ : SetRel A₁ A₁} {d₀ d₁ : ℕ}
    (hR₀ : IsAlmostBoundedWith R₀ d₀) (hR₁ : IsAlmostBoundedWith R₁ d₁)
    [Finite (infDegreeNodes R₀)] [Finite (infDegreeNodes R₁)]
    (e : @Language.ElementaryEmbedding Language.graph A₀ A₁
      R₀.toGraphStructure R₁.toGraphStructure)
    (w : infDegreeNodes R₀) :
    (infDegreeNodesEquivOfElementary hR₀ hR₁ e w).1 = e w.1 := by
  unfold infDegreeNodesEquivOfElementary
  rfl

end InfDegreeNodesEquiv

/-! ### Reindexing and Graph-Language Translation of `decomposedLang` -/

section DecomposedTranslation

/-- Reindex a `(decomposedLang I₁)`-structure on `M` along a bijection `eInf : I₀ ≃ I₁` to obtain a
`(decomposedLang I₀)`-structure on `M`. -/
@[instance_reducible]
def reindexDecomposedStructure {I₀ I₁ M : Type*} (eInf : I₀ ≃ I₁)
    (S : (decomposedLang I₁).Structure M) : (decomposedLang I₀).Structure M where
  funMap {n} f _x :=
    match n, f with
    | 0, w => @Language.Structure.funMap (decomposedLang I₁) M S 0 (eInf w) Fin.elim0
    | _ + 1, f => PEmpty.elim f
  RelMap {n} r x :=
    match n, r with
    | 2, DecomposedRel.S_rel =>
      @Language.Structure.RelMap (decomposedLang I₁) M S 2 DecomposedRel.S_rel x
    | 2, DecomposedRel.P_rel =>
      @Language.Structure.RelMap (decomposedLang I₁) M S 2 DecomposedRel.P_rel x
    | 0, r => PEmpty.elim r
    | 1, r => PEmpty.elim r
    | _ + 3, r => PEmpty.elim r

/-- Map a `(decomposedLang I₀)`-term along `eInf : I₀ ≃ I₁` to a `(decomposedLang I₁)`-term. -/
def mapDecomposedTerm {I₀ I₁ α : Type*} (eInf : I₀ ≃ I₁) :
    (decomposedLang I₀).Term α → (decomposedLang I₁).Term α
  | .var x => .var x
  | @Term.func _ _ 0 fn _ => Term.func (decomposedConst (eInf fn)) Fin.elim0
  | @Term.func _ _ (_ + 1) fn _ => PEmpty.elim fn

/-- Map a `(decomposedLang I₀)`-bounded formula along `eInf : I₀ ≃ I₁`. -/
def mapDecomposedBoundedFormula {I₀ I₁ α : Type*} (eInf : I₀ ≃ I₁) :
    ∀ {n : ℕ}, (decomposedLang I₀).BoundedFormula α n → (decomposedLang I₁).BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (mapDecomposedTerm eInf t₁) (mapDecomposedTerm eInf t₂)
  | _, @BoundedFormula.rel _ _ _ 2 DecomposedRel.S_rel ts =>
    BoundedFormula.rel (decomposedSRel I₁)
      ![mapDecomposedTerm eInf (ts 0), mapDecomposedTerm eInf (ts 1)]
  | _, @BoundedFormula.rel _ _ _ 2 DecomposedRel.P_rel ts =>
    BoundedFormula.rel (decomposedPRel I₁)
      ![mapDecomposedTerm eInf (ts 0), mapDecomposedTerm eInf (ts 1)]
  | _, @BoundedFormula.rel _ _ _ 0 r _ => PEmpty.elim r
  | _, @BoundedFormula.rel _ _ _ 1 r _ => PEmpty.elim r
  | _, @BoundedFormula.rel _ _ _ (_ + 3) r _ => PEmpty.elim r
  | _, .imp φ ψ => .imp (mapDecomposedBoundedFormula eInf φ) (mapDecomposedBoundedFormula eInf ψ)
  | _, .all φ => .all (mapDecomposedBoundedFormula eInf φ)

/-- Map a `(decomposedLang I₀)`-formula along `eInf : I₀ ≃ I₁`. -/
def mapDecomposedFormula {I₀ I₁ α : Type*} (eInf : I₀ ≃ I₁)
    (φ : (decomposedLang I₀).Formula α) : (decomposedLang I₁).Formula α :=
  mapDecomposedBoundedFormula eInf φ

theorem realize_mapDecomposedTerm {I₀ I₁ M α : Type*} (eInf : I₀ ≃ I₁)
    (S : (decomposedLang I₁).Structure M) (v : α → M) (t : (decomposedLang I₀).Term α) :
    @Term.realize (decomposedLang I₁) M S α v (mapDecomposedTerm eInf t) =
      @Term.realize (decomposedLang I₀) M (reindexDecomposedStructure eInf S) α v t := by
  induction t with
  | var x => rfl
  | @func l fn ts =>
    cases l with
    | zero =>
      simp only [mapDecomposedTerm, Term.realize_func]
      congr 1; ext j; exact Fin.elim0 j
    | succ _ => exact PEmpty.elim fn

theorem realize_mapDecomposedBoundedFormula_iff {I₀ I₁ M α : Type*} (eInf : I₀ ≃ I₁)
    (S : (decomposedLang I₁).Structure M) {n : ℕ}
    (φ : (decomposedLang I₀).BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    @BoundedFormula.Realize (decomposedLang I₁) M S α n
        (mapDecomposedBoundedFormula eInf φ) v xs ↔
      @BoundedFormula.Realize (decomposedLang I₀) M (reindexDecomposedStructure eInf S) α n
        φ v xs := by
  let _ : (decomposedLang I₁).Structure M := S
  let _ : (decomposedLang I₀).Structure M := reindexDecomposedStructure eInf S
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [mapDecomposedBoundedFormula, BoundedFormula.Realize, realize_mapDecomposedTerm]
  | @rel _ l r ts =>
    match l, r with
    | 2, DecomposedRel.S_rel =>
      simp only [mapDecomposedBoundedFormula, BoundedFormula.Realize]
      apply iff_of_eq; congr 1; ext j; fin_cases j <;>
        exact realize_mapDecomposedTerm eInf S (Sum.elim v xs) (ts _)
    | 2, DecomposedRel.P_rel =>
      simp only [mapDecomposedBoundedFormula, BoundedFormula.Realize]
      apply iff_of_eq; congr 1; ext j; fin_cases j <;>
        exact realize_mapDecomposedTerm eInf S (Sum.elim v xs) (ts _)
    | 0, r => exact PEmpty.elim r
    | 1, r => exact PEmpty.elim r
    | _ + 3, r => exact PEmpty.elim r
  | imp φ ψ ihφ ihψ =>
    simp only [mapDecomposedBoundedFormula, BoundedFormula.realize_imp, ihφ, ihψ]
  | all φ ih =>
    simp only [mapDecomposedBoundedFormula, BoundedFormula.realize_all, ih]

/-- Translate a `(decomposedLang I₀)`-term into a `Language.graph`-term with free variables
`Fin N ⊕ α` where `eNodes : I₀ ≃ Fin N` indexes the constant symbols for `infDegreeNodes`. -/
def circToGraphTerm {I₀ α : Type*} {N : ℕ} (eNodes : I₀ ≃ Fin N) :
    (decomposedLang I₀).Term α → Language.graph.Term (Fin N ⊕ α)
  | .var x => .var (Sum.inr x)
  | @Term.func _ _ 0 fn _ => .var (Sum.inl (eNodes fn))
  | @Term.func _ _ (_ + 1) fn _ => PEmpty.elim fn

/-- Translate a `(decomposedLang I₀)`-bounded formula into a `Language.graph`-bounded formula
with parameter variables `Fin N` for the infinite-degree vertices. -/
noncomputable def circToGraphBoundedFormula {I₀ α : Type*} {N : ℕ} (eNodes : I₀ ≃ Fin N) :
    ∀ {n : ℕ}, (decomposedLang I₀).BoundedFormula α n →
      Language.graph.BoundedFormula (Fin N ⊕ α) n
  | _, .falsum => .falsum
  | n, .equal t₁ t₂ =>
    let assoc := (Equiv.sumAssoc (Fin N) α (Fin n)).symm
    .equal (Term.relabel assoc (circToGraphTerm eNodes t₁))
      (Term.relabel assoc (circToGraphTerm eNodes t₂))
  | n, @BoundedFormula.rel _ _ _ 2 DecomposedRel.S_rel ts =>
    let assoc := (Equiv.sumAssoc (Fin N) α (Fin n)).symm
    let u := Term.relabel assoc (circToGraphTerm eNodes (ts 0))
    let v := Term.relabel assoc (circToGraphTerm eNodes (ts 1))
    BoundedFormula.rel Language.graphRel.adj ![u, v] ⊓
      (BoundedFormula.iInf fun c : Fin N ↦
        ∼(BoundedFormula.equal u (Term.var (Sum.inl (Sum.inl c)))) ⊓
        ∼(BoundedFormula.equal v (Term.var (Sum.inl (Sum.inl c)))))
  | n, @BoundedFormula.rel _ _ _ 2 DecomposedRel.P_rel ts =>
    let assoc := (Equiv.sumAssoc (Fin N) α (Fin n)).symm
    let u := Term.relabel assoc (circToGraphTerm eNodes (ts 0))
    let v := Term.relabel assoc (circToGraphTerm eNodes (ts 1))
    BoundedFormula.rel Language.graphRel.adj ![u, v] ⊓
      (BoundedFormula.iSup fun c : Fin N ↦
        BoundedFormula.equal u (Term.var (Sum.inl (Sum.inl c))) ⊔
        BoundedFormula.equal v (Term.var (Sum.inl (Sum.inl c))))
  | _, @BoundedFormula.rel _ _ _ 0 r _ => PEmpty.elim r
  | _, @BoundedFormula.rel _ _ _ 1 r _ => PEmpty.elim r
  | _, @BoundedFormula.rel _ _ _ (_ + 3) r _ => PEmpty.elim r
  | _, .imp φ ψ =>
    .imp (circToGraphBoundedFormula eNodes φ) (circToGraphBoundedFormula eNodes ψ)
  | _, .all φ => .all (circToGraphBoundedFormula eNodes φ)

theorem realize_circToGraphTerm {A I₀ α : Type*} (R : SetRel A A) {N : ℕ}
    (eNodes : I₀ ≃ Fin N) (d : I₀ → A) (v : α → A) (t : (decomposedLang I₀).Term α) :
    @Term.realize Language.graph A R.toGraphStructure (Fin N ⊕ α)
        (Sum.elim (fun c ↦ d (eNodes.symm c)) v) (circToGraphTerm eNodes t) =
      @Term.realize (decomposedLang I₀) A
        (mkDecomposedStructure (boundedPart R) (infEdges R) d) α v t := by
  induction t with
  | var x => rfl
  | @func l fn ts =>
    cases l with
    | zero =>
      simp only [circToGraphTerm, Term.realize_var, Sum.elim_inl, Term.realize_func]
      exact congrArg d (eNodes.symm_apply_apply (fn : I₀))
    | succ _ => exact PEmpty.elim fn

private theorem realize_circToGraphTerm_assoc {A I₀ α : Type*} (R : SetRel A A) {N n : ℕ}
    (eNodes : I₀ ≃ Fin N) (d : I₀ → A) (v : α → A) (xs : Fin n → A)
    (t : (decomposedLang I₀).Term (α ⊕ Fin n)) :
    @Term.realize Language.graph A R.toGraphStructure ((Fin N ⊕ α) ⊕ Fin n)
        (Sum.elim (Sum.elim (fun c ↦ d (eNodes.symm c)) v) xs)
        (Term.relabel (Equiv.sumAssoc (Fin N) α (Fin n)).symm (circToGraphTerm eNodes t)) =
      @Term.realize (decomposedLang I₀) A
        (mkDecomposedStructure (boundedPart R) (infEdges R) d) (α ⊕ Fin n)
        (Sum.elim v xs) t := by
  let _ : Language.graph.Structure A := R.toGraphStructure
  rw [Term.realize_relabel]
  have hvec : (Sum.elim (Sum.elim (fun c ↦ d (eNodes.symm c)) v) xs ∘
      (Equiv.sumAssoc (Fin N) α (Fin n)).symm) =
      (Sum.elim (fun c ↦ d (eNodes.symm c)) (Sum.elim v xs)) := by
    ext (c | x | i) <;> rfl
  rw [hvec]
  exact realize_circToGraphTerm R eNodes d (Sum.elim v xs) t

private lemma realize_graph_adj_iff {A α : Type*} (R : SetRel A A) {n : ℕ}
    (u v : Language.graph.Term (α ⊕ Fin n)) (w : α → A) (xs : Fin n → A) :
    @BoundedFormula.Realize Language.graph A R.toGraphStructure α n
        (BoundedFormula.rel Language.graphRel.adj ![u, v]) w xs ↔
      (@Term.realize Language.graph A R.toGraphStructure (α ⊕ Fin n) (Sum.elim w xs) u,
       @Term.realize Language.graph A R.toGraphStructure (α ⊕ Fin n) (Sum.elim w xs) v) ∈ R :=
  Iff.rfl

private lemma realize_decomposed_S_iff {A I₀ α : Type*} (R : SetRel A A) (d : I₀ → A) {n : ℕ}
    (ts : Fin 2 → (decomposedLang I₀).Term (α ⊕ Fin n)) (v : α → A) (xs : Fin n → A) :
    @BoundedFormula.Realize (decomposedLang I₀) A
        (mkDecomposedStructure (boundedPart R) (infEdges R) d) α n
        (BoundedFormula.rel (l := 2) DecomposedRel.S_rel ts) v xs ↔
      ((@Term.realize (decomposedLang I₀) A
          (mkDecomposedStructure (boundedPart R) (infEdges R) d) _ (Sum.elim v xs) (ts 0),
       @Term.realize (decomposedLang I₀) A
          (mkDecomposedStructure (boundedPart R) (infEdges R) d) _ (Sum.elim v xs) (ts 1)) ∈ R ∧
       ¬(@Term.realize (decomposedLang I₀) A
            (mkDecomposedStructure (boundedPart R) (infEdges R) d) _ (Sum.elim v xs) (ts 0) ∈
              infDegreeNodes R ∨
          @Term.realize (decomposedLang I₀) A
            (mkDecomposedStructure (boundedPart R) (infEdges R) d) _ (Sum.elim v xs) (ts 1) ∈
              infDegreeNodes R)) :=
  by
    constructor
    · rintro ⟨hR, hnot⟩; exact ⟨hR, fun h ↦ hnot ⟨hR, h⟩⟩
    · rintro ⟨hR, hnot⟩; exact ⟨hR, fun ⟨_, h⟩ ↦ hnot h⟩

private lemma realize_decomposed_P_iff {A I₀ α : Type*} (R : SetRel A A) (d : I₀ → A) {n : ℕ}
    (ts : Fin 2 → (decomposedLang I₀).Term (α ⊕ Fin n)) (v : α → A) (xs : Fin n → A) :
    @BoundedFormula.Realize (decomposedLang I₀) A
        (mkDecomposedStructure (boundedPart R) (infEdges R) d) α n
        (BoundedFormula.rel (l := 2) DecomposedRel.P_rel ts) v xs ↔
      ((@Term.realize (decomposedLang I₀) A
          (mkDecomposedStructure (boundedPart R) (infEdges R) d) _ (Sum.elim v xs) (ts 0),
       @Term.realize (decomposedLang I₀) A
          (mkDecomposedStructure (boundedPart R) (infEdges R) d) _ (Sum.elim v xs) (ts 1)) ∈ R ∧
       (@Term.realize (decomposedLang I₀) A
            (mkDecomposedStructure (boundedPart R) (infEdges R) d) _ (Sum.elim v xs) (ts 0) ∈
              infDegreeNodes R ∨
          @Term.realize (decomposedLang I₀) A
            (mkDecomposedStructure (boundedPart R) (infEdges R) d) _ (Sum.elim v xs) (ts 1) ∈
              infDegreeNodes R)) :=
  Iff.rfl

theorem realize_circToGraphBoundedFormula_iff {A I₀ α : Type*} (R : SetRel A A) {N : ℕ}
    (eNodes : I₀ ≃ Fin N) (d : I₀ → A) (hd_range : Set.range d = infDegreeNodes R)
    {n : ℕ} (φ : (decomposedLang I₀).BoundedFormula α n) (v : α → A) (xs : Fin n → A) :
    @BoundedFormula.Realize Language.graph A R.toGraphStructure (Fin N ⊕ α) n
        (circToGraphBoundedFormula eNodes φ) (Sum.elim (fun c ↦ d (eNodes.symm c)) v) xs ↔
      @BoundedFormula.Realize (decomposedLang I₀) A
        (mkDecomposedStructure (boundedPart R) (infEdges R) d) α n φ v xs := by
  have hmem_inf : ∀ z : A, z ∈ infDegreeNodes R ↔ ∃ c : Fin N, z = d (eNodes.symm c) := by
    intro z
    rw [← hd_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, rfl⟩; exact ⟨eNodes w, by simp⟩
    · rintro ⟨c, rfl⟩; exact ⟨eNodes.symm c, rfl⟩
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [circToGraphBoundedFormula, BoundedFormula.Realize, realize_circToGraphTerm_assoc]
  | @rel _ l r ts =>
    match l, r with
    | 2, DecomposedRel.S_rel =>
      have ht (j : Fin 2) := realize_circToGraphTerm_assoc R eNodes d v xs (ts j)
      simp only [circToGraphBoundedFormula,
        @BoundedFormula.realize_inf Language.graph A R.toGraphStructure,
        realize_graph_adj_iff,
        @BoundedFormula.realize_iInf Language.graph A R.toGraphStructure,
        realize_decomposed_S_iff]
      rw [ht 0, ht 1]
      constructor
      · rintro ⟨hR_uv, hnot_inf⟩
        refine ⟨hR_uv, ?_⟩
        rintro (hu | hv)
        · obtain ⟨c, hc⟩ := (hmem_inf _).mp hu
          have h0 := hnot_inf c
          simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inl] at h0
          exact h0.1 ((ht 0).trans hc)
        · obtain ⟨c, hc⟩ := (hmem_inf _).mp hv
          have h1 := hnot_inf c
          simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inl] at h1
          exact h1.2 ((ht 1).trans hc)
      · rintro ⟨hR_uv, hnot⟩
        refine ⟨hR_uv, fun c ↦ ?_⟩
        simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inl]
        exact ⟨fun h0 ↦ hnot (Or.inl ((hmem_inf _).mpr ⟨c, (ht 0).symm.trans h0⟩)),
          fun h1 ↦ hnot (Or.inr ((hmem_inf _).mpr ⟨c, (ht 1).symm.trans h1⟩))⟩
    | 2, DecomposedRel.P_rel =>
      have ht (j : Fin 2) := realize_circToGraphTerm_assoc R eNodes d v xs (ts j)
      simp only [circToGraphBoundedFormula,
        @BoundedFormula.realize_inf Language.graph A R.toGraphStructure,
        realize_graph_adj_iff,
        @BoundedFormula.realize_iSup Language.graph A R.toGraphStructure,
        realize_decomposed_P_iff]
      rw [ht 0, ht 1]
      constructor
      · rintro ⟨hR_uv, ⟨c, hc⟩⟩
        simp only [@BoundedFormula.realize_sup Language.graph A R.toGraphStructure,
          BoundedFormula.Realize, Term.realize_var, Sum.elim_inl] at hc
        rcases hc with h0 | h1
        · exact ⟨hR_uv, Or.inl ((hmem_inf _).mpr ⟨c, (ht 0).symm.trans h0⟩)⟩
        · exact ⟨hR_uv, Or.inr ((hmem_inf _).mpr ⟨c, (ht 1).symm.trans h1⟩)⟩
      · rintro ⟨hR_uv, hu | hv⟩
        · obtain ⟨c, hc⟩ := (hmem_inf _).mp hu
          refine ⟨hR_uv, ⟨c, ?_⟩⟩
          simp only [@BoundedFormula.realize_sup Language.graph A R.toGraphStructure,
            BoundedFormula.Realize, Term.realize_var, Sum.elim_inl]
          exact Or.inl ((ht 0).trans hc)
        · obtain ⟨c, hc⟩ := (hmem_inf _).mp hv
          refine ⟨hR_uv, ⟨c, ?_⟩⟩
          simp only [@BoundedFormula.realize_sup Language.graph A R.toGraphStructure,
            BoundedFormula.Realize, Term.realize_var, Sum.elim_inl]
          exact Or.inr ((ht 1).trans hc)
    | 0, r => exact PEmpty.elim r
    | 1, r => exact PEmpty.elim r
    | _ + 3, r => exact PEmpty.elim r
  | imp φ ψ ihφ ihψ =>
    simp only [circToGraphBoundedFormula, BoundedFormula.Realize, ihφ, ihψ]
  | all φ ih =>
    simp only [circToGraphBoundedFormula, BoundedFormula.Realize]
    exact forall_congr' fun z ↦ ih (Fin.snoc xs z)

/-- Any elementary embedding $\mathcal{A}_0 \preceq \mathcal{A}_1$ between almost bounded
structures lifts to an elementary embedding on the decomposed structures
$\mathcal{A}_0^\circ \preceq (\mathcal{A}_1^\circ)^{e_{\mathrm{Inf}}}$. -/
noncomputable def circElementaryEmbedding {A₀ : Type u} {A₁ : Type v}
    {R₀ : SetRel A₀ A₀} {R₁ : SetRel A₁ A₁} {d₀ d₁ : ℕ}
    (hR₀ : IsAlmostBoundedWith R₀ d₀) (hR₁ : IsAlmostBoundedWith R₁ d₁)
    [Finite (infDegreeNodes R₀)] [Finite (infDegreeNodes R₁)]
    (e : @Language.ElementaryEmbedding Language.graph A₀ A₁
      R₀.toGraphStructure R₁.toGraphStructure) :
    @Language.ElementaryEmbedding (decomposedLang (infDegreeNodes R₀)) A₀ A₁
      (structCirc R₀)
      (reindexDecomposedStructure (infDegreeNodesEquivOfElementary hR₀ hR₁ e) (structCirc R₁)) := by
  classical
  let eInf := infDegreeNodesEquivOfElementary hR₀ hR₁ e
  let _ : Fintype (infDegreeNodes R₀) := Fintype.ofFinite _
  let N := Fintype.card (infDegreeNodes R₀)
  let eNodes := Fintype.equivFin (infDegreeNodes R₀)
  have hrange₁ : Set.range (fun w : infDegreeNodes R₀ ↦ (eInf w).1) = infDegreeNodes R₁ := by
    ext z; refine ⟨?_, ?_⟩
    · rintro ⟨w, rfl⟩; exact (eInf w).2
    · intro hz; refine ⟨eInf.symm ⟨z, hz⟩, ?_⟩
      exact congrArg Subtype.val (eInf.apply_symm_apply ⟨z, hz⟩)
  have hreidx_def : reindexDecomposedStructure eInf (structCirc R₁) =
      mkDecomposedStructure (boundedPart R₁) (infEdges R₁)
        (fun w : infDegreeNodes R₀ ↦ (eInf w).1) := rfl
  let _ : Language.graph.Structure A₀ := R₀.toGraphStructure
  let _ : Language.graph.Structure A₁ := R₁.toGraphStructure
  let _ : (decomposedLang (infDegreeNodes R₀)).Structure A₀ := structCirc R₀
  let _ : (decomposedLang (infDegreeNodes R₀)).Structure A₁ :=
    reindexDecomposedStructure eInf (structCirc R₁)
  exact
    { toFun := e
      map_formula' := by
        intro n φ v
        let ψ_graph : Language.graph.Formula (Fin N ⊕ Fin n) :=
          circToGraphBoundedFormula eNodes φ
        let ψ_form : Language.graph.Formula (Fin (N + n)) :=
          Formula.relabel finSumFinEquiv ψ_graph
        have h0 : @Formula.Realize (decomposedLang (infDegreeNodes R₀)) A₀
            (structCirc R₀) (Fin n) φ v ↔
            @Formula.Realize Language.graph A₀ R₀.toGraphStructure (Fin (N + n)) ψ_form
              (Fin.addCases (fun c ↦ (eNodes.symm c).1) v) := by
          dsimp only [ψ_form]
          rw [Formula.realize_relabel]
          have harg : (Fin.addCases (fun c ↦ (eNodes.symm c).1) v ∘ finSumFinEquiv) =
              Sum.elim (fun c ↦ (eNodes.symm c).1) v := by
            ext (c | j) <;> simp
          rw [harg]
          exact (realize_circToGraphBoundedFormula_iff R₀ eNodes Subtype.val
            Subtype.range_val φ v default).symm
        have h1 : @Formula.Realize (decomposedLang (infDegreeNodes R₀)) A₁
            (reindexDecomposedStructure eInf (structCirc R₁)) (Fin n) φ (e ∘ v) ↔
            @Formula.Realize Language.graph A₁ R₁.toGraphStructure (Fin (N + n)) ψ_form
              (e ∘ Fin.addCases (fun c ↦ (eNodes.symm c).1) v) := by
          dsimp only [ψ_form]
          rw [Formula.realize_relabel]
          have harg : ((e ∘ Fin.addCases (fun c ↦ (eNodes.symm c).1) v) ∘ finSumFinEquiv) =
              Sum.elim (fun c ↦ (eInf (eNodes.symm c)).1) (e ∘ v) := by
            ext (c | j) <;> simp [eInf]
          rw [harg]
          change @BoundedFormula.Realize (decomposedLang (infDegreeNodes R₀)) A₁
              (reindexDecomposedStructure eInf (structCirc R₁)) (Fin n) 0 φ (e ∘ v) default ↔ _
          rw [hreidx_def]
          exact (realize_circToGraphBoundedFormula_iff R₁ eNodes
            (fun w : infDegreeNodes R₀ ↦ (eInf w).1) hrange₁ φ (e ∘ v) default).symm
        rw [h0, h1]
        exact e.map_formula ψ_form (Fin.addCases (fun c ↦ (eNodes.symm c).1) v) }

end DecomposedTranslation

end Papers.arxiv_2502_09451
