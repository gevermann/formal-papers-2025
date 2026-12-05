module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rutger Campbell, Noleen Köhler, "The role
   of counting quantifiers in laminar set systems", arXiv:2512.02617,
   https://arxiv.org/abs/2512.02617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02617.BijoinTheory
public import Papers.arxiv_2512_02617.Cotree
public import Papers.arxiv_2512_02617.SplitDecomp
import Mathlib.Tactic

/-!
# Bi-Join Decomposition MSO-Transduction and Corollary `cor:graphDecompositions`

This module constructs the counting-free non-deterministic `MSO`-transduction
`bijoinDecompTransduction` (`τ₄`) from `{E}` to `bijoinDecompVocab` using the leaf-leader
predicate `repLeaf` (`\leader_i(r, X)` in `main.tex:569-571`) to orient the four auxiliary marker
vertices (`X'`, `X \ X'`, `Y'`, `Y \ Y'`) of each non-root bi-join node, proves Item 4 of
Corollary `\label{cor:graphDecompositions}` (`main.tex:234`), and bundles all four items into
`cor_graphDecompositions` (`main.tex:224-236`).

## Main definitions

- `bijoinDecompTransduction`: counting-free non-deterministic `MSO`-transduction `τ₄` from `{E}`
  to `bijoinDecompVocab`.

## Main results

- `cor_graphDecompositions_bijoin` (`\label{cor:graphDecompositions}`, Item 4, `main.tex:234`).
- `cor_graphDecompositions` (`\label{cor:graphDecompositions}`, Items 1–4, `main.tex:224-236`).
-/

public section

namespace Papers.arxiv_2512_02617

universe u

/-! ### Auxiliary Helpers and Pre-Overlay Bi-Join Formulas -/

private def bj_subtypeTopEquiv {L₁ L₂ : ExtVocab} (A : ExtStructure.{u} L₁)
    (I : MSOInterpretation L₁ L₂) (hdom : I.domain = .top) :
    A.Univ ≃ (I.apply A).Univ where
  toFun x := ⟨x, by rw [hdom]; exact (MSOFormula.realize_top A ![x] Fin.elim0).2 trivial⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

private theorem bj_realize_congr_vec {L : ExtVocab} (A : ExtStructure.{u} L) {m n : ℕ}
    (φ : MSOFormula L m n) {v₁ v₂ : Fin m → A.Univ} {V₁ V₂ : Fin n → Set A.Univ}
    (hv : v₁ = v₂) (hV : V₁ = V₂) : φ.Realize A v₁ V₁ ↔ φ.Realize A v₂ V₂ := by
  subst hv; subst hV; rfl

/-- Lifting an isomorphism `ExtIso A B` to `k`-fold copies `A.copy k ≃ B.copy k`. -/
private def bj_extIsoCopy {L : ExtVocab} {A B : ExtStructure.{u} L} (e : ExtIso A B) (k : ℕ) :
    ExtIso (A.copy k) (B.copy k) where
  toEquiv := e.toEquiv.prodCongr (Equiv.refl (Fin (k + 1)))
  map_rel := fun R xs ↦ by
    cases R with
    | old R =>
      change ((∀ j, (xs j).2 = 0) ∧ B.relMap R (fun j ↦ e.toEquiv (xs j).1)) ↔
        ((∀ j, (xs j).2 = 0) ∧ A.relMap R (fun j ↦ (xs j).1))
      exact and_congr Iff.rfl (e.map_rel R (fun j ↦ (xs j).1))
    | copy i =>
      change ((xs 0).2 = i ∧ (xs 1).2 = 0 ∧ e.toEquiv (xs 0).1 = e.toEquiv (xs 1).1) ↔
        ((xs 0).2 = i ∧ (xs 1).2 = 0 ∧ (xs 0).1 = (xs 1).1)
      exact and_congr Iff.rfl (and_congr Iff.rfl e.toEquiv.injective.eq_iff)
  map_setPred := fun P Xs ↦ by
    change ((∀ j, ∀ p ∈ (e.toEquiv.prodCongr (Equiv.refl _)) '' Xs j, p.2 = 0) ∧
        B.setPredMap P (fun j ↦ {b : B.Univ |
          (b, (0 : Fin (k + 1))) ∈ (e.toEquiv.prodCongr (Equiv.refl _)) '' Xs j})) ↔
      ((∀ j, ∀ p ∈ Xs j, p.2 = 0) ∧
        A.setPredMap P (fun j ↦ {a : A.Univ | (a, (0 : Fin (k + 1))) ∈ Xs j}))
    refine and_congr ?_ ?_
    · constructor
      · intro h j p hp; exact h j _ ⟨p, hp, rfl⟩
      · rintro h j _ ⟨p, hp, rfl⟩; exact h j p hp
    · have hS : (fun j ↦ {b : B.Univ |
          (b, (0 : Fin (k + 1))) ∈ (e.toEquiv.prodCongr (Equiv.refl _)) '' Xs j}) =
        (fun j ↦ e.toEquiv '' {a : A.Univ | (a, (0 : Fin (k + 1))) ∈ Xs j}) := by
        funext j; ext b
        simp only [Set.mem_ofPred_eq, Set.mem_image, Equiv.prodCongr_apply]
        constructor
        · rintro ⟨⟨a, i⟩, hmem, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          exact ⟨a, hmem, rfl⟩
        · rintro ⟨a, hmem, rfl⟩
          exact ⟨(a, 0), hmem, rfl⟩
      rw [hS]
      exact e.map_setPred P (fun j ↦ {a : A.Univ | (a, (0 : Fin (k + 1))) ∈ Xs j})

private def bjCol0 {m n : ℕ} (i : Fin m) : MSOFormula (digraphVocab.addColors 1) m n :=
  .rel (.col 0) ![i]

private theorem realize_bjCol0 (A : ExtStructure.{u} (digraphVocab.addColors 1)) {m n : ℕ}
    (i : Fin m) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (bjCol0 i).Realize A v V ↔ A.relMap (.col 0) ![v i] := by
  have h : v ∘ ![i] = ![v i] := by funext k; fin_cases k; rfl
  exact (MSOFormula.realize_rel A (.col 0) ![i] v V).trans (by rw [h])

private def bjEdge1 {m n : ℕ} (i j : Fin m) : MSOFormula (digraphVocab.addColors 1) m n :=
  .rel (.old .edge) ![i, j]

private theorem realize_bjEdge1 (A : ExtStructure.{u} (digraphVocab.addColors 1)) {m n : ℕ}
    (i j : Fin m) (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (bjEdge1 i j).Realize A v V ↔ A.relMap (.old .edge) ![v i, v j] := by
  have h : v ∘ ![i, j] = ![v i, v j] := by funext k; fin_cases k <;> rfl
  exact (MSOFormula.realize_rel A (.old .edge) ![i, j] v V).trans (by rw [h])

/-- Filter sentence on `digraphVocab.addColors 1` enforcing that colour `0` is a singleton `{r}`.
-/
private def bjRootFilterSentence : MSOSentence (digraphVocab.addColors 1) :=
  .ex (.and (bjCol0 0)
    (.all (.imp (bjCol0 1) (.eq 1 0))))

private theorem models_bjRootFilterSentence {V : Type u} [Fintype V] (G : SimpleGraph V)
    (cs : Fin 1 → Set V) :
    bjRootFilterSentence.Models ((simpleGraphExtStructure G).withColors cs) ↔
      ∃ r : V, cs 0 = {r} := by
  have hgen : ∀ (A : ExtStructure.{u} (digraphVocab.addColors 1)),
      bjRootFilterSentence.Models A ↔
        ∃ r : A.Univ, A.relMap (.col 0) ![r] ∧ ∀ x : A.Univ, A.relMap (.col 0) ![x] → x = r :=
    fun A ↦ by
      simp only [MSOFormula.models_iff_realize, bjRootFilterSentence, MSOFormula.realize_ex,
        MSOFormula.realize_and, MSOFormula.realize_all, MSOFormula.realize_imp,
        MSOFormula.realize_eq, realize_bjCol0]
      have h0 : ∀ r : A.Univ, Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 r 0 = r := fun _ ↦ rfl
      have hv0 : ∀ r x : A.Univ,
          Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 r) x 0 = r :=
        fun _ _ ↦ rfl
      have hv1 : ∀ r x : A.Univ,
          Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 r) x 1 = x :=
        fun _ _ ↦ rfl
      simp only [h0, hv0, hv1]
  refine (hgen ((simpleGraphExtStructure G).withColors cs)).trans ?_
  constructor
  · rintro ⟨r, hr, huniq⟩
    exact ⟨r, Set.ext fun x ↦ ⟨fun hx ↦ huniq x hx, fun hx ↦ hx ▸ hr⟩⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, by change r ∈ cs 0; rw [hr]; rfl,
      fun x hx ↦ by change x ∈ cs 0 at hx; rw [hr] at hx; exact hx⟩

/-- Pure FO formula in `digraphVocab.addColors 1` asserting that set variable `i : Fin n` is a
bi-join of the graph (`isBijoin_iff_forall_two`). -/
private def isBijoinFormulaAt {n : ℕ} (i : Fin n) : MSOFormula (digraphVocab.addColors 1) 0 n :=
  .and (.ex (.mem 0 i))
    (.and (.ex (.not (.mem 0 i)))
      (.all (.imp (.mem 0 i)
        (.all (.imp (.mem 1 i)
          (.or
            (.all (.imp (.not (.mem 2 i))
              (.iff (bjEdge1 0 2) (bjEdge1 1 2))))
            (.all (.imp (.not (.mem 2 i))
              (.iff (bjEdge1 0 2) (.not (bjEdge1 1 2)))))))))))

private theorem realize_isBijoinFormulaAt {V : Type u} [Fintype V] (G : SimpleGraph V)
    (cs : Fin 1 → Set V) {n : ℕ} (i : Fin n) (Vs : Fin n → Set V) :
    (isBijoinFormulaAt i).Realize ((simpleGraphExtStructure G).withColors cs) Fin.elim0 Vs ↔
      IsBijoin G (Vs i) := by
  have hgen : ∀ (A : ExtStructure.{u} (digraphVocab.addColors 1)) (Ws : Fin n → Set A.Univ),
      (isBijoinFormulaAt i).Realize A Fin.elim0 Ws ↔
        (∃ x : A.Univ, x ∈ Ws i) ∧ (∃ x : A.Univ, x ∉ Ws i) ∧
        ∀ u₁ ∈ Ws i, ∀ u₂ ∈ Ws i,
          (∀ v ∉ Ws i, A.relMap (.old .edge) ![u₁, v] ↔ A.relMap (.old .edge) ![u₂, v]) ∨
          (∀ v ∉ Ws i, A.relMap (.old .edge) ![u₁, v] ↔ ¬ A.relMap (.old .edge) ![u₂, v]) :=
    fun A Ws ↦ by
      simp only [isBijoinFormulaAt, MSOFormula.realize_and, MSOFormula.realize_ex,
        MSOFormula.realize_all, MSOFormula.realize_imp, MSOFormula.realize_or,
        MSOFormula.realize_iff, MSOFormula.realize_not, MSOFormula.realize_mem, realize_bjEdge1]
      have h0 : ∀ x : A.Univ, Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x 0 = x := fun _ ↦ rfl
      have h1 : ∀ x y : A.Univ,
          Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x) y 1 = y :=
        fun _ _ ↦ rfl
      have h30 : ∀ a b c : A.Univ,
          Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ)
            (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 a) b) c 0 = a := fun _ _ _ ↦ rfl
      have h31 : ∀ a b c : A.Univ,
          Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ)
            (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 a) b) c 1 = b := fun _ _ _ ↦ rfl
      have h32 : ∀ a b c : A.Univ,
          Fin.snoc (α := fun _ ↦ A.Univ) (Fin.snoc (α := fun _ ↦ A.Univ)
            (Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 a) b) c 2 = c := fun _ _ _ ↦ rfl
      simp only [h0, h1, h30, h31, h32]
  refine (hgen ((simpleGraphExtStructure G).withColors cs) Vs).trans ?_
  rw [isBijoin_iff_forall_two]
  constructor
  · rintro ⟨hne, ⟨x, hx⟩, htwo⟩
    exact ⟨hne, fun hU ↦ hx (hU ▸ Set.mem_univ x), fun u₁ u₂ hu₁ hu₂ ↦ htwo u₁ hu₁ u₂ hu₂⟩
  · rintro ⟨hne, hneU, htwo⟩
    refine ⟨hne, ?_, fun u₁ hu₁ u₂ hu₂ ↦ htwo hu₁ hu₂⟩
    by_contra hall; push Not at hall
    exact hneU (Set.eq_univ_iff_forall.2 hall)

/-- Formula defining the rooted strong-bi-join laminar family in `digraphVocab.addColors 1`. -/
private def strongBijoinSetFormula : MSOFormula (digraphVocab.addColors 1) 0 1 :=
  .or (.all (.mem 0 0))
    (.or (.all (.iff (.mem 0 0) (bjCol0 0)))
      (.and (.all (.imp (bjCol0 0) (.not (.mem 0 0))))
        (.and (isBijoinFormulaAt (0 : Fin 1))
          (.allSet (.imp (isBijoinFormulaAt (1 : Fin 2))
            (.not (.and (.ex (.and (.mem 0 0) (.mem 0 1)))
              (.and (.ex (.and (.mem 0 0) (.not (.mem 0 1))))
                (.and (.ex (.and (.not (.mem 0 0)) (.mem 0 1)))
                  (.ex (.and (.not (.mem 0 0)) (.not (.mem 0 1)))))))))))))

private theorem realize_strongBijoinSetFormula {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (r : V) (X : Set V) :
    strongBijoinSetFormula.Realize ((simpleGraphExtStructure G).withColors ![{r}]) Fin.elim0 ![X] ↔
      ∃ F ∈ (bijoinLaminar G r).family, (F : Set V) = X := by
  classical
  have hgen : ∀ (A : ExtStructure.{u} (digraphVocab.addColors 1)) (Y : Set A.Univ),
      strongBijoinSetFormula.Realize A Fin.elim0 ![Y] ↔
        (∀ x : A.Univ, x ∈ Y) ∨
        (∀ x : A.Univ, x ∈ Y ↔ A.relMap (.col 0) ![x]) ∨
        ((∀ x : A.Univ, A.relMap (.col 0) ![x] → x ∉ Y) ∧
          (isBijoinFormulaAt (0 : Fin 1)).Realize A Fin.elim0 ![Y] ∧
          ∀ Z : Set A.Univ, (isBijoinFormulaAt (1 : Fin 2)).Realize A Fin.elim0 ![Y, Z] →
            ¬ ((∃ x, x ∈ Y ∧ x ∈ Z) ∧ (∃ x, x ∈ Y ∧ x ∉ Z) ∧
              (∃ x, x ∉ Y ∧ x ∈ Z) ∧ (∃ x, x ∉ Y ∧ x ∉ Z))) := fun A Y ↦ by
    simp only [strongBijoinSetFormula, MSOFormula.realize_or, MSOFormula.realize_all,
      MSOFormula.realize_mem, MSOFormula.realize_iff, MSOFormula.realize_and,
      MSOFormula.realize_imp, MSOFormula.realize_not, MSOFormula.realize_allSet,
      MSOFormula.realize_ex, realize_bjCol0]
    have h0 : ∀ x : A.Univ, Fin.snoc (α := fun _ ↦ A.Univ) Fin.elim0 x 0 = x := fun _ ↦ rfl
    have hsnoc : ∀ Z : Set A.Univ, Fin.snoc (α := fun _ ↦ Set A.Univ) ![Y] Z = ![Y, Z] :=
      fun Z ↦ by funext j; fin_cases j <;> rfl
    simp only [h0, hsnoc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine (hgen ((simpleGraphExtStructure G).withColors ![{r}]) X).trans ?_
  have h1 : (isBijoinFormulaAt (0 : Fin 1)).Realize
      ((simpleGraphExtStructure G).withColors ![{r}]) Fin.elim0 ![X] ↔ IsBijoin G X :=
    realize_isBijoinFormulaAt G ![{r}] (0 : Fin 1) ![X]
  have h2 : ∀ Z : Set V,
      (isBijoinFormulaAt (1 : Fin 2)).Realize ((simpleGraphExtStructure G).withColors ![{r}])
        Fin.elim0 ![X, Z] ↔ IsBijoin G Z :=
    fun Z ↦ realize_isBijoinFormulaAt G ![{r}] (1 : Fin 2) ![X, Z]
  have hcol : ∀ x : V,
      ((simpleGraphExtStructure G).withColors ![{r}]).relMap (.col 0) ![x] ↔ x = r := fun _ ↦
    Set.mem_singleton_iff
  let Xf : Finset V := Finset.univ.filter fun u ↦ u ∈ X
  have hXf_coe : (Xf : Set V) = X := by ext u; simp [Xf]
  constructor
  · rintro (hall | hsing | ⟨hnotr, hbj, hnc⟩)
    · exact ⟨Finset.univ, (bijoinLaminar G r).univ_mem,
        by ext x; simp only [Finset.coe_univ, Set.mem_univ, true_iff]; exact hall x⟩
    · refine ⟨{r}, (bijoinLaminar G r).singleton_mem r, ?_⟩
      ext x; simp only [Finset.coe_singleton, Set.mem_singleton_iff]
      exact ((hsing x).trans (hcol x)).symm
    · refine ⟨Xf, (mem_bijoinLaminar_iff G r Xf).2 (Or.inr (Or.inr
        ⟨?_, (isStrongBijoin_iff G Xf).2 ⟨?_, ?_⟩⟩)), hXf_coe⟩
      · intro hr; exact hnotr r ((hcol r).2 rfl) (hXf_coe ▸ Finset.mem_coe.2 hr)
      · exact hXf_coe.symm ▸ h1.1 hbj
      · intro H hHbj hcr
        rcases Finset.crosses_def.1 hcr with ⟨⟨a, ha1, ha2⟩, ⟨b, hb1, hb2⟩,
          ⟨c, hc1, hc2⟩, ⟨d, hd1, hd2⟩⟩
        refine hnc (H : Set V) ((h2 (H : Set V)).2 hHbj)
          ⟨⟨a, hXf_coe ▸ Finset.mem_coe.2 ha1, ha2⟩,
          ⟨b, hXf_coe ▸ Finset.mem_coe.2 hb1, hb2⟩,
          ⟨c, fun h ↦ hc2 (Finset.mem_coe.1 (hXf_coe.symm ▸ h)), hc1⟩,
          ⟨d, fun h ↦ hd1 (Finset.mem_coe.1 (hXf_coe.symm ▸ h)), hd2⟩⟩
  · rintro ⟨F, hF, rfl⟩
    rcases (mem_bijoinLaminar_iff G r F).1 hF with rfl | rfl | ⟨hrF, hFst⟩
    · exact Or.inl fun x ↦ Finset.mem_univ x
    · exact Or.inr (Or.inl fun x ↦ Finset.mem_singleton.trans (hcol x).symm)
    · rcases (isStrongBijoin_iff G F).1 hFst with ⟨hFbj, hFnc⟩
      refine Or.inr (Or.inr ⟨fun x hx ↦ ?_, h1.2 hFbj, fun Z hZbj ⟨⟨a, ha1, ha2⟩, ⟨b, hb1, hb2⟩,
        ⟨c, hc1, hc2⟩, ⟨d, hd1, hd2⟩⟩ ↦ ?_⟩)
      · have hxr : x = r := (hcol x).1 hx; exact hxr ▸ hrF
      · let Zf : Finset V := Finset.univ.filter fun u ↦ u ∈ Z
        have hZf_coe : (Zf : Set V) = Z := by
          ext u
          exact (Finset.mem_coe.trans (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ u))))
        refine hFnc Zf (hZf_coe.symm ▸ (h2 Z).1 hZbj) (Finset.crosses_def.2 ?_)
        exact ⟨⟨a, ha1, Finset.mem_coe.1 (hZf_coe.symm ▸ ha2)⟩,
          ⟨b, hb1, fun h ↦ hb2 (hZf_coe ▸ Finset.mem_coe.2 h)⟩,
          ⟨c, Finset.mem_coe.1 (hZf_coe.symm ▸ hc2), hc1⟩,
          ⟨d, hd1, fun h ↦ hd2 (hZf_coe ▸ Finset.mem_coe.2 h)⟩⟩

private def addStrongBijoinSetInterp :
    MSOInterpretation (digraphVocab.addColors 1) (setVocab.sum digraphVocab) where
  domain := .top
  relFormula
    | .inl R => nomatch R
    | .inr .edge => .rel (.old .edge) _root_.id
  setPredFormula
    | .inl .set => strongBijoinSetFormula
    | .inr P => nomatch P

/-! ### Overlay Formulas, Copy-4 Interpretation, and `bijoinDecompTransduction` -/

/-- Pre-copying overlay vocabulary `(setVocab ⊕ digraphVocab) ⊕ treeLeaderVocab`. -/
private abbrev bjOverlayVocab : ExtVocab :=
  (setVocab.sum digraphVocab).sum treeLeaderVocab

private def bjDesc {k : ℕ} (i j : Fin k) : MSOFormula bjOverlayVocab k 0 :=
  .rel (.inr .desc) ![i, j]

private theorem realize_bjDesc (D : ExtStructure.{u} bjOverlayVocab) {k : ℕ}
    (i j : Fin k) (v : Fin k → D.Univ) :
    (bjDesc i j).Realize D v Fin.elim0 ↔ D.relMap (.inr .desc) ![v i, v j] := by
  have h : v ∘ ![i, j] = ![v i, v j] := by funext t; fin_cases t <;> rfl
  exact (MSOFormula.realize_rel D (.inr .desc) ![i, j] v Fin.elim0).trans (by rw [h])

private def bjRepLeaf {k : ℕ} (i j : Fin k) : MSOFormula bjOverlayVocab k 0 :=
  .rel (.inr .repLeaf) ![i, j]

private theorem realize_bjRepLeaf (D : ExtStructure.{u} bjOverlayVocab) {k : ℕ}
    (i j : Fin k) (v : Fin k → D.Univ) :
    (bjRepLeaf i j).Realize D v Fin.elim0 ↔ D.relMap (.inr .repLeaf) ![v i, v j] := by
  have h : v ∘ ![i, j] = ![v i, v j] := by funext t; fin_cases t <;> rfl
  exact (MSOFormula.realize_rel D (.inr .repLeaf) ![i, j] v Fin.elim0).trans (by rw [h])

private def bjEdge {k : ℕ} (i j : Fin k) : MSOFormula bjOverlayVocab k 0 :=
  .rel (.inl (.inr .edge)) ![i, j]

private theorem realize_bjEdge (D : ExtStructure.{u} bjOverlayVocab) {k : ℕ}
    (i j : Fin k) (v : Fin k → D.Univ) :
    (bjEdge i j).Realize D v Fin.elim0 ↔ D.relMap (.inl (.inr .edge)) ![v i, v j] := by
  have h : v ∘ ![i, j] = ![v i, v j] := by funext t; fin_cases t <;> rfl
  exact (MSOFormula.realize_rel D (.inl (.inr .edge)) ![i, j] v Fin.elim0).trans (by rw [h])

private def bjIsLeaf {k : ℕ} (i : Fin k) : MSOFormula bjOverlayVocab k 0 :=
  .all (.imp (bjDesc (Fin.last k) i.castSucc) (.eq (Fin.last k) i.castSucc))

private def bjIsNotRoot {k : ℕ} (i : Fin k) : MSOFormula bjOverlayVocab k 0 :=
  .ex (.and (bjDesc i.castSucc (Fin.last k)) (.not (.eq i.castSucc (Fin.last k))))

private def bjIsChild {k : ℕ} (i j : Fin k) : MSOFormula bjOverlayVocab k 0 :=
  .and (.and (bjDesc i j) (.not (.eq i j)))
    (.all (.imp (.and (bjDesc i.castSucc (Fin.last k))
      (bjDesc (Fin.last k) j.castSucc))
      (.or (.eq (Fin.last k) i.castSucc) (.eq (Fin.last k) j.castSucc))))

/-- Formula `inMarker(i, u, N)` in `bjOverlayVocab` (2 free vars `u = 0, N = 1`) defining
membership of leaf `u` in the `i`-th auxiliary marker set (`0=X0, 1=X1, 2=Y0, 3=Y1`) of node `N`
via the leader predicate `repLeaf(ℓ, N)` (`main.tex:571`). -/
private def bjInMarkerFormula : Fin 4 → MSOFormula bjOverlayVocab 2 0
  | 0 => .and (bjIsLeaf (0 : Fin 2))
      (.and (bjDesc 0 1)
        (.ex (.and (bjRepLeaf 2 1)
          (.all (.imp (.and (bjIsLeaf (3 : Fin 4)) (.not (bjDesc 3 1)))
            (.iff (bjEdge 0 3) (bjEdge 2 3)))))))
  | 1 => .and (bjIsLeaf (0 : Fin 2))
      (.and (bjDesc 0 1)
        (.ex (.and (bjRepLeaf 2 1)
          (.not (.all (.imp (.and (bjIsLeaf (3 : Fin 4)) (.not (bjDesc 3 1)))
            (.iff (bjEdge 0 3) (bjEdge 2 3))))))))
  | 2 => .and (bjIsLeaf (0 : Fin 2))
      (.and (.not (bjDesc 0 1))
        (.ex (.and (bjRepLeaf 2 1) (bjEdge 2 0))))
  | 3 => .and (bjIsLeaf (0 : Fin 2))
      (.and (.not (bjDesc 0 1))
        (.ex (.and (bjRepLeaf 2 1) (.not (bjEdge 2 0)))))

private def bjMarkerNonemptyFormula (i : Fin 4) : MSOFormula bjOverlayVocab 1 0 :=
  .ex ((bjInMarkerFormula i).rename ![1, 0] Fin.elim0)

private def bjHasEdgeFormula (i j : Fin 4) : MSOFormula bjOverlayVocab 2 0 :=
  .ex (.ex (.and ((bjInMarkerFormula i).rename ![2, 0] Fin.elim0)
    (.and ((bjInMarkerFormula j).rename ![3, 1] Fin.elim0)
      (.rel (.inl (.inr .edge)) ![2, 3]))))

private def bjPairBagAdjFormula (i j : Fin 4) : MSOFormula bjOverlayVocab 2 0 :=
  if i.1 < 2 ∧ j.1 < 2 then
    .and (.not (.eq 0 1))
      (.and (.ex (.and (bjIsChild (0 : Fin 3) (2 : Fin 3)) (bjIsChild (1 : Fin 3) (2 : Fin 3))))
        (bjHasEdgeFormula i j))
  else if i.1 < 2 ∧ 2 ≤ j.1 then
    .and (bjIsChild (0 : Fin 2) (1 : Fin 2))
      (.and (bjIsNotRoot (1 : Fin 2)) (bjHasEdgeFormula i j))
  else if 2 ≤ i.1 ∧ j.1 < 2 then
    .and (bjIsChild (1 : Fin 2) (0 : Fin 2))
      (.and (bjIsNotRoot (0 : Fin 2)) (bjHasEdgeFormula i j))
  else
    .falsum

private theorem bjPairBagAdjFormula_of_lt_lt {i j : Fin 4} (hi : i.1 < 2) (hj : j.1 < 2) :
    bjPairBagAdjFormula i j =
      .and (.not (.eq 0 1))
        (.and (.ex (.and (bjIsChild (0 : Fin 3) (2 : Fin 3)) (bjIsChild (1 : Fin 3) (2 : Fin 3))))
          (bjHasEdgeFormula i j)) := by
  simp [bjPairBagAdjFormula, hi, hj]

private theorem bjPairBagAdjFormula_of_lt_ge {i j : Fin 4} (hi : i.1 < 2) (hj : ¬ j.1 < 2) :
    bjPairBagAdjFormula i j =
      .and (bjIsChild (0 : Fin 2) (1 : Fin 2))
        (.and (bjIsNotRoot (1 : Fin 2)) (bjHasEdgeFormula i j)) := by
  have hj2 : 2 ≤ j.1 := by omega
  simp [bjPairBagAdjFormula, hi, hj, hj2]

private theorem bjPairBagAdjFormula_of_ge_lt {i j : Fin 4} (hi : ¬ i.1 < 2) (hj : j.1 < 2) :
    bjPairBagAdjFormula i j =
      .and (bjIsChild (1 : Fin 2) (0 : Fin 2))
        (.and (bjIsNotRoot (0 : Fin 2)) (bjHasEdgeFormula i j)) := by
  have hi2 : 2 ≤ i.1 := by omega
  simp [bjPairBagAdjFormula, hi, hj, hi2]

private theorem bjPairBagAdjFormula_of_ge_ge {i j : Fin 4} (hi : ¬ i.1 < 2) (hj : ¬ j.1 < 2) :
    bjPairBagAdjFormula i j = .falsum := by
  simp [bjPairBagAdjFormula, hi, hj]

private theorem fin4_succ_eq_1_or_2 {i : Fin 4} (hi : i.1 < 2) : i.succ = 1 ∨ i.succ = 2 := by
  fin_cases i <;> simp_all

private theorem fin4_succ_eq_3_or_4 {i : Fin 4} (hi : ¬ i.1 < 2) : i.succ = 3 ∨ i.succ = 4 := by
  fin_cases i <;> simp_all

private theorem fin4_succ_ne_3_4 {i : Fin 4} (hi : i.1 < 2) : ¬ (i.succ = 3 ∨ i.succ = 4) := by
  fin_cases i <;> simp_all

private theorem fin4_succ_ne_1_2 {i : Fin 4} (hi : ¬ i.1 < 2) : ¬ (i.succ = 1 ∨ i.succ = 2) := by
  fin_cases i <;> simp_all

private theorem fin5_eq_succ_of_ne_zero {k : Fin 5} (hk : k ≠ 0) : ∃ i : Fin 4, k = i.succ := by
  fin_cases k
  · exact (hk rfl).elim
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

private def bjOnCopy1 (k : Fin 5) (φ : MSOFormula bjOverlayVocab 1 0) :
    MSOFormula (bjOverlayVocab.addCopies 4) 1 0 :=
  .ex (.and (.rel (.copy k) ![0, 1]) ((restrictToCopy0 4 φ).rename ![1] Fin.elim0))

private def bjOnCopy2 (k₁ k₂ : Fin 5) (φ : MSOFormula bjOverlayVocab 2 0) :
    MSOFormula (bjOverlayVocab.addCopies 4) 2 0 :=
  .ex (.ex (.and (.rel (.copy k₁) ![0, 2])
    (.and (.rel (.copy k₂) ![1, 3]) ((restrictToCopy0 4 φ).rename ![2, 3] Fin.elim0))))

private theorem realize_bjOnCopy1 (D : ExtStructure.{u} bjOverlayVocab) (k : Fin 5)
    (φ : MSOFormula bjOverlayVocab 1 0) (p : (D.copy 4).Univ) :
    (bjOnCopy1 k φ).Realize (D.copy 4) ![p] Fin.elim0 ↔ p.2 = k ∧ φ.Realize D ![p.1] Fin.elim0 := by
  simp only [bjOnCopy1, MSOFormula.realize_ex, MSOFormula.realize_and, MSOFormula.realize_rename]
  constructor
  · rintro ⟨t, hcopy, hφ⟩
    change (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p] t 0).2 = k ∧
      (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p] t 1).2 = 0 ∧
      (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p] t 0).1 =
        (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p] t 1).1 at hcopy
    have h0 : Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p] t 0 = p := rfl
    have h1 : Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p] t 1 = t := rfl
    rw [h0, h1] at hcopy
    rcases hcopy with ⟨hpk, ht2, hpt⟩
    have hteq : t = (p.1, 0) := Prod.ext hpt.symm ht2
    have hv : Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p] t ∘ ![1] =
        fun i : Fin 1 ↦ ((![p.1] i, (0 : Fin 5)) : (D.copy 4).Univ) := by
      funext i; fin_cases i; exact hteq
    have hE : (Fin.elim0 : Fin 0 → Set (D.copy 4).Univ) ∘ Fin.elim0 =
        fun j : Fin 0 ↦ (fun a ↦ ((a, (0 : Fin 5)) : (D.copy 4).Univ)) '' Fin.elim0 j := by
      funext j; exact j.elim0
    exact ⟨hpk, (realize_restrictToCopy0 D 4 φ ![p.1] Fin.elim0).1
      ((bj_realize_congr_vec (D.copy 4) (restrictToCopy0 4 φ) hv hE).1 hφ)⟩
  · rintro ⟨hpk, hφ⟩
    refine ⟨(p.1, 0), ?_, ?_⟩
    · change (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p] (p.1, 0) 0).2 = k ∧
        (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p] (p.1, 0) 1).2 = 0 ∧
        (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p] (p.1, 0) 0).1 =
          (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p] (p.1, 0) 1).1
      exact ⟨hpk, rfl, rfl⟩
    · have hv : Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p] (p.1, 0) ∘ ![1] =
          fun i : Fin 1 ↦ ((![p.1] i, (0 : Fin 5)) : (D.copy 4).Univ) := by
        funext i; fin_cases i; rfl
      have hE : (Fin.elim0 : Fin 0 → Set (D.copy 4).Univ) ∘ Fin.elim0 =
          fun j : Fin 0 ↦ (fun a ↦ ((a, (0 : Fin 5)) : (D.copy 4).Univ)) '' Fin.elim0 j := by
        funext j; exact j.elim0
      exact (bj_realize_congr_vec (D.copy 4) (restrictToCopy0 4 φ) hv hE).2
        ((realize_restrictToCopy0 D 4 φ ![p.1] Fin.elim0).2 hφ)

private theorem realize_bjOnCopy2 (D : ExtStructure.{u} bjOverlayVocab) (k₁ k₂ : Fin 5)
    (φ : MSOFormula bjOverlayVocab 2 0) (p q : (D.copy 4).Univ) :
    (bjOnCopy2 k₁ k₂ φ).Realize (D.copy 4) ![p, q] Fin.elim0 ↔
      p.2 = k₁ ∧ q.2 = k₂ ∧ φ.Realize D ![p.1, q.1] Fin.elim0 := by
  simp only [bjOnCopy2, MSOFormula.realize_ex, MSOFormula.realize_and, MSOFormula.realize_rename]
  have h40 : ∀ t₁ t₂ : (D.copy 4).Univ,
      Fin.snoc (α := fun _ ↦ (D.copy 4).Univ)
        (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p, q] t₁) t₂ 0 = p := fun _ _ ↦ rfl
  have h41 : ∀ t₁ t₂ : (D.copy 4).Univ,
      Fin.snoc (α := fun _ ↦ (D.copy 4).Univ)
        (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p, q] t₁) t₂ 1 = q := fun _ _ ↦ rfl
  have h42 : ∀ t₁ t₂ : (D.copy 4).Univ,
      Fin.snoc (α := fun _ ↦ (D.copy 4).Univ)
        (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p, q] t₁) t₂ 2 = t₁ := fun _ _ ↦ rfl
  have h43 : ∀ t₁ t₂ : (D.copy 4).Univ,
      Fin.snoc (α := fun _ ↦ (D.copy 4).Univ)
        (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p, q] t₁) t₂ 3 = t₂ := fun _ _ ↦ rfl
  constructor
  · rintro ⟨t₁, t₂, hc1, hc2, hφ⟩
    change (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ)
        (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p, q] t₁) t₂ 0).2 = k₁ ∧
      (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ)
        (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p, q] t₁) t₂ 2).2 = 0 ∧
      (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ)
        (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p, q] t₁) t₂ 0).1 =
      (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ)
        (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p, q] t₁) t₂ 2).1 at hc1
    change (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ)
        (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p, q] t₁) t₂ 1).2 = k₂ ∧
      (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ)
        (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p, q] t₁) t₂ 3).2 = 0 ∧
      (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ)
        (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p, q] t₁) t₂ 1).1 =
      (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ)
        (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p, q] t₁) t₂ 3).1 at hc2
    rw [h40, h42] at hc1
    rw [h41, h43] at hc2
    rcases hc1 with ⟨hpk, ht1_2, ht1_1⟩
    rcases hc2 with ⟨hqk, ht2_2, ht2_1⟩
    have ht1 : t₁ = (p.1, 0) := Prod.ext ht1_1.symm ht1_2
    have ht2 : t₂ = (q.1, 0) := Prod.ext ht2_1.symm ht2_2
    have hv : Fin.snoc (α := fun _ ↦ (D.copy 4).Univ)
        (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p, q] t₁) t₂ ∘ ![2, 3] =
        fun i : Fin 2 ↦ ((![p.1, q.1] i, (0 : Fin 5)) : (D.copy 4).Univ) := by
      funext i; fin_cases i
      · exact ht1
      · exact ht2
    have hE : (Fin.elim0 : Fin 0 → Set (D.copy 4).Univ) ∘ Fin.elim0 =
        fun j : Fin 0 ↦ (fun a ↦ ((a, (0 : Fin 5)) : (D.copy 4).Univ)) '' Fin.elim0 j := by
      funext j; exact j.elim0
    exact ⟨hpk, hqk, (realize_restrictToCopy0 D 4 φ ![p.1, q.1] Fin.elim0).1
      ((bj_realize_congr_vec (D.copy 4) (restrictToCopy0 4 φ) hv hE).1 hφ)⟩
  · rintro ⟨hpk, hqk, hφ⟩
    refine ⟨(p.1, 0), (q.1, 0), ?_, ?_, ?_⟩
    · change p.2 = k₁ ∧ (0 : Fin 5) = 0 ∧ p.1 = p.1; exact ⟨hpk, rfl, rfl⟩
    · change q.2 = k₂ ∧ (0 : Fin 5) = 0 ∧ q.1 = q.1; exact ⟨hqk, rfl, rfl⟩
    · have hv : Fin.snoc (α := fun _ ↦ (D.copy 4).Univ)
          (Fin.snoc (α := fun _ ↦ (D.copy 4).Univ) ![p, q] (p.1, 0)) (q.1, 0) ∘ ![2, 3] =
          fun i : Fin 2 ↦ ((![p.1, q.1] i, (0 : Fin 5)) : (D.copy 4).Univ) := by
        funext i; fin_cases i <;> rfl
      have hE : (Fin.elim0 : Fin 0 → Set (D.copy 4).Univ) ∘ Fin.elim0 =
          fun j : Fin 0 ↦ (fun a ↦ ((a, (0 : Fin 5)) : (D.copy 4).Univ)) '' Fin.elim0 j := by
        funext j; exact j.elim0
      exact (bj_realize_congr_vec (D.copy 4) (restrictToCopy0 4 φ) hv hE).2
        ((realize_restrictToCopy0 D 4 φ ![p.1, q.1] Fin.elim0).2 hφ)

private def projectToBijoinDecompInterp :
    MSOInterpretation (bjOverlayVocab.addCopies 4) bijoinDecompVocab where
  domain :=
    .or (.rel (.copy 0) ![0, 0])
      (.bigOr ((List.finRange 4).map fun i ↦ bjOnCopy1 i.succ (bjIsNotRoot (0 : Fin 1))))
  relFormula
    | .desc =>
      .and (.rel (.copy 0) ![0, 0])
        (.and (.rel (.copy 0) ![1, 1]) (.rel (.old (.inr .desc)) ![0, 1]))
    | .isTreeNode => .rel (.copy 0) ![0, 0]
    | .isX0 => .ex (.rel (.copy 1) ![0, 1])
    | .isX1 => .ex (.rel (.copy 2) ![0, 1])
    | .isY0 => .ex (.rel (.copy 3) ![0, 1])
    | .isY1 => .ex (.rel (.copy 4) ![0, 1])
    | .markerOf => .bigOr ((List.finRange 4).map fun i ↦ .rel (.copy i.succ) ![0, 1])
    | .isNonemptyMarker =>
      .bigOr ((List.finRange 4).map fun i ↦ bjOnCopy1 i.succ (bjMarkerNonemptyFormula i))
    | .bagAdj =>
      .bigOr ((List.finRange 4).flatMap fun i ↦
        (List.finRange 4).map fun j ↦ bjOnCopy2 i.succ j.succ (bjPairBagAdjFormula i j))
  setPredFormula P := nomatch P

/-- Non-deterministic counting-free `MSO`-transduction `τ₄` from `{E}` to `bijoinDecompVocab`
mapping any finite nonempty undirected graph `G` to a bi-join decomposition `(T, F)` of `G`
(`main.tex:234, 569-571`). -/
def bijoinDecompTransduction : MSOTransduction digraphVocab bijoinDecompVocab :=
  MSOTransduction.cons (.colouring digraphVocab 1)
    (.cons (.filtering bjRootFilterSentence)
      (.comp (.single (.interpretation addStrongBijoinSetInterp))
        (.comp (laminarOverlayWithLeaderTransduction digraphVocab)
          (.cons (.copying bjOverlayVocab 4)
            (.single (.interpretation projectToBijoinDecompInterp))))))

/-! ### Exact Semantics of Overlay Formulas and Proof of Item 4 -/

private theorem realize_bjIsNotRoot (D : ExtStructure.{u} bjOverlayVocab) (x : D.Univ) :
    (bjIsNotRoot (0 : Fin 1)).Realize D ![x] Fin.elim0 ↔
      ∃ w : D.Univ, D.relMap (.inr .desc) ![x, w] ∧ x ≠ w := by
  simp only [bjIsNotRoot, MSOFormula.realize_ex, MSOFormula.realize_and, MSOFormula.realize_not,
    MSOFormula.realize_eq, realize_bjDesc, Fin.snoc_castSucc, Fin.snoc_last]
  rfl

private theorem realize_bjIsChild (D : ExtStructure.{u} bjOverlayVocab) (x y : D.Univ) :
    (bjIsChild (0 : Fin 2) (1 : Fin 2)).Realize D ![x, y] Fin.elim0 ↔
      (D.relMap (.inr .desc) ![x, y] ∧ x ≠ y) ∧
      ∀ z : D.Univ, D.relMap (.inr .desc) ![x, z] ∧ D.relMap (.inr .desc) ![z, y] →
        z = x ∨ z = y := by
  simp only [bjIsChild, MSOFormula.realize_and, MSOFormula.realize_not, MSOFormula.realize_eq,
    MSOFormula.realize_all, MSOFormula.realize_imp, MSOFormula.realize_or, realize_bjDesc,
    Fin.snoc_castSucc, Fin.snoc_last]
  rfl

private theorem realize_bjInMarkerFormula (D : ExtStructure.{u} bjOverlayVocab)
    (i : Fin 4) (u N : D.Univ) :
    (bjInMarkerFormula i).Realize D ![u, N] Fin.elim0 ↔
      match i with
      | 0 => (∀ z, D.relMap (.inr .desc) ![z, u] → z = u) ∧ D.relMap (.inr .desc) ![u, N] ∧
          ∃ ℓ : D.Univ, D.relMap (.inr .repLeaf) ![ℓ, N] ∧
            ∀ v : D.Univ, (∀ z, D.relMap (.inr .desc) ![z, v] → z = v) ∧
              ¬ D.relMap (.inr .desc) ![v, N] →
              (D.relMap (.inl (.inr .edge)) ![u, v] ↔ D.relMap (.inl (.inr .edge)) ![ℓ, v])
      | 1 => (∀ z, D.relMap (.inr .desc) ![z, u] → z = u) ∧ D.relMap (.inr .desc) ![u, N] ∧
          ∃ ℓ : D.Univ, D.relMap (.inr .repLeaf) ![ℓ, N] ∧
            ¬ ∀ v : D.Univ, (∀ z, D.relMap (.inr .desc) ![z, v] → z = v) ∧
              ¬ D.relMap (.inr .desc) ![v, N] →
              (D.relMap (.inl (.inr .edge)) ![u, v] ↔ D.relMap (.inl (.inr .edge)) ![ℓ, v])
      | 2 => (∀ z, D.relMap (.inr .desc) ![z, u] → z = u) ∧ ¬ D.relMap (.inr .desc) ![u, N] ∧
          ∃ ℓ : D.Univ, D.relMap (.inr .repLeaf) ![ℓ, N] ∧ D.relMap (.inl (.inr .edge)) ![ℓ, u]
      | 3 => (∀ z, D.relMap (.inr .desc) ![z, u] → z = u) ∧ ¬ D.relMap (.inr .desc) ![u, N] ∧
          ∃ ℓ : D.Univ, D.relMap (.inr .repLeaf) ![ℓ, N] ∧
            ¬ D.relMap (.inl (.inr .edge)) ![ℓ, u] := by
  fin_cases i <;>
  · simp only [bjInMarkerFormula, bjIsLeaf, MSOFormula.realize_and, MSOFormula.realize_all,
      MSOFormula.realize_imp, MSOFormula.realize_eq, MSOFormula.realize_ex,
      MSOFormula.realize_not, MSOFormula.realize_iff, realize_bjDesc, realize_bjRepLeaf,
      realize_bjEdge, Fin.snoc_castSucc, Fin.snoc_last]
    rfl

private def bj_finsetMapEmb {α β : Type*} (e : α ≃ β) :
    Finset α ↪ Finset β where
  toFun F := F.map e.toEmbedding
  inj' F₁ F₂ h := by
    ext u; have hu := Finset.ext_iff.1 h (e u); simpa using hu

private theorem bj_finsetMapEmb_apply {α β : Type*} (e : α ≃ β) (F : Finset α) :
    bj_finsetMapEmb e F = F.map e.toEmbedding := rfl

private def bj_laminarMapEquiv {U W : Type u} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] (L : LaminarSystem U) (e : U ≃ W) : LaminarSystem W where
  family := L.family.map (bj_finsetMapEmb e)
  univ_mem := by
    refine Finset.mem_map.2 ⟨Finset.univ, L.univ_mem, ?_⟩
    rw [bj_finsetMapEmb_apply]
    ext w; simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
    exact ⟨e.symm w, e.apply_symm_apply w⟩
  nonempty_of_mem F hF := by
    rcases Finset.mem_map.1 hF with ⟨G, hG, rfl⟩
    rw [bj_finsetMapEmb_apply]
    rcases L.nonempty_of_mem G hG with ⟨u, hu⟩
    exact ⟨e u, Finset.mem_map.2 ⟨u, hu, rfl⟩⟩
  singleton_mem w := by
    refine Finset.mem_map.2 ⟨{e.symm w}, L.singleton_mem _, ?_⟩
    rw [bj_finsetMapEmb_apply]; simp
  laminar F₁ hF₁ F₂ hF₂ := by
    rcases Finset.mem_map.1 hF₁ with ⟨G₁, hG₁, rfl⟩
    rcases Finset.mem_map.1 hF₂ with ⟨G₂, hG₂, rfl⟩
    rw [bj_finsetMapEmb_apply, bj_finsetMapEmb_apply, Finset.nestedOrDisjoint_def]
    rcases Finset.nestedOrDisjoint_def.1 (L.laminar G₁ hG₁ G₂ hG₂) with h | h | h
    · exact Or.inl (Finset.map_subset_map.2 h)
    · exact Or.inr (Or.inl (Finset.map_subset_map.2 h))
    · exact Or.inr (Or.inr (Finset.disjoint_map _ |>.2 h))

/-- **Corollary** (`\label{cor:graphDecompositions}`, Item 4, `main.tex:234, 569-571`):
`bijoinDecompTransduction` maps every finite nonempty undirected graph `G` to a nonempty set of
outputs, every one of which is isomorphic to a bi-join decomposition `(T, F) = bijoinDecompStruct
G r lead` for some root `r : V` and valid leaf-leader assignment `lead` (completely recovering
`G` via `adj_iff_of_bijoinDecomp`). -/
theorem cor_graphDecompositions_bijoin {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) :
    (∃ C, bijoinDecompTransduction.Relates (simpleGraphExtStructure G) C) ∧
    (∀ C, bijoinDecompTransduction.Relates (simpleGraphExtStructure G) C →
      ∃ (r : V) (lead : (bijoinLaminar G r).Node → V),
        (∀ N, lead N ∈ N.1) ∧
        (∀ u, lead ((bijoinLaminar G r).leafEmb u) = u) ∧
        Nonempty (ExtIso (bijoinDecompStruct G r lead) C)) := by
  classical
  have hStep : ∀ r : V,
      let A₁ := addStrongBijoinSetInterp.apply ((simpleGraphExtStructure G).withColors ![{r}])
      let e₁ : V ≃ A₁.Univ := bj_subtypeTopEquiv ((simpleGraphExtStructure G).withColors ![{r}])
        addStrongBijoinSetInterp rfl
      let _ : DecidableEq A₁.Univ := e₁.symm.decidableEq
      let L₁ := bj_laminarMapEquiv (bijoinLaminar G r) e₁
      ∀ X : Set A₁.Univ, A₁.setPredMap (.inl .set) ![X] ↔
        ∃ F ∈ L₁.family, (F : Set A₁.Univ) = X := by
    intro r A₁ e₁ _ L₁ X
    change strongBijoinSetFormula.Realize ((simpleGraphExtStructure G).withColors ![{r}])
      Fin.elim0 (fun i ↦ Subtype.val '' (![X] i)) ↔ _
    have hV : (fun i : Fin 1 ↦ Subtype.val '' (![X] i)) = ![Subtype.val '' X] := by
      funext i; fin_cases i; rfl
    refine (bj_realize_congr_vec ((simpleGraphExtStructure G).withColors ![{r}])
      strongBijoinSetFormula rfl hV).trans
      ((realize_strongBijoinSetFormula G r (Subtype.val '' X)).trans ?_)
    constructor
    · rintro ⟨F, hF, hFX⟩
      refine ⟨F.map e₁.toEmbedding, Finset.mem_map.2 ⟨F, hF, rfl⟩, ?_⟩
      ext x; simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨u, hu, hux⟩
        rcases (hFX ▸ Finset.mem_coe.2 hu : u ∈ Subtype.val '' X) with ⟨y, hy, hyu⟩
        exact (Subtype.ext (hyu.trans (congrArg Subtype.val hux))) ▸ hy
      · intro hx; exact ⟨x.1, Finset.mem_coe.1 (hFX.symm ▸ ⟨x, hx, rfl⟩), rfl⟩
    · rintro ⟨F, hF, rfl⟩
      rcases Finset.mem_map.1 hF with ⟨Gfin, hGfin, rfl⟩
      rw [bj_finsetMapEmb_apply]
      refine ⟨Gfin, hGfin, ?_⟩
      ext u; simp only [Finset.coe_map, Equiv.coe_toEmbedding]
      exact ⟨fun hu ↦ ⟨e₁ u, ⟨u, hu, rfl⟩, rfl⟩, fun ⟨_, ⟨v, hv, rfl⟩, hvu⟩ ↦ hvu ▸ hv⟩
  constructor
  · obtain ⟨r₀⟩ := ‹Nonempty V›
    let A₁ := addStrongBijoinSetInterp.apply ((simpleGraphExtStructure G).withColors ![{r₀}])
    let e₁ : V ≃ A₁.Univ := bj_subtypeTopEquiv ((simpleGraphExtStructure G).withColors ![{r₀}])
      addStrongBijoinSetInterp rfl
    let _ : DecidableEq A₁.Univ := e₁.symm.decidableEq
    let L₁ := bj_laminarMapEquiv (bijoinLaminar G r₀) e₁
    have hfilt : bjRootFilterSentence.Models ((simpleGraphExtStructure G).withColors ![{r₀}]) :=
      (models_bjRootFilterSentence G ![{r₀}]).2 ⟨r₀, rfl⟩
    rcases (laminarOverlayWithLeader_spec A₁ L₁ (hStep r₀)).1 with ⟨B₁, hB₁⟩
    refine ⟨projectToBijoinDecompInterp.apply (B₁.copy 4), ?_⟩
    simp only [bijoinDecompTransduction, MSOTransduction.relates_cons, MSOTransduction.relates_comp,
      MSOTransduction.relates_single, AtomicTransduction.relates_colouring,
      AtomicTransduction.relates_filtering, AtomicTransduction.relates_copying,
      AtomicTransduction.relates_interpretation]
    exact ⟨(simpleGraphExtStructure G).withColors ![{r₀}], ⟨![{r₀}], rfl⟩,
      (simpleGraphExtStructure G).withColors ![{r₀}], ⟨hfilt, rfl⟩,
      A₁, rfl, B₁, hB₁, B₁.copy 4, rfl, rfl⟩
  · intro C hrel
    simp only [bijoinDecompTransduction, MSOTransduction.relates_cons, MSOTransduction.relates_comp,
      MSOTransduction.relates_single, AtomicTransduction.relates_colouring,
      AtomicTransduction.relates_filtering, AtomicTransduction.relates_copying,
      AtomicTransduction.relates_interpretation] at hrel
    rcases hrel with ⟨_, ⟨cs, rfl⟩, _, ⟨hfilt, rfl⟩, _, rfl, B₁, hB₁, _, rfl, rfl⟩
    rcases (models_bjRootFilterSentence G cs).1 hfilt with ⟨r, hr⟩
    have hcs : cs = ![{r}] := by funext i; fin_cases i; exact hr
    subst hcs
    let A₁ := addStrongBijoinSetInterp.apply ((simpleGraphExtStructure G).withColors ![{r}])
    let e₁ : V ≃ A₁.Univ := bj_subtypeTopEquiv ((simpleGraphExtStructure G).withColors ![{r}])
      addStrongBijoinSetInterp rfl
    let _ : DecidableEq A₁.Univ := e₁.symm.decidableEq
    let L := bijoinLaminar G r
    let L₁ := bj_laminarMapEquiv L e₁
    rcases (laminarOverlayWithLeader_spec A₁ L₁ (hStep r)).2 B₁ hB₁ with
      ⟨lead₁, hlead₁_mem, hlead₁_leaf, ⟨eIso⟩⟩
    let D₁ := A₁.overlay (laminarTreeWithLeaderStruct L₁ lead₁) L₁.leafEmb
    let nodeEquiv : L.Node ≃ L₁.Node :=
      { toFun := fun N ↦ ⟨N.1.map e₁.toEmbedding, Finset.mem_map.2 ⟨N.1, N.2, rfl⟩⟩
        invFun := fun N ↦ ⟨N.1.map e₁.symm.toEmbedding, by
          rcases Finset.mem_map.1 N.2 with ⟨F, hF, hFN⟩
          rw [bj_finsetMapEmb_apply] at hFN
          have heq : N.1.map e₁.symm.toEmbedding = F := by rw [← hFN]; ext u; simp
          exact heq ▸ hF⟩
        left_inv := fun N ↦ Subtype.ext (by ext u; simp)
        right_inv := fun N ↦ Subtype.ext (by ext x; simp) }
    let lead : L.Node → V := fun N ↦ e₁.symm (lead₁ (nodeEquiv N))
    have hlead_mem : ∀ N : L.Node, lead N ∈ N.1 := fun N ↦ by
      have h1 : lead₁ (nodeEquiv N) ∈ N.1.map e₁.toEmbedding := hlead₁_mem (nodeEquiv N)
      rcases Finset.mem_map.1 h1 with ⟨u, hu, huq⟩
      have : lead N = u := by simp [lead, ← huq]
      exact this ▸ hu
    have hleaf_comm : ∀ u : V, nodeEquiv (L.leafEmb u) = L₁.leafEmb (e₁ u) := fun u ↦
      Subtype.ext (by change ({u} : Finset V).map e₁.toEmbedding = {e₁ u}; simp)
    have hlead_leaf : ∀ u : V, lead (L.leafEmb u) = u := fun u ↦ by
      simp only [lead, hleaf_comm, hlead₁_leaf, Equiv.symm_apply_apply]
    have hdesc_iff : ∀ a b : L.Node,
        L₁.laminarTree.desc (nodeEquiv a) (nodeEquiv b) ↔ L.laminarTree.desc a b := fun a b ↦ by
      change a.1.map e₁.toEmbedding ⊆ b.1.map e₁.toEmbedding ↔ a.1 ⊆ b.1
      exact Finset.map_subset_map
    have hroot_eq : nodeEquiv L.laminarTree.root = L₁.laminarTree.root := by
      apply Subtype.ext
      change (Finset.univ : Finset V).map e₁.toEmbedding = Finset.univ
      ext x; simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
      exact ⟨e₁.symm x, e₁.apply_symm_apply x⟩
    have hchild_iff : ∀ a b : L.Node,
        L₁.laminarTree.IsChild (nodeEquiv a) (nodeEquiv b) ↔ L.laminarTree.IsChild a b :=
      fun a b ↦ by
        rw [L₁.laminarTree.isChild_iff, L.laminarTree.isChild_iff, nodeEquiv.injective.ne_iff,
          hdesc_iff]
        refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
        constructor
        · intro h z haz hzb
          have h1 := h (nodeEquiv z) ((hdesc_iff a z).2 haz) ((hdesc_iff z b).2 hzb)
          exact h1.imp (fun h ↦ nodeEquiv.injective h) (fun h ↦ nodeEquiv.injective h)
        · intro h z₁ haz₁ hz₁b
          obtain ⟨z, rfl⟩ := nodeEquiv.surjective z₁
          exact (h z ((hdesc_iff a z).1 haz₁) ((hdesc_iff z b).1 hz₁b)).imp
            (congrArg nodeEquiv) (congrArg nodeEquiv)
    -- Characterize leaves, non-roots, markers, nonemptiness, and bag adjacency in `D₁`.
    have hleafD : ∀ x : L₁.Node,
        (∀ z : D₁.Univ, D₁.relMap (.inr .desc) ![z, x] → z = x) ↔
          ∃ u : V, x = L₁.leafEmb (e₁ u) := fun x ↦ by
      constructor
      · intro hl
        rcases L₁.nonempty_of_mem x.1 x.2 with ⟨y, hy⟩
        have hsub : L₁.laminarTree.desc (L₁.leafEmb y) x := (L₁.desc_leafEmb_iff y x).2 hy
        exact ⟨e₁.symm y, (hl (L₁.leafEmb y) hsub).symm.trans (by rw [e₁.apply_symm_apply])⟩
      · rintro ⟨u, rfl⟩ z hz
        rcases L₁.nonempty_of_mem z.1 z.2 with ⟨y, hy⟩
        have hyu : y = e₁ u := Finset.mem_singleton.1 (hz hy)
        apply Subtype.ext
        ext w
        exact ⟨fun hw ↦ hz hw, fun hw ↦ by
          rw [Finset.mem_singleton.1 hw, ← hyu]; exact hy⟩
    have hnotRootD : ∀ N : L.Node,
        (bjIsNotRoot (0 : Fin 1)).Realize D₁ ![nodeEquiv N] Fin.elim0 ↔
          N ≠ L.laminarTree.root := fun N ↦
      (realize_bjIsNotRoot D₁ (nodeEquiv N)).trans ⟨
        fun ⟨w, hdw, hne⟩ hNr ↦
          hne (L₁.laminarTree.desc_antisymm hdw ((hNr ▸ hroot_eq) ▸ L₁.laminarTree.desc_root w)),
        fun hne ↦ ⟨L₁.laminarTree.root, L₁.laminarTree.desc_root _,
          fun h ↦ hne (nodeEquiv.injective (h.trans hroot_eq.symm))⟩⟩
    have hdescLeaf : ∀ (u : V) (N : L.Node),
        D₁.relMap (.inr .desc) ![L₁.leafEmb (e₁ u), nodeEquiv N] ↔ u ∈ N.1 := fun u N ↦ by
      rw [← hleaf_comm u]
      exact (hdesc_iff (L.leafEmb u) N).trans (L.desc_leafEmb_iff u N)
    have hedgeLeaf : ∀ u v : V,
        D₁.relMap (.inl (.inr .edge)) ![L₁.leafEmb (e₁ u), L₁.leafEmb (e₁ v)] ↔ G.Adj u v :=
      fun u v ↦ by
        constructor
        · rintro ⟨ys, hys, hadj⟩
          have h0 : ys 0 = e₁ u :=
            Finset.singleton_injective (congrArg Subtype.val (congr_fun hys 0))
          have h1 : ys 1 = e₁ v :=
            Finset.singleton_injective (congrArg Subtype.val (congr_fun hys 1))
          have h0' : (ys 0).1 = u := congrArg Subtype.val h0
          have h1' : (ys 1).1 = v := congrArg Subtype.val h1
          exact h0' ▸ h1' ▸ hadj
        · intro hadj
          exact ⟨![e₁ u, e₁ v], by funext i; fin_cases i <;> rfl, hadj⟩
    have hrepLeaf : ∀ (ℓ : D₁.Univ) (N : L.Node),
        D₁.relMap (.inr .repLeaf) ![ℓ, nodeEquiv N] ↔ ℓ = L₁.leafEmb (e₁ (lead N)) := fun ℓ N ↦ by
      change ℓ = L₁.leafEmb (lead₁ (nodeEquiv N)) ↔ _
      simp only [lead, e₁.apply_symm_apply]
    have hinMarkerD : ∀ (i : Fin 4) (x : L₁.Node) (N : L.Node),
        (bjInMarkerFormula i).Realize D₁ ![x, nodeEquiv N] Fin.elim0 ↔
          ∃ u : V, x = L₁.leafEmb (e₁ u) ∧ u ∈ bijoinMarkerSet G r lead N i.succ := by
      intro i x N
      refine (realize_bjInMarkerFormula D₁ i x (nodeEquiv N)).trans ?_
      fin_cases i
      · simp only [Fin.zero_eta, Fin.succ_zero_eq_one, bijoinMarkerSet_one, mem_bijoinX0_iff]
        constructor
        · rintro ⟨hxL, hxd, ℓ, hℓ, hall⟩
          rcases (hleafD x).1 hxL with ⟨u, rfl⟩
          have hℓeq : ℓ = L₁.leafEmb (e₁ (lead N)) := (hrepLeaf ℓ N).1 hℓ
          subst hℓeq
          refine ⟨u, rfl, (hdescLeaf u N).1 hxd, fun v hv ↦ ?_⟩
          have hvL : ∀ z : D₁.Univ, D₁.relMap (.inr .desc) ![z, L₁.leafEmb (e₁ v)] →
              z = L₁.leafEmb (e₁ v) := (hleafD _).2 ⟨v, rfl⟩
          have hvnot : ¬ D₁.relMap (.inr .desc) ![L₁.leafEmb (e₁ v), nodeEquiv N] :=
            fun h ↦ hv ((hdescLeaf v N).1 h)
          exact (hedgeLeaf u v).symm.trans ((hall _ ⟨hvL, hvnot⟩).trans (hedgeLeaf (lead N) v))
        · rintro ⟨u, rfl, huN, hall⟩
          refine ⟨(hleafD _).2 ⟨u, rfl⟩, (hdescLeaf u N).2 huN,
            L₁.leafEmb (e₁ (lead N)), (hrepLeaf _ N).2 rfl, fun y ⟨hyL, hynot⟩ ↦ ?_⟩
          rcases (hleafD y).1 hyL with ⟨v, rfl⟩
          have hvnot : v ∉ N.1 := fun h ↦ hynot ((hdescLeaf v N).2 h)
          exact (hedgeLeaf u v).trans ((hall v hvnot).trans (hedgeLeaf (lead N) v).symm)
      · simp only [Fin.mk_one, Fin.succ_one_eq_two, bijoinMarkerSet_two, mem_bijoinX1_iff]
        constructor
        · rintro ⟨hxL, hxd, ℓ, hℓ, hnotall⟩
          rcases (hleafD x).1 hxL with ⟨u, rfl⟩
          have hℓeq : ℓ = L₁.leafEmb (e₁ (lead N)) := (hrepLeaf ℓ N).1 hℓ
          subst hℓeq
          refine ⟨u, rfl, (hdescLeaf u N).1 hxd, fun hall ↦ hnotall fun y ⟨hyL, hynot⟩ ↦ ?_⟩
          rcases (hleafD y).1 hyL with ⟨v, rfl⟩
          have hvnot : v ∉ N.1 := fun h ↦ hynot ((hdescLeaf v N).2 h)
          exact (hedgeLeaf u v).trans ((hall v hvnot).trans (hedgeLeaf (lead N) v).symm)
        · rintro ⟨u, rfl, huN, hnotall⟩
          refine ⟨(hleafD _).2 ⟨u, rfl⟩, (hdescLeaf u N).2 huN,
            L₁.leafEmb (e₁ (lead N)), (hrepLeaf _ N).2 rfl, fun hall ↦ hnotall fun v hv ↦ ?_⟩
          have hvL : ∀ z : D₁.Univ, D₁.relMap (.inr .desc) ![z, L₁.leafEmb (e₁ v)] →
              z = L₁.leafEmb (e₁ v) := (hleafD _).2 ⟨v, rfl⟩
          have hvnot : ¬ D₁.relMap (.inr .desc) ![L₁.leafEmb (e₁ v), nodeEquiv N] :=
            fun h ↦ hv ((hdescLeaf v N).1 h)
          exact (hedgeLeaf u v).symm.trans ((hall _ ⟨hvL, hvnot⟩).trans (hedgeLeaf (lead N) v))
      · change _ ↔ ∃ u : V, x = L₁.leafEmb (e₁ u) ∧ u ∈ bijoinMarkerSet G r lead N 3
        simp only [bijoinMarkerSet_three, mem_bijoinY0_iff]
        constructor
        · rintro ⟨hxL, hxnot, ℓ, hℓ, hadj⟩
          rcases (hleafD x).1 hxL with ⟨u, rfl⟩
          have hℓeq : ℓ = L₁.leafEmb (e₁ (lead N)) := (hrepLeaf ℓ N).1 hℓ
          subst hℓeq
          exact ⟨u, rfl, fun h ↦ hxnot ((hdescLeaf u N).2 h), (hedgeLeaf (lead N) u).1 hadj⟩
        · rintro ⟨u, rfl, hunot, hadj⟩
          exact ⟨(hleafD _).2 ⟨u, rfl⟩, fun h ↦ hunot ((hdescLeaf u N).1 h),
            L₁.leafEmb (e₁ (lead N)), (hrepLeaf _ N).2 rfl, (hedgeLeaf (lead N) u).2 hadj⟩
      · change _ ↔ ∃ u : V, x = L₁.leafEmb (e₁ u) ∧ u ∈ bijoinMarkerSet G r lead N 4
        simp only [bijoinMarkerSet_four, mem_bijoinY1_iff]
        constructor
        · rintro ⟨hxL, hxnot, ℓ, hℓ, hnadj⟩
          rcases (hleafD x).1 hxL with ⟨u, rfl⟩
          have hℓeq : ℓ = L₁.leafEmb (e₁ (lead N)) := (hrepLeaf ℓ N).1 hℓ
          subst hℓeq
          exact ⟨u, rfl, fun h ↦ hxnot ((hdescLeaf u N).2 h),
            fun h ↦ hnadj ((hedgeLeaf (lead N) u).2 h)⟩
        · rintro ⟨u, rfl, hunot, hnadj⟩
          exact ⟨(hleafD _).2 ⟨u, rfl⟩, fun h ↦ hunot ((hdescLeaf u N).1 h),
            L₁.leafEmb (e₁ (lead N)), (hrepLeaf _ N).2 rfl,
            fun h ↦ hnadj ((hedgeLeaf (lead N) u).1 h)⟩
    have hnonemptyD : ∀ (i : Fin 4) (N : L.Node),
        (bjMarkerNonemptyFormula i).Realize D₁ ![nodeEquiv N] Fin.elim0 ↔
          (bijoinMarkerSet G r lead N i.succ).Nonempty := fun i N ↦ by
      simp only [bjMarkerNonemptyFormula, MSOFormula.realize_ex, MSOFormula.realize_rename]
      have hvec : ∀ x : D₁.Univ,
          Fin.snoc (α := fun _ ↦ D₁.Univ) ![nodeEquiv N] x ∘ ![1, 0] = ![x, nodeEquiv N] :=
        fun x ↦ by funext k; fin_cases k <;> rfl
      have hE : (Fin.elim0 : Fin 0 → Set D₁.Univ) ∘ Fin.elim0 = Fin.elim0 := by
        funext j; exact j.elim0
      constructor
      · rintro ⟨x, hx⟩
        have hx' := (bj_realize_congr_vec D₁ (bjInMarkerFormula i) (hvec x) hE).1 hx
        rcases (hinMarkerD i x N).1 hx' with ⟨u, _, hu⟩
        exact ⟨u, hu⟩
      · rintro ⟨u, hu⟩
        refine ⟨L₁.leafEmb (e₁ u),
          (bj_realize_congr_vec D₁ (bjInMarkerFormula i) (hvec _) hE).2
            ((hinMarkerD i _ N).2 ⟨u, rfl, hu⟩)⟩
    have hpairBagD : ∀ (i j : Fin 4) (N₁ N₂ : L.Node),
        (bjPairBagAdjFormula i j).Realize D₁ ![nodeEquiv N₁, nodeEquiv N₂] Fin.elim0 ↔
          bijoinBagAdj G r lead (N₁, i.succ) (N₂, j.succ) := fun i j N₁ N₂ ↦ by
      have hhasEdge : (bjHasEdgeFormula i j).Realize
            D₁ ![nodeEquiv N₁, nodeEquiv N₂] Fin.elim0 ↔
          ∃ u ∈ bijoinMarkerSet G r lead N₁ i.succ,
            ∃ v ∈ bijoinMarkerSet G r lead N₂ j.succ, G.Adj u v := by
        simp only [bjHasEdgeFormula, MSOFormula.realize_ex, MSOFormula.realize_and,
          MSOFormula.realize_rename]
        have hv1 : ∀ x y : D₁.Univ,
            Fin.snoc (α := fun _ ↦ D₁.Univ)
              (Fin.snoc (α := fun _ ↦ D₁.Univ) ![nodeEquiv N₁, nodeEquiv N₂] x) y ∘ ![2, 0] =
              ![x, nodeEquiv N₁] := fun _ _ ↦ by funext k; fin_cases k <;> rfl
        have hv2 : ∀ x y : D₁.Univ,
            Fin.snoc (α := fun _ ↦ D₁.Univ)
              (Fin.snoc (α := fun _ ↦ D₁.Univ) ![nodeEquiv N₁, nodeEquiv N₂] x) y ∘ ![3, 1] =
              ![y, nodeEquiv N₂] := fun _ _ ↦ by funext k; fin_cases k <;> rfl
        have hve : ∀ x y : D₁.Univ,
            Fin.snoc (α := fun _ ↦ D₁.Univ)
              (Fin.snoc (α := fun _ ↦ D₁.Univ) ![nodeEquiv N₁, nodeEquiv N₂] x) y ∘ ![2, 3] =
              ![x, y] := fun _ _ ↦ by funext k; fin_cases k <;> rfl
        have hE : (Fin.elim0 : Fin 0 → Set D₁.Univ) ∘ Fin.elim0 = Fin.elim0 := by
          funext k; exact k.elim0
        constructor
        · rintro ⟨x, y, hx, hy, he⟩
          rcases (hinMarkerD i x N₁).1
            ((bj_realize_congr_vec D₁ _ (hv1 x y) hE).1 hx) with ⟨u, rfl, hu⟩
          rcases (hinMarkerD j y N₂).1
            ((bj_realize_congr_vec D₁ _ (hv2 (L₁.leafEmb (e₁ u)) y) hE).1 hy) with ⟨v, rfl, hv⟩
          have he' : D₁.relMap (.inl (.inr .edge)) ![L₁.leafEmb (e₁ u), L₁.leafEmb (e₁ v)] := by
            change D₁.relMap (.inl (.inr .edge)) _ at he
            rwa [hve (L₁.leafEmb (e₁ u)) (L₁.leafEmb (e₁ v))] at he
          exact ⟨u, hu, v, hv, (hedgeLeaf u v).1 he'⟩
        · rintro ⟨u, hu, v, hv, huv⟩
          refine ⟨L₁.leafEmb (e₁ u), L₁.leafEmb (e₁ v),
            (bj_realize_congr_vec D₁ _ (hv1 (L₁.leafEmb (e₁ u)) (L₁.leafEmb (e₁ v))) hE).2
              ((hinMarkerD i _ N₁).2 ⟨u, rfl, hu⟩),
            (bj_realize_congr_vec D₁ _ (hv2 (L₁.leafEmb (e₁ u)) (L₁.leafEmb (e₁ v))) hE).2
              ((hinMarkerD j _ N₂).2 ⟨v, rfl, hv⟩), ?_⟩
          change D₁.relMap (.inl (.inr .edge)) _
          rw [hve (L₁.leafEmb (e₁ u)) (L₁.leafEmb (e₁ v))]
          exact (hedgeLeaf u v).2 huv
      have hch12 : (bjIsChild (0 : Fin 2) (1 : Fin 2)).Realize
          D₁ ![nodeEquiv N₁, nodeEquiv N₂] Fin.elim0 ↔ L.laminarTree.IsChild N₁ N₂ :=
        (realize_bjIsChild D₁ (nodeEquiv N₁) (nodeEquiv N₂)).trans (by
          rw [← hchild_iff N₁ N₂, L₁.laminarTree.isChild_iff]
          exact ⟨fun ⟨⟨hd, hne⟩, hm⟩ ↦ ⟨hne, hd, fun z h1 h2 ↦ hm z ⟨h1, h2⟩⟩,
            fun ⟨hne, hd, hm⟩ ↦ ⟨⟨hd, hne⟩, fun z ⟨h1, h2⟩ ↦ hm z h1 h2⟩⟩)
      have hch21 : (bjIsChild (1 : Fin 2) (0 : Fin 2)).Realize
          D₁ ![nodeEquiv N₁, nodeEquiv N₂] Fin.elim0 ↔ L.laminarTree.IsChild N₂ N₁ := by
        have hswap : (bjIsChild (1 : Fin 2) (0 : Fin 2)).Realize
            D₁ ![nodeEquiv N₁, nodeEquiv N₂] Fin.elim0 ↔
            (bjIsChild (0 : Fin 2) (1 : Fin 2)).Realize
              D₁ ![nodeEquiv N₂, nodeEquiv N₁] Fin.elim0 := by
          simp only [bjIsChild, MSOFormula.realize_and, MSOFormula.realize_not,
            MSOFormula.realize_eq, MSOFormula.realize_all, MSOFormula.realize_imp,
            MSOFormula.realize_or, realize_bjDesc, Fin.snoc_castSucc, Fin.snoc_last]
          rfl
        exact hswap.trans ((realize_bjIsChild D₁ (nodeEquiv N₂) (nodeEquiv N₁)).trans (by
          rw [← hchild_iff N₂ N₁, L₁.laminarTree.isChild_iff]
          exact ⟨fun ⟨⟨hd, hne⟩, hm⟩ ↦ ⟨hne, hd, fun z h1 h2 ↦ hm z ⟨h1, h2⟩⟩,
            fun ⟨hne, hd, hm⟩ ↦ ⟨⟨hd, hne⟩, fun z ⟨h1, h2⟩ ↦ hm z h1 h2⟩⟩))
      have hnr1 : (bjIsNotRoot (0 : Fin 2)).Realize
          D₁ ![nodeEquiv N₁, nodeEquiv N₂] Fin.elim0 ↔ N₁ ≠ L.laminarTree.root := by
        have hEq : (bjIsNotRoot (0 : Fin 2)).Realize D₁ ![nodeEquiv N₁, nodeEquiv N₂] Fin.elim0 ↔
            (bjIsNotRoot (0 : Fin 1)).Realize D₁ ![nodeEquiv N₁] Fin.elim0 := by
          simp only [bjIsNotRoot, MSOFormula.realize_ex, MSOFormula.realize_and,
            MSOFormula.realize_not, MSOFormula.realize_eq, realize_bjDesc,
            Fin.snoc_castSucc, Fin.snoc_last]; rfl
        exact hEq.trans (hnotRootD N₁)
      have hnr2 : (bjIsNotRoot (1 : Fin 2)).Realize
          D₁ ![nodeEquiv N₁, nodeEquiv N₂] Fin.elim0 ↔ N₂ ≠ L.laminarTree.root := by
        have hEq : (bjIsNotRoot (1 : Fin 2)).Realize D₁ ![nodeEquiv N₁, nodeEquiv N₂] Fin.elim0 ↔
            (bjIsNotRoot (0 : Fin 1)).Realize D₁ ![nodeEquiv N₂] Fin.elim0 := by
          simp only [bjIsNotRoot, MSOFormula.realize_ex, MSOFormula.realize_and,
            MSOFormula.realize_not, MSOFormula.realize_eq, realize_bjDesc,
            Fin.snoc_castSucc, Fin.snoc_last]; rfl
        exact hEq.trans (hnotRootD N₂)
      have hsib : (MSOFormula.ex (.and (bjIsChild (0 : Fin 3) (2 : Fin 3))
          (bjIsChild (1 : Fin 3) (2 : Fin 3)))).Realize
          D₁ ![nodeEquiv N₁, nodeEquiv N₂] Fin.elim0 ↔
          ∃ p : L.Node, L.laminarTree.IsChild N₁ p ∧ L.laminarTree.IsChild N₂ p := by
        simp only [bjIsChild, MSOFormula.realize_ex, MSOFormula.realize_and,
          MSOFormula.realize_not, MSOFormula.realize_eq, MSOFormula.realize_all,
          MSOFormula.realize_imp, MSOFormula.realize_or, realize_bjDesc,
          Fin.snoc_castSucc, Fin.snoc_last]
        constructor
        · rintro ⟨p₁, ⟨⟨hd1, hne1⟩, hm1⟩, ⟨⟨hd2, hne2⟩, hm2⟩⟩
          obtain ⟨p, rfl⟩ := nodeEquiv.surjective p₁
          refine ⟨p, (hchild_iff N₁ p).1 ?_, (hchild_iff N₂ p).1 ?_⟩
          · exact L₁.laminarTree.isChild_iff.2 ⟨hne1, hd1, fun z h1 h2 ↦ hm1 z ⟨h1, h2⟩⟩
          · exact L₁.laminarTree.isChild_iff.2 ⟨hne2, hd2, fun z h1 h2 ↦ hm2 z ⟨h1, h2⟩⟩
        · rintro ⟨p, h1, h2⟩
          rcases L₁.laminarTree.isChild_iff.1 ((hchild_iff N₁ p).2 h1) with ⟨hne1, hd1, hm1⟩
          rcases L₁.laminarTree.isChild_iff.1 ((hchild_iff N₂ p).2 h2) with ⟨hne2, hd2, hm2⟩
          exact ⟨nodeEquiv p, ⟨⟨hd1, hne1⟩, fun z ⟨a, b⟩ ↦ hm1 z a b⟩,
            ⟨⟨hd2, hne2⟩, fun z ⟨a, b⟩ ↦ hm2 z a b⟩⟩
      rw [bijoinBagAdj_iff, bijoinInSameBag_iff]
      by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
      · rw [bjPairBagAdjFormula_of_lt_lt hi hj, MSOFormula.realize_and, MSOFormula.realize_not,
          MSOFormula.realize_eq, MSOFormula.realize_and, hsib, hhasEdge]
        have hne_iff : ¬ (![nodeEquiv N₁, nodeEquiv N₂] : Fin 2 → D₁.Univ) 0 =
            (![nodeEquiv N₁, nodeEquiv N₂] : Fin 2 → D₁.Univ) 1 ↔ N₁ ≠ N₂ :=
          nodeEquiv.injective.ne_iff
        rw [hne_iff]
        constructor
        · rintro ⟨hne, hp, he⟩
          exact ⟨Or.inl ⟨hne, hp, fin4_succ_eq_1_or_2 hi, fin4_succ_eq_1_or_2 hj⟩, he⟩
        · rintro ⟨⟨hne, hp, _, _⟩ | ⟨_, _, _, hbad⟩ | ⟨_, _, hbad, _⟩, he⟩
          · exact ⟨hne, hp, he⟩
          · exact (fin4_succ_ne_3_4 hj hbad).elim
          · exact (fin4_succ_ne_3_4 hi hbad).elim
      · rw [bjPairBagAdjFormula_of_lt_ge hi hj, MSOFormula.realize_and, MSOFormula.realize_and,
          hch12, hnr2, hhasEdge]
        constructor
        · rintro ⟨hch, hnr, he⟩
          exact ⟨Or.inr (Or.inl ⟨hch, hnr, fin4_succ_eq_1_or_2 hi, fin4_succ_eq_3_or_4 hj⟩), he⟩
        · rintro ⟨⟨_, _, _, hbad⟩ | ⟨hch, hnr, _, _⟩ | ⟨_, _, hbad, _⟩, he⟩
          · exact (fin4_succ_ne_1_2 hj hbad).elim
          · exact ⟨hch, hnr, he⟩
          · exact (fin4_succ_ne_3_4 hi hbad).elim
      · rw [bjPairBagAdjFormula_of_ge_lt hi hj, MSOFormula.realize_and, MSOFormula.realize_and,
          hch21, hnr1, hhasEdge]
        constructor
        · rintro ⟨hch, hnr, he⟩
          exact ⟨Or.inr (Or.inr ⟨hch, hnr, fin4_succ_eq_3_or_4 hi, fin4_succ_eq_1_or_2 hj⟩), he⟩
        · rintro ⟨⟨_, _, hbad, _⟩ | ⟨_, _, hbad, _⟩ | ⟨hch, hnr, _, _⟩, he⟩
          · exact (fin4_succ_ne_1_2 hi hbad).elim
          · exact (fin4_succ_ne_1_2 hi hbad).elim
          · exact ⟨hch, hnr, he⟩
      · rw [bjPairBagAdjFormula_of_ge_ge hi hj, MSOFormula.realize_falsum]
        constructor
        · intro h; exact h.elim
        · rintro ⟨⟨_, _, hbad, _⟩ | ⟨_, _, hbad, _⟩ | ⟨_, _, _, hbad⟩, _⟩
          · exact fin4_succ_ne_1_2 hi hbad
          · exact fin4_succ_ne_1_2 hi hbad
          · exact fin4_succ_ne_1_2 hj hbad
    -- Assemble domain equivalence and `ExtIso` to `projectToBijoinDecompInterp.apply (B₁.copy 4)`.
    let eCopy : ExtIso (D₁.copy 4) (B₁.copy 4) := bj_extIsoCopy eIso 4
    have hdom_D : ∀ p : (D₁.copy 4).Univ,
        projectToBijoinDecompInterp.domain.Realize (D₁.copy 4) ![p] Fin.elim0 ↔
          p.2 = 0 ∨ nodeEquiv.symm p.1 ≠ L.laminarTree.root := fun p ↦ by
      simp only [projectToBijoinDecompInterp, MSOFormula.realize_or, MSOFormula.realize_bigOr,
        List.mem_map, List.mem_finRange, true_and]
      have h0 : (MSOFormula.rel (L := bjOverlayVocab.addCopies 4) (.copy 0) ![0, 0]).Realize
          (D₁.copy 4) ![p] Fin.elim0 ↔ p.2 = 0 := by
        change p.2 = 0 ∧ p.2 = 0 ∧ p.1 = p.1 ↔ p.2 = 0; simp
      rw [h0]
      have hpeq : (![nodeEquiv (nodeEquiv.symm p.1)] : Fin 1 → D₁.Univ) = ![p.1] := by
        funext j; fin_cases j; exact nodeEquiv.apply_symm_apply p.1
      constructor
      · rintro (hp0 | ⟨_, ⟨i, rfl⟩, hi⟩)
        · exact Or.inl hp0
        · rcases (realize_bjOnCopy1 D₁ i.succ (bjIsNotRoot (0 : Fin 1)) p).1 hi with ⟨_, hnr⟩
          exact Or.inr ((hnotRootD (nodeEquiv.symm p.1)).1
            ((bj_realize_congr_vec D₁ _ hpeq rfl).2 hnr))
      · rintro (hp0 | hne)
        · exact Or.inl hp0
        · by_cases hp0 : p.2 = 0
          · exact Or.inl hp0
          · right
            obtain ⟨i, hi⟩ := fin5_eq_succ_of_ne_zero hp0
            refine ⟨bjOnCopy1 i.succ (bjIsNotRoot (0 : Fin 1)), ⟨i, rfl⟩,
              (realize_bjOnCopy1 D₁ i.succ (bjIsNotRoot (0 : Fin 1)) p).2
                ⟨hi, (bj_realize_congr_vec D₁ _ hpeq rfl).1
                  ((hnotRootD (nodeEquiv.symm p.1)).2 hne)⟩⟩
    let toD4 : BijoinNode G r → (D₁.copy 4).Univ := fun q ↦ (nodeEquiv q.1.1, q.1.2)
    have hdom_B : ∀ q : BijoinNode G r,
        projectToBijoinDecompInterp.domain.Realize (B₁.copy 4)
          ![eCopy.toEquiv (toD4 q)] Fin.elim0 := fun q ↦ by
      have hiso := MSOFormula.realize_iff_of_iso eCopy projectToBijoinDecompInterp.domain
        ![toD4 q] Fin.elim0
      have hE : (fun i : Fin 0 ↦ eCopy.toEquiv '' Fin.elim0 i) = Fin.elim0 := by
        funext i; exact i.elim0
      have hv : (⇑eCopy.toEquiv ∘ ![toD4 q]) = ![eCopy.toEquiv (toD4 q)] := by
        funext i; fin_cases i; rfl
      rw [hE, hv] at hiso
      refine hiso.2 ((hdom_D (toD4 q)).2 ?_)
      have hq2 : q.1.2 = 0 ∨ q.1.1 ≠ L.laminarTree.root := q.2
      simpa only [toD4, Equiv.symm_apply_apply] using hq2
    let eUniv : BijoinNode G r ≃ (projectToBijoinDecompInterp.apply (B₁.copy 4)).Univ :=
      { toFun := fun q ↦ ⟨eCopy.toEquiv (toD4 q), hdom_B q⟩
        invFun := fun y ↦
          let p : (D₁.copy 4).Univ := eCopy.toEquiv.symm y.1
          ⟨(nodeEquiv.symm p.1, p.2), by
            have hiso := MSOFormula.realize_iff_of_iso eCopy projectToBijoinDecompInterp.domain
              ![p] Fin.elim0
            have hE : (fun i : Fin 0 ↦ eCopy.toEquiv '' Fin.elim0 i) = Fin.elim0 := by
              funext i; exact i.elim0
            have hv : (⇑eCopy.toEquiv ∘ ![p]) = ![y.1] := by
              funext i; fin_cases i; exact eCopy.toEquiv.apply_symm_apply y.1
            rw [hE, hv] at hiso
            exact (hdom_D p).1 (hiso.1 y.2)⟩
        left_inv := fun q ↦ by
          apply Subtype.ext
          change (nodeEquiv.symm (eCopy.toEquiv.symm (eCopy.toEquiv (toD4 q))).1,
            (eCopy.toEquiv.symm (eCopy.toEquiv (toD4 q))).2) = q.1
          rw [eCopy.toEquiv.symm_apply_apply]
          exact Prod.ext (nodeEquiv.symm_apply_apply q.1.1) rfl
        right_inv := fun y ↦ by
          apply Subtype.ext
          let p : (D₁.copy 4).Univ := eCopy.toEquiv.symm y.1
          change eCopy.toEquiv ((nodeEquiv (nodeEquiv.symm p.1), p.2) : (D₁.copy 4).Univ) = y.1
          have hpeq : ((nodeEquiv (nodeEquiv.symm p.1), p.2) : (D₁.copy 4).Univ) = p :=
            Prod.ext (nodeEquiv.apply_symm_apply p.1) rfl
          rw [hpeq]
          exact eCopy.toEquiv.apply_symm_apply y.1 }
    have hrel_pull : ∀ {k : ℕ} (R : BijoinDecompRelSym k) (xs : Fin k → BijoinNode G r),
        (projectToBijoinDecompInterp.relFormula R).Realize (B₁.copy 4)
          (fun i ↦ (eUniv (xs i)).1) Fin.elim0 ↔
        (projectToBijoinDecompInterp.relFormula R).Realize (D₁.copy 4)
          (fun i ↦ toD4 (xs i)) Fin.elim0 := fun R xs ↦ by
      have h0 := MSOFormula.realize_iff_of_iso eCopy (projectToBijoinDecompInterp.relFormula R)
        (fun i ↦ toD4 (xs i)) Fin.elim0
      have hE : (fun i : Fin 0 ↦ eCopy.toEquiv '' Fin.elim0 i) = Fin.elim0 := by
        funext i; exact i.elim0
      rw [hE] at h0
      exact h0
    refine ⟨r, lead, hlead_mem, hlead_leaf, ⟨{
      toEquiv := eUniv
      map_rel := fun R xs ↦ by
        refine (hrel_pull R xs).trans ?_
        cases R with
        | desc =>
          have hvec : (fun i : Fin 2 ↦ toD4 (xs i)) = ![toD4 (xs 0), toD4 (xs 1)] := by
            funext i; fin_cases i <;> rfl
          refine (bj_realize_congr_vec (D₁.copy 4) _ hvec rfl).trans ?_
          simp only [projectToBijoinDecompInterp, MSOFormula.realize_and]
          have hd_vec : (fun j : Fin 2 ↦ ((![toD4 (xs 0), toD4 (xs 1)] ∘ ![0, 1]) j).1) =
              ![nodeEquiv (xs 0).1.1, nodeEquiv (xs 1).1.1] := by funext j; fin_cases j <;> rfl
          have hd := hdesc_iff (xs 0).1.1 (xs 1).1.1
          change (((xs 0).1.2 = 0 ∧ (xs 0).1.2 = 0 ∧ nodeEquiv (xs 0).1.1 = nodeEquiv (xs 0).1.1) ∧
            ((xs 1).1.2 = 0 ∧ (xs 1).1.2 = 0 ∧ nodeEquiv (xs 1).1.1 = nodeEquiv (xs 1).1.1) ∧
            ((∀ j : Fin 2, ((![toD4 (xs 0), toD4 (xs 1)] ∘ ![0, 1]) j).2 = 0) ∧
              D₁.relMap (.inr .desc) (fun j ↦ ((![toD4 (xs 0), toD4 (xs 1)] ∘ ![0, 1]) j).1))) ↔ _
          rw [hd_vec]
          constructor
          · rintro ⟨⟨h0, _, _⟩, ⟨h1, _, _⟩, _, hdesc⟩
            exact ⟨h0, h1, hd.1 hdesc⟩
          · rintro ⟨h0, h1, hdesc⟩
            refine ⟨⟨h0, h0, rfl⟩, ⟨h1, h1, rfl⟩, ⟨fun j ↦ ?_, hd.2 hdesc⟩⟩
            fin_cases j <;> assumption
        | isTreeNode =>
          change (xs 0).1.2 = 0 ∧ (xs 0).1.2 = 0 ∧ nodeEquiv (xs 0).1.1 = nodeEquiv (xs 0).1.1 ↔
            (xs 0).1.2 = 0
          simp
        | isX0 =>
          simp only [projectToBijoinDecompInterp, MSOFormula.realize_ex]
          constructor
          · rintro ⟨t, ht⟩; exact ht.1
          · intro h1; exact ⟨(nodeEquiv (xs 0).1.1, 0), h1, rfl, rfl⟩
        | isX1 =>
          simp only [projectToBijoinDecompInterp, MSOFormula.realize_ex]
          constructor
          · rintro ⟨t, ht⟩; exact ht.1
          · intro h2; exact ⟨(nodeEquiv (xs 0).1.1, 0), h2, rfl, rfl⟩
        | isY0 =>
          simp only [projectToBijoinDecompInterp, MSOFormula.realize_ex]
          constructor
          · rintro ⟨t, ht⟩; exact ht.1
          · intro h3; exact ⟨(nodeEquiv (xs 0).1.1, 0), h3, rfl, rfl⟩
        | isY1 =>
          simp only [projectToBijoinDecompInterp, MSOFormula.realize_ex]
          constructor
          · rintro ⟨t, ht⟩; exact ht.1
          · intro h4; exact ⟨(nodeEquiv (xs 0).1.1, 0), h4, rfl, rfl⟩
        | markerOf =>
          simp only [projectToBijoinDecompInterp, MSOFormula.realize_bigOr, List.mem_map,
            List.mem_finRange, true_and]
          constructor
          · rintro ⟨_, ⟨i, rfl⟩, hi⟩
            exact ⟨hi.1 ▸ Fin.succ_ne_zero i, hi.2.1, nodeEquiv.injective hi.2.2⟩
          · rintro ⟨hne0, h1, heq⟩
            obtain ⟨i, hi⟩ := fin5_eq_succ_of_ne_zero hne0
            exact ⟨.rel (.copy i.succ) ![0, 1], ⟨i, rfl⟩, hi, h1, congrArg nodeEquiv heq⟩
        | isNonemptyMarker =>
          have hvec : (fun i : Fin 1 ↦ toD4 (xs i)) = ![toD4 (xs 0)] := by
            funext i; fin_cases i; rfl
          refine (bj_realize_congr_vec (D₁.copy 4) _ hvec rfl).trans ?_
          simp only [projectToBijoinDecompInterp, MSOFormula.realize_bigOr, List.mem_map,
            List.mem_finRange, true_and]
          constructor
          · rintro ⟨_, ⟨i, rfl⟩, hi⟩
            rcases (realize_bjOnCopy1 D₁ i.succ (bjMarkerNonemptyFormula i) (toD4 (xs 0))).1 hi with
              ⟨hk, hne⟩
            exact ⟨hk ▸ Fin.succ_ne_zero i, hk ▸ (hnonemptyD i (xs 0).1.1).1 hne⟩
          · rintro ⟨hne0, hne⟩
            obtain ⟨i, hi⟩ := fin5_eq_succ_of_ne_zero hne0
            exact ⟨bjOnCopy1 i.succ (bjMarkerNonemptyFormula i), ⟨i, rfl⟩,
              (realize_bjOnCopy1 D₁ i.succ (bjMarkerNonemptyFormula i) (toD4 (xs 0))).2
                ⟨hi, (hnonemptyD i (xs 0).1.1).2 (hi ▸ hne)⟩⟩
        | bagAdj =>
          have hvec : (fun i : Fin 2 ↦ toD4 (xs i)) = ![toD4 (xs 0), toD4 (xs 1)] := by
            funext i; fin_cases i <;> rfl
          refine (bj_realize_congr_vec (D₁.copy 4) _ hvec rfl).trans ?_
          simp only [projectToBijoinDecompInterp, MSOFormula.realize_bigOr, List.mem_flatMap,
            List.mem_map, List.mem_finRange, true_and]
          constructor
          · rintro ⟨_, ⟨i, ⟨j, rfl⟩⟩, hij⟩
            rcases (realize_bjOnCopy2 D₁ i.succ j.succ (bjPairBagAdjFormula i j)
                (toD4 (xs 0)) (toD4 (xs 1))).1 hij with ⟨hk0, hk1, hpair⟩
            have h0 := (hpairBagD i j (xs 0).1.1 (xs 1).1.1).1 hpair
            have hx0 : (xs 0).1 = ((xs 0).1.1, i.succ) := Prod.ext rfl hk0
            have hx1 : (xs 1).1 = ((xs 1).1.1, j.succ) := Prod.ext rfl hk1
            change bijoinBagAdj G r lead (xs 0).1 (xs 1).1
            rw [hx0, hx1]; exact h0
          · intro hbag
            change bijoinBagAdj G r lead (xs 0).1 (xs 1).1 at hbag
            have hsame := (bijoinInSameBag_iff G r _ _).1 ((bijoinBagAdj_iff G r lead _ _).1 hbag).1
            have hk0_ne : (xs 0).1.2 ≠ 0 := by
              rcases hsame with ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ <;>
                rcases h1 with h | h <;> simp [h]
            have hk1_ne : (xs 1).1.2 ≠ 0 := by
              rcases hsame with ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ <;>
                rcases h2 with h | h <;> simp [h]
            obtain ⟨i, hi⟩ := fin5_eq_succ_of_ne_zero hk0_ne
            obtain ⟨j, hj⟩ := fin5_eq_succ_of_ne_zero hk1_ne
            have hx0 : (xs 0).1 = ((xs 0).1.1, i.succ) := Prod.ext rfl hi
            have hx1 : (xs 1).1 = ((xs 1).1.1, j.succ) := Prod.ext rfl hj
            rw [hx0, hx1] at hbag
            exact ⟨bjOnCopy2 i.succ j.succ (bjPairBagAdjFormula i j), ⟨i, ⟨j, rfl⟩⟩,
              (realize_bjOnCopy2 D₁ i.succ j.succ (bjPairBagAdjFormula i j)
                  (toD4 (xs 0)) (toD4 (xs 1))).2
                ⟨hi, hj, (hpairBagD i j (xs 0).1.1 (xs 1).1.1).2 hbag⟩⟩
      map_setPred := fun P _ ↦ nomatch P }⟩⟩

/-! ### Bundled Corollary `\label{cor:graphDecompositions}` (`main.tex:224-236`) -/

/-- **Corollary** (`\label{cor:graphDecompositions}`, `main.tex:224-236`):
There exist four counting-free non-deterministic `MSO`-transductions `τ₁, τ₂, τ₃, τ₄` such that:
1. On any finite nonempty directed (or undirected) graph `G`, `τ₁` outputs its modular
   decomposition `(T, F)`.
2. On any finite nonempty directed (or undirected) cograph `G`, `τ₂` outputs its cotree `(T, λ)`.
3. On any finite nonempty directed (or undirected) graph `G`, `τ₃` outputs a split decomposition
   `(T, F)` of `G`.
4. On any finite nonempty undirected graph `G`, `τ₄` outputs a bi-join decomposition `(T, F)` of
   `G`. -/
theorem cor_graphDecompositions :
    ∃ (τ₁ : MSOTransduction digraphVocab modDecompVocab)
      (τ₂ : MSOTransduction digraphVocab cotreeVocab)
      (τ₃ : MSOTransduction digraphVocab splitDecompVocab)
      (τ₄ : MSOTransduction digraphVocab bijoinDecompVocab),
      (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V),
        (∃ B, τ₁.Relates G.toExtStructure B) ∧
        (∀ B, τ₁.Relates G.toExtStructure B →
          Nonempty (ExtIso G.modularDecompStruct B))) ∧
      (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V),
        G.IsDirectedCograph →
        (∀ N : G.moduleSystem.strongLaminar.Node,
          G.moduleSystem.strongLaminar.laminarTree.IsInner N →
            G.IsParallelNode N ∨ G.IsSeriesNode N ∨ G.IsOrderNode N) ∧
        (∃ B, τ₂.Relates G.toExtStructure B) ∧
        (∀ B, τ₂.Relates G.toExtStructure B →
          Nonempty (ExtIso G.cotreeStruct B))) ∧
      (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V),
        (∃ B, τ₃.Relates G.toExtStructure B) ∧
        (∀ B, τ₃.Relates G.toExtStructure B →
          ∃ r : V, Nonempty (ExtIso (G.splitDecompStruct r) B))) ∧
      (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V),
        (∃ B, τ₄.Relates (simpleGraphExtStructure G) B) ∧
        (∀ B, τ₄.Relates (simpleGraphExtStructure G) B →
          ∃ (r : V) (lead : (bijoinLaminar G r).Node → V),
            (∀ N, lead N ∈ N.1) ∧
            (∀ u, lead ((bijoinLaminar G r).leafEmb u) = u) ∧
            Nonempty (ExtIso (bijoinDecompStruct G r lead) B))) :=
  ⟨modularDecompTransduction, cotreeTransduction, splitDecompTransduction, bijoinDecompTransduction,
    fun G ↦ cor_graphDecompositions_modular G,
    fun G hG ↦ cor_graphDecompositions_cotree G hG,
    fun G ↦ cor_graphDecompositions_split G,
    fun G ↦ cor_graphDecompositions_bijoin G⟩

end Papers.arxiv_2512_02617
