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

public import PaperLib.Logic.Modal.UltrafilterExtension
public import Papers.arxiv_2502_09451.ElementaryExtensions
public import Papers.arxiv_2502_09451.ElementaryPreservation

import Mathlib.Tactic.FinCases

/-!
# Decomposed Elementary Equivalence from Graph Equivalence (Section 2.5)

Formalization of the first-order definability bridge used in Theorem 2.12 (`thm:almost_modal`)
and Corollary 2.13 (`cor`) of Zalán Molnár, *"Notes on ultrafilter extensions of almost
bounded structures"* (`arXiv:2502.09451`):
- `decomposedToGraphTerm` and `decomposedToGraphBoundedFormula`: translation of formulas in the
  decomposed language `decomposedLang (infDegreeNodes R)` into `Language.graph` formulas with
  parameters for the finitely many infinite-degree vertices.
- `exists_decomposed_equiv_of_graph_equiv`: elementary equivalence of almost bounded graphs
  $\mathcal{A}_0 \equiv \mathcal{A}_1$ induces a bijection $e_\infty : R_{0,\infty} \simeq
  R_{1,\infty}$ such that $\mathcal{A}_0^\circ \equiv \mathcal{A}_1^\circ$.
-/


@[expose] public section

namespace Papers.arxiv_2502_09451

universe u v

open FirstOrder FirstOrder.Language SetRel

section DecomposedEquivBridge

/-- Translate a `(decomposedLang IInf)`-term (given `e₀ : IInf ≃ Fin n₀`) to a
`Language.graph`-term with free variables `Fin n₀ ⊕ Fin k`. -/
def decomposedToGraphTerm {IInf : Type u} {n₀ k : ℕ} (e₀ : IInf ≃ Fin n₀) :
    (decomposedLang IInf).Term (Empty ⊕ Fin k) → Language.graph.Term (Fin n₀ ⊕ Fin k)
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr j) => .var (Sum.inr j)
  | @Term.func _ _ 0 fn _ => .var (Sum.inl (e₀ fn))
  | @Term.func _ _ (_ + 1) fn _ => PEmpty.elim fn

/-- Embed a `(α ⊕ Fin k)`-indexed zero-bound formula as an `α`-indexed `k`-bound formula. -/
def embedSumBoundedFormula {L : Language} {α : Type*} {k : ℕ}
    (φ : L.BoundedFormula (α ⊕ Fin k) 0) : L.BoundedFormula α k :=
  BoundedFormula.relabel (id : α ⊕ Fin k → α ⊕ Fin k) φ

lemma realize_embedSumBoundedFormula {L : Language} {M : Type*} [L.Structure M]
    {α : Type*} {k : ℕ} (φ : L.BoundedFormula (α ⊕ Fin k) 0)
    (v : α → M) (xs : Fin k → M) :
    (embedSumBoundedFormula φ).Realize v xs ↔ φ.Realize (Sum.elim v xs) default := by
  rw [embedSumBoundedFormula, BoundedFormula.realize_relabel]
  refine ⟨fun h ↦ Eq.mp ?_ h, fun h ↦ Eq.mp ?_ h⟩
  · congr 1
    funext j; exact Fin.elim0 j
  · congr 1
    funext j; exact Fin.elim0 j

/-- Translate a `(decomposedLang IInf)`-bounded formula into `Language.graph.BoundedFormula`
by replacing `d_w` with variable `Sum.inl (e₀ w)` and interpreting `S_rel` and `P_rel` via the
first-order definition of `infDegreeNodes` using `ψ_inf := hasDistinctNeighborsFormula (2 * d + 1)`.
-/
noncomputable def decomposedToGraphBoundedFormula {IInf : Type u} {n₀ : ℕ} (e₀ : IInf ≃ Fin n₀)
    (d : ℕ) :
    ∀ {k : ℕ}, (decomposedLang IInf).BoundedFormula Empty k →
      Language.graph.BoundedFormula (Fin n₀) k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (decomposedToGraphTerm e₀ t₁) (decomposedToGraphTerm e₀ t₂)
  | _, @BoundedFormula.rel _ _ k 2 DecomposedRel.S_rel ts =>
    let t₁ := decomposedToGraphTerm e₀ (ts 0)
    let t₂ := decomposedToGraphTerm e₀ (ts 1)
    let ψ_inf := hasDistinctNeighborsFormula (2 * d + 1)
    let inf₁ := embedSumBoundedFormula (ψ_inf.subst (fun _ : Fin 1 ↦ t₁))
    let inf₂ := embedSumBoundedFormula (ψ_inf.subst (fun _ : Fin 1 ↦ t₂))
    (Language.adj.boundedFormula ![t₁, t₂]) ⊓ ∼inf₁ ⊓ ∼inf₂
  | _, @BoundedFormula.rel _ _ k 2 DecomposedRel.P_rel ts =>
    let t₁ := decomposedToGraphTerm e₀ (ts 0)
    let t₂ := decomposedToGraphTerm e₀ (ts 1)
    let ψ_inf := hasDistinctNeighborsFormula (2 * d + 1)
    let inf₁ := embedSumBoundedFormula (ψ_inf.subst (fun _ : Fin 1 ↦ t₁))
    let inf₂ := embedSumBoundedFormula (ψ_inf.subst (fun _ : Fin 1 ↦ t₂))
    (Language.adj.boundedFormula ![t₁, t₂]) ⊓ (inf₁ ⊔ inf₂)
  | _, @BoundedFormula.rel _ _ _ 0 r _ => PEmpty.elim r
  | _, @BoundedFormula.rel _ _ _ 1 r _ => PEmpty.elim r
  | _, @BoundedFormula.rel _ _ _ (_ + 3) r _ => PEmpty.elim r
  | _, .imp φ ψ =>
    .imp (decomposedToGraphBoundedFormula e₀ d φ) (decomposedToGraphBoundedFormula e₀ d ψ)
  | _, .all φ => .all (decomposedToGraphBoundedFormula e₀ d φ)

lemma realize_decomposedToGraphTerm {A : Type*} {IInf : Type u} {n₀ k : ℕ}
    (R : SetRel A A) (e₀ : IInf ≃ Fin n₀) (g : IInf → A) (xs : Fin k → A)
    (t : (decomposedLang IInf).Term (Empty ⊕ Fin k)) :
    @Term.realize Language.graph A R.toGraphStructure (Fin n₀ ⊕ Fin k)
        (Sum.elim (fun j ↦ g (e₀.symm j)) xs) (decomposedToGraphTerm e₀ t) =
      @Term.realize (decomposedLang IInf) A (mkDecomposedStructure (boundedPart R) (infEdges R) g)
        (Empty ⊕ Fin k) (Sum.elim Empty.elim xs) t := by
  cases t with
  | var x =>
    rcases x with e | j
    · exact Empty.elim e
    · rfl
  | @func l fn ts =>
    cases l with
    | zero =>
      let w : IInf := fn
      simp only [decomposedToGraphTerm, Term.realize_var, Term.realize_func]
      change g (e₀.symm (e₀ w)) = g w
      rw [e₀.symm_apply_apply]
    | succ _ => exact PEmpty.elim fn

lemma realize_decomposedToGraphBoundedFormula_iff {A : Type*} {IInf : Type u} {n₀ d : ℕ}
    {R : SetRel A A} (hR : IsAlmostBoundedWith R d) (e₀ : IInf ≃ Fin n₀) (g : IInf → A)
    {k : ℕ} (φ : (decomposedLang IInf).BoundedFormula Empty k) (xs : Fin k → A) :
    @BoundedFormula.Realize Language.graph A R.toGraphStructure (Fin n₀) k
        (decomposedToGraphBoundedFormula e₀ d φ) (fun j ↦ g (e₀.symm j)) xs ↔
      @BoundedFormula.Realize (decomposedLang IInf) A
        (mkDecomposedStructure (boundedPart R) (infEdges R) g) Empty k φ Empty.elim xs := by
  let _ : Language.graph.Structure A := R.toGraphStructure
  let _ : (decomposedLang IInf).Structure A := mkDecomposedStructure (boundedPart R) (infEdges R) g
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [decomposedToGraphBoundedFormula, BoundedFormula.Realize,
      realize_decomposedToGraphTerm]
  | @rel _ l r ts =>
    match l, r with
    | 2, DecomposedRel.S_rel =>
      simp only [decomposedToGraphBoundedFormula, BoundedFormula.realize_inf,
        BoundedFormula.realize_rel, realize_embedSumBoundedFormula, BoundedFormula.realize_subst,
        BoundedFormula.Realize, realize_decomposedToGraphTerm]
      have hadj : (Structure.RelMap adj fun i ↦
          Term.realize (Sum.elim (fun j ↦ g (e₀.symm j)) xs)
            (![decomposedToGraphTerm e₀ (ts 0), decomposedToGraphTerm e₀ (ts 1)] i)) ↔
          (Term.realize (Sum.elim Empty.elim xs) (ts 0),
            Term.realize (Sum.elim Empty.elim xs) (ts 1)) ∈ R := by
        change (Term.realize (Sum.elim (fun j ↦ g (e₀.symm j)) xs)
            (![decomposedToGraphTerm e₀ (ts 0), decomposedToGraphTerm e₀ (ts 1)] 0),
          Term.realize (Sum.elim (fun j ↦ g (e₀.symm j)) xs)
            (![decomposedToGraphTerm e₀ (ts 0), decomposedToGraphTerm e₀ (ts 1)] 1)) ∈ R ↔ _
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, realize_decomposedToGraphTerm]
      have hs0 : (fun _ : Fin 1 ↦ Term.realize (Sum.elim Empty.elim xs) (ts 0)) =
          ![Term.realize (Sum.elim Empty.elim xs) (ts 0)] := by ext j; fin_cases j; rfl
      have hs1 : (fun _ : Fin 1 ↦ Term.realize (Sum.elim Empty.elim xs) (ts 1)) =
          ![Term.realize (Sum.elim Empty.elim xs) (ts 1)] := by ext j; fin_cases j; rfl
      rw [hadj, hs0, hs1]
      have hinf0 : (hasDistinctNeighborsFormula (2 * d + 1)).Realize
          ![Term.realize (Sum.elim Empty.elim xs) (ts 0)] ↔
          Term.realize (Sum.elim Empty.elim xs) (ts 0) ∈ infDegreeNodes R :=
        (mem_infDegreeNodes_iff_realize hR _).symm
      have hinf1 : (hasDistinctNeighborsFormula (2 * d + 1)).Realize
          ![Term.realize (Sum.elim Empty.elim xs) (ts 1)] ↔
          Term.realize (Sum.elim Empty.elim xs) (ts 1) ∈ infDegreeNodes R :=
        (mem_infDegreeNodes_iff_realize hR _).symm
      change ((Term.realize (Sum.elim Empty.elim xs) (ts 0),
          Term.realize (Sum.elim Empty.elim xs) (ts 1)) ∈ R ∧
        ¬ (hasDistinctNeighborsFormula (2 * d + 1)).Realize
          ![Term.realize (Sum.elim Empty.elim xs) (ts 0)]) ∧
        ¬ (hasDistinctNeighborsFormula (2 * d + 1)).Realize
          ![Term.realize (Sum.elim Empty.elim xs) (ts 1)] ↔
        (Term.realize (Sum.elim Empty.elim xs) (ts 0),
          Term.realize (Sum.elim Empty.elim xs) (ts 1)) ∈ boundedPart R
      rw [hinf0, hinf1]
      simp only [boundedPart_def, Set.mem_sdiff, infEdges_def, Set.mem_ofPred_eq]
      tauto
    | 2, DecomposedRel.P_rel =>
      simp only [decomposedToGraphBoundedFormula, BoundedFormula.realize_inf,
        BoundedFormula.realize_sup, BoundedFormula.realize_rel, realize_embedSumBoundedFormula,
        BoundedFormula.realize_subst, BoundedFormula.Realize, realize_decomposedToGraphTerm]
      have hadj : (Structure.RelMap adj fun i ↦
          Term.realize (Sum.elim (fun j ↦ g (e₀.symm j)) xs)
            (![decomposedToGraphTerm e₀ (ts 0), decomposedToGraphTerm e₀ (ts 1)] i)) ↔
          (Term.realize (Sum.elim Empty.elim xs) (ts 0),
            Term.realize (Sum.elim Empty.elim xs) (ts 1)) ∈ R := by
        change (Term.realize (Sum.elim (fun j ↦ g (e₀.symm j)) xs)
            (![decomposedToGraphTerm e₀ (ts 0), decomposedToGraphTerm e₀ (ts 1)] 0),
          Term.realize (Sum.elim (fun j ↦ g (e₀.symm j)) xs)
            (![decomposedToGraphTerm e₀ (ts 0), decomposedToGraphTerm e₀ (ts 1)] 1)) ∈ R ↔ _
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, realize_decomposedToGraphTerm]
      have hs0 : (fun _ : Fin 1 ↦ Term.realize (Sum.elim Empty.elim xs) (ts 0)) =
          ![Term.realize (Sum.elim Empty.elim xs) (ts 0)] := by ext j; fin_cases j; rfl
      have hs1 : (fun _ : Fin 1 ↦ Term.realize (Sum.elim Empty.elim xs) (ts 1)) =
          ![Term.realize (Sum.elim Empty.elim xs) (ts 1)] := by ext j; fin_cases j; rfl
      rw [hadj, hs0, hs1]
      have hinf0 : (hasDistinctNeighborsFormula (2 * d + 1)).Realize
          ![Term.realize (Sum.elim Empty.elim xs) (ts 0)] ↔
          Term.realize (Sum.elim Empty.elim xs) (ts 0) ∈ infDegreeNodes R :=
        (mem_infDegreeNodes_iff_realize hR _).symm
      have hinf1 : (hasDistinctNeighborsFormula (2 * d + 1)).Realize
          ![Term.realize (Sum.elim Empty.elim xs) (ts 1)] ↔
          Term.realize (Sum.elim Empty.elim xs) (ts 1) ∈ infDegreeNodes R :=
        (mem_infDegreeNodes_iff_realize hR _).symm
      change (Term.realize (Sum.elim Empty.elim xs) (ts 0),
          Term.realize (Sum.elim Empty.elim xs) (ts 1)) ∈ R ∧
        ((hasDistinctNeighborsFormula (2 * d + 1)).Realize
          ![Term.realize (Sum.elim Empty.elim xs) (ts 0)] ∨
        (hasDistinctNeighborsFormula (2 * d + 1)).Realize
          ![Term.realize (Sum.elim Empty.elim xs) (ts 1)]) ↔
        (Term.realize (Sum.elim Empty.elim xs) (ts 0),
          Term.realize (Sum.elim Empty.elim xs) (ts 1)) ∈ infEdges R
      rw [hinf0, hinf1]
      simp only [infEdges_def, Set.mem_ofPred_eq]
    | 0, r => exact PEmpty.elim r
    | 1, r => exact PEmpty.elim r
    | _ + 3, r => exact PEmpty.elim r
  | imp φ ψ ihφ ihψ =>
    simp only [decomposedToGraphBoundedFormula, BoundedFormula.realize_imp, ihφ, ihψ]
  | all φ ih =>
    simp only [decomposedToGraphBoundedFormula, BoundedFormula.realize_all]
    refine forall_congr' fun a ↦ ?_
    have ih' := ih (Fin.snoc xs a)
    refine ⟨fun h ↦ ih'.mp (Eq.mp (by congr 1) h), fun h ↦ Eq.mp (by congr 1) (ih'.mpr h)⟩

/-- If two almost bounded graphs $\mathcal{A}_0$ and $\mathcal{A}_1$ are elementarily
equivalent, then there exists a bijection $e_\infty : R_{0,\infty} \simeq R_{1,\infty}$ such that
$\mathcal{A}_0^\circ \equiv \mathcal{A}_1^\circ$ (with constants reindexed by $e_\infty$). -/
theorem exists_decomposed_equiv_of_graph_equiv {A₀ : Type u} {A₁ : Type v}
    {R₀ : SetRel A₀ A₀} {R₁ : SetRel A₁ A₁} {d₀ d₁ : ℕ}
    (hR₀ : IsAlmostBoundedWith R₀ d₀) (hR₁ : IsAlmostBoundedWith R₁ d₁)
    [Finite (infDegreeNodes R₀)] [Finite (infDegreeNodes R₁)]
    (heq : @Language.ElementarilyEquivalent Language.graph A₀ A₁
      R₀.toGraphStructure R₁.toGraphStructure) :
    ∃ eInf : infDegreeNodes R₀ ≃ infDegreeNodes R₁,
      @Language.ElementarilyEquivalent (decomposedLang (infDegreeNodes R₀)) A₀ A₁
        (structCirc R₀) (reindexDecomposedStructure eInf (structCirc R₁)) := by
  classical
  let _ : Language.graph.Structure A₀ := R₀.toGraphStructure
  let _ : Language.graph.Structure A₁ := R₁.toGraphStructure
  let _ : Fintype (infDegreeNodes R₀) := Fintype.ofFinite _
  let _ : Fintype (infDegreeNodes R₁) := Fintype.ofFinite _
  let d := max d₀ d₁
  have hR₀' : IsAlmostBoundedWith R₀ d := hR₀.mono (le_max_left _ _)
  have hR₁' : IsAlmostBoundedWith R₁ d := hR₁.mono (le_max_right _ _)
  let ψ_inf : Language.graph.Formula (Fin 1) := hasDistinctNeighborsFormula (2 * d + 1)
  let exactInfSent (n : ℕ) : Language.graph.Sentence :=
    BoundedFormula.exs
      ((BoundedFormula.iInf fun p : Fin n × Fin n ↦
        if p.1 < p.2 then ∼(BoundedFormula.equal (Term.var (Sum.inr p.1)) (Term.var (Sum.inr p.2)))
        else ⊤) ⊓
       (BoundedFormula.iInf fun i : Fin n ↦
        BoundedFormula.relabel (fun _ : Fin 1 ↦ Sum.inr i) ψ_inf) ⊓
       BoundedFormula.all
        (BoundedFormula.imp
          (BoundedFormula.relabel (fun _ : Fin 1 ↦ Sum.inr (Fin.last n)) ψ_inf)
          (BoundedFormula.iSup fun i : Fin n ↦
            BoundedFormula.equal (Term.var (Sum.inr (Fin.last n)))
              (Term.var (Sum.inr i.castSucc)))))
  let n₀ := Fintype.card (infDegreeNodes R₀)
  let e₀ := Fintype.equivFin (infDegreeNodes R₀)
  have hsent₀ : @Sentence.Realize Language.graph A₀ R₀.toGraphStructure (exactInfSent n₀) := by
    refine BoundedFormula.realize_exs.mpr ⟨fun i ↦ (e₀.symm i).1,
      BoundedFormula.realize_inf.mpr ⟨BoundedFormula.realize_inf.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · refine BoundedFormula.realize_iInf.mpr fun p ↦ ?_
      split_ifs with hlt
      · simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr]
        exact fun heq' ↦ ne_of_lt hlt (e₀.symm.injective (Subtype.ext heq'))
      · exact BoundedFormula.realize_top.mpr trivial
    · refine BoundedFormula.realize_iInf.mpr fun i ↦ ?_
      rw [BoundedFormula.realize_relabel]
      have hi_real : BoundedFormula.Realize ψ_inf ![(e₀.symm i).1] default :=
        (mem_infDegreeNodes_iff_realize hR₀' (e₀.symm i).1).mp (e₀.symm i).2
      refine Eq.mp ?_ hi_real
      congr 1
      · funext j; fin_cases j; simp
      · funext (j : Fin 0); exact Fin.elim0 j
    · refine BoundedFormula.realize_all.mpr fun a ↦ BoundedFormula.realize_imp.mpr fun ha ↦ ?_
      rw [BoundedFormula.realize_relabel] at ha
      have ha' : BoundedFormula.Realize ψ_inf ![a] default := by
        refine Eq.mp ?_ ha
        congr 1
        · funext j; fin_cases j; simp
        · funext (j : Fin 0); exact Fin.elim0 j
      have ha_mem : a ∈ infDegreeNodes R₀ := (mem_infDegreeNodes_iff_realize hR₀' a).mpr ha'
      refine BoundedFormula.realize_iSup.mpr ⟨e₀ ⟨a, ha_mem⟩, ?_⟩
      simp [BoundedFormula.Realize]
  have hsent₁ : @Sentence.Realize Language.graph A₁ R₁.toGraphStructure (exactInfSent n₀) :=
    (Language.elementarilyEquivalent_iff.mp heq (exactInfSent n₀)).mp hsent₀
  obtain ⟨g₁, hg₁⟩ := BoundedFormula.realize_exs.mp hsent₁
  rcases BoundedFormula.realize_inf.mp hg₁ with ⟨hg₁_12, hg₁_all⟩
  rcases BoundedFormula.realize_inf.mp hg₁_12 with ⟨hg₁_inj, hg₁_inf⟩
  have hg₁_mem : ∀ i : Fin n₀, g₁ i ∈ infDegreeNodes R₁ := by
    intro i
    have hi := BoundedFormula.realize_iInf.mp hg₁_inf i
    rw [BoundedFormula.realize_relabel] at hi
    refine (mem_infDegreeNodes_iff_realize hR₁' (g₁ i)).mpr ?_
    change BoundedFormula.Realize ψ_inf ![g₁ i] default
    refine Eq.mp ?_ hi
    congr 1
    · funext j; fin_cases j; simp
    · funext (j : Fin 0); exact Fin.elim0 j
  have hg₁_inj' : Function.Injective g₁ := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h := BoundedFormula.realize_iInf.mp hg₁_inj (i, j)
      dsimp only at h
      rw [ite_eq_left (show i < j from hlt)] at h
      simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] at h
      exact h hij
    · have h := BoundedFormula.realize_iInf.mp hg₁_inj (j, i)
      dsimp only at h
      rw [ite_eq_left (show j < i from hgt)] at h
      simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] at h
      exact h hij.symm
  let g₁_sub : Fin n₀ → infDegreeNodes R₁ := fun i ↦ ⟨g₁ i, hg₁_mem i⟩
  have hg₁_sub_bij : Function.Bijective g₁_sub := by
    refine ⟨fun i j hij ↦ hg₁_inj' (congrArg Subtype.val hij), fun y₁ ↦ ?_⟩
    have hy₁_real : BoundedFormula.Realize ψ_inf ![y₁.1] default :=
      (mem_infDegreeNodes_iff_realize hR₁' y₁.1).mp y₁.2
    have hy₁_rel : (BoundedFormula.relabel (fun _ : Fin 1 ↦ Sum.inr (Fin.last n₀)) ψ_inf).Realize
        (default : Empty → A₁) (Fin.snoc g₁ y₁.1) := by
      rw [BoundedFormula.realize_relabel]
      refine Eq.mp ?_ hy₁_real
      congr 1
      · funext j; fin_cases j; simp
      · funext (j : Fin 0); exact Fin.elim0 j
    obtain ⟨i, hi⟩ := BoundedFormula.realize_iSup.mp
      (BoundedFormula.realize_imp.mp (BoundedFormula.realize_all.mp hg₁_all y₁.1) hy₁_rel)
    simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc] at hi
    exact ⟨i, Subtype.ext hi.symm⟩
  let Bij := infDegreeNodes R₀ ≃ infDegreeNodes R₁
  have hBij_nonempty : Nonempty Bij := ⟨e₀.trans (Equiv.ofBijective g₁_sub hg₁_sub_bij)⟩
  let _ : Fintype Bij := Fintype.ofFinite Bij
  let _ : (decomposedLang (infDegreeNodes R₀)).Structure A₀ := structCirc R₀
  by_contra hnot
  push Not at hnot
  have hex_sent : ∀ f : Bij, ∃ σ : (decomposedLang (infDegreeNodes R₀)).Sentence,
      @Sentence.Realize (decomposedLang (infDegreeNodes R₀)) A₀ (structCirc R₀) σ ∧
      ¬ @Sentence.Realize (decomposedLang (infDegreeNodes R₀)) A₁
        (reindexDecomposedStructure f (structCirc R₁)) σ := by
    intro f
    let _ : (decomposedLang (infDegreeNodes R₀)).Structure A₁ :=
      reindexDecomposedStructure f (structCirc R₁)
    by_contra hall
    push Not at hall
    apply hnot f
    refine Language.elementarilyEquivalent_iff.mpr fun σ ↦ ?_
    refine ⟨hall σ, fun h1 ↦ ?_⟩
    by_contra h0
    have hneg0 : @Sentence.Realize (decomposedLang (infDegreeNodes R₀)) A₀ (structCirc R₀) (∼σ) :=
      BoundedFormula.realize_not.mpr h0
    exact BoundedFormula.realize_not.mp (hall (∼σ) hneg0) h1
  choose σ hσ₀ hσ₁ using hex_sent
  let bigSigma : (decomposedLang (infDegreeNodes R₀)).Sentence := BoundedFormula.iInf σ
  let bigGraphSent : Language.graph.Sentence :=
    BoundedFormula.exs
      ((BoundedFormula.iInf fun p : Fin n₀ × Fin n₀ ↦
        if p.1 < p.2 then ∼(BoundedFormula.equal (Term.var (Sum.inr p.1)) (Term.var (Sum.inr p.2)))
        else ⊤) ⊓
       (BoundedFormula.iInf fun i : Fin n₀ ↦
        BoundedFormula.relabel (fun _ : Fin 1 ↦ Sum.inr i) ψ_inf) ⊓
       BoundedFormula.relabel Sum.inr (decomposedToGraphBoundedFormula e₀ d bigSigma))
  have hbig₀ : @Sentence.Realize Language.graph A₀ R₀.toGraphStructure bigGraphSent := by
    refine BoundedFormula.realize_exs.mpr ⟨fun i ↦ (e₀.symm i).1,
      BoundedFormula.realize_inf.mpr ⟨BoundedFormula.realize_inf.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · refine BoundedFormula.realize_iInf.mpr fun p ↦ ?_
      split_ifs with hlt
      · simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr]
        exact fun heq' ↦ ne_of_lt hlt (e₀.symm.injective (Subtype.ext heq'))
      · exact BoundedFormula.realize_top.mpr trivial
    · refine BoundedFormula.realize_iInf.mpr fun i ↦ ?_
      rw [BoundedFormula.realize_relabel]
      have hi_real : BoundedFormula.Realize ψ_inf ![(e₀.symm i).1] default :=
        (mem_infDegreeNodes_iff_realize hR₀' (e₀.symm i).1).mp (e₀.symm i).2
      refine Eq.mp ?_ hi_real
      congr 1
      · funext j; fin_cases j; simp
      · funext (j : Fin 0); exact Fin.elim0 j
    · rw [BoundedFormula.realize_relabel]
      have htrans := (realize_decomposedToGraphBoundedFormula_iff hR₀' e₀ (fun w ↦ w.1)
        bigSigma default).mpr (BoundedFormula.realize_iInf.mpr fun f ↦ by
          refine Eq.mp ?_ (hσ₀ f)
          change BoundedFormula.Realize (σ f) default default =
            BoundedFormula.Realize (σ f) Empty.elim default
          congr 1; funext x; exact Empty.elim x)
      refine Eq.mp ?_ htrans
      congr 1
      funext (j : Fin 0); exact Fin.elim0 j
  have hbig₁ : @Sentence.Realize Language.graph A₁ R₁.toGraphStructure bigGraphSent :=
    (Language.elementarilyEquivalent_iff.mp heq bigGraphSent).mp hbig₀
  obtain ⟨ys, hys⟩ := BoundedFormula.realize_exs.mp hbig₁
  rcases BoundedFormula.realize_inf.mp hys with ⟨hys_12, hys_sig⟩
  rcases BoundedFormula.realize_inf.mp hys_12 with ⟨hys_inj, hys_inf⟩
  have hys_mem : ∀ i : Fin n₀, ys i ∈ infDegreeNodes R₁ := by
    intro i
    have hi := BoundedFormula.realize_iInf.mp hys_inf i
    rw [BoundedFormula.realize_relabel] at hi
    refine (mem_infDegreeNodes_iff_realize hR₁' (ys i)).mpr ?_
    change BoundedFormula.Realize ψ_inf ![ys i] default
    refine Eq.mp ?_ hi
    congr 1
    · funext j; fin_cases j; simp
    · funext (j : Fin 0); exact Fin.elim0 j
  have hys_inj' : Function.Injective ys := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h := BoundedFormula.realize_iInf.mp hys_inj (i, j)
      dsimp only at h
      rw [ite_eq_left (show i < j from hlt)] at h
      simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] at h
      exact h hij
    · have h := BoundedFormula.realize_iInf.mp hys_inj (j, i)
      dsimp only at h
      rw [ite_eq_left (show j < i from hgt)] at h
      simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] at h
      exact h hij.symm
  let ys_sub : Fin n₀ → infDegreeNodes R₁ := fun i ↦ ⟨ys i, hys_mem i⟩
  have hcard_eq : Fintype.card (Fin n₀) = Fintype.card (infDegreeNodes R₁) :=
    Fintype.card_of_bijective (α := Fin n₀) (β := infDegreeNodes R₁) hg₁_sub_bij
  have hys_bij : Function.Bijective ys_sub :=
    (Fintype.bijective_iff_injective_and_card ys_sub).mpr
      ⟨fun i j hij ↦ hys_inj' (congrArg Subtype.val hij), hcard_eq⟩
  let f_found : Bij := e₀.trans (Equiv.ofBijective ys_sub hys_bij)
  rw [BoundedFormula.realize_relabel] at hys_sig
  have htrans₁ : @BoundedFormula.Realize Language.graph A₁ R₁.toGraphStructure (Fin n₀) 0
      (decomposedToGraphBoundedFormula e₀ d bigSigma)
      (fun j ↦ (f_found (e₀.symm j)).1) default := by
    refine Eq.mp ?_ hys_sig
    congr 1
    · funext (j : Fin n₀)
      change ys j = ((Equiv.ofBijective ys_sub hys_bij) (e₀ (e₀.symm j))).1
      rw [e₀.apply_symm_apply]
      rfl
    · funext (j : Fin 0); exact Fin.elim0 j
  have hcirc₁ := (realize_decomposedToGraphBoundedFormula_iff hR₁' e₀
    (fun w ↦ (f_found w).1) bigSigma default).mp htrans₁
  have hreidx_eq : mkDecomposedStructure (boundedPart R₁) (infEdges R₁) (fun w ↦ (f_found w).1) =
      reindexDecomposedStructure f_found (structCirc R₁) := by
    refine Structure.ext ?_ ?_
    · funext n fn x
      cases n with
      | zero => rfl
      | succ _ => exact PEmpty.elim fn
    · funext n r x
      cases n with
      | zero => exact PEmpty.elim r
      | succ m =>
        cases m with
        | zero => exact PEmpty.elim r
        | succ l =>
          cases l with
          | zero => cases r <;> rfl
          | succ _ => exact PEmpty.elim r
  rw [hreidx_eq] at hcirc₁
  let _ : (decomposedLang (infDegreeNodes R₀)).Structure A₁ :=
    reindexDecomposedStructure f_found (structCirc R₁)
  refine hσ₁ f_found (Eq.mp ?_ (BoundedFormula.realize_iInf.mp hcirc₁ f_found))
  change BoundedFormula.Realize (σ f_found) Empty.elim default =
    BoundedFormula.Realize (σ f_found) default default
  congr 1; funext x; exact Empty.elim x

/-- Given a decreasing sequence `B : ℕ → Set A` of infinite sets, there exists a nonprincipal
ultrafilter `v : Ultrafilter A` containing `B n` for every `n : ℕ`. -/
lemma exists_nonprincipal_ultrafilter_of_antitone_infinite {A : Type*} (B : ℕ → Set A)
    (hB_anti : Antitone B) (hB_inf : ∀ n : ℕ, (B n).Infinite) :
    ∃ v : Ultrafilter A, (∀ a : A, v ≠ pure a) ∧ ∀ n : ℕ, B n ∈ v := by
  classical
  let fam : Set (Set A) := Set.range B ∪ {S : Set A | ∃ F : Set A, F.Finite ∧ S = Fᶜ}
  have hgen_ne : (Filter.generate fam).NeBot := by
    refine Filter.generate_neBot_iff.mpr fun G hG_sub hG_fin ↦ ?_
    let G_B : Set (Set A) := G ∩ Set.range B
    have _ : Fintype G_B := (hG_fin.inter_of_left _).fintype
    let idxOf (S : G_B) : ℕ := Classical.choose S.2.2
    let N_max : ℕ := Finset.univ.sup idxOf
    let F_union : Set A := ⋃₀ {F : Set A | F.Finite ∧ Fᶜ ∈ G}
    have hF_fin : F_union.Finite := by
      refine Set.Finite.sUnion ?_ (fun F hF ↦ hF.1)
      refine (hG_fin.preimage (f := fun F : Set A ↦ Fᶜ)
        (fun _ _ _ _ h ↦ compl_injective h)).subset fun F hF ↦ hF.2
    obtain ⟨z, hz_B, hz_not_F⟩ := ((hB_inf N_max).sdiff hF_fin).nonempty
    refine ⟨z, Set.mem_sInter.mpr fun S hS ↦ ?_⟩
    rcases hG_sub hS with hS_B | ⟨F, hF_fin', rfl⟩
    · have hle : idxOf ⟨S, hS, hS_B⟩ ≤ N_max := Finset.le_sup (Finset.mem_univ _)
      rw [← Classical.choose_spec hS_B]
      exact hB_anti hle hz_B
    · exact fun hzF ↦ hz_not_F (Set.mem_sUnion.mpr ⟨F, ⟨hF_fin', hS⟩, hzF⟩)
  let _ : (Filter.generate fam).NeBot := hgen_ne
  let v : Ultrafilter A := Ultrafilter.of (Filter.generate fam)
  have hv_fam : ∀ S ∈ fam, S ∈ v := fun S hS ↦
    Ultrafilter.of_le (Filter.generate fam) (Filter.mem_generate_of_mem hS)
  refine ⟨v, fun a heq ↦ ?_, fun n ↦ hv_fam (B n) (Set.mem_union_left _ ⟨n, rfl⟩)⟩
  have hcompl : ({a} : Set A)ᶜ ∈ v :=
    hv_fam ({a}ᶜ) (Set.mem_union_right _ ⟨{a}, Set.finite_singleton a, rfl⟩)
  exact Ultrafilter.compl_notMem_iff.mpr (heq ▸ Ultrafilter.mem_pure.mpr rfl) hcompl

end DecomposedEquivBridge

end Papers.arxiv_2502_09451
