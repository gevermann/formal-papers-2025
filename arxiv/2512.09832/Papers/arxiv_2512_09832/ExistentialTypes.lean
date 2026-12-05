/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work):
  Title: Dichotomy results for classes of countable graphs
  Author(s): Vittorio Cipriani, Ekaterina Fokina, Matthew Harrison-Trainor, Liling Ko,
    Dino Rossegger
  Source: https://arxiv.org/abs/2512.09832 (arXiv:2512.09832v2)
  Copyright (c) 2026 Vittorio Cipriani, Ekaterina Fokina, Matthew Harrison-Trainor, Liling Ko,
    Dino Rossegger (retained under CC BY 4.0)
  Source License: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
  Legal Code: https://creativecommons.org/licenses/by/4.0/legalcode
  Warranty Disclaimer: Provided as-is without warranties of any kind (CC BY 4.0 Section 5).
  Modifications: Adapted into a Lean 4 formalization; no endorsement by the authors is implied.
-/

public import Mathlib.Computability.RE
public import Mathlib.ModelTheory.Complexity
public import Papers.arxiv_2512_09832.GraphFormulaCode
public import Papers.arxiv_2512_09832.KruskalCograph
public import Papers.arxiv_2512_09832.Preliminaries
public import TauCeti.ModelTheory.Counting.EquivalenceRelation
public import TauCeti.ModelTheory.Encoding.BoundedFormula

/-!
# Existential Types, Well-Quasi-Orders, and `Σ`-Smallness

This module formalizes the core definitions and model-theoretic dichotomy machinery of Section 3 of
Cipriani–Fokina–Harrison-Trainor–Ko–Rossegger:
- **Definition 3.1**: The computable embeddability condition (`HasCEC`, `ClassHasCEC`).
- **Definition 3.2**: `Σ`-smallness (`IsSigmaSmall`) and `ClassHasCEC → IsSigmaSmall`.
- **Theorem 3.4** (`theorem:wqocondition`): If the finite extensions of every finite substructure
  in a class `K` are well-quasi-ordered, then every `Σ₁^{inf}` formula is equivalent over `K` to a
  finitary existential formula (`sigma1Inf_equiv_finitaryExistential_of_wqo`) and `K` is `Σ`-small
  (`isSigmaSmall_of_wqo`).
- **Theorem 3.5** (`theorem:p4freesigmasmall`): Finite extensions of `Free(P₄)` are
  well-quasi-ordered (`wellQuasiOrdered_finExt_free_pathGraph_four`), so `Free(P₄)` is `Σ`-small
  (`isSigmaSmall_free_pathGraph_four`).
- **Proposition 3.7** (`proposition:sigma2small`): Neither `Free(P₃)` nor `Free(P₄)` is
  `Σ₂^{inf}`-small (`not_isSigma2InfSmall_free_pathGraph_three`,
  `not_isSigma2InfSmall_free_pathGraph_four`).
-/

public section

open FirstOrder FirstOrder.Language SimpleGraph Set
open TauCeti TauCeti.RelationalConfiguration

namespace Papers.arxiv_2512_09832

/-! ### 1. Existential types, c.e.c., and `Σ`-smallness (Defs 3.1–3.2) -/

section BasicDefs

/-- The existential type of a `k`-tuple `a` in an `L`-structure `M`. -/
@[expose] def existentialType {L : Language} {M : Type*} [L.Structure M] {k : ℕ} (a : Fin k → M) :
    Set (L.Formula (Fin k)) :=
  {φ | φ.IsExistential ∧ φ.Realize a}

/-- **Definition 3.1** (structure level): `M` satisfies the *computable embeddability condition*
(c.e.c.) if for every `k` and every tuple `a : Fin k → M`, the set of Gödel codes of existential
formulas in `existentialType a` is computable. -/
@[expose] def HasCEC {L : Language}
    [Encodable (Σ n, L.Functions n)] [Encodable (Σ n, L.Relations n)]
    (M : Type*) [L.Structure M] : Prop :=
  ∀ (k : ℕ) (a : Fin k → M),
    ComputablePred fun c : ℕ =>
      ∃ φ : L.Formula (Fin k), φ.code = c ∧ φ ∈ existentialType (M := M) a

/-- **Definition 3.1** (class level): a class `K` of countable `L`-structures satisfies the c.e.c.
if every member of `K` satisfies `HasCEC`. -/
@[expose] def ClassHasCEC {L : Language} [L.IsRelational]
    [Encodable (Σ n, L.Functions n)] [Encodable (Σ n, L.Relations n)]
    (K : Set (RelationalConfiguration L ℕ)) : Prop :=
  ∀ c ∈ K, @HasCEC L _ _ ℕ c.toStructure

/-- **Definition 3.2**: a class `K` of countable `L`-structures is `Σ`-small if for every `k`,
there are at most countably many existential `k`-types realized in `K`. -/
@[expose] def IsSigmaSmall {L : Language} [L.IsRelational]
    (K : Set (RelationalConfiguration L ℕ)) : Prop :=
  ∀ k : ℕ, Set.Countable {S : Set (L.Formula (Fin k)) |
    ∃ c ∈ K, ∃ a : Fin k → ℕ, @existentialType L ℕ c.toStructure k a = S}

theorem classHasCEC_mono {L : Language} [L.IsRelational] [Encodable (Σ n, L.Functions n)]
    [Encodable (Σ n, L.Relations n)] {K₁ K₂ : Set (RelationalConfiguration L ℕ)}
    (hsub : K₁ ⊆ K₂) (h : ClassHasCEC K₂) : ClassHasCEC K₁ :=
  fun c hc => h c (hsub hc)

theorem isSigmaSmall_mono {L : Language} [L.IsRelational]
    {K₁ K₂ : Set (RelationalConfiguration L ℕ)}
    (hsub : K₁ ⊆ K₂) (h : IsSigmaSmall K₂) : IsSigmaSmall K₁ :=
  fun k => (h k).mono fun _ hp => by rcases hp with ⟨c, hc, a, rfl⟩; exact ⟨c, hsub hc, a, rfl⟩

/-- Every class satisfying the computable embeddability condition is `Σ`-small. -/
theorem isSigmaSmall_of_classHasCEC {L : Language} [L.IsRelational]
    [Encodable (Σ n, L.Functions n)] [Encodable (Σ n, L.Relations n)]
    {K : Set (RelationalConfiguration L ℕ)}
    (hcec : ClassHasCEC K) : IsSigmaSmall K := by
  classical
  intro k
  let S := {p : Set (L.Formula (Fin k)) |
    ∃ c ∈ K, ∃ a : Fin k → ℕ, @existentialType L ℕ c.toStructure k a = p}
  have hcode' : ∀ s : S, ∃ code : Nat.Partrec.Code,
      ∀ n : ℕ, code.eval n =
        Part.some (if ∃ φ : L.Formula (Fin k), φ.code = n ∧ φ ∈ s.1 then 1 else 0) := by
    rintro ⟨p, c, hc, a, rfl⟩
    have hcomp := hcec c hc k a
    rw [ComputablePred.computable_iff] at hcomp
    obtain ⟨f, hf, hfeq⟩ := hcomp
    have hnat : Computable (fun n : ℕ => if f n = true then (1 : ℕ) else 0) := by
      have hc0 : Computable (fun n : ℕ => bif f n then (1 : ℕ) else 0) :=
        Computable.cond hf (Computable.const 1) (Computable.const 0)
      convert hc0 using 1
      funext n
      cases f n <;> rfl
    obtain ⟨code, hcode_eq⟩ := Nat.Partrec.Code.exists_code.mp hnat
    refine ⟨code, fun n => ?_⟩
    have hev : code.eval n = Part.some (if f n = true then 1 else 0) := by
      simpa using congrFun hcode_eq n
    rw [hev]
    congr 1
    have hiff : (∃ φ : L.Formula (Fin k), φ.code = n ∧
        φ ∈ @existentialType L ℕ c.toStructure k a) ↔ f n = true := by
      have := congrFun hfeq n
      simpa using this
    by_cases h : f n = true
    · simp [h, hiff.mpr h]
    · have h' : ¬ ∃ φ : L.Formula (Fin k), φ.code = n ∧
          φ ∈ @existentialType L ℕ c.toStructure k a := mt hiff.mp h
      simp [h, h']
  choose toCode htoCode using hcode'
  have hinj : Function.Injective toCode := by
    rintro ⟨p₁, hs₁⟩ ⟨p₂, hs₂⟩ hcodeEq
    apply Subtype.ext
    ext φ
    have h1 := htoCode ⟨p₁, hs₁⟩ φ.code
    have h2 := htoCode ⟨p₂, hs₂⟩ φ.code
    rw [hcodeEq] at h1
    have hsome := Part.some_injective (h1.symm.trans h2)
    have hiff1 : (∃ ψ : L.Formula (Fin k), ψ.code = φ.code ∧ ψ ∈ p₁) ↔ φ ∈ p₁ :=
      ⟨fun ⟨ψ, hψ, hmem⟩ => BoundedFormula.code_injective hψ ▸ hmem, fun h => ⟨φ, rfl, h⟩⟩
    have hiff2 : (∃ ψ : L.Formula (Fin k), ψ.code = φ.code ∧ ψ ∈ p₂) ↔ φ ∈ p₂ :=
      ⟨fun ⟨ψ, hψ, hmem⟩ => BoundedFormula.code_injective hψ ▸ hmem, fun h => ⟨φ, rfl, h⟩⟩
    simp only [hiff1, hiff2] at hsome
    by_cases h1m : φ ∈ p₁ <;> by_cases h2m : φ ∈ p₂
    · exact iff_of_true h1m h2m
    · exfalso; simp [h1m, h2m] at hsome
    · exfalso; simp [h1m, h2m] at hsome
    · exact iff_of_false h1m h2m
  have : Countable S := Function.Injective.countable hinj
  exact Set.countable_coe_iff.mp this

end BasicDefs

/-! ### 2. Finite extensions, finite bases, and Theorem 3.4 (`theorem:wqocondition`) -/

section WQOCondition

/-- Finite basis property of a well-quasi-order: every upward-closed subset `U` is generated by a
finite list of elements of `U`. -/
theorem exists_finBasis_of_wqo {α : Type*} {r : α → α → Prop} (hr : WellQuasiOrdered r)
    {U : Set α} (hup : ∀ {x y}, x ∈ U → r x y → y ∈ U) :
    ∃ l : List α, (∀ b ∈ l, b ∈ U) ∧ ∀ x, x ∈ U ↔ ∃ b ∈ l, r b x := by
  classical
  by_contra hno
  have hstep : ∀ l : List α, (∀ b ∈ l, b ∈ U) → ∃ x ∈ U, ∀ b ∈ l, ¬ r b x := by
    intro l hl
    by_contra hall
    push Not at hall
    apply hno
    refine ⟨l, hl, fun x => ⟨fun hx => hall x hx, fun ⟨b, hb, hbx⟩ => hup (hl b hb) hbx⟩⟩
  let next : {l : List α // ∀ b ∈ l, b ∈ U} → {l : List α // ∀ b ∈ l, b ∈ U} := fun s =>
    let hx := hstep s.1 s.2
    ⟨Classical.choose hx :: s.1, fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact (Classical.choose_spec hx).1
      · exact s.2 b hmem⟩
  let seq : ℕ → {l : List α // ∀ b ∈ l, b ∈ U} :=
    fun n => Nat.rec ⟨[], by simp⟩ (fun _ s => next s) n
  let f : ℕ → α := fun n => Classical.choose (hstep (seq n).1 (seq n).2)
  have hmem_seq : ∀ i j, i < j → f i ∈ (seq j).1 := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      have heq : (seq (j + 1)).1 = f j :: (seq j).1 := rfl
      rw [heq]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact List.mem_cons_of_mem _ (ih hlt)
      · exact List.mem_cons_self ..
  obtain ⟨i, j, hij, hrij⟩ := hr f
  have hfi : f i ∈ (seq j).1 := hmem_seq i j hij
  exact (Classical.choose_spec (hstep (seq j).1 (seq j).2)).2 (f i) hfi hrij

/-- A finite `L`-structure on `Fin n` (with carrier `Fin n`). -/
structure FinStruct (L : Language) where
  /-- Cardinality of the finite domain `Fin size`. -/
  size : ℕ
  /-- The `L`-structure on `Fin size`. -/
  str : L.Structure (Fin size)

attribute [instance] FinStruct.str

/-- A finite extension of a finite `L`-structure `A` (on `Fin m`) inside a class `K` of countable
`L`-structures: a finite `L`-structure `B` together with an `L`-embedding `ι : A ↪[L] B` such that
`B` embeds into some structure in `K`. -/
structure FinExt (L : Language) [L.IsRelational] (K : Set (RelationalConfiguration L ℕ))
    (A : FinStruct L) where
  /-- Underlying finite `L`-structure `B`. -/
  base : FinStruct L
  /-- The `L`-embedding from `A` into `base`. -/
  emb : @FirstOrder.Language.Embedding L (Fin A.size) (Fin base.size) A.str base.str
  /-- Witness that `base` embeds into some structure in `K`. -/
  mem_class : ∃ c ∈ K,
    Nonempty (@FirstOrder.Language.Embedding L (Fin base.size) ℕ base.str c.toStructure)

/-- An `A`-fixing `L`-embedding between two finite extensions of `A`. -/
@[expose] def FinExt.Emb {L : Language} [L.IsRelational] {K : Set (RelationalConfiguration L ℕ)}
    {A : FinStruct L} (B₁ B₂ : FinExt L K A) : Prop :=
  ∃ f : @FirstOrder.Language.Embedding L (Fin B₁.base.size) (Fin B₂.base.size)
    B₁.base.str B₂.base.str, ∀ x : Fin A.size, f (B₁.emb x) = B₂.emb x

theorem finExt_emb_refl {L : Language} [L.IsRelational] {K : Set (RelationalConfiguration L ℕ)}
    {A : FinStruct L} (B : FinExt L K A) : FinExt.Emb B B :=
  ⟨FirstOrder.Language.Embedding.refl L (Fin B.base.size), fun _ => rfl⟩

theorem finExt_emb_trans {L : Language} [L.IsRelational] {K : Set (RelationalConfiguration L ℕ)}
    {A : FinStruct L} {B₁ B₂ B₃ : FinExt L K A}
    (h₁ : FinExt.Emb B₁ B₂) (h₂ : FinExt.Emb B₂ B₃) :
    FinExt.Emb B₁ B₃ := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨g.comp f, fun x => by change g (f (B₁.emb x)) = B₃.emb x; rw [hf x, hg x]⟩

/-- A finite structure `A` embeds into some member of `K`. -/
@[expose] def IsFinSubstructOf {L : Language} [L.IsRelational]
    (K : Set (RelationalConfiguration L ℕ)) (A : FinStruct L) : Prop :=
  ∃ c ∈ K, Nonempty (@FirstOrder.Language.Embedding L (Fin A.size) ℕ A.str c.toStructure)

/-- A `Σ₁^{inf}` formula in `k` free variables is a countable disjunction of finitary existential
formulas `⋁_{i : ℕ} φ i`. -/
structure Sigma1InfFormula (L : Language) (k : ℕ) where
  /-- The `i`-th finitary existential disjunct. -/
  disjunct : ℕ → L.Formula (Fin k)
  /-- Proof that every disjunct is existential. -/
  isExistential : ∀ i, (disjunct i).IsExistential

/-- Realization of a `Σ₁^{inf}` formula in a structure `M`. -/
def Sigma1InfFormula.Realize {L : Language} {k : ℕ} (Φ : Sigma1InfFormula L k)
    {M : Type*} [L.Structure M] (a : Fin k → M) : Prop :=
  ∃ i : ℕ, (Φ.disjunct i).Realize a

/-- Finite conjunction of a list of bounded formulas. -/
def listInfFormula {L : Language} {α : Type*} {n : ℕ} :
    List (L.BoundedFormula α n) → L.BoundedFormula α n
  | [] => ⊤
  | φ :: rest => φ ⊓ listInfFormula rest

theorem listInfFormula_isQF {L : Language} {α : Type*} {n : ℕ}
    {l : List (L.BoundedFormula α n)} (hl : ∀ φ ∈ l, φ.IsQF) :
    (listInfFormula l).IsQF := by
  induction l with
  | nil => exact BoundedFormula.IsQF.falsum.imp BoundedFormula.IsQF.falsum
  | cons φ rest ih =>
    exact (hl φ (List.mem_cons_self ..)).inf
      (ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ))

theorem listInfFormula_realize {L : Language} {α : Type*} {n : ℕ}
    {M : Type*} [L.Structure M] {v : α → M} {xs : Fin n → M}
    (l : List (L.BoundedFormula α n)) :
    (listInfFormula l).Realize v xs ↔ ∀ φ ∈ l, φ.Realize v xs := by
  induction l with
  | nil => simp [listInfFormula]
  | cons φ rest ih => simp [listInfFormula, ih]

/-- Finite disjunction of a list of bounded formulas. -/
def listSupFormula {L : Language} {α : Type*} {n : ℕ} :
    List (L.BoundedFormula α n) → L.BoundedFormula α n
  | [] => ⊥
  | φ :: rest => φ ⊔ listSupFormula rest

theorem listSupFormula_isQF {L : Language} {α : Type*} {n : ℕ}
    {l : List (L.BoundedFormula α n)} (hl : ∀ φ ∈ l, φ.IsQF) :
    (listSupFormula l).IsQF := by
  induction l with
  | nil => exact BoundedFormula.IsQF.falsum
  | cons φ rest ih =>
    exact (hl φ (List.mem_cons_self ..)).sup
      (ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ))

theorem listSupFormula_realize {L : Language} {α : Type*} {n : ℕ}
    {M : Type*} [L.Structure M] {v : α → M} {xs : Fin n → M}
    (l : List (L.BoundedFormula α n)) :
    (listSupFormula l).Realize v xs ↔ ∃ φ ∈ l, φ.Realize v xs := by
  induction l with
  | nil => simp [listSupFormula]
  | cons φ rest ih => simp [listSupFormula, ih]

/-- Existential closure `∃ y₀ ... ∃ y_{m-1} ψ` of a bounded formula. -/
def exsFormula {L : Language} {α : Type*} :
    ∀ {m : ℕ}, L.BoundedFormula α m → L.Formula α
  | 0, φ => φ
  | _ + 1, φ => exsFormula φ.ex

theorem exsFormula_isExistential {L : Language} {α : Type*} :
    ∀ {m : ℕ} {φ : L.BoundedFormula α m}, φ.IsExistential → (exsFormula φ).IsExistential
  | 0, _, h => h
  | m + 1, φ, h => exsFormula_isExistential (m := m) (φ := φ.ex) h.ex

theorem exsFormula_realize {L : Language} {α : Type*} {M : Type*} [L.Structure M] {v : α → M} :
    ∀ {m : ℕ} (φ : L.BoundedFormula α m),
      (exsFormula φ).Realize v ↔ ∃ xs : Fin m → M, φ.Realize v xs
  | 0, φ => by
    constructor
    · intro h; exact ⟨default, h⟩
    · rintro ⟨xs, h⟩; rwa [Subsingleton.elim xs default] at h
  | m + 1, φ => by
    rw [exsFormula, exsFormula_realize]
    constructor
    · rintro ⟨xs, hx⟩
      rw [BoundedFormula.realize_ex] at hx
      obtain ⟨x, hx⟩ := hx
      exact ⟨Fin.snoc xs x, hx⟩
    · rintro ⟨xs, hx⟩
      refine ⟨Fin.init xs, ?_⟩
      rw [BoundedFormula.realize_ex]
      refine ⟨xs (Fin.last m), ?_⟩
      rwa [Fin.snoc_init_self]

/-- A relational structure `M` induces a canonical finite `L`-structure on `Fin m` via any
map `e : Fin m → M`. -/
def inducedFinStruct {L : Language} [∀ n, IsEmpty (L.Functions n)]
    {M : Type*} [L.Structure M] {m : ℕ} (e : Fin m → M) : FinStruct L where
  size := m
  str :=
    { funMap := fun fn => (‹∀ n, IsEmpty (L.Functions n)› _).elim fn
      RelMap := fun R t => Structure.RelMap R (e ∘ t) }

/-- Every tuple `a : Fin k → M` in a relational structure factors through a canonical finite
substructure `A` on `Fin m` (`m ≤ k`) with a surjective map `p : Fin k → Fin m` and an
`L`-embedding `ι : A ↪[L] M` such that `ι (p j) = a j`. -/
theorem exists_factor_finStruct {L : Language} [∀ n, IsEmpty (L.Functions n)]
    {M : Type*} [L.Structure M] {k : ℕ} (a : Fin k → M) :
    ∃ (A : FinStruct L) (p : Fin k → Fin A.size)
      (ι : @FirstOrder.Language.Embedding L (Fin A.size) M A.str _),
      A.size ≤ k ∧ Function.Surjective p ∧ ∀ j, ι (p j) = a j := by
  classical
  let img : Finset M := Finset.univ.image a
  let eImg : Fin img.card ≃ img := (Fintype.equivFinOfCardEq (Fintype.card_coe img)).symm
  let ιFun : Fin img.card → M := fun i => (eImg i).1
  have hιInj : Function.Injective ιFun := fun i j hij => eImg.injective (Subtype.ext hij)
  let A : FinStruct L := inducedFinStruct ιFun
  let p : Fin k → Fin img.card := fun j =>
    eImg.symm ⟨a j, Finset.mem_image_of_mem a (Finset.mem_univ j)⟩
  let ι : @FirstOrder.Language.Embedding L (Fin A.size) M A.str _ :=
    { toFun := ιFun
      inj' := hιInj
      map_fun' := fun fn => (‹∀ n, IsEmpty (L.Functions n)› _).elim fn
      map_rel' := fun _ _ => Iff.rfl }
  refine ⟨A, p, ι, ?_, ?_, ?_⟩
  · simpa [A, inducedFinStruct] using Finset.card_image_le (f := a) (s := Finset.univ)
  · intro i
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (eImg i).2
    refine ⟨j, ?_⟩
    simp only [p]
    apply eImg.injective
    apply Subtype.ext
    simp [hj]
  · intro j
    change ιFun (p j) = a j
    simp [ιFun, p]

/-- Every realized finitary existential formula `φ` in a relational structure `M` is already
witnessed inside a finite substructure `B` of `M` extending any given finite substructure `A`
containing the parameters. -/
theorem exists_finStruct_realize_of_isExistential {L : Language} [∀ n, IsEmpty (L.Functions n)]
    {M : Type*} [L.Structure M] {k : ℕ} :
    ∀ {n : ℕ} {φ : L.BoundedFormula (Fin k) n}, φ.IsExistential →
      ∀ (a : Fin k → M) (xs : Fin n → M), φ.Realize a xs →
      ∀ (A : FinStruct L) (p : Fin k → Fin A.size)
        (ιA : @FirstOrder.Language.Embedding L (Fin A.size) M A.str _),
        (∀ j, ιA (p j) = a j) →
        ∃ (B : FinStruct L)
          (eAB : @FirstOrder.Language.Embedding L (Fin A.size) (Fin B.size) A.str B.str)
          (q : Fin n → Fin B.size)
          (ιB : @FirstOrder.Language.Embedding L (Fin B.size) M B.str _),
          (∀ x, ιB (eAB x) = ιA x) ∧ (∀ i, ιB (q i) = xs i) ∧
          @BoundedFormula.Realize L (Fin B.size) B.str (Fin k) n φ (eAB ∘ p) q := by
  intro n φ h
  induction h with
  | @of_isQF n φ hqf =>
    intro a xs hreal A p ιA hιA
    classical
    let img : Finset M := Finset.univ.image ιA ∪ Finset.univ.image xs
    let eImg : Fin img.card ≃ img := (Fintype.equivFinOfCardEq (Fintype.card_coe img)).symm
    let ιFun : Fin img.card → M := fun i => (eImg i).1
    have hιInj : Function.Injective ιFun := fun i j hij => eImg.injective (Subtype.ext hij)
    let B : FinStruct L := inducedFinStruct ιFun
    let ιB : @FirstOrder.Language.Embedding L (Fin B.size) M B.str _ :=
      { toFun := ιFun
        inj' := hιInj
        map_fun' := fun fn => (‹∀ n, IsEmpty (L.Functions n)› _).elim fn
        map_rel' := fun _ _ => Iff.rfl }
    let eABFun : Fin A.size → Fin B.size := fun x =>
      eImg.symm ⟨ιA x, Finset.mem_union_left _ (Finset.mem_image_of_mem ιA (Finset.mem_univ x))⟩
    have heAB : ∀ x, ιB (eABFun x) = ιA x := fun x => by
      change ιFun (eABFun x) = ιA x
      simp [ιFun, eABFun]
    let eAB : @FirstOrder.Language.Embedding L (Fin A.size) (Fin B.size) A.str B.str :=
      { toFun := eABFun
        inj' := fun x y hxy => ιA.injective (by rw [← heAB x, ← heAB y, hxy])
        map_fun' := fun fn => (‹∀ n, IsEmpty (L.Functions n)› _).elim fn
        map_rel' := fun R t => by
          change Structure.RelMap R (ιFun ∘ eABFun ∘ t) ↔ Structure.RelMap R t
          have hcomp : ιFun ∘ eABFun ∘ t = ιA ∘ t := funext fun i => heAB (t i)
          rw [hcomp]
          exact ιA.map_rel' R t }
    let q : Fin n → Fin B.size := fun i =>
      eImg.symm ⟨xs i, Finset.mem_union_right _ (Finset.mem_image_of_mem xs (Finset.mem_univ i))⟩
    have hq : ∀ i, ιB (q i) = xs i := fun i => by
      change ιFun (q i) = xs i
      simp [ιFun, q]
    refine ⟨B, eAB, q, ιB, heAB, hq, ?_⟩
    rw [← hqf.realize_embedding ιB]
    have h1 : (ιB ∘ eAB ∘ p) = a := funext fun j => (heAB (p j)).trans (hιA j)
    have h2 : (ιB ∘ q) = xs := funext hq
    rwa [h1, h2]
  | @ex n φ _ ih =>
    intro a xs hreal A p ιA hιA
    rw [BoundedFormula.realize_ex] at hreal
    obtain ⟨y, hy⟩ := hreal
    obtain ⟨B, eAB, q', ιB, heAB, hq', hrealB⟩ := ih a (Fin.snoc xs y) hy A p ιA hιA
    refine ⟨B, eAB, Fin.init q', ιB, heAB, fun i => ?_, ?_⟩
    · simpa [Fin.init] using hq' i.castSucc
    · rw [BoundedFormula.realize_ex]
      refine ⟨q' (Fin.last n), ?_⟩
      simpa [Fin.snoc_init_self] using hrealB

/-- Quantifier-free diagram of a finite relational structure `B` on `Fin n` with parameter
assignment `p : Fin k → Fin n`. -/
noncomputable def finStructDiagram {L : Language} [Finite (Σ r, L.Relations r)]
    {k : ℕ} (B : FinStruct L) (p : Fin k → Fin B.size) :
    L.BoundedFormula (Fin k) B.size := by
  classical
  let _ : Fintype (Σ r, L.Relations r) := Fintype.ofFinite _
  let neqFormulas : List (L.BoundedFormula (Fin k) B.size) :=
    ((Finset.univ : Finset (Fin B.size × Fin B.size)).filter fun q => q.1 ≠ q.2).toList.map
      fun q => ∼((Term.var (.inr q.1)).bdEqual (Term.var (.inr q.2)))
  let paramFormulas : List (L.BoundedFormula (Fin k) B.size) :=
    (List.finRange k).map fun j =>
      (Term.var (.inl j)).bdEqual (Term.var (.inr (p j)))
  let relFormulas : List (L.BoundedFormula (Fin k) B.size) :=
    (Finset.univ : Finset (Σ r, L.Relations r)).toList.flatMap fun ⟨r, R⟩ =>
      (Finset.univ : Finset (Fin r → Fin B.size)).toList.map fun t =>
        let atom : L.BoundedFormula (Fin k) B.size :=
          BoundedFormula.rel R (fun i => Term.var (.inr (t i)))
        if Structure.RelMap R t then atom else ∼atom
  exact listInfFormula (neqFormulas ++ paramFormulas ++ relFormulas)

theorem finStructDiagram_isQF {L : Language} [Finite (Σ r, L.Relations r)]
    {k : ℕ} (B : FinStruct L) (p : Fin k → Fin B.size) :
    (finStructDiagram B p).IsQF := by
  classical
  unfold finStructDiagram
  refine listInfFormula_isQF fun φ hφ => ?_
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hφ
  rcases hφ with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩
  · exact (BoundedFormula.IsAtomic.equal _ _).isQF.not
  · exact (BoundedFormula.IsAtomic.equal _ _).isQF
  · split_ifs
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF.not

theorem finStructDiagram_realize_iff {L : Language} [∀ n, IsEmpty (L.Functions n)]
    [Finite (Σ r, L.Relations r)] {k : ℕ} (B : FinStruct L) (p : Fin k → Fin B.size)
    {M : Type*} [L.Structure M] (a : Fin k → M) (xs : Fin B.size → M) :
    (finStructDiagram B p).Realize a xs ↔
      (∃ f : @FirstOrder.Language.Embedding L (Fin B.size) M B.str _,
        (∀ i, f i = xs i) ∧ ∀ j, f (p j) = a j) := by
  classical
  unfold finStructDiagram
  rw [listInfFormula_realize]
  constructor
  · intro hall
    have hinj : Function.Injective xs := by
      intro i j hij
      by_contra hne
      have h := hall (∼((Term.var (.inr i) : L.Term (Fin k ⊕ Fin B.size)).bdEqual
          (Term.var (.inr j)))) (by
        simp only [List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact .inl (.inl ⟨(i, j), hne, rfl⟩))
      simp only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Term.realize,
        Sum.elim_inr] at h
      exact h hij
    have hrel : ∀ {r} (R : L.Relations r) (t : Fin r → Fin B.size),
        Structure.RelMap R (xs ∘ t) ↔ Structure.RelMap R t := by
      intro r R t
      have h := hall (if Structure.RelMap R t then
          BoundedFormula.rel R (fun i => Term.var (.inr (t i)))
        else ∼(BoundedFormula.rel R (fun i => Term.var (.inr (t i))))) (by
        simp only [List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList,
          Finset.mem_univ, true_and]
        exact .inr ⟨⟨r, R⟩, ⟨t, rfl⟩⟩)
      by_cases hR : Structure.RelMap R t
      · simp only [hR, ↓reduceIte, BoundedFormula.Realize] at h
        exact iff_of_true h hR
      · simp only [hR, ↓reduceIte, BoundedFormula.realize_not, BoundedFormula.Realize] at h
        exact iff_of_false h hR
    let f : @FirstOrder.Language.Embedding L (Fin B.size) M B.str _ :=
      { toFun := xs
        inj' := hinj
        map_fun' := fun {n} fn => (‹∀ n, IsEmpty (L.Functions n)› n).elim fn
        map_rel' := fun R t => hrel R t }
    refine ⟨f, fun _ => rfl, fun j => ?_⟩
    have h := hall ((Term.var (.inl j) : L.Term (Fin k ⊕ Fin B.size)).bdEqual
        (Term.var (.inr (p j)))) (by
      simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
      exact .inl (.inr ⟨j, rfl⟩))
    simp [BoundedFormula.realize_bdEqual] at h
    exact h.symm
  · rintro ⟨f, hfx, hfp⟩ φ hφ
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_univ, true_and, List.mem_finRange] at hφ
    rcases hφ with (⟨⟨i, j⟩, hne, rfl⟩ | ⟨j, rfl⟩) | ⟨⟨r, R⟩, ⟨t, rfl⟩⟩
    · simp only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Term.realize,
        Sum.elim_inr]
      intro hEq
      exact hne (f.injective ((hfx i).trans (hEq.trans (hfx j).symm)))
    · simp only [BoundedFormula.realize_bdEqual, Term.realize, Sum.elim_inl, Sum.elim_inr]
      exact (hfp j).symm.trans (hfx (p j))
    · by_cases hR : Structure.RelMap R t
      · simp only [hR, ↓reduceIte, BoundedFormula.Realize]
        have hcomp : (fun i => (Term.var (.inr (t i)) : L.Term _).realize (Sum.elim a xs)) =
            f ∘ t := funext fun i => (hfx (t i)).symm
        rw [hcomp]
        exact (f.map_rel' R t).mpr hR
      · simp only [hR, ↓reduceIte, BoundedFormula.realize_not, BoundedFormula.Realize]
        have hcomp : (fun i => (Term.var (.inr (t i)) : L.Term _).realize (Sum.elim a xs)) =
            f ∘ t := funext fun i => (hfx (t i)).symm
        rw [hcomp]
        exact mt (f.map_rel' R t).mp hR

/-- Realization of `BoundedFormula.castLE` on a quantifier-free formula. -/
private theorem realize_castLE_of_isQF {L : Language} {α : Type*} {M : Type*} [L.Structure M]
    {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) {θ : L.BoundedFormula α n₁} (hθ : θ.IsQF)
    (v : α → M) (xs : Fin n₂ → M) :
    (θ.castLE h).Realize v xs ↔ θ.Realize v (xs ∘ Fin.castLE h) := by
  have hterm : ∀ (t : L.Term (α ⊕ Fin n₁)),
      (t.relabel (Sum.map id (Fin.castLE h))).realize (Sum.elim v xs) =
        t.realize (Sum.elim v (xs ∘ Fin.castLE h)) := by
    intro t
    induction t with
    | var x => cases x <;> rfl
    | func fn ts ih =>
      simp only [Term.relabel, Term.realize]
      congr 1; funext i; exact ih i
  induction hθ with
  | falsum => rfl
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      simp only [Term.bdEqual, BoundedFormula.castLE, BoundedFormula.Realize, hterm]
    | rel R ts =>
      simp only [Relations.boundedFormula, BoundedFormula.castLE, BoundedFormula.Realize]
      have hvec : (fun i => ((ts i).relabel (Sum.map id (Fin.castLE h))).realize (Sum.elim v xs)) =
          (fun i => (ts i).realize (Sum.elim v (xs ∘ Fin.castLE h))) := funext fun i => hterm (ts i)
      change Structure.RelMap R
          (fun i => ((ts i).relabel (Sum.map id (Fin.castLE h))).realize (Sum.elim v xs)) ↔ _
      rw [hvec]
  | imp _ _ ih1 ih2 =>
    simp only [BoundedFormula.castLE, BoundedFormula.realize_imp, ih1, ih2]

/-- Any finite collection of finite structures with `k`-parameter assignments can be expressed as a
single finitary existential formula `φ : L.Formula (Fin k)` on nonempty structures. -/
theorem exists_finitaryExistential_of_finList {L : Language} [∀ n, IsEmpty (L.Functions n)]
    [Finite (Σ r, L.Relations r)] {k : ℕ}
    (l : List (Σ B : FinStruct L, Fin k → Fin B.size)) :
    ∃ φ : L.Formula (Fin k), φ.IsExistential ∧
      ∀ {M : Type*} [Nonempty M] [L.Structure M] (a : Fin k → M),
        φ.Realize a ↔ ∃ entry ∈ l,
          ∃ f : @FirstOrder.Language.Embedding L (Fin entry.1.size) M entry.1.str _,
            ∀ j, f (entry.2 j) = a j := by
  classical
  let N : ℕ := l.foldr (fun e acc => max e.1.size acc) 0
  have hleN : ∀ e ∈ l, e.1.size ≤ N := by
    intro e he
    induction l with
    | nil => cases he
    | cons x xs ih =>
      rcases List.mem_cons.mp he with rfl | hxs
      · exact le_max_left _ _
      · exact (ih hxs).trans (le_max_right _ _)
  let ψs : List (L.BoundedFormula (Fin k) N) :=
    l.pmap (fun e (he : e ∈ l) =>
      (finStructDiagram e.1 e.2).castLE (hleN e he)) (fun _ h => h)
  have hcastQF : ∀ {n₁ n₂} (h : n₁ ≤ n₂) {θ : L.BoundedFormula (Fin k) n₁},
      θ.IsQF → (θ.castLE h).IsQF := by
    intro n₁ n₂ h θ hθ
    induction hθ with
    | falsum => exact BoundedFormula.IsQF.falsum
    | of_isAtomic ha =>
      cases ha with
      | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
      | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isQF
    | imp _ _ ih1 ih2 => exact ih1.imp ih2
  have hψs_qf : ∀ ψ ∈ ψs, ψ.IsQF := by
    intro ψ hψ
    obtain ⟨e, he, rfl⟩ := List.mem_pmap.mp hψ
    exact hcastQF (hleN e he) (finStructDiagram_isQF e.1 e.2)
  refine ⟨exsFormula (listSupFormula ψs),
    exsFormula_isExistential (listSupFormula_isQF hψs_qf).isExistential,
    fun {M} _ _ a => ?_⟩
  rw [exsFormula_realize]
  constructor
  · rintro ⟨xs, hxs⟩
    rw [listSupFormula_realize] at hxs
    obtain ⟨ψ, hψ, hreal⟩ := hxs
    obtain ⟨e, he, rfl⟩ := List.mem_pmap.mp hψ
    rw [realize_castLE_of_isQF (hleN e he) (finStructDiagram_isQF e.1 e.2)] at hreal
    obtain ⟨f, _, hfp⟩ := (finStructDiagram_realize_iff e.1 e.2 a _).mp hreal
    exact ⟨e, he, f, hfp⟩
  · rintro ⟨e, he, f, hfp⟩
    let m0 : M := Classical.arbitrary M
    let xs : Fin N → M := fun i =>
      if h : i.val < e.1.size then f ⟨i.val, h⟩ else m0
    refine ⟨xs, ?_⟩
    rw [listSupFormula_realize]
    refine ⟨(finStructDiagram e.1 e.2).castLE (hleN e he),
      List.mem_pmap.mpr ⟨e, he, rfl⟩, ?_⟩
    rw [realize_castLE_of_isQF (hleN e he) (finStructDiagram_isQF e.1 e.2)]
    rw [finStructDiagram_realize_iff]
    refine ⟨f, fun i => ?_, hfp⟩
    simp [xs, i.isLt]

/-- In a finite relational language, there are only finitely many `L`-structures on `Fin n`. -/
private theorem finite_structure_fin {L : Language} [∀ n, IsEmpty (L.Functions n)]
    [Finite (Σ r, L.Relations r)] (n : ℕ) : Finite (L.Structure (Fin n)) := by
  let toRel : L.Structure (Fin n) → ∀ s : Σ r, L.Relations r, (Fin s.1 → Fin n) → Prop :=
    fun S s t => @Structure.RelMap L (Fin n) S s.1 s.2 t
  have hinj : Function.Injective toRel := by
    intro S₁ S₂ h
    cases S₁ with | mk f₁ r₁ =>
    cases S₂ with | mk f₂ r₂ =>
    congr 1
    · funext m fn; exact (‹∀ m, IsEmpty (L.Functions m)› m).elim fn
    · funext m R t; exact congrFun (congrFun h ⟨m, R⟩) t
  exact Finite.of_injective toRel hinj

/-- **Theorem 3.4** (`theorem:wqocondition`, first part): In a finite relational language, if for
every finite substructure `A` of a class `K` the finite extensions `FinExt L K A` are
well-quasi-ordered under `A`-fixing embeddings, then every `Σ₁^{inf}` formula is equivalent over
`K` to a finitary existential formula. -/
theorem sigma1Inf_equiv_finitaryExistential_of_wqo {L : Language} [L.IsRelational]
    [Finite (Σ r, L.Relations r)] {K : Set (RelationalConfiguration L ℕ)}
    (hwqo : ∀ A : FinStruct L, IsFinSubstructOf K A →
      WellQuasiOrdered (FinExt.Emb (L := L) (K := K) (A := A)))
    {k : ℕ} (Φ : Sigma1InfFormula L k) :
    ∃ φ : L.Formula (Fin k), φ.IsExistential ∧
      ∀ c ∈ K, ∀ a : Fin k → ℕ,
        @Sigma1InfFormula.Realize L k Φ ℕ c.toStructure a ↔
          @Formula.Realize L ℕ c.toStructure (Fin k) φ a := by
  classical
  -- Index type of all finite structures of size ≤ k together with a parameter assignment.
  let BaseIdx := Σ m : Fin (k + 1), L.Structure (Fin m.1) × (Fin k → Fin m.1)
  have : ∀ m : Fin (k + 1), Finite (L.Structure (Fin m.1)) := fun m => finite_structure_fin m.1
  have : Finite BaseIdx := inferInstance
  let _ : Fintype BaseIdx := Fintype.ofFinite BaseIdx
  -- For each index `idx`, obtain a finite basis of extensions forcing `Φ`.
  have hbasis : ∀ idx : BaseIdx,
      ∃ l : List (Σ B : FinStruct L, Fin k → Fin B.size),
        (∀ e ∈ l, ∀ c ∈ K, ∀ f : @FirstOrder.Language.Embedding L (Fin e.1.size) ℕ e.1.str
          c.toStructure, @Sigma1InfFormula.Realize L k Φ ℕ c.toStructure (f ∘ e.2)) ∧
        (∀ c ∈ K, ∀ ι : @FirstOrder.Language.Embedding L (Fin idx.1.1) ℕ idx.2.1 c.toStructure,
          @Sigma1InfFormula.Realize L k Φ ℕ c.toStructure (ι ∘ idx.2.2) →
          ∃ e ∈ l, ∃ f : @FirstOrder.Language.Embedding L (Fin e.1.size) ℕ e.1.str c.toStructure,
            ∀ j, f (e.2 j) = ι (idx.2.2 j)) := by
    intro idx
    let A : FinStruct L := ⟨idx.1.1, idx.2.1⟩
    by_cases hA : IsFinSubstructOf K A
    · let U : Set (FinExt L K A) :=
        {B | ∀ c ∈ K, ∀ f : @FirstOrder.Language.Embedding L (Fin B.base.size) ℕ B.base.str
          c.toStructure, @Sigma1InfFormula.Realize L k Φ ℕ c.toStructure (f ∘ B.emb ∘ idx.2.2)}
      have hup : ∀ {B₁ B₂ : FinExt L K A}, B₁ ∈ U → FinExt.Emb B₁ B₂ → B₂ ∈ U := by
        intro B₁ B₂ hB₁ ⟨g, hg⟩ c hc f
        let _ : L.Structure ℕ := c.toStructure
        have hcomp : (f ∘ B₂.emb ∘ idx.2.2) = ((f.comp g) ∘ B₁.emb ∘ idx.2.2) := by
          ext j; change f (B₂.emb (idx.2.2 j)) = f (g (B₁.emb (idx.2.2 j))); rw [hg (idx.2.2 j)]
        rw [hcomp]
        exact hB₁ c hc (f.comp g)
      obtain ⟨lB, hlBU, hlBgen⟩ := exists_finBasis_of_wqo (hwqo A hA) hup
      refine ⟨lB.map fun B => ⟨B.base, B.emb ∘ idx.2.2⟩, ?_, ?_⟩
      · intro e he c hc f
        obtain ⟨B, hBl, rfl⟩ := List.mem_map.mp he
        exact hlBU B hBl c hc f
      · intro c hc ι hΦ
        let _ : L.Structure ℕ := c.toStructure
        obtain ⟨i, hi⟩ := hΦ
        have hi' : BoundedFormula.Realize (Φ.disjunct i) (ι ∘ idx.2.2) (default : Fin 0 → ℕ) := by
          unfold Formula.Realize at hi
          rwa [Subsingleton.elim (default : Fin 0 → ℕ) _]
        obtain ⟨B, eAB, q, ιB, heAB, _, hrealB⟩ :=
          @exists_finStruct_realize_of_isExistential L _ ℕ c.toStructure k 0
            (Φ.disjunct i) (Φ.isExistential i) (ι ∘ idx.2.2) default hi'
            A idx.2.2 ι (fun _ => rfl)
        let Bext : FinExt L K A := ⟨B, eAB, ⟨c, hc, ⟨ιB⟩⟩⟩
        have hBextU : Bext ∈ U := by
          intro c' hc' f'
          let _ : L.Structure ℕ := c'.toStructure
          refine ⟨i, ?_⟩
          have hasc := (Φ.isExistential i).realize_embedding f' hrealB
          unfold Formula.Realize
          rwa [Subsingleton.elim (f' ∘ q) _] at hasc
        obtain ⟨B₀, hB₀l, ⟨g, hg⟩⟩ := (hlBgen Bext).mp hBextU
        refine ⟨⟨B₀.base, B₀.emb ∘ idx.2.2⟩, List.mem_map.mpr ⟨B₀, hB₀l, rfl⟩, ιB.comp g, ?_⟩
        intro j
        change ιB (g (B₀.emb (idx.2.2 j))) = ι (idx.2.2 j)
        rw [hg (idx.2.2 j), heAB (idx.2.2 j)]
    · refine ⟨[], by simp, fun c hc ι _ => False.elim (hA ⟨c, hc, ⟨ι⟩⟩)⟩
  choose lOf hlOf_sound hlOf_comp using hbasis
  let Lall : List (Σ B : FinStruct L, Fin k → Fin B.size) :=
    (Finset.univ : Finset BaseIdx).toList.flatMap lOf
  obtain ⟨φ, hφex, hφreal⟩ := exists_finitaryExistential_of_finList Lall
  refine ⟨φ, hφex, fun c hc a => ?_⟩
  let _ : L.Structure ℕ := c.toStructure
  rw [hφreal a]
  constructor
  · intro hΦ
    obtain ⟨A, p, ι, hle, _, hιp⟩ := @exists_factor_finStruct L _ ℕ c.toStructure k a
    let idx : BaseIdx := ⟨⟨A.size, Nat.lt_succ_of_le hle⟩, (A.str, p)⟩
    have hΦ' : @Sigma1InfFormula.Realize L k Φ ℕ c.toStructure (ι ∘ idx.2.2) := by
      have : (ι ∘ idx.2.2) = a := funext hιp
      rwa [this]
    obtain ⟨e, hel, f, hf⟩ := hlOf_comp idx c hc ι hΦ'
    refine ⟨e, ?_, f, fun j => (hf j).trans (hιp j)⟩
    exact List.mem_flatMap.mpr ⟨idx, Finset.mem_toList.mpr (Finset.mem_univ idx), hel⟩
  · rintro ⟨e, he, f, hf⟩
    obtain ⟨idx, _, hel⟩ := List.mem_flatMap.mp he
    have h1 := hlOf_sound idx e hel c hc f
    have hEq : (f ∘ e.2) = a := funext hf
    rwa [hEq] at h1

/-- **Theorem 3.4** (`theorem:wqocondition`, second part): Under the same WQO hypothesis, `K` is
`Σ`-small. -/
theorem isSigmaSmall_of_wqo {L : Language} [L.IsRelational]
    [Finite (Σ r, L.Relations r)] {K : Set (RelationalConfiguration L ℕ)}
    (hwqo : ∀ A : FinStruct L, IsFinSubstructOf K A →
      WellQuasiOrdered (FinExt.Emb (L := L) (K := K) (A := A))) :
    IsSigmaSmall K := by
  classical
  intro k
  have : ∀ n : ℕ, Finite (L.Structure (Fin n)) := finite_structure_fin
  let Invariant :=
    Σ m : ℕ, L.Structure (Fin m) × (Fin k → Fin m) ×
      List (Σ n : ℕ, L.Structure (Fin n) × (Fin m → Fin n))
  have : Countable Invariant := inferInstance
  let S := {tp : Set (L.Formula (Fin k)) |
    ∃ c ∈ K, ∃ a : Fin k → ℕ, @existentialType L ℕ c.toStructure k a = tp}
  have hexInv : ∀ s : S, ∃ inv : Invariant,
      ∀ (φ : L.Formula (Fin k)), φ ∈ s.1 ↔
        (φ.IsExistential ∧ ∃ (B : FinStruct L)
          (eAB : @FirstOrder.Language.Embedding L (Fin inv.1) (Fin B.size) inv.2.1 B.str),
          IsFinSubstructOf K B ∧
          (∀ bad ∈ inv.2.2.2,
            ¬ ∃ g : @FirstOrder.Language.Embedding L (Fin bad.1) (Fin B.size) bad.2.1 B.str,
              ∀ x, g (bad.2.2 x) = eAB x) ∧
          @Formula.Realize L (Fin B.size) B.str (Fin k) φ (eAB ∘ inv.2.2.1)) := by
    rintro ⟨tp, c, hc, a, rfl⟩
    let _ : L.Structure ℕ := c.toStructure
    obtain ⟨A, p, ιA, _, _, hιA⟩ := @exists_factor_finStruct L _ ℕ c.toStructure k a
    have hA : IsFinSubstructOf K A := ⟨c, hc, ⟨ιA⟩⟩
    let U : Set (FinExt L K A) :=
      {B | ¬ ∃ f : @FirstOrder.Language.Embedding L (Fin B.base.size) ℕ B.base.str c.toStructure,
        ∀ x, f (B.emb x) = ιA x}
    have hup : ∀ {B₁ B₂ : FinExt L K A}, B₁ ∈ U → FinExt.Emb B₁ B₂ → B₂ ∈ U := by
      intro B₁ B₂ hB₁ ⟨g, hg⟩ ⟨f, hf⟩
      exact hB₁ ⟨f.comp g, fun x => by change f (g (B₁.emb x)) = ιA x; rw [hg x, hf x]⟩
    obtain ⟨lB, hlBU, hlBgen⟩ := exists_finBasis_of_wqo (hwqo A hA) hup
    let inv : Invariant :=
      ⟨A.size, A.str, p, lB.map fun B => ⟨B.base.size, B.base.str, fun x => B.emb x⟩⟩
    refine ⟨inv, fun φ => ?_⟩
    constructor
    · rintro ⟨hφex, hφreal⟩
      have hφreal' : BoundedFormula.Realize φ a (default : Fin 0 → ℕ) := by
        unfold Formula.Realize at hφreal
        rwa [Subsingleton.elim (default : Fin 0 → ℕ) _]
      obtain ⟨B, eAB, q, ιB, heAB, _, hrealB⟩ :=
        @exists_finStruct_realize_of_isExistential L _ ℕ c.toStructure k 0
          φ hφex a default hφreal' A p ιA hιA
      refine ⟨hφex, B, eAB, ⟨c, hc, ⟨ιB⟩⟩, ?_, ?_⟩
      · intro bad hbad ⟨g, hg⟩
        obtain ⟨B₀, hB₀l, rfl⟩ := List.mem_map.mp hbad
        exact hlBU B₀ hB₀l ⟨ιB.comp g, fun x => by
          change ιB (g (B₀.emb x)) = ιA x; rw [hg x, heAB x]⟩
      · unfold Formula.Realize
        rwa [Subsingleton.elim q _] at hrealB
    · rintro ⟨hφex, B, eAB, hBK, hnobad, hrealB⟩
      refine ⟨hφex, ?_⟩
      let Bext : FinExt L K A := ⟨B, eAB, hBK⟩
      have hnotU : Bext ∉ U := by
        intro hU
        obtain ⟨B₀, hB₀l, ⟨g, hg⟩⟩ := (hlBgen Bext).mp hU
        exact hnobad ⟨B₀.base.size, B₀.base.str, fun x => B₀.emb x⟩
          (List.mem_map.mpr ⟨B₀, hB₀l, rfl⟩) ⟨g, hg⟩
      have hexF : ∃ f : @FirstOrder.Language.Embedding L (Fin B.size) ℕ B.str c.toStructure,
          ∀ x, f (eAB x) = ιA x := by
        by_contra hno
        exact hnotU hno
      obtain ⟨f, hf⟩ := hexF
      have hasc := hφex.realize_embedding f hrealB
      have hEq : (f ∘ eAB ∘ p) = a := funext fun j => (hf (p j)).trans (hιA j)
      unfold Formula.Realize
      have hdef : (f ∘ (default : Fin 0 → Fin B.size)) = (default : Fin 0 → ℕ) :=
        Subsingleton.elim _ _
      rw [hEq, hdef] at hasc
      rwa [Subsingleton.elim (default : Fin 0 → ℕ) _] at hasc
  choose toInv htoInv_spec using hexInv
  have hinj : Function.Injective toInv := by
    rintro ⟨tp₁, hs₁⟩ ⟨tp₂, hs₂⟩ hEq
    apply Subtype.ext
    ext φ
    have h1 := htoInv_spec ⟨tp₁, hs₁⟩ φ
    have h2 := htoInv_spec ⟨tp₂, hs₂⟩ φ
    rw [h1, h2, hEq]
  have : Countable S := Function.Injective.countable hinj
  exact Set.countable_coe_iff.mp this

end WQOCondition

/-! ### 3. Theorem 3.5: `Free(P₄)` is `Σ`-small -/

section P4SigmaSmall

/-- The graph language has finitely many relation symbols (only the binary adjacency symbol). -/
instance instFiniteSigmaGraphRelations : Finite (Σ r, Language.graph.Relations r) := by
  have : Subsingleton (Σ r, Language.graph.Relations r) :=
    ⟨fun ⟨_, r₁⟩ ⟨_, r₂⟩ => by cases r₁; cases r₂; rfl⟩
  exact Finite.of_subsingleton

/-- Every finite structure embedding into a cograph is itself a `SimpleGraph` cograph. -/
theorem isCograph_of_finExt_free_pathGraph_four {A : FinStruct Language.graph}
    (B : FinExt Language.graph (FreeClass (pathGraph 4)) A) :
    ∃ G : SimpleGraph (Fin B.base.size), G.structure = B.base.str ∧ G.IsCograph := by
  obtain ⟨c, hc, ⟨ι⟩⟩ := B.mem_class
  let _ : Language.graph.Structure ℕ := c.toStructure
  obtain ⟨hcSG, hG⟩ := mem_freeClass_pathGraph_four_iff.mp hc
  have hcEq : (c.toSimpleGraph hcSG).toRelationalConfiguration = c := by
    ext a
    induction a using Atom.induction_adjAtom with
    | h u v =>
      rw [SimpleGraph.eval_toRelationalConfiguration_adjAtom]
      simp [toSimpleGraph_adj]
  have hcStr : c.toStructure = (c.toSimpleGraph hcSG).structure :=
    (congrArg RelationalConfiguration.toStructure hcEq).symm.trans
      (toStructure_toRelationalConfiguration (c.toSimpleGraph hcSG))
  let G : SimpleGraph (Fin B.base.size) := (c.toSimpleGraph hcSG).comap ι
  have hstr : G.structure = B.base.str := by
    cases hB : B.base.str with
    | mk f r =>
      change ({ funMap := _, RelMap := _ } : Language.graph.Structure (Fin B.base.size)) = _
      congr 1
      · funext n fn; exact fn.elim
      · funext n R t
        cases R
        have h1 : @Structure.RelMap Language.graph ℕ c.toStructure 2 Language.adj (ι ∘ t) ↔
            @Structure.RelMap Language.graph (Fin B.base.size) B.base.str 2 Language.adj t :=
          ι.map_rel' Language.adj t
        have h2 : @Structure.RelMap Language.graph ℕ c.toStructure 2 Language.adj (ι ∘ t) ↔
            G.Adj (t 0) (t 1) := by
          have heq := congrArg (fun S : Language.graph.Structure ℕ =>
            @Structure.RelMap Language.graph ℕ S 2 Language.adj (ι ∘ t)) hcStr
          exact iff_of_eq heq
        have h3 : @Structure.RelMap Language.graph (Fin B.base.size) B.base.str 2 Language.adj t ↔
            r Language.adj t := by
          have heq := congrArg (fun S : Language.graph.Structure (Fin B.base.size) =>
            @Structure.RelMap Language.graph (Fin B.base.size) S 2 Language.adj t) hB
          exact iff_of_eq heq
        change G.Adj (t 0) (t 1) = r Language.adj t
        exact propext (h2.symm.trans (h1.trans h3))
  refine ⟨G, hstr, ?_⟩
  refine ⟨fun e => ?_⟩
  have he : pathGraph 4 ↪g c.toSimpleGraph hcSG :=
    { toEmbedding := e.toEmbedding.trans ι.toEmbedding
      map_rel_iff' := fun {u v} => by
        change (c.toSimpleGraph hcSG).Adj (ι (e u)) (ι (e v)) ↔ (pathGraph 4).Adj u v
        exact e.map_rel_iff }
  exact hG.false he

/-- **Theorem 3.5** (WQO step): For every finite substructure `A` of `Free(P₄)`, the finite
extensions `FinExt Language.graph (FreeClass (pathGraph 4)) A` are well-quasi-ordered under
`A`-fixing embeddings (via the Damaschke–Ding WQO theorem `wellQuasiOrdered_labeledFinCograph`). -/
theorem wellQuasiOrdered_finExt_free_pathGraph_four (A : FinStruct Language.graph) :
    WellQuasiOrdered
      (FinExt.Emb (L := Language.graph) (K := FreeClass (pathGraph 4)) (A := A)) := by
  classical
  have hr : WellQuasiOrdered (Eq : Option (Fin A.size) → Option (Fin A.size) → Prop) := by
    intro f
    obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, hEq⟩
    · exact ⟨j, i, hgt, hEq.symm⟩
  let toLab : FinExt Language.graph (FreeClass (pathGraph 4)) A →
      LabeledFinCograph (Option (Fin A.size)) := fun B =>
    let hG := isCograph_of_finExt_free_pathGraph_four B
    let G := Classical.choose hG
    let ℓ : Fin B.base.size → Option (Fin A.size) := fun v =>
      if h : ∃ x : Fin A.size, B.emb x = v then some (Classical.choose h) else none
    ⟨B.base.size, ⟨⟨G, ℓ⟩, (Classical.choose_spec hG).2⟩⟩
  have hlab_emb : ∀ B x, (toLab B).2.1.label (B.emb x) = some x := by
    intro B x
    have hex : ∃ y : Fin A.size, B.emb y = B.emb x := ⟨x, rfl⟩
    dsimp only [toLab]
    simp only [hex, ↓reduceDIte]
    exact congrArg some (B.emb.injective (Classical.choose_spec hex))
  have hlab_eq : ∀ B v x, (toLab B).2.1.label v = some x → v = B.emb x := by
    intro B v x hv
    dsimp only [toLab] at hv
    split_ifs at hv with hex
    simp only [Option.some.injEq] at hv
    rw [← hv, Classical.choose_spec hex]
  intro seq
  obtain ⟨i, j, hij, ⟨e⟩⟩ := wellQuasiOrdered_labeledFinCograph hr (fun n => toLab (seq n))
  refine ⟨i, j, hij, ?_⟩
  have hG₁ := (Classical.choose_spec (isCograph_of_finExt_free_pathGraph_four (seq i))).1
  have hG₂ := (Classical.choose_spec (isCograph_of_finExt_free_pathGraph_four (seq j))).1
  let f : @FirstOrder.Language.Embedding Language.graph
      (Fin (seq i).base.size) (Fin (seq j).base.size) (seq i).base.str (seq j).base.str :=
    { toFun := e.toEmb
      inj' := e.toEmb.injective
      map_fun' := fun fn => fn.elim
      map_rel' := fun {n} R t => by
        cases R
        rw [← hG₁, ← hG₂]
        change (Classical.choose (isCograph_of_finExt_free_pathGraph_four (seq j))).Adj
            (e.toEmb (t 0)) (e.toEmb (t 1)) ↔
          (Classical.choose (isCograph_of_finExt_free_pathGraph_four (seq i))).Adj (t 0) (t 1)
        exact e.toEmb.map_rel_iff }
  refine ⟨f, fun x => ?_⟩
  have h1 : (toLab (seq j)).2.1.label (e.toEmb ((seq i).emb x)) = some x := by
    have hr := e.label_rel ((seq i).emb x)
    rw [hlab_emb (seq i) x] at hr
    exact hr.symm
  exact hlab_eq (seq j) (e.toEmb ((seq i).emb x)) x h1

/-- **Theorem 3.5** (`theorem:p4freesigmasmall`): The class `Free(P₄)` of countable cographs is
`Σ`-small. -/
theorem isSigmaSmall_free_pathGraph_four : IsSigmaSmall (FreeClass (pathGraph 4)) :=
  isSigmaSmall_of_wqo fun A _ => wellQuasiOrdered_finExt_free_pathGraph_four A

end P4SigmaSmall

/-! ### 4. Proposition 3.7: `Free(P₃)` and `Free(P₄)` are not `Σ₂^{inf}`-small -/

section Sigma2Inf

/-- A `Σ₂^{inf}` formula in `k` free variables: a countable disjunction of existential blocks over
countable conjunctions of universal quantifier-free formulas,
`⋁_{i : ℕ} ∃ x̄_i ⋀_{j : ℕ} ∀ ȳ_{i,j} ψ_{i,j}(ā, x̄_i, ȳ_{i,j})`. -/
structure Sigma2InfFormula (L : Language) (k : ℕ) where
  /-- Number of existentially quantified variables in the `i`-th disjunct. -/
  exArity : ℕ → ℕ
  /-- Number of universally quantified variables in the `(i, j)`-th conjunct. -/
  univArity : ℕ → ℕ → ℕ
  /-- Quantifier-free matrix of the `(i, j)`-th conjunct. -/
  matrix : (i j : ℕ) → L.BoundedFormula (Fin k) (exArity i + univArity i j)
  /-- Proof that every matrix formula is quantifier-free. -/
  matrix_isQF : ∀ i j, (matrix i j).IsQF

/-- Realization of a `Σ₂^{inf}` formula in an `L`-structure `M`. -/
def Sigma2InfFormula.Realize {L : Language} {k : ℕ} (Φ : Sigma2InfFormula L k)
    {M : Type*} [L.Structure M] (a : Fin k → M) : Prop :=
  ∃ i : ℕ, ∃ xs : Fin (Φ.exArity i) → M,
    ∀ j : ℕ, ∀ ys : Fin (Φ.univArity i j) → M,
      (Φ.matrix i j).Realize a (Fin.append xs ys)

/-- The `Σ₂^{inf}`-type of a `k`-tuple `a` in an `L`-structure `M`. -/
def sigma2InfType {L : Language} {M : Type*} [L.Structure M] {k : ℕ} (a : Fin k → M) :
    Set (Sigma2InfFormula L k) :=
  {Φ | Φ.Realize a}

/-- A class `K` of countable `L`-structures is `Σ₂^{inf}`-small if for every `k`, there are at most
countably many `Σ₂^{inf}` `k`-types realized in `K`. -/
def IsSigma2InfSmall {L : Language} [L.IsRelational]
    (K : Set (RelationalConfiguration L ℕ)) : Prop :=
  ∀ k : ℕ, Set.Countable {S : Set (Sigma2InfFormula L k) |
    ∃ c ∈ K, ∃ a : Fin k → ℕ, @sigma2InfType L ℕ c.toStructure k a = S}

/-- Monotonicity of `IsSigma2InfSmall` under inclusion of classes. -/
theorem isSigma2InfSmall_mono {L : Language} [L.IsRelational]
    {K₁ K₂ : Set (RelationalConfiguration L ℕ)}
    (hsub : K₁ ⊆ K₂) (h : IsSigma2InfSmall K₂) : IsSigma2InfSmall K₁ :=
  fun k => (h k).mono fun _ hp => by rcases hp with ⟨c, hc, a, rfl⟩; exact ⟨c, hsub hc, a, rfl⟩

/-- A `Σ₂^{inf}` sentence (in fact finitary `∃^{n} ∀¹`) asserting the existence of a connected
component that is a clique of exact size `n` (for `n ≥ 2`). -/
noncomputable def exactCliqueSentence (n : ℕ) : Sigma2InfFormula Language.graph 0 := by
  classical
  let distinctLits : List (Language.graph.BoundedFormula (Fin 0) (n + 1)) :=
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun q => q.1 ≠ q.2).toList.map fun q =>
      ∼((Term.var (.inr (Fin.castAdd 1 q.1))).bdEqual (Term.var (.inr (Fin.castAdd 1 q.2))))
  let adjLits : List (Language.graph.BoundedFormula (Fin 0) (n + 1)) :=
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun q => q.1 ≠ q.2).toList.map fun q =>
      BoundedFormula.rel Language.adj
        ![Term.var (.inr (Fin.castAdd 1 q.1)), Term.var (.inr (Fin.castAdd 1 q.2))]
  let yTerm : Language.graph.Term (Fin 0 ⊕ Fin (n + 1)) := Term.var (.inr (Fin.last n))
  let maxLits : List (Language.graph.BoundedFormula (Fin 0) (n + 1)) :=
    (List.finRange n).map fun i =>
      BoundedFormula.rel Language.adj ![Term.var (.inr (Fin.castAdd 1 i)), yTerm] ⟹
        listSupFormula ((List.finRange n).map fun j =>
          yTerm.bdEqual (Term.var (.inr (Fin.castAdd 1 j))))
  let mat : Language.graph.BoundedFormula (Fin 0) (n + 1) :=
    listInfFormula (distinctLits ++ adjLits ++ maxLits)
  have hmatQF : mat.IsQF := by
    refine listInfFormula_isQF fun φ hφ => ?_
    dsimp only [distinctLits, adjLits, maxLits] at hφ
    simp only [List.mem_append, List.mem_map] at hφ
    rcases hφ with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF.not
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF
    · refine (BoundedFormula.IsAtomic.rel _ _).isQF.imp (listSupFormula_isQF fun ψ hψ => ?_)
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hψ
      exact (BoundedFormula.IsAtomic.equal _ _).isQF
  exact
    { exArity := fun _ => n
      univArity := fun _ _ => 1
      matrix := fun _ _ => mat
      matrix_isQF := fun _ _ => hmatQF }

theorem exactCliqueSentence_realize_iff {n : ℕ} {G : SimpleGraph ℕ} :
    @Sigma2InfFormula.Realize Language.graph 0 (exactCliqueSentence n) ℕ G.structure Fin.elim0 ↔
      ∃ xs : Fin n → ℕ, Function.Injective xs ∧
        (∀ i j, i ≠ j → G.Adj (xs i) (xs j)) ∧
        (∀ i y, G.Adj (xs i) y → ∃ j, y = xs j) := by
  classical
  let _ : Language.graph.Structure ℕ := G.structure
  unfold Sigma2InfFormula.Realize exactCliqueSentence
  simp only [exists_const]
  refine exists_congr fun xs => ?_
  have happend : ∀ (ys : Fin 1 → ℕ) (i : Fin n),
      Fin.append xs ys (Fin.castAdd 1 i) = xs i := fun ys i => Fin.append_left xs ys i
  have hlast : ∀ (ys : Fin 1 → ℕ),
      Fin.append xs ys (Fin.last n) = ys 0 := fun ys => by
    change Fin.append xs ys (Fin.natAdd n 0) = ys 0
    exact Fin.append_right xs ys 0
  have hrel_iff : ∀ (t₀ t₁ : Language.graph.Term (Fin 0 ⊕ Fin (n + 1))) (ys : Fin 1 → ℕ),
      BoundedFormula.Realize (BoundedFormula.rel Language.adj ![t₀, t₁]) Fin.elim0
        (Fin.append xs ys) ↔
      G.Adj (t₀.realize (Sum.elim Fin.elim0 (Fin.append xs ys)))
        (t₁.realize (Sum.elim Fin.elim0 (Fin.append xs ys))) := by
    intro t₀ t₁ ys
    simp only [BoundedFormula.Realize]
    have hvec : (fun t : Fin 2 =>
        (![t₀, t₁] t : Language.graph.Term _).realize (Sum.elim Fin.elim0 (Fin.append xs ys))) =
      ![t₀.realize (Sum.elim Fin.elim0 (Fin.append xs ys)),
        t₁.realize (Sum.elim Fin.elim0 (Fin.append xs ys))] := by
      ext ⟨t, ht⟩; match t with | 0 => rfl | 1 => rfl
    rw [hvec]
    rfl
  constructor
  · intro hall
    have h0 := hall 0 (fun _ => 0)
    rw [listInfFormula_realize] at h0
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      by_contra hne
      have hmem := h0 (∼((Term.var (.inr (Fin.castAdd 1 i))).bdEqual
        (Term.var (.inr (Fin.castAdd 1 j))))) (by
          simp only [List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact .inl (.inl ⟨(i, j), hne, rfl⟩))
      simp only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Term.realize,
        Sum.elim_inr, happend] at hmem
      exact hmem hij
    · intro i j hne
      have hmem := h0 (BoundedFormula.rel Language.adj
        ![Term.var (.inr (Fin.castAdd 1 i)), Term.var (.inr (Fin.castAdd 1 j))]) (by
          simp only [List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact .inl (.inr ⟨(i, j), hne, rfl⟩))
      rw [hrel_iff] at hmem
      simpa [Term.realize, happend] using hmem
    · intro i y hadj
      have hy := hall 0 (fun _ => y)
      rw [listInfFormula_realize] at hy
      have hmem := hy _ (by
        simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
        exact .inr ⟨i, rfl⟩)
      simp only [BoundedFormula.realize_imp, listSupFormula_realize] at hmem
      have hant : BoundedFormula.Realize
          (BoundedFormula.rel Language.adj
            ![Term.var (.inr (Fin.castAdd 1 i)), Term.var (.inr (Fin.last n))])
          Fin.elim0 (Fin.append xs (fun _ => y)) := by
        rw [hrel_iff]
        simpa [Term.realize, happend, hlast] using hadj
      obtain ⟨ψ, hψ, hψr⟩ := hmem hant
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hψ
      simp only [BoundedFormula.realize_bdEqual, Term.realize, Sum.elim_inr, hlast, happend] at hψr
      exact ⟨j, hψr⟩
  · rintro ⟨hinj, hadj, hmax⟩ _ ys
    rw [listInfFormula_realize]
    intro φ hφ
    simp only [List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and, List.mem_finRange] at hφ
    rcases hφ with (⟨⟨i, j⟩, hne, rfl⟩ | ⟨⟨i, j⟩, hne, rfl⟩) | ⟨i, rfl⟩
    · simp only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Term.realize,
        Sum.elim_inr, happend]
      intro hEq; exact hne (hinj hEq)
    · rw [hrel_iff]
      simpa [Term.realize, happend] using hadj i j hne
    · simp only [BoundedFormula.realize_imp, listSupFormula_realize]
      intro hrel
      rw [hrel_iff] at hrel
      simp only [Term.realize, Sum.elim_inr, happend, hlast] at hrel
      obtain ⟨j, hj⟩ := hmax i (ys 0) hrel
      refine ⟨_, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
      simp [BoundedFormula.realize_bdEqual, hlast, happend, hj]

/-- Explicit `P₃`-free countable graph family indexed by `z : ℕ → Bool`: for each `k : ℕ` with
`z k = true`, the vertices `{Nat.pair k i | i < k + 2}` form an isolated clique of exact size
`k + 2`; all other vertices are isolated. -/
def cliqueFamily (z : ℕ → Bool) : SimpleGraph ℕ where
  Adj u v :=
    u ≠ v ∧ u.unpair.1 = v.unpair.1 ∧ z u.unpair.1 = true ∧
      u.unpair.2 < u.unpair.1 + 2 ∧ v.unpair.2 < u.unpair.1 + 2
  symm := ⟨by
    rintro u v ⟨hne, h1, hz, hu, hv⟩
    exact ⟨hne.symm, h1.symm, h1 ▸ hz, h1 ▸ hv, h1 ▸ hu⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

/-- Every graph in `cliqueFamily` is `P₃`-free (each connected component is a clique). -/
theorem cliqueFamily_mem_freeClass_pathGraph_three (z : ℕ → Bool) :
    (cliqueFamily z).toRelationalConfiguration ∈ FreeClass (pathGraph 3) := by
  rw [toRelationalConfiguration_mem_freeClass_iff, mem_freeGraphClass_iff,
    isEmpty_pathGraph_three_iff]
  rintro x y w ⟨_, hxy1, hxz, hxlt, _⟩ ⟨_, hyw1, _, _, hwlt⟩ hne
  exact ⟨hne, hxy1.trans hyw1, hxz, hxlt, hxy1 ▸ hwlt⟩

/-- In `cliqueFamily z`, `exactCliqueSentence (k + 2)` holds iff `z k = true`. -/
theorem exactCliqueSentence_cliqueFamily_iff (z : ℕ → Bool) (k : ℕ) :
    @Sigma2InfFormula.Realize Language.graph 0 (exactCliqueSentence (k + 2)) ℕ
      (cliqueFamily z).toRelationalConfiguration.toStructure Fin.elim0 ↔ z k = true := by
  rw [toStructure_toRelationalConfiguration, exactCliqueSentence_realize_iff]
  constructor
  · rintro ⟨xs, hinj, hadj, hmax⟩
    have h01 : (cliqueFamily z).Adj (xs 0) (xs 1) :=
      hadj 0 1 (by simp)
    set k' : ℕ := (xs 0).unpair.1 with hk'
    have hzk' : z k' = true := h01.2.2.1
    have hfirst : ∀ i : Fin (k + 2), (xs i).unpair.1 = k' := by
      intro i
      by_cases hi : i = 0
      · subst hi; rfl
      · exact (hadj 0 i (Ne.symm hi)).2.1.symm
    have hlt : ∀ i : Fin (k + 2), (xs i).unpair.2 < k' + 2 := by
      intro i
      by_cases hi : i = 0
      · subst hi; exact h01.2.2.2.1
      · exact (hadj 0 i (Ne.symm hi)).2.2.2.2
    let f : Fin (k + 2) → Fin (k' + 2) := fun i => ⟨(xs i).unpair.2, hlt i⟩
    have hfinj : Function.Injective f := by
      intro i j hij
      apply hinj
      have h2 : (xs i).unpair.2 = (xs j).unpair.2 := congrArg Fin.val hij
      have hpair : (xs i).unpair = (xs j).unpair :=
        Prod.ext ((hfirst i).trans (hfirst j).symm) h2
      have h := congrArg (Function.uncurry Nat.pair) hpair
      simpa [Function.uncurry, Nat.pair_unpair] using h
    have hfsurj : Function.Surjective f := by
      intro ⟨m, hm⟩
      by_cases heq : Nat.pair k' m = xs 0
      · refine ⟨0, Fin.ext ?_⟩
        simp [f, ← heq, Nat.unpair_pair]
      · have hadj0 : (cliqueFamily z).Adj (xs 0) (Nat.pair k' m) := by
          refine ⟨Ne.symm heq, ?_, hzk', h01.2.2.2.1, ?_⟩
          · simp [hk', Nat.unpair_pair]
          · simpa [Nat.unpair_pair] using hm
        obtain ⟨j, hj⟩ := hmax 0 (Nat.pair k' m) hadj0
        refine ⟨j, Fin.ext ?_⟩
        simp [f, ← hj, Nat.unpair_pair]
    have hcard : Fintype.card (Fin (k + 2)) = Fintype.card (Fin (k' + 2)) :=
      Fintype.card_of_bijective ⟨hfinj, hfsurj⟩
    simp only [Fintype.card_fin] at hcard
    have hkk' : k = k' := by omega
    rw [hkk']
    exact hzk'
  · intro hzk
    refine ⟨fun i => Nat.pair k i.val, ?_, ?_, ?_⟩
    · intro i j hij
      have h := congrArg Nat.unpair hij
      simp only [Nat.unpair_pair, Prod.mk.injEq] at h
      exact Fin.ext h.2
    · intro i j hij
      refine ⟨fun h => hij (Fin.ext (by
        have h' := congrArg Nat.unpair h
        simp only [Nat.unpair_pair, Prod.mk.injEq] at h'
        exact h'.2)), ?_, ?_, ?_, ?_⟩
      · simp [Nat.unpair_pair]
      · simpa [Nat.unpair_pair] using hzk
      · simp [Nat.unpair_pair]
      · simp [Nat.unpair_pair]
    · intro i y hadj
      have hy1 : y.unpair.1 = k := by
        have := hadj.2.1
        simpa [Nat.unpair_pair] using this.symm
      have hy2 : y.unpair.2 < k + 2 := by
        have := hadj.2.2.2.2
        simpa [Nat.unpair_pair] using this
      refine ⟨⟨y.unpair.2, hy2⟩, ?_⟩
      simpa [hy1] using (Nat.pair_unpair y).symm

/-- **Proposition 3.7** (`prop:cographsnot2small`, sharp form for `Free(P₃)`): the class of
`P₃`-free countable graphs is not `Σ₂^{inf}`-small, because the family `cliqueFamily` realizes
uncountably many distinct `Σ₂^{inf}` `0`-types. -/
theorem not_isSigma2InfSmall_free_pathGraph_three :
    ¬ IsSigma2InfSmall (FreeClass (pathGraph 3)) := by
  intro hsmall
  have hcount : Countable {S : Set (Sigma2InfFormula Language.graph 0) //
      ∃ c ∈ FreeClass (pathGraph 3), ∃ a : Fin 0 → ℕ,
        @sigma2InfType Language.graph ℕ c.toStructure 0 a = S} :=
    Set.countable_coe_iff.mpr (hsmall 0)
  let F : (ℕ → Bool) →
      {S : Set (Sigma2InfFormula Language.graph 0) //
        ∃ c ∈ FreeClass (pathGraph 3), ∃ a : Fin 0 → ℕ,
          @sigma2InfType Language.graph ℕ c.toStructure 0 a = S} :=
    fun z => ⟨@sigma2InfType Language.graph ℕ
        (cliqueFamily z).toRelationalConfiguration.toStructure 0 Fin.elim0,
      ⟨(cliqueFamily z).toRelationalConfiguration,
        cliqueFamily_mem_freeClass_pathGraph_three z, Fin.elim0, rfl⟩⟩
  have hFinj : Function.Injective F := by
    intro z₁ z₂ hEq
    funext k
    have hmem : exactCliqueSentence (k + 2) ∈ (F z₁).val ↔
        exactCliqueSentence (k + 2) ∈ (F z₂).val := by
      rw [hEq]
    change (@Sigma2InfFormula.Realize Language.graph 0 (exactCliqueSentence (k + 2)) ℕ
        (cliqueFamily z₁).toRelationalConfiguration.toStructure Fin.elim0) ↔
      (@Sigma2InfFormula.Realize Language.graph 0 (exactCliqueSentence (k + 2)) ℕ
        (cliqueFamily z₂).toRelationalConfiguration.toStructure Fin.elim0) at hmem
    rw [exactCliqueSentence_cliqueFamily_iff, exactCliqueSentence_cliqueFamily_iff] at hmem
    cases hz₁ : z₁ k <;> cases hz₂ : z₂ k <;> simp_all
  have : Countable (ℕ → Bool) := Function.Injective.countable hFinj
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := he (fun m => !(e m m))
  have hdiag := congrFun hn n
  cases h : e n n <;> simp [h] at hdiag

/-- **Proposition 3.7** (`prop:cographsnot2small`): the class of countable cographs (`Free(P₄)`)
is not `Σ₂^{inf}`-small. -/
theorem not_isSigma2InfSmall_free_pathGraph_four :
    ¬ IsSigma2InfSmall (FreeClass (pathGraph 4)) := by
  intro h4
  have hsub : FreeClass (pathGraph 3) ⊆ FreeClass (pathGraph 4) := by
    rw [← forbiddenGH_iff]
    refine ⟨⟨⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (Fin.mk.inj h)⟩, ?_⟩⟩
    intro i j
    simp [pathGraph_adj]
    rfl
  exact not_isSigma2InfSmall_free_pathGraph_three (isSigma2InfSmall_mono hsub h4)

end Sigma2Inf

end Papers.arxiv_2512_09832
