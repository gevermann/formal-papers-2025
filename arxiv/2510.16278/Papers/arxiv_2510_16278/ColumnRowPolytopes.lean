module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Vallejo, Pedro David Sánchez
   Salazar, "On the computation of Kronecker coefficients I: column-row polytopes",
   arXiv:2510.16278, https://arxiv.org/abs/2510.16278. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Plactic.Knuth
public import PaperLib.Combinatorics.Young.ColumnInsertion
public import PaperLib.Combinatorics.Young.MatrixRSK
public import Papers.arxiv_2510_16278.Defs
public import Papers.arxiv_2510_16278.WordInsertion
public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.Combinatorics.Young.Partitions

import PaperLib.Combinatorics.Plactic.Basic
import PaperLib.Combinatorics.Young.TableauProduct
import Papers.arxiv_2510_16278.RobinsonTaulbee

/-!
# Three-Way Contingency Tables, Iterated RSK, and Column-Row Polytopes

This module formalizes Sections 4 and 5 (up to `\label{teor:cr-poli}`) of *On the computation of
Kronecker coefficients I: column-row polytopes* (`arXiv:2510.16278`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_16278.foldProdLREquiv`: iterated Fulton column-insertion
  Littlewood–Richardson bijection folding a sequence of semistandard tableaux `(P_k)` into a
  product tableau `P` and a Littlewood–Richardson multitableau `S`.
* `Papers.arxiv_2510_16278.contingencyTablesEquiv`: explicit bijection between three-way
  contingency tables `contingencyTables lam mu tau` and triples `(Q, P, (T, S))` in the disjoint
  union over `alpha, beta : n.Partition`, together with dominance, transpose symmetry, and
  vertically/horizontally stacked RSK identities (`matCol`, `matRow`).
* `Papers.arxiv_2510_16278.contingencyTablesEquiv_P_eq_canonicalRows_iff`,
  `Papers.arxiv_2510_16278.contingencyTablesEquiv_Q_eq_canonicalRows_iff`: linear matrix
  criteria characterizing when `P = C(mu)` or `Q = C(lam)`.
* `Papers.arxiv_2510_16278.crPolytopeIntEquiv`,
  `Papers.arxiv_2510_16278.lrMultitableauCount_eq_intPointCount_crPolytope`: restriction of the
  three-way correspondence to integer points of the column-row polytope `crPolytope lam mu tau` and
  `LRMultitableauPair`, proving `lr(lam, mu; tau) = # CR(lam, mu; tau)`.

## Source correspondence

`computing_kronecker_2.tex` (`arXiv:2510.16278`):
* `\label{teor:rsk-3}` & `\label{ecua:corresp}`: `foldProdLREquiv`, `contingencyTablesEquiv`,
  `contingencyTablesEquiv_dominates`, `contingencyTablesEquiv_transpose3`,
  `contingencyTablesEquiv_P_toRows`, `contingencyTablesEquiv_Q_toRows`.
* `\label{prop:column-conditions}`: `contingencyTablesEquiv_P_eq_canonicalRows_iff`,
  `contingencyTablesEquiv_beta_eq_iff`, `contingencyTablesEquiv_P_eq_highestWeight_iff`.
* `\label{prop:row-conditions}`: `contingencyTablesEquiv_Q_eq_canonicalRows_iff`,
  `contingencyTablesEquiv_alpha_eq_iff`, `contingencyTablesEquiv_Q_eq_highestWeight_iff`.
* `\label{teor:cr-poli}`: `crPolytopeIntEquiv`, `lrMultitableauCount_eq_intPointCount_crPolytope`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2510_16278

/-! ### Iterated Littlewood–Richardson product bijection -/

section IteratedLRProduct

private lemma heq_ssyt_iff_toRows_eq {μ ν : YoungDiagram} (T : SemistandardYoungTableau μ)
    (U : SemistandardYoungTableau ν) : (μ = ν ∧ HEq T U) ↔ T.toRows = U.toRows :=
  ⟨fun ⟨h1, h2⟩ ↦ by subst h1; cases eq_of_heq h2; rfl, fun hr ↦ by
    have hsh := SemistandardYoungTableau.eq_of_toRows_eq hr; subst hsh
    exact ⟨rfl, heq_of_eq (SemistandardYoungTableau.toRows_injective hr)⟩⟩

private def lrTableauCast {a₁ a₂ b₁ b₂ c₁ c₂ : YoungDiagram} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (hc : c₁ = c₂) (T : TauCeti.LRTableau a₁ b₁ c₁) : TauCeti.LRTableau a₂ b₂ c₂ :=
  ha ▸ hb ▸ hc ▸ T

private theorem lrTableauCast_entry {a₁ a₂ b₁ b₂ c₁ c₂ : YoungDiagram} (ha : a₁ = a₂)
    (hb : b₁ = b₂) (hc : c₁ = c₂) (T : TauCeti.LRTableau a₁ b₁ c₁) (i j : ℕ) :
    (lrTableauCast ha hb hc T).1.entry i j = T.1.entry i j := by
  subst ha hb hc; rfl

private theorem lrTableau_heq {a₁ a₂ b₁ b₂ c₁ c₂ : YoungDiagram} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (hc : c₁ = c₂) {t₁ : TauCeti.LRTableau a₁ b₁ c₁} {t₂ : TauCeti.LRTableau a₂ b₂ c₂}
    (he : ∀ i j, t₁.1.entry i j = t₂.1.entry i j) : HEq t₁ t₂ := by
  subst ha hb hc
  exact heq_of_eq (Subtype.ext (TauCeti.SkewSemistandardYoungTableau.ext he))

private def lrMultitableauInit {r : ℕ} {lam : YoungDiagram} {g : Fin (r + 1) → YoungDiagram}
    (T : LRMultitableau lam g) :
    LRMultitableau (T.chain (Fin.last r).castSucc) (fun k : Fin r ↦ g k.castSucc) where
  chain i := T.chain i.castSucc
  chain_zero := T.chain_zero
  chain_last := rfl
  tabs k := lrTableauCast rfl (congrArg T.chain (Fin.castSucc_succ k)) rfl (T.tabs k.castSucc)

private theorem lrMultitableauInit_tabs {r : ℕ} {lam : YoungDiagram}
    {g : Fin (r + 1) → YoungDiagram} (T : LRMultitableau lam g) (k : Fin r) (i j : ℕ) :
    ((lrMultitableauInit T).tabs k).1.entry i j = (T.tabs k.castSucc).1.entry i j :=
  lrTableauCast_entry _ _ _ _ i j

private def snocChain {r : ℕ} (lam : YoungDiagram) (c : Fin (r + 1) → YoungDiagram)
    (i : Fin (r + 2)) : YoungDiagram :=
  if h : i.1 ≤ r then c ⟨i.1, Nat.lt_succ_of_le h⟩ else lam

private theorem snocChain_castSucc {r : ℕ} (lam : YoungDiagram) (c : Fin (r + 1) → YoungDiagram)
    (i : Fin (r + 1)) : snocChain lam c i.castSucc = c i := by
  dsimp only [snocChain]
  split_ifs with h
  · rfl
  · exact absurd (Nat.lt_succ_iff.mp i.isLt) h

private theorem snocChain_last {r : ℕ} (lam : YoungDiagram) (c : Fin (r + 1) → YoungDiagram) :
    snocChain lam c (Fin.last (r + 1)) = lam := by
  dsimp only [snocChain]
  split_ifs with h
  · exact absurd h (by simp)
  · rfl

private def lrMultitableauSnoc {r : ℕ} {D lam : YoungDiagram} {g : Fin (r + 1) → YoungDiagram}
    (tL : TauCeti.LRTableau D lam (g (Fin.last r)))
    (T' : LRMultitableau D (fun k : Fin r ↦ g k.castSucc)) : LRMultitableau lam g where
  chain := snocChain lam T'.chain
  chain_zero := (snocChain_castSucc lam T'.chain 0).trans T'.chain_zero
  chain_last := snocChain_last lam T'.chain
  tabs k := if hk : k.1 < r then
    lrTableauCast (snocChain_castSucc lam T'.chain (⟨k.1, hk⟩ : Fin r).castSucc).symm
      (snocChain_castSucc lam T'.chain (⟨k.1, hk⟩ : Fin r).succ).symm rfl (T'.tabs ⟨k.1, hk⟩)
  else
    have hkr : k = Fin.last r := Fin.ext (by simp; omega)
    lrTableauCast (hkr ▸ (snocChain_castSucc lam T'.chain (Fin.last r)).trans T'.chain_last).symm
      (hkr ▸ (congrArg (snocChain lam T'.chain) (Fin.succ_last r)).trans
        (snocChain_last lam T'.chain)).symm (congrArg g hkr.symm) tL

private theorem lrMultitableauSnoc_tabs_last {r : ℕ} {D lam : YoungDiagram}
    {g : Fin (r + 1) → YoungDiagram} (tL : TauCeti.LRTableau D lam (g (Fin.last r)))
    (T' : LRMultitableau D (fun k : Fin r ↦ g k.castSucc)) (i j : ℕ) :
    ((lrMultitableauSnoc tL T').tabs (Fin.last r)).1.entry i j = tL.1.entry i j := by
  dsimp only [lrMultitableauSnoc]
  split_ifs with h
  · exact absurd h (by simp)
  · exact lrTableauCast_entry _ _ _ _ i j

private theorem lrMultitableauSnoc_tabs_of_lt {r : ℕ} {D lam : YoungDiagram}
    {g : Fin (r + 1) → YoungDiagram} (tL : TauCeti.LRTableau D lam (g (Fin.last r)))
    (T' : LRMultitableau D (fun k : Fin r ↦ g k.castSucc)) {k : Fin (r + 1)} (hk : k.1 < r)
    (i j : ℕ) : ((lrMultitableauSnoc tL T').tabs k).1.entry i j =
      (T'.tabs ⟨k.1, hk⟩).1.entry i j := by
  dsimp only [lrMultitableauSnoc]
  split_ifs
  exact lrTableauCast_entry _ _ _ _ i j

private def lrMultitableauSuccEquivDiag {r : ℕ} (lam : YoungDiagram)
    (gamma : Fin (r + 1) → YoungDiagram) :
    LRMultitableau lam gamma ≃
      Σ D : YoungDiagram,
        TauCeti.LRTableau D lam (gamma (Fin.last r)) ×
          LRMultitableau D (fun k : Fin r ↦ gamma k.castSucc) where
  toFun T := ⟨T.chain (Fin.last r).castSucc,
    lrTableauCast rfl ((congrArg T.chain (Fin.succ_last r)).trans T.chain_last) rfl
      (T.tabs (Fin.last r)), lrMultitableauInit T⟩
  invFun p := lrMultitableauSnoc p.2.1 p.2.2
  left_inv T := by
    have hc : (lrMultitableauSnoc (lrTableauCast rfl ((congrArg T.chain (Fin.succ_last r)).trans
        T.chain_last) rfl (T.tabs (Fin.last r))) (lrMultitableauInit T)).chain = T.chain :=
      funext <| Fin.lastCases ((snocChain_last _ _).trans T.chain_last.symm)
        (fun i ↦ snocChain_castSucc _ _ i)
    refine LRMultitableau.ext hc (Function.hfunext rfl fun k₁ k₂ hk ↦ ?_)
    obtain rfl := eq_of_heq hk; clear hk
    refine lrTableau_heq (congrFun hc k₁.castSucc) (congrFun hc k₁.succ) rfl fun i j ↦ ?_
    by_cases hlt : k₁.1 < r
    · rw [lrMultitableauSnoc_tabs_of_lt _ _ hlt, lrMultitableauInit_tabs]; rfl
    · obtain rfl : k₁ = Fin.last r := Fin.ext (by simp; omega)
      rw [lrMultitableauSnoc_tabs_last, lrTableauCast_entry]
  right_inv p := by
    rcases p with ⟨D₁, t₁, T₁⟩
    have hD : (lrMultitableauSnoc t₁ T₁).chain (Fin.last r).castSucc = D₁ :=
      (snocChain_castSucc lam T₁.chain (Fin.last r)).trans T₁.chain_last
    refine Sigma.ext hD ?_
    have hPair {E₁ E₂ : YoungDiagram} (hE : E₁ = E₂)
        {t₁ : TauCeti.LRTableau E₁ lam (gamma (Fin.last r))}
        {t₂ : TauCeti.LRTableau E₂ lam (gamma (Fin.last r))}
        {T₁ : LRMultitableau E₁ (fun k : Fin r ↦ gamma k.castSucc)}
        {T₂ : LRMultitableau E₂ (fun k : Fin r ↦ gamma k.castSucc)}
        (ht : ∀ i j, t₁.1.entry i j = t₂.1.entry i j) (hc : T₁.chain = T₂.chain)
        (hT : ∀ k i j, (T₁.tabs k).1.entry i j = (T₂.tabs k).1.entry i j) :
        HEq (t₁, T₁) (t₂, T₂) := by
      subst hE
      refine heq_of_eq (Prod.ext (Subtype.ext (TauCeti.SkewSemistandardYoungTableau.ext ht))
        (LRMultitableau.ext hc (Function.hfunext rfl fun k₁ k₂ hk ↦ ?_)))
      obtain rfl := eq_of_heq hk
      exact lrTableau_heq (congrFun hc k₁.castSucc) (congrFun hc k₁.succ) rfl (hT k₁)
    exact hPair hD
      (fun i j ↦ by rw [lrTableauCast_entry, lrMultitableauSnoc_tabs_last])
      (funext fun i ↦ snocChain_castSucc lam T₁.chain i)
      (fun k i j ↦ by rw [lrMultitableauInit_tabs, lrMultitableauSnoc_tabs_of_lt _ _ k.isLt]; rfl)

private def piFinSuccEquiv {r : ℕ} (gamma : Fin (r + 1) → YoungDiagram) :
    (∀ k : Fin (r + 1), SemistandardYoungTableau (gamma k)) ≃
      (∀ k : Fin r, SemistandardYoungTableau (gamma k.castSucc)) ×
        SemistandardYoungTableau (gamma (Fin.last r)) where
  toFun Pseq := (fun k ↦ Pseq k.castSucc, Pseq (Fin.last r))
  invFun p := Fin.lastCases (motive := fun k ↦ SemistandardYoungTableau (gamma k)) p.2 p.1
  left_inv Pseq := funext <| Fin.lastCases Fin.lastCases_last
    (fun k ↦ Fin.lastCases_castSucc k)
  right_inv p := Prod.ext (funext fun k ↦ by dsimp only; exact Fin.lastCases_castSucc k)
    (by dsimp only; exact Fin.lastCases_last)

private def sigmaProdReassoc {α : Type*} (B : α → Type*) (C : α → Type*) (D : Type*) :
    (Σ a : α, B a × C a) × D ≃ Σ a : α, (B a × D) × C a where
  toFun x := ⟨x.1.1, (x.1.2.1, x.2), x.1.2.2⟩
  invFun y := (⟨y.1, y.2.1.1, y.2.2⟩, y.2.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def sigmaProdSwapReassoc {α β : Type*} (B : β → Type*) (C : α → β → Type*)
    (E : α → Type*) :
    (Σ a : α, (Σ b : β, B b × C a b) × E a) ≃
      Σ b : β, B b × Σ a : α, C a b × E a where
  toFun x := ⟨x.2.1.1, x.2.1.2.1, ⟨x.1, x.2.1.2.2, x.2.2⟩⟩
  invFun y := ⟨y.2.2.1, ⟨y.1, y.2.1, y.2.2.2.1⟩, y.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def foldProdLRZeroEquiv (gamma : Fin 0 → YoungDiagram) :
    (∀ k : Fin 0, SemistandardYoungTableau (gamma k)) ≃
      Σ alpha : YoungDiagram, SemistandardYoungTableau alpha × LRMultitableau alpha gamma where
  toFun _ := ⟨⊥, SemistandardYoungTableau.highestWeight ⊥, ⟨fun _ ↦ ⊥, rfl, rfl, fun k ↦ k.elim0⟩⟩
  invFun _ k := k.elim0
  left_inv Pseq := funext fun k ↦ k.elim0
  right_inv x := by
    rcases x with ⟨alpha, P, T⟩
    have hbot : ⊥ = alpha := T.chain_zero.symm.trans T.chain_last
    subst hbot
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    · exact SemistandardYoungTableau.toRows_injective
        (by simp [SemistandardYoungTableau.toRows_bot])
    · exact LRMultitableau.ext (funext fun i ↦ by rw [Fin.eq_zero i, T.chain_zero])
        (Function.hfunext rfl fun k _ _ ↦ k.elim0)

/-- Iterated Fulton column-insertion Littlewood–Richardson bijection folding a sequence of
semistandard Young tableaux `(P_0, …, P_{r-1})` of shapes `gamma k` into a product tableau `P` of
shape `alpha` and a Littlewood–Richardson multitableau of shape `alpha` and content `gamma`. -/
noncomputable def foldProdLREquiv : (r : ℕ) → (gamma : Fin r → YoungDiagram) →
    (∀ k : Fin r, SemistandardYoungTableau (gamma k)) ≃
      Σ alpha : YoungDiagram, SemistandardYoungTableau alpha × LRMultitableau alpha gamma
  | 0, gamma => foldProdLRZeroEquiv gamma
  | r + 1, gamma =>
    ((piFinSuccEquiv gamma).trans
      ((foldProdLREquiv r (fun k ↦ gamma k.castSucc)).prodCongr (Equiv.refl _))).trans
      (((sigmaProdReassoc _ _ _).trans
        (Equiv.sigmaCongrRight fun D ↦
          (SemistandardYoungTableau.prodLREquiv D (gamma (Fin.last r))).prodCongr
            (Equiv.refl _))).trans
        ((sigmaProdSwapReassoc _ _ _).trans
          (Equiv.sigmaCongrRight fun alpha ↦
            Equiv.prodCongr (Equiv.refl _) (lrMultitableauSuccEquivDiag alpha gamma).symm)))

private theorem foldProdLREquiv_succ_snd_fst {r : ℕ} (gamma : Fin (r + 1) → YoungDiagram)
    (Pseq : ∀ k : Fin (r + 1), SemistandardYoungTableau (gamma k)) :
    let ih := foldProdLREquiv r (fun k ↦ gamma k.castSucc) (fun k ↦ Pseq k.castSucc)
    let step := SemistandardYoungTableau.prodLREquiv ih.1 (gamma (Fin.last r))
      (ih.2.1, Pseq (Fin.last r))
    (foldProdLREquiv (r + 1) gamma Pseq).1 = step.1 ∧
      HEq (foldProdLREquiv (r + 1) gamma Pseq).2.1 step.2.1 := by
  dsimp only
  simp only [foldProdLREquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.sigmaCongrRight_apply, piFinSuccEquiv, sigmaProdReassoc,
    sigmaProdSwapReassoc, Equiv.coe_fn_mk]
  exact ⟨rfl, HEq.rfl⟩

/-- The insertion tableau of `foldProdLREquiv` coincides with Schensted insertion of the
concatenated column words `(Pseq b.rev).colWord` from `b = 0` to `r - 1`. -/
theorem foldProdLREquiv_snd_fst_toRows (r : ℕ) (gamma : Fin r → YoungDiagram)
    (Pseq : ∀ k : Fin r, SemistandardYoungTableau (gamma k)) :
    (foldProdLREquiv r gamma Pseq).2.1.toRows =
      Plactic.insertionTableau ((List.finRange r).flatMap fun b ↦ (Pseq b.rev).colWord) := by
  induction r with
  | zero =>
    simp [foldProdLREquiv, foldProdLRZeroEquiv, SemistandardYoungTableau.toRows_bot]
  | succ r ih =>
    have hsucc := foldProdLREquiv_succ_snd_fst gamma Pseq
    dsimp only at hsucc
    have hrows_eq : (foldProdLREquiv (r + 1) gamma Pseq).2.1.toRows =
        (SemistandardYoungTableau.prodLREquiv
          (foldProdLREquiv r (fun k ↦ gamma k.castSucc) (fun k ↦ Pseq k.castSucc)).1
          (gamma (Fin.last r))
          ((foldProdLREquiv r (fun k ↦ gamma k.castSucc) (fun k ↦ Pseq k.castSucc)).2.1,
            Pseq (Fin.last r))).2.1.toRows :=
      (heq_ssyt_iff_toRows_eq _ _).mp hsucc
    rw [hrows_eq, SemistandardYoungTableau.prodLREquiv_snd_fst_eq_insertionTableau]
    set P' := (foldProdLREquiv r (fun k ↦ gamma k.castSucc) (fun k ↦ Pseq k.castSucc)).2.1
    have hkeq : Plactic.KnuthEquiv (Plactic.rowReadingWord P'.toRows)
        ((List.finRange r).flatMap fun b ↦ (Pseq b.rev.castSucc).colWord) := by
      rw [Plactic.knuthEquiv_iff_insertionTableau_eq,
        Plactic.insertionTableau_rowReadingWord P'.isTableauRows_toRows]
      exact ih (fun k ↦ gamma k.castSucc) (fun k ↦ Pseq k.castSucc)
    have hflat : (List.finRange (r + 1)).flatMap (fun b ↦ (Pseq b.rev).colWord) =
        (Pseq (Fin.last r)).colWord ++
          (List.finRange r).flatMap fun b ↦ (Pseq b.rev.castSucc).colWord := by
      rw [List.finRange_succ, List.flatMap_cons, Fin.rev_zero, List.flatMap_map]
      congr 1
      refine List.flatMap_congr fun b _ ↦ ?_
      rw [Fin.rev_succ]
    rw [hflat]
    exact Plactic.knuthEquiv_imp_insertionTableau_eq
      ((Plactic.knuthEquiv_refl _).append hkeq)

/-- The content of the product tableau produced by `foldProdLREquiv` is the sum of the contents
of the factor tableaux `Pseq k`. -/
@[simp, grind =]
theorem content_foldProdLREquiv_snd_fst (r : ℕ) (gamma : Fin r → YoungDiagram)
    (Pseq : ∀ k : Fin r, SemistandardYoungTableau (gamma k)) (a : ℕ) :
    (foldProdLREquiv r gamma Pseq).2.1.content a = ∑ k : Fin r, (Pseq k).content a := by
  induction r with
  | zero =>
    simp [foldProdLREquiv, foldProdLRZeroEquiv, SemistandardYoungTableau.content_apply]
  | succ r ih =>
    have hsucc := foldProdLREquiv_succ_snd_fst gamma Pseq
    dsimp only at hsucc
    set res := foldProdLREquiv r (fun k ↦ gamma k.castSucc) (fun k ↦ Pseq k.castSucc)
    set step := SemistandardYoungTableau.prodLREquiv res.1 (gamma (Fin.last r))
      (res.2.1, Pseq (Fin.last r))
    have hrows_eq : (foldProdLREquiv (r + 1) gamma Pseq).2.1.toRows = step.2.1.toRows :=
      (heq_ssyt_iff_toRows_eq _ _).mp hsucc
    have hcnt_eq : (foldProdLREquiv (r + 1) gamma Pseq).2.1.content a = step.2.1.content a := by
      simp only [← SemistandardYoungTableau.count_flatten_toRows, hrows_eq]
    rw [hcnt_eq, SemistandardYoungTableau.content_prodLREquiv_snd_fst,
      ih (fun k ↦ gamma k.castSucc) (fun k ↦ Pseq k.castSucc), Fin.sum_univ_castSucc]

/-- The outer shape of `foldProdLREquiv r gamma Pseq` has cardinality `∑ k, (gamma k).card`. -/
@[simp, grind =]
theorem card_foldProdLREquiv_fst (r : ℕ) (gamma : Fin r → YoungDiagram)
    (Pseq : ∀ k : Fin r, SemistandardYoungTableau (gamma k)) :
    (foldProdLREquiv r gamma Pseq).1.card = ∑ k : Fin r, (gamma k).card :=
  (foldProdLREquiv r gamma Pseq).2.2.card_eq_sum

end IteratedLRProduct

/-! ### Three-way contingency tables and RSK correspondence -/

section Section4RSK3

private lemma sum_eq_card_of_content_eq_rowLen {n : ℕ} {lam : n.Partition} {D : YoungDiagram}
    {Q : SemistandardYoungTableau D} (hQ : ⇑Q.content = (YoungDiagram.ofPartition lam).rowLen) :
    D.card = n := by
  have hlt : ∀ c ∈ D.cells, Q c.1 c.2 < lam.parts.card := fun c hc ↦ by
    have hpos : 0 < Q.content (Q c.1 c.2) := by
      rw [SemistandardYoungTableau.content_apply]
      exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
    rw [hQ, ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.colLen_zero_ofPartition] at hpos
    exact hpos
  rw [← SemistandardYoungTableau.sum_content_eq_card hlt]
  simp_rw [hQ]
  rw [← YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition lam)
    (YoungDiagram.colLen_zero_ofPartition lam).le, YoungDiagram.card_ofPartition]

private noncomputable def matrixRSKTableauEquiv (p q : ℕ) :
    Matrix (Fin p) (Fin q) ℕ ≃
      Σ γ : YoungDiagram,
        {P : SemistandardYoungTableau γ // ∀ x, q ≤ x → P.content x = 0} ×
          {Q : SemistandardYoungTableau γ // ∀ x, p ≤ x → Q.content x = 0} :=
  let toFun : Matrix (Fin p) (Fin q) ℕ →
      Σ γ : YoungDiagram,
        {P : SemistandardYoungTableau γ // ∀ x, q ≤ x → P.content x = 0} ×
          {Q : SemistandardYoungTableau γ // ∀ x, p ≤ x → Q.content x = 0} :=
    fun B ↦
      let rsk := Matrix.rskRowsEquiv p q B
      let γ := rsk.1.1.tableauShape rsk.2.1
      have hsh : rsk.1.2.tableauShape rsk.2.2.1 = γ := by
        apply YoungDiagram.rowLen_injective
        funext i
        rw [← SemistandardYoungTableau.length_getD_toRows
            (SemistandardYoungTableau.ofRows rsk.1.2 rsk.2.2.1),
          SemistandardYoungTableau.toRows_ofRows, ← rsk.2.2.2.1,
          ← SemistandardYoungTableau.toRows_ofRows rsk.1.1 rsk.2.1,
          SemistandardYoungTableau.length_getD_toRows]
      let P := SemistandardYoungTableau.ofRows rsk.1.1 rsk.2.1
      let Q := SemistandardYoungTableau.ofRowsOfShape γ rsk.1.2 rsk.2.2.1
        (by rw [← List.rowLens_tableauShape rsk.1.2 rsk.2.2.1, hsh])
      ⟨γ,
        ⟨P, fun x hx ↦ by
          rw [← SemistandardYoungTableau.count_flatten_toRows, List.count_eq_zero]
          intro hmem
          rw [SemistandardYoungTableau.toRows_ofRows] at hmem
          exact absurd (rsk.2.2.2.2.1 x hmem) (not_lt.mpr hx)⟩,
        ⟨Q, fun x hx ↦ by
          rw [← SemistandardYoungTableau.count_flatten_toRows, List.count_eq_zero]
          intro hmem
          rw [SemistandardYoungTableau.toRows_ofRowsOfShape] at hmem
          exact absurd (rsk.2.2.2.2.2 x hmem) (not_lt.mpr hx)⟩⟩
  let invFun : (Σ γ : YoungDiagram,
      {P : SemistandardYoungTableau γ // ∀ x, q ≤ x → P.content x = 0} ×
        {Q : SemistandardYoungTableau γ // ∀ x, p ≤ x → Q.content x = 0}) →
      Matrix (Fin p) (Fin q) ℕ :=
    fun z ↦ (Matrix.rskRowsEquiv p q).symm ⟨(z.2.1.1.toRows, z.2.2.1.toRows),
      z.2.1.1.isTableauRows_toRows, z.2.2.1.isTableauRows_toRows,
      fun i ↦ by
        rw [SemistandardYoungTableau.length_getD_toRows,
          SemistandardYoungTableau.length_getD_toRows],
      fun x hx ↦ by_contra fun hge ↦ by
        have hpos := List.count_pos_iff.mpr hx
        rw [SemistandardYoungTableau.count_flatten_toRows] at hpos
        have := z.2.1.2 x (not_lt.mp hge); omega,
      fun x hx ↦ by_contra fun hge ↦ by
        have hpos := List.count_pos_iff.mpr hx
        rw [SemistandardYoungTableau.count_flatten_toRows] at hpos
        have := z.2.2.2 x (not_lt.mp hge); omega⟩
  { toFun := toFun
    invFun := invFun
    left_inv := fun B ↦ by
      dsimp only [toFun, invFun]
      exact (congrArg (Matrix.rskRowsEquiv p q).symm (Subtype.ext (Prod.ext
        (SemistandardYoungTableau.toRows_ofRows _ _)
        (SemistandardYoungTableau.toRows_ofRowsOfShape _ _ _ _)))).trans
          ((Matrix.rskRowsEquiv p q).symm_apply_apply B)
    right_inv := fun ⟨γ, ⟨P, hP⟩, ⟨Q, hQ⟩⟩ ↦ by
      dsimp only [toFun, invFun]
      set B := (Matrix.rskRowsEquiv p q).symm ⟨(P.toRows, Q.toRows),
        P.isTableauRows_toRows, Q.isTableauRows_toRows,
        fun i ↦ by
          rw [SemistandardYoungTableau.length_getD_toRows,
            SemistandardYoungTableau.length_getD_toRows],
        fun x hx ↦ by_contra fun hge ↦ by
          have hpos := List.count_pos_iff.mpr hx
          rw [SemistandardYoungTableau.count_flatten_toRows] at hpos
          have := hP x (not_lt.mp hge); omega,
        fun x hx ↦ by_contra fun hge ↦ by
          have hpos := List.count_pos_iff.mpr hx
          rw [SemistandardYoungTableau.count_flatten_toRows] at hpos
          have := hQ x (not_lt.mp hge); omega⟩
      have hr : (Matrix.rskRowsEquiv p q B : List (List ℕ) × List (List ℕ)) =
          (P.toRows, Q.toRows) :=
        congrArg Subtype.val ((Matrix.rskRowsEquiv p q).apply_symm_apply _)
      have hr1 : (Matrix.rskRowsEquiv p q B).1.1 = P.toRows := congrArg Prod.fst hr
      have hr2 : (Matrix.rskRowsEquiv p q B).1.2 = Q.toRows := congrArg Prod.snd hr
      have hPto : (SemistandardYoungTableau.ofRows (Matrix.rskRowsEquiv p q B).1.1
          (Matrix.rskRowsEquiv p q B).2.1).toRows = P.toRows :=
        (SemistandardYoungTableau.toRows_ofRows _ _).trans hr1
      have hγ : ((Matrix.rskRowsEquiv p q B).1.1.tableauShape
          (Matrix.rskRowsEquiv p q B).2.1) = γ :=
        SemistandardYoungTableau.eq_of_toRows_eq hPto
      have hsub : ∀ {γ' : YoungDiagram} (h : γ' = γ)
          (P' : SemistandardYoungTableau γ') (Q' : SemistandardYoungTableau γ')
          (hP'' : ∀ x, q ≤ x → P'.content x = 0) (hQ'' : ∀ x, p ≤ x → Q'.content x = 0),
          P'.toRows = P.toRows → Q'.toRows = Q.toRows →
          (⟨γ', ⟨P', hP''⟩, ⟨Q', hQ''⟩⟩ :
            Σ δ : YoungDiagram,
              {P : SemistandardYoungTableau δ // ∀ x, q ≤ x → P.content x = 0} ×
                {Q : SemistandardYoungTableau δ // ∀ x, p ≤ x → Q.content x = 0}) =
          ⟨γ, ⟨P, hP⟩, ⟨Q, hQ⟩⟩ := by
        intro γ' h P' Q' hP'' hQ'' hp hq
        subst h
        have hp' := SemistandardYoungTableau.toRows_injective hp
        have hq' := SemistandardYoungTableau.toRows_injective hq
        subst hp' hq'
        rfl
      exact hsub hγ _ _ _ _ hPto
        ((SemistandardYoungTableau.toRows_ofRowsOfShape _ _ _ _).trans hr2) }

private theorem matrixRSKTableauEquiv_P_toRows {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℕ) :
    (matrixRSKTableauEquiv p q B).2.1.1.toRows = (Matrix.rskRowsEquiv p q B).1.1 :=
  SemistandardYoungTableau.toRows_ofRows _ _

private theorem matrixRSKTableauEquiv_Q_toRows {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℕ) :
    (matrixRSKTableauEquiv p q B).2.2.1.toRows = (Matrix.rskRowsEquiv p q B).1.2 :=
  SemistandardYoungTableau.toRows_ofRowsOfShape _ _ _ _

private theorem matrixRSKTableauEquiv_card {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℕ) :
    (matrixRSKTableauEquiv p q B).1.card = ∑ i : Fin p, ∑ j : Fin q, B i j := by
  rw [← (matrixRSKTableauEquiv p q B).2.1.1.length_flatten_toRows,
    matrixRSKTableauEquiv_P_toRows, Matrix.rskRowsEquiv_apply_coe,
    (TauCeti.flatten_robinsonSchenstedKnuth_fst_perm B.toTwoLineArray).length_eq,
    List.length_map, Matrix.length_toTwoLineArray]

private theorem matrixRSKTableauEquiv_P_content {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℕ)
    (j : Fin q) : (matrixRSKTableauEquiv p q B).2.1.1.content j.1 = ∑ i : Fin p, B i j := by
  rw [← SemistandardYoungTableau.count_flatten_toRows, matrixRSKTableauEquiv_P_toRows,
    Matrix.rskRowsEquiv_apply_coe, Matrix.count_flatten_robinsonSchenstedKnuth_toTwoLineArray_fst]

private theorem matrixRSKTableauEquiv_Q_content {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℕ)
    (i : Fin p) : (matrixRSKTableauEquiv p q B).2.2.1.content i.1 = ∑ j : Fin q, B i j := by
  rw [← SemistandardYoungTableau.count_flatten_toRows, matrixRSKTableauEquiv_Q_toRows,
    Matrix.rskRowsEquiv_apply_coe, Matrix.count_flatten_robinsonSchenstedKnuth_toTwoLineArray_snd]

private def piSigmaSplitEquiv {r : ℕ} (F : YoungDiagram → Type*)
    (hcard : Fin r → ℕ) :
    {f : (k : Fin r) → Σ γ : YoungDiagram, F γ // ∀ k, (f k).1.card = hcard k} ≃
      Σ gamma : (k : Fin r) → {D : YoungDiagram // D.card = hcard k},
        (k : Fin r) → F (gamma k).1 where
  toFun f := ⟨fun k ↦ ⟨(f.1 k).1, f.2 k⟩, fun k ↦ (f.1 k).2⟩
  invFun z := ⟨fun k ↦ ⟨(z.1 k).1, z.2 k⟩, fun k ↦ (z.1 k).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def pairProdSubtypeEquiv {r : ℕ} {γ : Fin r → YoungDiagram}
    (A B : ∀ k, SemistandardYoungTableau (γ k) → Prop) :
    ((k : Fin r) →
        {P : SemistandardYoungTableau (γ k) // A k P} ×
          {Q : SemistandardYoungTableau (γ k) // B k Q}) ≃
      {Qseq : ∀ k, SemistandardYoungTableau (γ k) // ∀ k, B k (Qseq k)} ×
        {Pseq : ∀ k, SemistandardYoungTableau (γ k) // ∀ k, A k (Pseq k)} where
  toFun f := (⟨fun k ↦ (f k).2.1, fun k ↦ (f k).2.2⟩,
    ⟨fun k ↦ (f k).1.1, fun k ↦ (f k).1.2⟩)
  invFun p k := (⟨p.2.1 k, p.2.2 k⟩, ⟨p.1.1 k, p.1.2 k⟩)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem fold_content_eq_rowLen_iff {n r : ℕ} (lam : n.Partition)
    (gamma : Fin r → YoungDiagram) (Pseq : ∀ k : Fin r, SemistandardYoungTableau (gamma k)) :
    ((∀ k x, lam.parts.card ≤ x → (Pseq k).content x = 0) ∧
        ∀ i : Fin lam.parts.card, ∑ k : Fin r, (Pseq k).content i.1 = partVec lam i) ↔
      ⇑(foldProdLREquiv r gamma Pseq).2.1.content = (YoungDiagram.ofPartition lam).rowLen := by
  constructor
  · rintro ⟨hbdd, hsum⟩
    funext a
    rw [content_foldProdLREquiv_snd_fst]
    by_cases ha : a < lam.parts.card
    · exact (hsum ⟨a, ha⟩).trans (partVec_apply lam ⟨a, ha⟩)
    · rw [Finset.sum_eq_zero fun k _ ↦ hbdd k a (not_lt.mp ha)]
      exact ((YoungDiagram.ofPartition lam).rowLen_eq_zero_of_colLen_le
        ((YoungDiagram.colLen_zero_ofPartition lam).trans_le (not_lt.mp ha))).symm
  · intro hcnt
    refine ⟨fun k x hx ↦ ?_, fun i ↦ ?_⟩
    · have hzero : ∑ j : Fin r, (Pseq j).content x = 0 := by
        rw [← content_foldProdLREquiv_snd_fst, hcnt]
        exact (YoungDiagram.ofPartition lam).rowLen_eq_zero_of_colLen_le
          ((YoungDiagram.colLen_zero_ofPartition lam).trans_le hx)
      exact Finset.sum_eq_zero_iff.mp hzero k (Finset.mem_univ k)
    · have hi := congrFun hcnt i.1
      rwa [content_foldProdLREquiv_snd_fst, ← partVec_apply lam i] at hi

private def foldDiagCast {r : ℕ} {lam D₁ D₂ : YoungDiagram} (h : D₁ = D₂)
    {gamma : Fin r → YoungDiagram}
    (x : {Q : SemistandardYoungTableau D₁ // ⇑Q.content = lam.rowLen} × LRMultitableau D₁ gamma) :
    {Q : SemistandardYoungTableau D₂ // ⇑Q.content = lam.rowLen} × LRMultitableau D₂ gamma :=
  h ▸ x

private lemma foldDiagCast_heq {r : ℕ} {lam D₁ D₂ : YoungDiagram} (h : D₁ = D₂)
    {gamma : Fin r → YoungDiagram}
    (x : {Q : SemistandardYoungTableau D₁ // ⇑Q.content = lam.rowLen} × LRMultitableau D₁ gamma) :
    HEq (foldDiagCast h x) x := by
  subst h; rfl

private lemma foldDiagCast_fst_toRows {r : ℕ} {lam D₁ D₂ : YoungDiagram} (h : D₁ = D₂)
    {gamma : Fin r → YoungDiagram}
    (x : {Q : SemistandardYoungTableau D₁ // ⇑Q.content = lam.rowLen} × LRMultitableau D₁ gamma) :
    (foldDiagCast h x).1.1.toRows = x.1.1.toRows := by
  subst h; rfl

private lemma foldDiagCast_snd_heq {r : ℕ} {lam D₁ D₂ : YoungDiagram} (h : D₁ = D₂)
    {gamma : Fin r → YoungDiagram}
    (x : {Q : SemistandardYoungTableau D₁ // ⇑Q.content = lam.rowLen} × LRMultitableau D₁ gamma) :
    HEq (foldDiagCast h x).2 x.2 := by
  subst h; rfl

private noncomputable def foldMarginalEquiv {n r : ℕ} (lam : n.Partition)
    (gamma : Fin r → YoungDiagram) :
    {Pseq : ∀ k : Fin r, SemistandardYoungTableau (gamma k) //
        (∀ k x, lam.parts.card ≤ x → (Pseq k).content x = 0) ∧
          ∀ i : Fin lam.parts.card, ∑ k : Fin r, (Pseq k).content i.1 = partVec lam i} ≃
      Σ alpha : n.Partition,
        {Q : SemistandardYoungTableau (YoungDiagram.ofPartition alpha) //
          ⇑Q.content = (YoungDiagram.ofPartition lam).rowLen} ×
          LRMultitableau (YoungDiagram.ofPartition alpha) gamma :=
  let e1 := Equiv.subtypeEquiv (foldProdLREquiv r gamma) (fun Pseq ↦
    fold_content_eq_rowLen_iff lam gamma Pseq)
  let e2 : {x : Σ D : YoungDiagram, SemistandardYoungTableau D × LRMultitableau D gamma //
        ⇑x.2.1.content = (YoungDiagram.ofPartition lam).rowLen} ≃
      Σ D : {D : YoungDiagram // D.card = n},
        {Q : SemistandardYoungTableau D.1 // ⇑Q.content = (YoungDiagram.ofPartition lam).rowLen} ×
          LRMultitableau D.1 gamma :=
    { toFun := fun x ↦ ⟨⟨x.1.1, sum_eq_card_of_content_eq_rowLen x.2⟩,
        ⟨x.1.2.1, x.2⟩, x.1.2.2⟩
      invFun := fun y ↦ ⟨⟨y.1.1, y.2.1.1, y.2.2⟩, y.2.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e3 : (Σ D : {D : YoungDiagram // D.card = n},
        {Q : SemistandardYoungTableau D.1 // ⇑Q.content = (YoungDiagram.ofPartition lam).rowLen} ×
          LRMultitableau D.1 gamma) ≃
      Σ alpha : n.Partition,
        {Q : SemistandardYoungTableau (YoungDiagram.ofPartition alpha) //
          ⇑Q.content = (YoungDiagram.ofPartition lam).rowLen} ×
          LRMultitableau (YoungDiagram.ofPartition alpha) gamma :=
    { toFun := fun z ↦ ⟨z.1.1.toPartition z.1.2,
        foldDiagCast (YoungDiagram.ofPartition_toPartition z.1.2).symm z.2⟩
      invFun := fun z ↦ ⟨⟨YoungDiagram.ofPartition z.1, YoungDiagram.card_ofPartition z.1⟩, z.2⟩
      left_inv := fun ⟨⟨D, hD⟩, x⟩ ↦ by
        refine Sigma.ext (Subtype.ext (YoungDiagram.ofPartition_toPartition hD)) ?_
        exact foldDiagCast_heq _ x
      right_inv := fun ⟨alpha, x⟩ ↦ by
        have h : (YoungDiagram.ofPartition alpha).toPartition
            (YoungDiagram.card_ofPartition alpha) = alpha :=
          YoungDiagram.ofPartition_injective
            (YoungDiagram.ofPartition_toPartition (YoungDiagram.card_ofPartition alpha))
        refine Sigma.ext h ?_
        exact foldDiagCast_heq _ x }
  (e1.trans e2).trans e3

private lemma foldMarginalEquiv_fst {n r : ℕ} (lam : n.Partition) (gamma : Fin r → YoungDiagram)
    (x) : YoungDiagram.ofPartition (foldMarginalEquiv lam gamma x).1 =
      (foldProdLREquiv r gamma x.1).1 := by
  simp only [foldMarginalEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply, Equiv.coe_fn_mk]
  exact YoungDiagram.ofPartition_toPartition _

private lemma foldMarginalEquiv_snd_fst_toRows {n r : ℕ} (lam : n.Partition)
    (gamma : Fin r → YoungDiagram) (x) :
    (foldMarginalEquiv lam gamma x).2.1.1.toRows = (foldProdLREquiv r gamma x.1).2.1.toRows :=
  foldDiagCast_fst_toRows _ _

private lemma foldMarginalEquiv_snd_snd_heq {n r : ℕ} (lam : n.Partition)
    (gamma : Fin r → YoungDiagram) (x) :
    HEq (foldMarginalEquiv lam gamma x).2.2 (foldProdLREquiv r gamma x.1).2.2 :=
  foldDiagCast_snd_heq _ _

private def lrPairReassocEquiv (n r : ℕ) (lam mu : n.Partition) (tau : Fin r → ℕ) :
    (Σ gamma : (k : Fin r) → {D : YoungDiagram // D.card = tau k},
      (Σ alpha : n.Partition,
        {Q : SemistandardYoungTableau (YoungDiagram.ofPartition alpha) //
          ⇑Q.content = (YoungDiagram.ofPartition lam).rowLen} ×
          LRMultitableau (YoungDiagram.ofPartition alpha) (fun k ↦ (gamma k).1)) ×
      (Σ beta : n.Partition,
        {P : SemistandardYoungTableau (YoungDiagram.ofPartition beta) //
          ⇑P.content = (YoungDiagram.ofPartition mu).rowLen} ×
          LRMultitableau (YoungDiagram.ofPartition beta) (fun k ↦ (gamma k).1))) ≃
      Σ alpha beta : n.Partition,
        {Q : SemistandardYoungTableau (YoungDiagram.ofPartition alpha) //
          ⇑Q.content = (YoungDiagram.ofPartition lam).rowLen} ×
        {P : SemistandardYoungTableau (YoungDiagram.ofPartition beta) //
          ⇑P.content = (YoungDiagram.ofPartition mu).rowLen} ×
        LRMultitableauPair (YoungDiagram.ofPartition alpha)
          (YoungDiagram.ofPartition beta) tau where
  toFun x := ⟨x.2.1.1, x.2.2.1, x.2.1.2.1, x.2.2.2.1, ⟨x.1, x.2.1.2.2, x.2.2.2.2⟩⟩
  invFun y := ⟨y.2.2.2.2.1, ⟨y.1, y.2.2.1, y.2.2.2.2.2.1⟩, ⟨y.2.1, y.2.2.2.1, y.2.2.2.2.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def contingencyTablesLevelEquiv {n r : ℕ} (lam mu : n.Partition)
    (tau : Fin r → ℕ) :
    ↥(contingencyTables lam mu tau) ≃
      Σ gamma : (k : Fin r) → {D : YoungDiagram // D.card = tau k},
        {Qseq : ∀ k, SemistandardYoungTableau (gamma k).1 //
          (∀ k x, lam.parts.card ≤ x → (Qseq k).content x = 0) ∧
            ∀ i : Fin lam.parts.card,
              ∑ k : Fin r, (Qseq k).content i.1 = partVec lam i} ×
        {Pseq : ∀ k, SemistandardYoungTableau (gamma k).1 //
          (∀ k x, mu.parts.card ≤ x → (Pseq k).content x = 0) ∧
            ∀ j : Fin mu.parts.card,
              ∑ k : Fin r, (Pseq k).content j.1 = partVec mu j} :=
  let e1 : ↥(contingencyTables lam mu tau) ≃
      {f : (k : Fin r) → Σ γ : YoungDiagram,
          {P : SemistandardYoungTableau γ // ∀ x, mu.parts.card ≤ x → P.content x = 0} ×
            {Q : SemistandardYoungTableau γ // ∀ x, lam.parts.card ≤ x → Q.content x = 0} //
        (∀ i : Fin lam.parts.card, ∑ k : Fin r, (f k).2.2.1.content i.1 = partVec lam i) ∧
          (∀ j : Fin mu.parts.card, ∑ k : Fin r, (f k).2.1.1.content j.1 = partVec mu j) ∧
          (∀ k : Fin r, (f k).1.card = tau k)} :=
    Equiv.subtypeEquiv
      (Equiv.piCongrRight fun _ ↦ matrixRSKTableauEquiv lam.parts.card mu.parts.card)
      fun A ↦ by
        rw [mem_contingencyTables_iff, funext_iff, funext_iff, funext_iff]
        refine and_congr (forall_congr' fun i ↦ ?_)
          (and_congr (forall_congr' fun j ↦ ?_) (forall_congr' fun k ↦ ?_))
        · have h1 : rowMarginal A i = ∑ k : Fin r,
              (matrixRSKTableauEquiv lam.parts.card mu.parts.card (A k)).2.2.1.content i.1 := by
            rw [rowMarginal_apply]
            exact Finset.sum_congr rfl fun k _ ↦ (matrixRSKTableauEquiv_Q_content (A k) i).symm
          change (rowMarginal A i = partVec lam i) ↔
            ((∑ k : Fin r,
              (matrixRSKTableauEquiv lam.parts.card mu.parts.card (A k)).2.2.1.content i.1) =
              partVec lam i)
          rw [h1]
        · have h2 : colMarginal A j = ∑ k : Fin r,
              (matrixRSKTableauEquiv lam.parts.card mu.parts.card (A k)).2.1.1.content j.1 := by
            rw [colMarginal_apply]
            exact Finset.sum_congr rfl fun k _ ↦ (matrixRSKTableauEquiv_P_content (A k) j).symm
          change (colMarginal A j = partVec mu j) ↔
            ((∑ k : Fin r,
              (matrixRSKTableauEquiv lam.parts.card mu.parts.card (A k)).2.1.1.content j.1) =
              partVec mu j)
          rw [h2]
        · have h3 : levelMarginal A k =
              (matrixRSKTableauEquiv lam.parts.card mu.parts.card (A k)).1.card := by
            rw [levelMarginal_apply]
            exact (matrixRSKTableauEquiv_card (A k)).symm
          change (levelMarginal A k = tau k) ↔
            ((matrixRSKTableauEquiv lam.parts.card mu.parts.card (A k)).1.card = tau k)
          rw [h3]
  let e2 : {f : (k : Fin r) → Σ γ : YoungDiagram,
          {P : SemistandardYoungTableau γ // ∀ x, mu.parts.card ≤ x → P.content x = 0} ×
            {Q : SemistandardYoungTableau γ // ∀ x, lam.parts.card ≤ x → Q.content x = 0} //
        (∀ i : Fin lam.parts.card, ∑ k : Fin r, (f k).2.2.1.content i.1 = partVec lam i) ∧
          (∀ j : Fin mu.parts.card, ∑ k : Fin r, (f k).2.1.1.content j.1 = partVec mu j) ∧
          (∀ k : Fin r, (f k).1.card = tau k)} ≃
      Σ gamma : (k : Fin r) → {D : YoungDiagram // D.card = tau k},
        {Qseq : ∀ k, SemistandardYoungTableau (gamma k).1 //
          (∀ k x, lam.parts.card ≤ x → (Qseq k).content x = 0) ∧
            ∀ i : Fin lam.parts.card,
              ∑ k : Fin r, (Qseq k).content i.1 = partVec lam i} ×
        {Pseq : ∀ k, SemistandardYoungTableau (gamma k).1 //
          (∀ k x, mu.parts.card ≤ x → (Pseq k).content x = 0) ∧
            ∀ j : Fin mu.parts.card,
              ∑ k : Fin r, (Pseq k).content j.1 = partVec mu j} :=
    { toFun := fun ⟨f, hrow, hcol, hlev⟩ ↦
        ⟨fun k ↦ ⟨(f k).1, hlev k⟩,
          ⟨fun k ↦ (f k).2.2.1, fun k ↦ (f k).2.2.2, hrow⟩,
          ⟨fun k ↦ (f k).2.1.1, fun k ↦ (f k).2.1.2, hcol⟩⟩
      invFun := fun ⟨gamma, ⟨Qseq, hQbdd, hQsum⟩, ⟨Pseq, hPbdd, hPsum⟩⟩ ↦
        ⟨fun k ↦ ⟨(gamma k).1, ⟨Pseq k, hPbdd k⟩, ⟨Qseq k, hQbdd k⟩⟩,
          hQsum, hPsum, fun k ↦ (gamma k).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  e1.trans e2

/-- Explicit bijection between three-way nonnegative integer contingency tables
`contingencyTables lam mu tau` and triples `(Q, P, (T, S))` in the disjoint union over
`alpha, beta : n.Partition` of `SSYT(alpha, lam) × SSYT(beta, mu) × LR(alpha, beta; tau)`. -/
noncomputable def contingencyTablesEquiv {n r : ℕ} (lam mu : n.Partition) (tau : Fin r → ℕ) :
    ↥(contingencyTables lam mu tau) ≃
      Σ alpha beta : n.Partition,
        {Q : SemistandardYoungTableau (YoungDiagram.ofPartition alpha) //
          ⇑Q.content = (YoungDiagram.ofPartition lam).rowLen} ×
        {P : SemistandardYoungTableau (YoungDiagram.ofPartition beta) //
          ⇑P.content = (YoungDiagram.ofPartition mu).rowLen} ×
        LRMultitableauPair (YoungDiagram.ofPartition alpha) (YoungDiagram.ofPartition beta) tau :=
  ((contingencyTablesLevelEquiv lam mu tau).trans
    (Equiv.sigmaCongrRight fun gamma ↦
      (foldMarginalEquiv lam (fun k ↦ (gamma k).1)).prodCongr
        (foldMarginalEquiv mu (fun k ↦ (gamma k).1)))).trans
    (lrPairReassocEquiv n r lam mu tau)

/-- The shapes `(alpha, beta)` in the image of `contingencyTablesEquiv` dominate `(lam, mu)`. -/
theorem contingencyTablesEquiv_dominates {n r : ℕ} (lam mu : n.Partition) (tau : Fin r → ℕ)
    (A : ↥(contingencyTables lam mu tau)) :
    (contingencyTablesEquiv lam mu tau A).1.Dominates lam ∧
      (contingencyTablesEquiv lam mu tau A).2.1.Dominates mu := by
  set res := contingencyTablesEquiv lam mu tau A
  refine ⟨?_, ?_⟩ <;>
  · by_contra hnot
    have hk := TauCeti.kostkaNumber_eq_zero_of_not_dominates hnot
    rw [← not_ne_iff, TauCeti.kostkaNumber_ne_zero_iff] at hk
    first
    | exact hk ⟨res.2.2.1.1, res.2.2.1.2⟩
    | exact hk ⟨res.2.2.2.1.1, res.2.2.2.1.2⟩

/-- Levelwise matrix transposition preserves contingency table membership while swapping row and
column marginals. -/
theorem mem_contingencyTables_transpose3_iff {n r : ℕ} {lam mu : n.Partition} {tau : Fin r → ℕ}
    {A : Tensor3 lam.parts.card mu.parts.card r ℕ} :
    transpose3 A ∈ contingencyTables mu lam tau ↔ A ∈ contingencyTables lam mu tau := by
  simp only [mem_contingencyTables_iff, rowMarginal_transpose3, colMarginal_transpose3,
    levelMarginal_transpose3]
  tauto

private lemma foldProdLREquiv_congr {r : ℕ} {γ₁ γ₂ : Fin r → YoungDiagram} (hγ : γ₁ = γ₂)
    {P₁ : ∀ k : Fin r, SemistandardYoungTableau (γ₁ k)}
    {P₂ : ∀ k : Fin r, SemistandardYoungTableau (γ₂ k)}
    (hP : ∀ k, (P₁ k).toRows = (P₂ k).toRows) :
    (foldProdLREquiv r γ₁ P₁).1 = (foldProdLREquiv r γ₂ P₂).1 ∧
      (foldProdLREquiv r γ₁ P₁).2.1.toRows = (foldProdLREquiv r γ₂ P₂).2.1.toRows ∧
      HEq (foldProdLREquiv r γ₁ P₁).2.2 (foldProdLREquiv r γ₂ P₂).2.2 := by
  subst hγ
  have hP' : P₁ = P₂ := funext fun k ↦ SemistandardYoungTableau.toRows_injective (hP k)
  subst hP'
  exact ⟨rfl, rfl, HEq.rfl⟩

private lemma contingencyTablesEquiv_spec {n r : ℕ} (lam mu : n.Partition) (tau : Fin r → ℕ)
    (A : ↥(contingencyTables lam mu tau)) :
    let res := contingencyTablesEquiv lam mu tau A
    let L := contingencyTablesLevelEquiv lam mu tau A
    let fQ := foldProdLREquiv r (fun k ↦ (L.1 k).1) L.2.1.1
    let fP := foldProdLREquiv r (fun k ↦ (L.1 k).1) L.2.2.1
    YoungDiagram.ofPartition res.1 = fQ.1 ∧
      YoungDiagram.ofPartition res.2.1 = fP.1 ∧
      res.2.2.1.1.toRows = fQ.2.1.toRows ∧
      res.2.2.2.1.1.toRows = fP.2.1.toRows ∧
      res.2.2.2.2.1 = L.1 ∧
      HEq res.2.2.2.2.2.1 fQ.2.2 ∧
      HEq res.2.2.2.2.2.2 fP.2.2 := by
  dsimp only [contingencyTablesEquiv, Equiv.trans_apply, lrPairReassocEquiv, Equiv.coe_fn_mk]
  rcases hL : contingencyTablesLevelEquiv lam mu tau A with ⟨g, Qs, Ps⟩
  exact ⟨foldMarginalEquiv_fst _ _ _, foldMarginalEquiv_fst _ _ _,
    foldMarginalEquiv_snd_fst_toRows _ _ _, foldMarginalEquiv_snd_fst_toRows _ _ _,
    rfl, foldMarginalEquiv_snd_snd_heq _ _ _, foldMarginalEquiv_snd_snd_heq _ _ _⟩

/-- Symmetry of the three-way contingency table correspondence: applying
`contingencyTablesEquiv mu lam tau` to `transpose3 A` swaps `alpha ↔ beta`, `Q ↔ P`, and
`T ↔ S`. -/
theorem contingencyTablesEquiv_transpose3 {n r : ℕ} (lam mu : n.Partition) (tau : Fin r → ℕ)
    (A : ↥(contingencyTables lam mu tau)) :
    let res := contingencyTablesEquiv lam mu tau A
    let resT := contingencyTablesEquiv mu lam tau
      ⟨transpose3 A.1, mem_contingencyTables_transpose3_iff.mpr A.2⟩
    resT.1 = res.2.1 ∧ resT.2.1 = res.1 ∧
      resT.2.2.1.1.toRows = res.2.2.2.1.1.toRows ∧
      resT.2.2.2.1.1.toRows = res.2.2.1.1.toRows ∧
      resT.2.2.2.2.1 = res.2.2.2.2.1 ∧
      HEq resT.2.2.2.2.2.1 res.2.2.2.2.2.2 ∧
      HEq resT.2.2.2.2.2.2 res.2.2.2.2.2.1 := by
  intro res resT
  have hspec := contingencyTablesEquiv_spec lam mu tau A
  have hspecT := contingencyTablesEquiv_spec mu lam tau
    ⟨transpose3 A.1, mem_contingencyTables_transpose3_iff.mpr A.2⟩
  dsimp only at hspec hspecT
  have hlevel (k : Fin r) :
      (matrixRSKTableauEquiv mu.parts.card lam.parts.card (transpose3 A.1 k)).1 =
        (matrixRSKTableauEquiv lam.parts.card mu.parts.card (A.1 k)).1 ∧
      (matrixRSKTableauEquiv mu.parts.card lam.parts.card (transpose3 A.1 k)).2.1.1.toRows =
        (matrixRSKTableauEquiv lam.parts.card mu.parts.card (A.1 k)).2.2.1.toRows ∧
      (matrixRSKTableauEquiv mu.parts.card lam.parts.card (transpose3 A.1 k)).2.2.1.toRows =
        (matrixRSKTableauEquiv lam.parts.card mu.parts.card (A.1 k)).2.1.1.toRows := by
    have hsw := Matrix.rskRowsEquiv_transpose_coe (A.1 k)
    have htr : transpose3 A.1 k = (A.1 k)ᵀ := by rw [transpose3_def]
    have hp : (matrixRSKTableauEquiv mu.parts.card lam.parts.card (transpose3 A.1 k)).2.1.1.toRows =
        (matrixRSKTableauEquiv lam.parts.card mu.parts.card (A.1 k)).2.2.1.toRows := by
      rw [matrixRSKTableauEquiv_P_toRows, matrixRSKTableauEquiv_Q_toRows, htr]
      exact congrArg Prod.fst hsw
    have hq : (matrixRSKTableauEquiv mu.parts.card lam.parts.card (transpose3 A.1 k)).2.2.1.toRows =
        (matrixRSKTableauEquiv lam.parts.card mu.parts.card (A.1 k)).2.1.1.toRows := by
      rw [matrixRSKTableauEquiv_Q_toRows, matrixRSKTableauEquiv_P_toRows, htr]
      exact congrArg Prod.snd hsw
    exact ⟨SemistandardYoungTableau.eq_of_toRows_eq hp, hp, hq⟩
  have hγ : resT.2.2.2.2.1 = res.2.2.2.2.1 := by
    rw [hspecT.2.2.2.2.1, hspec.2.2.2.2.1]
    exact funext fun k ↦ Subtype.ext (hlevel k).1
  have hγL : (fun k ↦ ((contingencyTablesLevelEquiv mu lam tau
        ⟨transpose3 A.1, mem_contingencyTables_transpose3_iff.mpr A.2⟩).1 k).1) =
      (fun k ↦ ((contingencyTablesLevelEquiv lam mu tau A).1 k).1) :=
    funext fun k ↦ (hlevel k).1
  have hQ_fold := foldProdLREquiv_congr hγL (fun k ↦ (hlevel k).2.2)
  have hP_fold := foldProdLREquiv_congr hγL (fun k ↦ (hlevel k).2.1)
  have halpha : resT.1 = res.2.1 := YoungDiagram.ofPartition_injective
    (hspecT.1.trans (hQ_fold.1.trans hspec.2.1.symm))
  have hbeta : resT.2.1 = res.1 := YoungDiagram.ofPartition_injective
    (hspecT.2.1.trans (hP_fold.1.trans hspec.1.symm))
  have hP_rows : resT.2.2.1.1.toRows = res.2.2.2.1.1.toRows :=
    hspecT.2.2.1.trans (hQ_fold.2.1.trans hspec.2.2.2.1.symm)
  have hQ_rows : resT.2.2.2.1.1.toRows = res.2.2.1.1.toRows :=
    hspecT.2.2.2.1.trans (hP_fold.2.1.trans hspec.2.2.1.symm)
  exact ⟨halpha, hbeta, hP_rows, hQ_rows, hγ,
    hspecT.2.2.2.2.2.1.trans (hQ_fold.2.2.trans hspec.2.2.2.2.2.2.symm),
    hspecT.2.2.2.2.2.2.trans (hP_fold.2.2.trans hspec.2.2.2.2.2.1.symm)⟩

private lemma knuthEquiv_flatMap {α : Type*} {β : Type*} [LinearOrder β] (l : List α)
    {f g : α → List β} (h : ∀ a ∈ l, Plactic.KnuthEquiv (f a) (g a)) :
    Plactic.KnuthEquiv (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h a List.mem_cons_self).append (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private lemma matCol_eq_revColStack {p q r : ℕ} (A : Tensor3 p q r ℕ) :
    matCol A = Matrix.revColStack A := by
  ext u j; rw [matCol_apply, Matrix.revColStack_apply]

/-- The insertion tableau `P` in `(Q, P, (T, S))` coincides with the RSK insertion tableau of the
vertically stacked matrix `Matrix.revColStack A.1` (which equals `matCol A.1`). -/
theorem contingencyTablesEquiv_P_toRows {n r : ℕ} (lam mu : n.Partition) (tau : Fin r → ℕ)
    (A : ↥(contingencyTables lam mu tau)) :
    (contingencyTablesEquiv lam mu tau A).2.2.2.1.1.toRows =
      (Matrix.rskRowsEquiv (lam.parts.card * r) mu.parts.card (Matrix.revColStack A.1)).1.1 := by
  have hspec := contingencyTablesEquiv_spec lam mu tau A
  dsimp only at hspec
  have hfold : (contingencyTablesEquiv lam mu tau A).2.2.2.1.1.toRows =
      Plactic.insertionTableau ((List.finRange r).flatMap fun b ↦
        ((matrixRSKTableauEquiv lam.parts.card mu.parts.card (A.1 b.rev)).2.1.1).colWord) :=
    hspec.2.2.2.1.trans (foldProdLREquiv_snd_fst_toRows r _ _)
  rw [hfold]
  have hkeq : Plactic.KnuthEquiv
      ((List.finRange r).flatMap fun b ↦
        ((matrixRSKTableauEquiv lam.parts.card mu.parts.card (A.1 b.rev)).2.1.1).colWord)
      ((Matrix.revColStack A.1).toTwoLineArray.map Prod.snd) := by
    rw [Matrix.map_snd_toTwoLineArray_revColStack A.1]
    refine knuthEquiv_flatMap (List.finRange r) fun b _ ↦ ?_
    rw [Plactic.knuthEquiv_iff_insertionTableau_eq, Plactic.insertionTableau_colWord,
      matrixRSKTableauEquiv_P_toRows, Matrix.rskRowsEquiv_apply_coe,
      List.robinsonSchenstedKnuth_fst_eq_robinsonSchensted_fst, ← Plactic.insertionTableau_def]
  rw [Plactic.knuthEquiv_imp_insertionTableau_eq hkeq, Plactic.insertionTableau_def,
    ← List.robinsonSchenstedKnuth_fst_eq_robinsonSchensted_fst, ← Matrix.rskRowsEquiv_apply_coe]

/-- Dual stacking identity: the tableau `Q` in `(Q, P, (T, S))` coincides with the RSK recording
tableau of the horizontally stacked matrix `matRow A.1`. -/
theorem contingencyTablesEquiv_Q_toRows {n r : ℕ} (lam mu : n.Partition) (tau : Fin r → ℕ)
    (A : ↥(contingencyTables lam mu tau)) :
    (contingencyTablesEquiv lam mu tau A).2.2.1.1.toRows =
      (Matrix.rskRowsEquiv lam.parts.card (mu.parts.card * r) (matRow A.1)).1.2 := by
  have hT := contingencyTablesEquiv_transpose3 lam mu tau A
  dsimp only at hT
  have hP := contingencyTablesEquiv_P_toRows mu lam tau
    ⟨transpose3 A.1, mem_contingencyTables_transpose3_iff.mpr A.2⟩
  have hstack : Matrix.revColStack (transpose3 A.1) = (matRow A.1)ᵀ :=
    (matCol_eq_revColStack _).symm.trans (transpose_matRow A.1).symm
  rw [← hT.2.2.2.1, hP, hstack]
  exact congrArg Prod.fst (Matrix.rskRowsEquiv_transpose_coe (matRow A.1))

end Section4RSK3

/-! ### Column-row conditions and polytope integer-point bijection -/

section Section5Polytopes

private lemma colSum_matCol_eq_colMarginal {p q r : ℕ} {R : Type*} [AddCommMonoid R]
    (X : Tensor3 p q r R) (j : Fin q) :
    ∑ u : Fin (p * r), matCol X u j = colMarginal X j := by
  let e : Fin r × Fin p ≃ Fin (p * r) :=
    { toFun := fun p' ↦ levelBlockIdx p'.1 p'.2
      invFun := fun u ↦ (Fin.rev ⟨u.1 / p, Nat.div_lt_of_lt_mul u.isLt⟩,
        ⟨u.1 % p, Nat.mod_lt u.1 (Nat.pos_of_ne_zero fun hp ↦ absurd u.isLt (by simp [hp]))⟩)
      left_inv := fun ⟨k, i⟩ ↦ by
        have hp : 0 < p := Nat.zero_lt_of_lt i.isLt
        refine Prod.ext (Fin.rev_inj.mp (Fin.ext ?_)) (Fin.ext ?_)
        · dsimp only
          have hdiv : (levelBlockIdx k i).1 / p = k.rev.1 := by
            rw [val_levelBlockIdx, Nat.mul_add_div hp, Nat.div_eq_zero_iff.mpr (Or.inr i.isLt),
              Nat.add_zero]
          exact (congrArg Fin.val (Fin.rev_rev _)).trans hdiv
        · dsimp only
          rw [val_levelBlockIdx, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun u ↦ by
        ext
        dsimp only
        rw [val_levelBlockIdx, Fin.rev_rev]
        exact Nat.div_add_mod u.1 p }
  exact (Fintype.sum_equiv e (fun p' ↦ matCol X (levelBlockIdx p'.1 p'.2) j)
    (fun u ↦ matCol X u j) fun _ ↦ rfl).symm.trans
      (by
        simp_rw [matCol_levelBlockIdx]
        rw [Fintype.sum_prod_type]
        dsimp only
        exact (colMarginal_apply X j).symm)

private lemma rowSum_matRow_eq_rowMarginal {p q r : ℕ} {R : Type*} [AddCommMonoid R]
    (X : Tensor3 p q r R) (i : Fin p) :
    ∑ v : Fin (q * r), matRow X i v = rowMarginal X i := by
  rw [← colMarginal_transpose3, ← colSum_matCol_eq_colMarginal (transpose3 X), ← transpose_matRow]
  simp only [Matrix.transpose_apply]

private lemma colMarginal_matCol_eq_partVec {n r : ℕ} {lam mu : n.Partition} {tau : Fin r → ℕ}
    (A : ↥(contingencyTables lam mu tau)) (j : Fin mu.parts.card) :
    ∑ u : Fin (lam.parts.card * r), matCol A.1 u j = partVec mu j :=
  (colSum_matCol_eq_colMarginal A.1 j).trans (congrFun (mem_contingencyTables_iff.mp A.2).2.1 j)

private lemma rowMarginal_matRow_eq_partVec {n r : ℕ} {lam mu : n.Partition} {tau : Fin r → ℕ}
    (A : ↥(contingencyTables lam mu tau)) (i : Fin lam.parts.card) :
    ∑ v : Fin (mu.parts.card * r), matRow A.1 i v = partVec lam i :=
  (rowSum_matRow_eq_rowMarginal A.1 i).trans (congrFun (mem_contingencyTables_iff.mp A.2).1 i)

/-- **Column conditions characterization**: for `A ∈ M(lam, mu, tau)` mapping to `(Q, P, (T, S))`,
we have `P = C(mu)` (both `P.toRows = (ofPartition mu).canonicalRows` and `beta = mu`) if and
only if `matCol A.1` satisfies `SatisfiesMatrixColCond`. -/
theorem contingencyTablesEquiv_P_eq_canonicalRows_iff {n r : ℕ} {lam mu : n.Partition}
    {tau : Fin r → ℕ} (A : ↥(contingencyTables lam mu tau)) :
    let res := contingencyTablesEquiv lam mu tau A
    (res.2.2.2.1.1.toRows = (YoungDiagram.ofPartition mu).canonicalRows ∧ res.2.1 = mu) ↔
      SatisfiesMatrixColCond (matCol A.1) := by
  intro res
  have hcol := rskRowsEquiv_fst_eq_canonicalRows_iff (colMarginal_matCol_eq_partVec A)
  have hP : res.2.2.2.1.1.toRows =
      (Matrix.rskRowsEquiv (lam.parts.card * r) mu.parts.card (matCol A.1)).1.1 := by
    rw [matCol_eq_revColStack]
    exact contingencyTablesEquiv_P_toRows lam mu tau A
  rw [← hcol, ← hP]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, YoungDiagram.ofPartition_injective ?_⟩⟩
  have hr : res.2.2.2.1.1.toRows =
      (SemistandardYoungTableau.highestWeight (YoungDiagram.ofPartition mu)).toRows := by
    rw [SemistandardYoungTableau.toRows_highestWeight]
    exact h
  exact SemistandardYoungTableau.eq_of_toRows_eq hr

/-- Shape-equality form of the column conditions: `beta = mu` if and only if
`SatisfiesMatrixColCond (matCol A.1)`. -/
theorem contingencyTablesEquiv_beta_eq_iff {n r : ℕ} {lam mu : n.Partition} {tau : Fin r → ℕ}
    (A : ↥(contingencyTables lam mu tau)) :
    (contingencyTablesEquiv lam mu tau A).2.1 = mu ↔ SatisfiesMatrixColCond (matCol A.1) := by
  have hc := contingencyTablesEquiv_P_eq_canonicalRows_iff A
  dsimp only at hc
  rw [← hc]
  refine ⟨fun hbeta ↦ ⟨?_, hbeta⟩, fun h ↦ h.2⟩
  set res := contingencyTablesEquiv lam mu tau A
  have h : ∀ (α : n.Partition) (P : SemistandardYoungTableau (YoungDiagram.ofPartition α)),
      ⇑P.content = (YoungDiagram.ofPartition mu).rowLen → α = mu →
      P.toRows = (YoungDiagram.ofPartition mu).canonicalRows := by
    rintro _ P hcnt rfl
    rw [SemistandardYoungTableau.eq_highestWeight_of_content_eq_rowLen hcnt,
      SemistandardYoungTableau.toRows_highestWeight]
  exact h _ _ res.2.2.2.1.2 hbeta

/-- Highest-weight `HEq` form of the column conditions. -/
theorem contingencyTablesEquiv_P_eq_highestWeight_iff {n r : ℕ} {lam mu : n.Partition}
    {tau : Fin r → ℕ} (A : ↥(contingencyTables lam mu tau)) :
    let res := contingencyTablesEquiv lam mu tau A
    (res.2.1 = mu ∧ HEq res.2.2.2.1.1
        (SemistandardYoungTableau.highestWeight (YoungDiagram.ofPartition mu))) ↔
      SatisfiesMatrixColCond (matCol A.1) := by
  intro res
  have hc := contingencyTablesEquiv_P_eq_canonicalRows_iff A
  dsimp only at hc
  rw [← hc]
  constructor
  · rintro ⟨hbeta, hheq⟩
    have hto : res.2.2.2.1.1.toRows =
        (SemistandardYoungTableau.highestWeight (YoungDiagram.ofPartition mu)).toRows :=
      (heq_ssyt_iff_toRows_eq _ _).mp ⟨congrArg YoungDiagram.ofPartition hbeta, hheq⟩
    rw [SemistandardYoungTableau.toRows_highestWeight] at hto
    exact ⟨hto, hbeta⟩
  · rintro ⟨hto, hbeta⟩
    rw [← SemistandardYoungTableau.toRows_highestWeight] at hto
    exact ⟨hbeta, ((heq_ssyt_iff_toRows_eq _ _).mpr hto).2⟩

/-- **Row conditions characterization**: for `A ∈ M(lam, mu, tau)` mapping to `(Q, P, (T, S))`, we
have `Q = C(lam)` (both `Q.toRows = (ofPartition lam).canonicalRows` and `alpha = lam`) if and
only if `matRow A.1` satisfies `SatisfiesMatrixRowCond`. -/
theorem contingencyTablesEquiv_Q_eq_canonicalRows_iff {n r : ℕ} {lam mu : n.Partition}
    {tau : Fin r → ℕ} (A : ↥(contingencyTables lam mu tau)) :
    let res := contingencyTablesEquiv lam mu tau A
    (res.2.2.1.1.toRows = (YoungDiagram.ofPartition lam).canonicalRows ∧ res.1 = lam) ↔
      SatisfiesMatrixRowCond (matRow A.1) := by
  intro res
  have hT := contingencyTablesEquiv_transpose3 lam mu tau A
  dsimp only at hT
  have hcol := contingencyTablesEquiv_P_eq_canonicalRows_iff
    ⟨transpose3 A.1, mem_contingencyTables_transpose3_iff.mpr A.2⟩
  dsimp only at hcol
  rw [hT.2.2.2.1, hT.2.1, ← transpose_matRow A.1,
    ← satisfiesMatrixRowCond_iff_colCond_transpose] at hcol
  exact hcol

/-- Shape-equality form of the row conditions: `alpha = lam` if and only if
`SatisfiesMatrixRowCond (matRow A.1)`. -/
theorem contingencyTablesEquiv_alpha_eq_iff {n r : ℕ} {lam mu : n.Partition} {tau : Fin r → ℕ}
    (A : ↥(contingencyTables lam mu tau)) :
    (contingencyTablesEquiv lam mu tau A).1 = lam ↔ SatisfiesMatrixRowCond (matRow A.1) := by
  have hT := contingencyTablesEquiv_transpose3 lam mu tau A
  dsimp only at hT
  have hcol := contingencyTablesEquiv_beta_eq_iff
    ⟨transpose3 A.1, mem_contingencyTables_transpose3_iff.mpr A.2⟩
  rw [hT.2.1, ← transpose_matRow A.1, ← satisfiesMatrixRowCond_iff_colCond_transpose] at hcol
  exact hcol

/-- Highest-weight `HEq` form of the row conditions. -/
theorem contingencyTablesEquiv_Q_eq_highestWeight_iff {n r : ℕ} {lam mu : n.Partition}
    {tau : Fin r → ℕ} (A : ↥(contingencyTables lam mu tau)) :
    let res := contingencyTablesEquiv lam mu tau A
    (res.1 = lam ∧ HEq res.2.2.1.1
        (SemistandardYoungTableau.highestWeight (YoungDiagram.ofPartition lam))) ↔
      SatisfiesMatrixRowCond (matRow A.1) := by
  intro res
  have hT := contingencyTablesEquiv_transpose3 lam mu tau A
  dsimp only at hT
  have hcol := contingencyTablesEquiv_P_eq_highestWeight_iff
    ⟨transpose3 A.1, mem_contingencyTables_transpose3_iff.mpr A.2⟩
  dsimp only at hcol
  rw [← transpose_matRow A.1, ← satisfiesMatrixRowCond_iff_colCond_transpose] at hcol
  have hheq : HEq (contingencyTablesEquiv mu lam tau
      ⟨transpose3 A.1, mem_contingencyTables_transpose3_iff.mpr A.2⟩).2.2.2.1.1
      res.2.2.1.1 := ((heq_ssyt_iff_toRows_eq _ _).mpr hT.2.2.2.1).2
  exact Iff.trans ⟨fun ⟨hl, h⟩ ↦ ⟨hT.2.1.trans hl, hheq.trans h⟩,
    fun ⟨hl, h⟩ ↦ ⟨hT.2.1.symm.trans hl, hheq.symm.trans h⟩⟩ hcol

private theorem matCol_natToRealTensor {p q r : ℕ} (A : Tensor3 p q r ℕ) :
    matCol (natToRealTensor A) = (matCol A).map Nat.cast := by
  ext u j; simp [matCol_apply]

private theorem matRow_natToRealTensor {p q r : ℕ} (A : Tensor3 p q r ℕ) :
    matRow (natToRealTensor A) = (matRow A).map Nat.cast := by
  ext i v; simp [matRow_apply]

private theorem matrixColVanish_map_natCast {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℕ) :
    MatrixColVanish (B.map (Nat.cast : ℕ → ℝ)) ↔ MatrixColVanish B := by
  simp [matrixColVanish_iff]

private theorem matrixRowVanish_map_natCast {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℕ) :
    MatrixRowVanish (B.map (Nat.cast : ℕ → ℝ)) ↔ MatrixRowVanish B := by
  simp [matrixRowVanish_iff]

private theorem matrixColIneq_map_natCast {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℕ) :
    MatrixColIneq (B.map (Nat.cast : ℕ → ℝ)) ↔ MatrixColIneq B := by
  simp only [matrixColIneq_iff, Matrix.map_apply]
  refine forall₅_congr fun j hj i hi1 hij ↦ ?_
  rw [← Nat.cast_sum, ← Nat.cast_sum, Nat.cast_le]

private theorem matrixRowIneq_map_natCast {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℕ) :
    MatrixRowIneq (B.map (Nat.cast : ℕ → ℝ)) ↔ MatrixRowIneq B := by
  simp only [matrixRowIneq_iff, Matrix.map_apply]
  refine forall₅_congr fun i hi j hj1 hj2 ↦ ?_
  rw [← Nat.cast_sum, ← Nat.cast_sum, Nat.cast_le]

/-- A cast nonnegative integer tensor `natToRealTensor A` lies in the column-row cone `crCone`
if and only if `matCol A` satisfies `SatisfiesMatrixColCond` and `matRow A` satisfies
`SatisfiesMatrixRowCond`. -/
theorem natToRealTensor_mem_crCone_iff {p q r : ℕ} (A : Tensor3 p q r ℕ) :
    natToRealTensor A ∈ crCone p q r ↔
      SatisfiesMatrixColCond (matCol A) ∧ SatisfiesMatrixRowCond (matRow A) := by
  rw [mem_crCone_iff, satisfiesVanishing_iff, satisfiesColIneq_iff, satisfiesRowIneq_iff,
    satisfiesMatrixColCond_iff, satisfiesMatrixRowCond_iff, matCol_natToRealTensor,
    matRow_natToRealTensor, matrixColVanish_map_natCast, matrixRowVanish_map_natCast,
    matrixColIneq_map_natCast, matrixRowIneq_map_natCast]
  have hnonneg : ∀ k i j, (0 : ℝ) ≤ natToRealTensor A k i j := fun _ _ _ ↦ by
    rw [natToRealTensor_apply]; exact Nat.cast_nonneg _
  tauto

/-- **Column-row polytope bijection**: the correspondence `contingencyTablesEquiv` restricts to an
explicit bijection between integer points in `crPolytope lam mu tau` and
`LRMultitableauPair (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition mu) tau`. -/
noncomputable def crPolytopeIntEquiv {n r : ℕ} (lam mu : n.Partition) (tau : Fin r → ℕ) :
    {X : Tensor3 lam.parts.card mu.parts.card r ℝ // X ∈ crPolytope lam mu tau ∧ IsIntTensor X} ≃
      LRMultitableauPair (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition mu) tau :=
  let e1 : {X : Tensor3 lam.parts.card mu.parts.card r ℝ //
        X ∈ crPolytope lam mu tau ∧ IsIntTensor X} ≃
      {X : {X : Tensor3 lam.parts.card mu.parts.card r ℝ //
          X ∈ transportPolytope lam mu tau ∧ IsIntTensor X} //
        X.1 ∈ crCone lam.parts.card mu.parts.card r} :=
    { toFun := fun X ↦ ⟨⟨X.1, (mem_crPolytope_iff.mp X.2.1).1, X.2.2⟩,
        (mem_crPolytope_iff.mp X.2.1).2⟩
      invFun := fun X ↦ ⟨X.1.1, mem_crPolytope_iff.mpr ⟨X.1.2.1, X.2⟩, X.1.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e2 : {X : {X : Tensor3 lam.parts.card mu.parts.card r ℝ //
          X ∈ transportPolytope lam mu tau ∧ IsIntTensor X} //
        X.1 ∈ crCone lam.parts.card mu.parts.card r} ≃
      {A : ↥(contingencyTables lam mu tau) //
        SatisfiesMatrixColCond (matCol A.1) ∧ SatisfiesMatrixRowCond (matRow A.1)} :=
    Equiv.subtypeEquiv (contingencyTablesEquivIntPoints lam mu tau).symm fun X ↦ by
      have himg : (contingencyTablesEquivIntPoints lam mu tau
          ((contingencyTablesEquivIntPoints lam mu tau).symm X)).1 = X.1 :=
        congrArg Subtype.val ((contingencyTablesEquivIntPoints lam mu tau).apply_symm_apply X)
      rw [contingencyTablesEquivIntPoints_apply_coe] at himg
      rw [← himg, natToRealTensor_mem_crCone_iff]
  let e3 : {A : ↥(contingencyTables lam mu tau) //
        SatisfiesMatrixColCond (matCol A.1) ∧ SatisfiesMatrixRowCond (matRow A.1)} ≃
      {z : Σ alpha beta : n.Partition,
          {Q : SemistandardYoungTableau (YoungDiagram.ofPartition alpha) //
            ⇑Q.content = (YoungDiagram.ofPartition lam).rowLen} ×
          {P : SemistandardYoungTableau (YoungDiagram.ofPartition beta) //
            ⇑P.content = (YoungDiagram.ofPartition mu).rowLen} ×
          LRMultitableauPair (YoungDiagram.ofPartition alpha)
            (YoungDiagram.ofPartition beta) tau //
        z.1 = lam ∧ z.2.1 = mu} :=
    Equiv.subtypeEquiv (contingencyTablesEquiv lam mu tau) fun A ↦ by
      rw [← contingencyTablesEquiv_beta_eq_iff A, ← contingencyTablesEquiv_alpha_eq_iff A, and_comm]
  let e4 : {z : Σ alpha beta : n.Partition,
          {Q : SemistandardYoungTableau (YoungDiagram.ofPartition alpha) //
            ⇑Q.content = (YoungDiagram.ofPartition lam).rowLen} ×
          {P : SemistandardYoungTableau (YoungDiagram.ofPartition beta) //
            ⇑P.content = (YoungDiagram.ofPartition mu).rowLen} ×
          LRMultitableauPair (YoungDiagram.ofPartition alpha)
            (YoungDiagram.ofPartition beta) tau //
        z.1 = lam ∧ z.2.1 = mu} ≃
      {Q : SemistandardYoungTableau (YoungDiagram.ofPartition lam) //
          ⇑Q.content = (YoungDiagram.ofPartition lam).rowLen} ×
        {P : SemistandardYoungTableau (YoungDiagram.ofPartition mu) //
          ⇑P.content = (YoungDiagram.ofPartition mu).rowLen} ×
        LRMultitableauPair (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition mu) tau :=
    { toFun := fun ⟨⟨alpha, beta, Q, P, TS⟩, ha, hb⟩ ↦ by
        dsimp only at ha hb
        subst ha; subst hb
        exact (Q, P, TS)
      invFun := fun ⟨Q, P, TS⟩ ↦ ⟨⟨lam, mu, Q, P, TS⟩, rfl, rfl⟩
      left_inv := fun ⟨⟨alpha, beta, Q, P, TS⟩, ha, hb⟩ ↦ by
        dsimp only at ha hb
        subst ha; subst hb
        rfl
      right_inv := fun _ ↦ rfl }
  let u1 : Unique {Q : SemistandardYoungTableau (YoungDiagram.ofPartition lam) //
      ⇑Q.content = (YoungDiagram.ofPartition lam).rowLen} :=
    { default := ⟨SemistandardYoungTableau.highestWeight (YoungDiagram.ofPartition lam),
        SemistandardYoungTableau.content_highestWeight _⟩
      uniq := fun T ↦ Subtype.ext
        (SemistandardYoungTableau.eq_highestWeight_of_content_eq_rowLen T.2) }
  let u2 : Unique {P : SemistandardYoungTableau (YoungDiagram.ofPartition mu) //
      ⇑P.content = (YoungDiagram.ofPartition mu).rowLen} :=
    { default := ⟨SemistandardYoungTableau.highestWeight (YoungDiagram.ofPartition mu),
        SemistandardYoungTableau.content_highestWeight _⟩
      uniq := fun T ↦ Subtype.ext
        (SemistandardYoungTableau.eq_highestWeight_of_content_eq_rowLen T.2) }
  let e5 : {Q : SemistandardYoungTableau (YoungDiagram.ofPartition lam) //
          ⇑Q.content = (YoungDiagram.ofPartition lam).rowLen} ×
        {P : SemistandardYoungTableau (YoungDiagram.ofPartition mu) //
          ⇑P.content = (YoungDiagram.ofPartition mu).rowLen} ×
        LRMultitableauPair (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition mu) tau ≃
      LRMultitableauPair (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition mu) tau :=
    (@Equiv.uniqueProd _ _ u1).trans (@Equiv.uniqueProd _ _ u2)
  (((e1.trans e2).trans e3).trans e4).trans e5

/-- The Littlewood–Richardson multitableau count `lr(lam, mu; tau)` equals the number of integer
points `# CR(lam, mu; tau)` in the column-row polytope. -/
theorem lrMultitableauCount_eq_intPointCount_crPolytope {n r : ℕ} (lam mu : n.Partition)
    (tau : Fin r → ℕ) :
    lrMultitableauCount lam mu tau = intPointCount (crPolytope lam mu tau) := by
  rw [lrMultitableauCount_def, intPointCount_def]
  exact (Nat.card_congr (crPolytopeIntEquiv lam mu tau)).symm

end Section5Polytopes

end Papers.arxiv_2510_16278
