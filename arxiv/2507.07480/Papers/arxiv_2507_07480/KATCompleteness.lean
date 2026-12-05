module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Kappé, "On Propositional Program
   Equivalence (extended abstract)", arXiv:2507.07480, https://arxiv.org/abs/2507.07480.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07480.KATAutomata

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Basic

/-!
# Kozen–Smith Completeness of Kleene Algebra with Tests

This module completes Kozen–Smith's proof of KAT completeness (`main.tex:337, 354`): powerset
determinization preserving `FinGSA.val`, bisimulation/product invariance for deterministic finite
guarded-string automata, finite-support reduction to arbitrary test and action alphabets, and the
headline soundness-and-completeness equivalences.

## Main definitions

- `FinDetGSA`, `determinize`: Total deterministic finite guarded-string automata and powerset
  determinization.
- `BExp.support`, `KATExp.testSupport`, `KATExp.actSupport`: Finite test and action supports.

## Main results

- `determinize_val`: Powerset determinization preserves `FinGSA.val` in `KATQuot`.
- `finDetGSA_val_eq_of_lang_eq`: Language-equivalent `FinDetGSA`s have equal matrix values.
- `kat_complete`: Kozen–Smith completeness of KAT (`main.tex:337`) for arbitrary alphabets `T`, `A`.
- `guardLang_eq_iff_katEquiv`: Soundness and completeness of `KATEquiv` (`main.tex:336-337`).
- `forall_relSem_eq_iff_katEquiv`: Soundness and completeness of `KATEquiv` for relational
  interpretations (`main.tex:263, 336-337`).
-/

public section

namespace Papers.arxiv_2507_07480

open scoped Computability BigOperators

universe u v w

/-! ## Determinization and bisimulation of finite deterministic GSAs -/

/-- A classically deterministic total finite automaton on guarded strings. -/
@[ext]
structure FinDetGSA (T : Type u) (A : Type v) (Q : Type w) where
  /-- Unique initial state. -/
  start : Q
  /-- Total deterministic transition function. -/
  delta : Q → FinAtom T → A → Q
  /-- Acceptance predicate. -/
  accept : Q → FinAtom T → Bool

/-- View a `FinDetGSA` as a `FinGSA`. -/
noncomputable def FinDetGSA.toFinGSA {T : Type u} {A : Type v} {Q : Type w}
    (D : FinDetGSA T A Q) : FinGSA T A Q where
  start q := @decide (q = D.start) (Classical.propDecidable _)
  step q α p q' := @decide (q' = D.delta q α p) (Classical.propDecidable _)
  accept := D.accept

/-- Powerset determinization of a `FinGSA` onto `Finset Q`. -/
noncomputable def determinize {T : Type u} {A : Type v} {Q : Type w} [Fintype Q]
    (M : FinGSA T A Q) : FinDetGSA T A (Finset Q) where
  start := Finset.univ.filter fun q ↦ M.start q = true
  delta S α p := Finset.univ.filter fun q' ↦
    @decide (∃ q ∈ S, M.step q α p q' = true) (Classical.propDecidable _) = true
  accept S α := @decide (∃ q ∈ S, M.accept q α = true) (Classical.propDecidable _)

/-- Determinization preserves the algebraic matrix value `FinGSA.val` in `KATQuot T A`. -/
theorem determinize_val {T : Type u} {A : Type v} {Q : Type w}
    [Fintype T] [DecidableEq T] [Fintype A] [Fintype Q] (M : FinGSA T A Q) :
    (determinize M).toFinGSA.val = M.val := by
  classical
  let D := (determinize M).toFinGSA
  let X : Matrix (Finset Q) Q (KATQuot T A) := fun S q ↦ if q ∈ S then 1 else 0
  have hcomm : D.transMat * X = X * M.transMat := by
    ext S q'
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : (∑ S' : Finset Q, D.transMat S S' * X S' q') =
        ∑ α : FinAtom T, ∑ p : A,
          if (∃ q ∈ S, M.step q α p q' = true) then atomKAT α * KATQuot.ofAct p else 0 := by
      simp only [D, FinGSA.transMat_eq, FinDetGSA.toFinGSA, X, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single ((determinize M).delta S α p)]
      · simp [determinize]
      · intro S' _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hR : (∑ q : Q, X S q * M.transMat q q') =
        ∑ α : FinAtom T, ∑ p : A,
          if (∃ q ∈ S, M.step q α p q' = true) then atomKAT α * KATQuot.ofAct p else 0 := by
      have hfilter : (∑ q : Q, X S q * M.transMat q q') = ∑ q ∈ S, M.transMat q q' := by
        simp only [X, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hfilter]
      simp only [FinGSA.transMat_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact sum_ite_const_idem S (fun q ↦ M.step q α p q') (atomKAT α * KATQuot.ofAct p)
    rw [hL, hR]
  have hstar := matrixStar_mul_eq_of_comm hcomm
  have hacc : ∀ S : Finset Q, D.acceptVec S = ∑ q : Q, X S q * M.acceptVec q := by
    intro S
    have hfilter : (∑ q : Q, X S q * M.acceptVec q) = ∑ q ∈ S, M.acceptVec q := by
      simp only [X, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hfilter]
    simp only [D, FinGSA.acceptVec_eq, FinDetGSA.toFinGSA, determinize]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [sum_ite_const_idem S (fun q ↦ M.accept q α) (atomKAT α)]
    simp
  have hstart : ∀ q : Q, M.startVec q = ∑ S : Finset Q, D.startVec S * X S q := by
    intro q
    rw [Finset.sum_eq_single (determinize M).start]
    · simp only [D, FinGSA.startVec_eq, FinDetGSA.toFinGSA, X, determinize,
        decide_true, ↓reduceIte, one_mul, Finset.mem_filter, Finset.mem_univ, true_and]
    · intro S _ hne
      simp [D, FinGSA.startVec_eq, FinDetGSA.toFinGSA, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [FinGSA.val_eq, FinGSA.val_eq]
  change ∑ S : Finset Q, ∑ S' : Finset Q,
    D.startVec S * matrixStar D.transMat S S' * D.acceptVec S' = _
  simp only [hacc]
  calc
    ∑ S : Finset Q, ∑ S' : Finset Q,
        D.startVec S * matrixStar D.transMat S S' * ∑ q' : Q, X S' q' * M.acceptVec q'
      = ∑ S : Finset Q, ∑ q' : Q,
          D.startVec S * (matrixStar D.transMat * X) S q' * M.acceptVec q' := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          simp only [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
    _ = ∑ S : Finset Q, ∑ q' : Q,
          D.startVec S * (X * matrixStar M.transMat) S q' * M.acceptVec q' := by
          rw [hstar]
    _ = ∑ q : Q, ∑ q' : Q,
          (∑ S : Finset Q, D.startVec S * X S q) * matrixStar M.transMat q q' *
            M.acceptVec q' := by
          simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          calc
            ∑ S : Finset Q, ∑ q' : Q, ∑ q : Q,
                D.startVec S * (X S q * (matrixStar M.transMat q q' * M.acceptVec q'))
              = ∑ S : Finset Q, ∑ q : Q, ∑ q' : Q,
                  D.startVec S * (X S q * (matrixStar M.transMat q q' * M.acceptVec q')) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ q : Q, ∑ S : Finset Q, ∑ q' : Q,
                  D.startVec S * (X S q * (matrixStar M.transMat q q' * M.acceptVec q')) :=
                Finset.sum_comm
            _ = ∑ q : Q, ∑ q' : Q, ∑ S : Finset Q,
                  D.startVec S * (X S q * (matrixStar M.transMat q q' * M.acceptVec q')) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ q : Q, ∑ q' : Q, M.startVec q * matrixStar M.transMat q q' * M.acceptVec q' := by
          simp only [← hstart]

/-- Homomorphism invariance of `FinGSA.val` between `FinDetGSA`s. -/
theorem finDetGSA_hom_val_eq {T : Type u} {A : Type v} {Q₁ Q₂ : Type w}
    [Fintype T] [DecidableEq T] [Fintype A] [Fintype Q₁] [Fintype Q₂]
    (D₁ : FinDetGSA T A Q₁) (D₂ : FinDetGSA T A Q₂) (h : Q₁ → Q₂)
    (hstart : h D₁.start = D₂.start)
    (hdelta : ∀ q α p, h (D₁.delta q α p) = D₂.delta (h q) α p)
    (hacc : ∀ q α, D₁.accept q α = D₂.accept (h q) α) :
    D₁.toFinGSA.val = D₂.toFinGSA.val := by
  classical
  let M₁ := D₁.toFinGSA
  let M₂ := D₂.toFinGSA
  let X : Matrix Q₁ Q₂ (KATQuot T A) := fun q₁ q₂ ↦ if q₂ = h q₁ then 1 else 0
  have hcomm : M₁.transMat * X = X * M₂.transMat := by
    ext q₁ q₂
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : (∑ r : Q₁, M₁.transMat q₁ r * X r q₂) =
        ∑ α : FinAtom T, ∑ p : A,
          if q₂ = D₂.delta (h q₁) α p then atomKAT α * KATQuot.ofAct p else 0 := by
      simp only [M₁, FinGSA.transMat_eq, FinDetGSA.toFinGSA, X, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single (D₁.delta q₁ α p)]
      · simp [hdelta]
      · intro r _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hR : (∑ s : Q₂, X q₁ s * M₂.transMat s q₂) =
        ∑ α : FinAtom T, ∑ p : A,
          if q₂ = D₂.delta (h q₁) α p then atomKAT α * KATQuot.ofAct p else 0 := by
      rw [Finset.sum_eq_single (h q₁)]
      · simp [M₂, FinGSA.transMat_eq, FinDetGSA.toFinGSA, X]
      · intro s _ hne; simp [X, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hL, hR]
  have hstar := matrixStar_mul_eq_of_comm hcomm
  have hacc_vec : ∀ q₁, M₁.acceptVec q₁ = ∑ q₂ : Q₂, X q₁ q₂ * M₂.acceptVec q₂ := by
    intro q₁
    rw [Finset.sum_eq_single (h q₁)]
    · simp only [X, ↓reduceIte, one_mul, M₁, M₂, FinGSA.acceptVec_eq, FinDetGSA.toFinGSA, hacc]
    · intro q₂ _ hne; simp [X, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hst_vec : ∀ q₂, M₂.startVec q₂ = ∑ q₁ : Q₁, M₁.startVec q₁ * X q₁ q₂ := by
    intro q₂
    rw [Finset.sum_eq_single D₁.start]
    · simp [M₁, M₂, FinGSA.startVec_eq, FinDetGSA.toFinGSA, X, hstart]
    · intro q₁ _ hne; simp [M₁, FinGSA.startVec_eq, FinDetGSA.toFinGSA, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [FinGSA.val_eq, FinGSA.val_eq]
  change ∑ q₁ : Q₁, ∑ r₁ : Q₁, M₁.startVec q₁ * matrixStar M₁.transMat q₁ r₁ * M₁.acceptVec r₁ =
    ∑ q₂ : Q₂, ∑ r₂ : Q₂, M₂.startVec q₂ * matrixStar M₂.transMat q₂ r₂ * M₂.acceptVec r₂
  simp only [hacc_vec]
  calc
    ∑ q₁ : Q₁, ∑ r₁ : Q₁,
        M₁.startVec q₁ * matrixStar M₁.transMat q₁ r₁ * ∑ r₂ : Q₂, X r₁ r₂ * M₂.acceptVec r₂
      = ∑ q₁ : Q₁, ∑ r₂ : Q₂,
          M₁.startVec q₁ * (matrixStar M₁.transMat * X) q₁ r₂ * M₂.acceptVec r₂ := by
          refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
          simp only [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
    _ = ∑ q₁ : Q₁, ∑ r₂ : Q₂,
          M₁.startVec q₁ * (X * matrixStar M₂.transMat) q₁ r₂ * M₂.acceptVec r₂ := by
          rw [hstar]
    _ = ∑ q₂ : Q₂, ∑ r₂ : Q₂,
          (∑ q₁ : Q₁, M₁.startVec q₁ * X q₁ q₂) * matrixStar M₂.transMat q₂ r₂ *
            M₂.acceptVec r₂ := by
          simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          calc
            ∑ q₁ : Q₁, ∑ r₂ : Q₂, ∑ q₂ : Q₂,
                M₁.startVec q₁ * (X q₁ q₂ * (matrixStar M₂.transMat q₂ r₂ * M₂.acceptVec r₂))
              = ∑ q₁ : Q₁, ∑ q₂ : Q₂, ∑ r₂ : Q₂,
                  M₁.startVec q₁ * (X q₁ q₂ * (matrixStar M₂.transMat q₂ r₂ * M₂.acceptVec r₂)) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ q₂ : Q₂, ∑ q₁ : Q₁, ∑ r₂ : Q₂,
                  M₁.startVec q₁ * (X q₁ q₂ * (matrixStar M₂.transMat q₂ r₂ * M₂.acceptVec r₂)) :=
                Finset.sum_comm
            _ = ∑ q₂ : Q₂, ∑ r₂ : Q₂, ∑ q₁ : Q₁,
                  M₁.startVec q₁ * (X q₁ q₂ * (matrixStar M₂.transMat q₂ r₂ * M₂.acceptVec r₂)) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ q₂ : Q₂, ∑ r₂ : Q₂,
          M₂.startVec q₂ * matrixStar M₂.transMat q₂ r₂ * M₂.acceptVec r₂ := by
          simp only [← hst_vec]

/-- Two `FinDetGSA`s accepting the same guarded language have equal matrix values in `KATQuot`. -/
theorem finDetGSA_val_eq_of_lang_eq {T : Type u} {A : Type v} {Q₁ Q₂ : Type w}
    [Fintype T] [DecidableEq T] [Fintype A] [Fintype Q₁] [Fintype Q₂]
    (D₁ : FinDetGSA T A Q₁) (D₂ : FinDetGSA T A Q₂)
    (hlang : D₁.toFinGSA.lang = D₂.toFinGSA.lang) :
    D₁.toFinGSA.val = D₂.toFinGSA.val := by
  classical
  have hstart_lang : D₁.toFinGSA.toGSAutomaton.lang D₁.start =
      D₂.toFinGSA.toGSAutomaton.lang D₂.start := by
    have hD : ∀ {Q : Type w} (D : FinDetGSA T A Q),
        D.toFinGSA.lang = D.toFinGSA.toGSAutomaton.lang D.start := by
      intro Q D
      ext w
      rw [FinGSA.mem_lang]
      simp only [FinDetGSA.toFinGSA, decide_eq_true_eq]
      exact ⟨fun ⟨q, hq, hw⟩ ↦ hq ▸ hw, fun hw ↦ ⟨D.start, rfl, hw⟩⟩
    rw [← hD D₁, ← hD D₂, hlang]
  let Qp := {p : Q₁ × Q₂ //
    D₁.toFinGSA.toGSAutomaton.lang p.1 = D₂.toFinGSA.toGSAutomaton.lang p.2}
  have hstep_cons : ∀ {Q : Type w} (D : FinDetGSA T A Q) (q : Q) (α : FinAtom T) (p : A)
      (w : GuardedString T A),
      GuardedString.cons α.toAtom p w ∈ D.toFinGSA.toGSAutomaton.lang q ↔
        w ∈ D.toFinGSA.toGSAutomaton.lang (D.delta q α p) := by
    intro Q D q α p w
    rw [GSAutomaton.mem_lang_cons]
    simp only [FinGSA.toGSAutomaton_step, FinDetGSA.toFinGSA, FinAtom.ofAtom_toAtom,
      decide_eq_true_eq]
    exact ⟨fun ⟨q', hq', hw⟩ ↦ hq' ▸ hw, fun hw ↦ ⟨D.delta q α p, rfl, hw⟩⟩
  have hclosed : ∀ (p : Qp) (α : FinAtom T) (a : A),
      D₁.toFinGSA.toGSAutomaton.lang (D₁.delta p.1.1 α a) =
        D₂.toFinGSA.toGSAutomaton.lang (D₂.delta p.1.2 α a) := by
    intro p α a
    ext w
    rw [← hstep_cons D₁, ← hstep_cons D₂, p.2]
  have hacc_eq : ∀ (p : Qp) (α : FinAtom T), D₁.accept p.1.1 α = D₂.accept p.1.2 α := by
    intro p α
    have h1 : D₁.accept p.1.1 α = true ↔
        GuardedString.single α.toAtom ∈ D₁.toFinGSA.toGSAutomaton.lang p.1.1 := by
      rw [GSAutomaton.mem_lang_single, FinGSA.toGSAutomaton_accept]
      simp [FinDetGSA.toFinGSA]
    have h2 : D₂.accept p.1.2 α = true ↔
        GuardedString.single α.toAtom ∈ D₂.toFinGSA.toGSAutomaton.lang p.1.2 := by
      rw [GSAutomaton.mem_lang_single, FinGSA.toGSAutomaton_accept]
      simp [FinDetGSA.toFinGSA]
    rw [Bool.eq_iff_iff, h1, h2, p.2]
  let P : FinDetGSA T A Qp :=
    { start := ⟨(D₁.start, D₂.start), hstart_lang⟩
      delta := fun p α a ↦ ⟨(D₁.delta p.1.1 α a, D₂.delta p.1.2 α a), hclosed p α a⟩
      accept := fun p α ↦ D₁.accept p.1.1 α }
  have h1 : P.toFinGSA.val = D₁.toFinGSA.val :=
    finDetGSA_hom_val_eq P D₁ (fun p ↦ p.1.1) rfl (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have h2 : P.toFinGSA.val = D₂.toFinGSA.val :=
    finDetGSA_hom_val_eq P D₂ (fun p ↦ p.1.2) rfl (fun _ _ _ ↦ rfl) (fun p α ↦ hacc_eq p α)
  rw [← h1, h2]

/-- Kozen–Smith KAT completeness over finite test and action alphabets (`main.tex:337`). -/
theorem kat_complete_fintype {T : Type u} {A : Type v}
    [Finite T] [Finite A] {e f : KATExp T A}
    (h : guardLang e = guardLang f) : KATEquiv e f := by
  classical
  have := Fintype.ofFinite T
  have := Fintype.ofFinite A
  have hM₁ : (ofKATExp e).val = KATQuot.mk e := ofKATExp_val e
  have hM₂ : (ofKATExp f).val = KATQuot.mk f := ofKATExp_val f
  let D₁ := determinize (ofKATExp e)
  let D₂ := determinize (ofKATExp f)
  have hD₁_val : D₁.toFinGSA.val = KATQuot.mk e := by
    rw [determinize_val, hM₁]
  have hD₂_val : D₂.toFinGSA.val = KATQuot.mk f := by
    rw [determinize_val, hM₂]
  have hD_lang : D₁.toFinGSA.lang = D₂.toFinGSA.lang := by
    rw [← FinGSA.val_guardLang_eq_lang, ← FinGSA.val_guardLang_eq_lang, hD₁_val, hD₂_val]
    simpa [KATQuot.guardLang_mk] using h
  have hval_eq : D₁.toFinGSA.val = D₂.toFinGSA.val :=
    finDetGSA_val_eq_of_lang_eq D₁ D₂ hD_lang
  rw [hD₁_val, hD₂_val] at hval_eq
  exact KATQuot.mk_eq_iff.mp hval_eq

/-! ## Finite-support reduction to arbitrary alphabets `T` and `A` -/

/-- Finite set of primitive tests occurring in a Boolean test expression. -/
noncomputable def BExp.support {T : Type u} : BExp T → Finset T
  | .zero => ∅
  | .one => ∅
  | .prim t => {t}
  | .or b c => by classical exact b.support ∪ c.support
  | .and b c => by classical exact b.support ∪ c.support
  | .not b => b.support

/-- Finite set of primitive tests occurring in a KAT expression. -/
noncomputable def KATExp.testSupport {T : Type u} {A : Type v} : KATExp T A → Finset T
  | .test b => b.support
  | .act _ => ∅
  | .add e f => by classical exact e.testSupport ∪ f.testSupport
  | .mul e f => by classical exact e.testSupport ∪ f.testSupport
  | .star e => e.testSupport

/-- Finite set of primitive actions occurring in a KAT expression. -/
noncomputable def KATExp.actSupport {T : Type u} {A : Type v} : KATExp T A → Finset A
  | .test _ => ∅
  | .act p => {p}
  | .add e f => by classical exact e.actSupport ∪ f.actSupport
  | .mul e f => by classical exact e.actSupport ∪ f.actSupport
  | .star e => e.actSupport

private noncomputable def BExp.restrict {T : Type u} (ts : Finset T) :
    ∀ b : BExp T, b.support ⊆ ts → BExp {t // t ∈ ts}
  | .zero, _ => .zero
  | .one, _ => .one
  | .prim t, h => .prim ⟨t, h (by simp [BExp.support])⟩
  | .or b c, h =>
    have hb : b.support ⊆ ts := fun t ht ↦ h (by classical exact Finset.mem_union_left _ ht)
    have hc : c.support ⊆ ts := fun t ht ↦ h (by classical exact Finset.mem_union_right _ ht)
    .or (b.restrict ts hb) (c.restrict ts hc)
  | .and b c, h =>
    have hb : b.support ⊆ ts := fun t ht ↦ h (by classical exact Finset.mem_union_left _ ht)
    have hc : c.support ⊆ ts := fun t ht ↦ h (by classical exact Finset.mem_union_right _ ht)
    .and (b.restrict ts hb) (c.restrict ts hc)
  | .not b, h => .not (b.restrict ts h)

private theorem BExp.map_restrict {T : Type u} (ts : Finset T) :
    ∀ (b : BExp T) (h : b.support ⊆ ts), (b.restrict ts h).map Subtype.val = b
  | .zero, _ => BExp.map_zero _
  | .one, _ => BExp.map_one _
  | .prim t, h => by simp [BExp.restrict]
  | .or b c, h => by
    simp only [BExp.restrict, BExp.map_or]
    rw [BExp.map_restrict ts b _, BExp.map_restrict ts c _]
  | .and b c, h => by
    simp only [BExp.restrict, BExp.map_and]
    rw [BExp.map_restrict ts b _, BExp.map_restrict ts c _]
  | .not b, h => by
    have h' : b.support ⊆ ts := h
    change ((b.restrict ts h').not).map Subtype.val = b.not
    rw [BExp.map_not, BExp.map_restrict ts b h']

private noncomputable def KATExp.restrict {T : Type u} {A : Type v}
    (ts : Finset T) (as : Finset A) :
    ∀ e : KATExp T A, e.testSupport ⊆ ts → e.actSupport ⊆ as →
      KATExp {t // t ∈ ts} {a // a ∈ as}
  | .test b, ht, _ => .test (b.restrict ts ht)
  | .act p, _, ha => .act ⟨p, ha (by simp [KATExp.actSupport])⟩
  | .add e f, ht, ha =>
    have hte : e.testSupport ⊆ ts := fun t h ↦ ht (by classical exact Finset.mem_union_left _ h)
    have htf : f.testSupport ⊆ ts := fun t h ↦ ht (by classical exact Finset.mem_union_right _ h)
    have hae : e.actSupport ⊆ as := fun a h ↦ ha (by classical exact Finset.mem_union_left _ h)
    have haf : f.actSupport ⊆ as := fun a h ↦ ha (by classical exact Finset.mem_union_right _ h)
    .add (e.restrict ts as hte hae) (f.restrict ts as htf haf)
  | .mul e f, ht, ha =>
    have hte : e.testSupport ⊆ ts := fun t h ↦ ht (by classical exact Finset.mem_union_left _ h)
    have htf : f.testSupport ⊆ ts := fun t h ↦ ht (by classical exact Finset.mem_union_right _ h)
    have hae : e.actSupport ⊆ as := fun a h ↦ ha (by classical exact Finset.mem_union_left _ h)
    have haf : f.actSupport ⊆ as := fun a h ↦ ha (by classical exact Finset.mem_union_right _ h)
    .mul (e.restrict ts as hte hae) (f.restrict ts as htf haf)
  | .star e, ht, ha => .star (e.restrict ts as ht ha)

private theorem KATExp.map_restrict {T : Type u} {A : Type v}
    (ts : Finset T) (as : Finset A) :
    ∀ (e : KATExp T A) (ht : e.testSupport ⊆ ts) (ha : e.actSupport ⊆ as),
      (e.restrict ts as ht ha).map Subtype.val Subtype.val = e
  | .test b, ht, _ => by
    have ht' : b.support ⊆ ts := ht
    change (KATExp.test (b.restrict ts ht')).map Subtype.val Subtype.val = .test b
    rw [KATExp.map_test, BExp.map_restrict ts b ht']
  | .act p, _, ha => by simp [KATExp.restrict]
  | .add e f, ht, ha => by
    simp only [KATExp.restrict, KATExp.map_add]
    rw [KATExp.map_restrict ts as e _ _, KATExp.map_restrict ts as f _ _]
  | .mul e f, ht, ha => by
    simp only [KATExp.restrict, KATExp.map_mul]
    rw [KATExp.map_restrict ts as e _ _, KATExp.map_restrict ts as f _ _]
  | .star e, ht, ha => by
    have ht' : e.testSupport ⊆ ts := ht
    have ha' : e.actSupport ⊆ as := ha
    change (KATExp.star (e.restrict ts as ht' ha')).map Subtype.val Subtype.val = e.star
    rw [KATExp.map_star, KATExp.map_restrict ts as e ht' ha']

/-- Pushforward of a guarded string along injections `ιT : T' → T` and `ιA : A' → A`. -/
private def mapGuardedString {T' T : Type u} {A' A : Type v}
    (ιT : T' → T) (ιA : A' → A) (w : GuardedString T' A') : GuardedString T A where
  head := ιT '' w.head
  tail := w.tail.map fun p ↦ (ιA p.1, ιT '' p.2)

private theorem mapGuardedString_single {T' T : Type u} {A' A : Type v}
    (ιT : T' → T) (ιA : A' → A) (α : Atom T') :
    mapGuardedString ιT ιA (GuardedString.single α) = GuardedString.single (ιT '' α) := by
  ext <;> simp [mapGuardedString]

private theorem mapGuardedString_step {T' T : Type u} {A' A : Type v}
    (ιT : T' → T) (ιA : A' → A) (α : Atom T') (p : A') (β : Atom T') :
    mapGuardedString ιT ιA (GuardedString.step α p β) =
      GuardedString.step (ιT '' α) (ιA p) (ιT '' β) := by
  ext <;> simp [mapGuardedString]

private theorem mapGuardedString_cons {T' T : Type u} {A' A : Type v}
    (ιT : T' → T) (ιA : A' → A) (α : Atom T') (p : A') (w : GuardedString T' A') :
    mapGuardedString ιT ιA (GuardedString.cons α p w) =
      GuardedString.cons (ιT '' α) (ιA p) (mapGuardedString ιT ιA w) := by
  ext <;> simp [mapGuardedString]

private theorem mapGuardedString_last {T' T : Type u} {A' A : Type v}
    (ιT : T' → T) (ιA : A' → A) (w : GuardedString T' A') :
    (mapGuardedString ιT ιA w).last = ιT '' w.last := by
  induction w using GuardedString.ind with
  | hsingle α =>
    rw [mapGuardedString_single, GuardedString.last_single, GuardedString.last_single]
  | hcons α p w ih =>
    rw [mapGuardedString_cons, GuardedString.last_cons, GuardedString.last_cons, ih]

private theorem mapGuardedString_concat {T' T : Type u} {A' A : Type v}
    (ιT : T' → T) (ιA : A' → A) (w₁ w₂ : GuardedString T' A') :
    mapGuardedString ιT ιA (w₁.concat w₂) =
      (mapGuardedString ιT ιA w₁).concat (mapGuardedString ιT ιA w₂) := by
  ext <;> simp [mapGuardedString]

private theorem mapGuardedString_injective {T' T : Type u} {A' A : Type v}
    {ιT : T' → T} {ιA : A' → A} (hT : Function.Injective ιT) (hA : Function.Injective ιA) :
    Function.Injective (mapGuardedString ιT ιA) := by
  intro w₁ w₂ h
  have himg : Function.Injective (Set.image ιT) := Set.image_injective.mpr hT
  have hhd : w₁.head = w₂.head := himg (congrArg GuardedString.head h)
  have htl : w₁.tail = w₂.tail := by
    have hmap := congrArg GuardedString.tail h
    simp only [mapGuardedString] at hmap
    exact List.map_injective_iff.mpr
      (fun ⟨a₁, β₁⟩ ⟨a₂, β₂⟩ hpair ↦ by
        simp only [Prod.mk.injEq] at hpair
        exact Prod.ext (hA hpair.1) (himg hpair.2))
      hmap
  exact GuardedString.ext hhd htl

private theorem mapGuardedString_concat_split {T' T : Type u} {A' A : Type v}
    {ιT : T' → T} {ιA : A' → A} (hT : Function.Injective ιT) (hA : Function.Injective ιA)
    {w : GuardedString T' A'} {u₁ u₂ : GuardedString T A}
    (hlast : u₁.last = u₂.head) (hcat : mapGuardedString ιT ιA w = u₁.concat u₂) :
    ∃ w₁ w₂ : GuardedString T' A',
      w₁.last = w₂.head ∧ w = w₁.concat w₂ ∧
        u₁ = mapGuardedString ιT ιA w₁ ∧ u₂ = mapGuardedString ιT ιA w₂ := by
  rcases w with ⟨α, l⟩
  rcases u₁ with ⟨α₁, l₁⟩
  rcases u₂ with ⟨α₂, l₂⟩
  have hhd : ιT '' α = α₁ := by
    have h := congrArg GuardedString.head hcat
    simpa [mapGuardedString] using h
  have htl : l.map (fun p ↦ (ιA p.1, ιT '' p.2)) = l₁ ++ l₂ := by
    have h := congrArg GuardedString.tail hcat
    simpa [mapGuardedString] using h
  let k := l₁.length
  let s₁ := l.take k
  let s₂ := l.drop k
  have hs₁_map : s₁.map (fun p ↦ (ιA p.1, ιT '' p.2)) = l₁ := by
    calc
      s₁.map (fun p ↦ (ιA p.1, ιT '' p.2))
        = (l.map (fun p ↦ (ιA p.1, ιT '' p.2))).take k := List.map_take
      _ = (l₁ ++ l₂).take k := by rw [htl]
      _ = l₁ := List.take_left
  have hs₂_map : s₂.map (fun p ↦ (ιA p.1, ιT '' p.2)) = l₂ := by
    calc
      s₂.map (fun p ↦ (ιA p.1, ιT '' p.2))
        = (l.map (fun p ↦ (ιA p.1, ιT '' p.2))).drop k := List.map_drop
      _ = (l₁ ++ l₂).drop k := by rw [htl]
      _ = l₂ := List.drop_left
  let w₁ : GuardedString T' A' := ⟨α, s₁⟩
  let w₂ : GuardedString T' A' := ⟨w₁.last, s₂⟩
  have hu₁ : (⟨α₁, l₁⟩ : GuardedString T A) = mapGuardedString ιT ιA w₁ :=
    GuardedString.ext hhd.symm hs₁_map.symm
  have hα₂ : α₂ = ιT '' w₁.last := by
    have hl : (⟨α₁, l₁⟩ : GuardedString T A).last = α₂ := hlast
    rw [← hl, hu₁, mapGuardedString_last]
  have hu₂ : (⟨α₂, l₂⟩ : GuardedString T A) = mapGuardedString ιT ιA w₂ :=
    GuardedString.ext hα₂ hs₂_map.symm
  have hw : (⟨α, l⟩ : GuardedString T' A') = w₁.concat w₂ := by
    apply mapGuardedString_injective hT hA
    rw [mapGuardedString_concat, ← hu₁, ← hu₂, hcat]
  exact ⟨w₁, w₂, rfl, hw, hu₁, hu₂⟩

private theorem evalAtom_map_image {T' T : Type u} {ιT : T' → T} (hT : Function.Injective ιT)
    (b : BExp T') (α : Atom T') :
    (b.map ιT).evalAtom (ιT '' α) ↔ b.evalAtom α := by
  induction b with
  | zero => simp
  | one => simp
  | prim t =>
    simp only [BExp.map_prim, BExp.evalAtom_prim, Set.mem_image]
    exact ⟨fun ⟨t', ht', heq⟩ ↦ hT heq ▸ ht', fun ht ↦ ⟨t, ht, rfl⟩⟩
  | or b c ihb ihc => simp [ihb, ihc]
  | and b c ihb ihc => simp [ihb, ihc]
  | not b ih => simp [ih]

private theorem mem_guardLang_map_iff {T' T : Type u} {A' A : Type v}
    {ιT : T' → T} {ιA : A' → A} (hT : Function.Injective ιT) (hA : Function.Injective ιA)
    (e : KATExp T' A') (w : GuardedString T' A') :
    mapGuardedString ιT ιA w ∈ guardLang (e.map ιT ιA) ↔ w ∈ guardLang e := by
  have hfusion : ∀ {L₁' L₂' : GuardedLang T' A'} {L₁ L₂ : GuardedLang T A},
      (∀ u, mapGuardedString ιT ιA u ∈ L₁ ↔ u ∈ L₁') →
      (∀ u, mapGuardedString ιT ιA u ∈ L₂ ↔ u ∈ L₂') →
      ∀ u, mapGuardedString ιT ιA u ∈ fusion L₁ L₂ ↔ u ∈ fusion L₁' L₂' := by
    intro L₁' L₂' L₁ L₂ h₁ h₂ u
    rw [mem_fusion, mem_fusion]
    constructor
    · rintro ⟨u₁, hu₁, u₂, hu₂, hlast, hcat⟩
      rcases mapGuardedString_concat_split hT hA hlast hcat with
        ⟨w₁, w₂, hlw, rfl, rfl, rfl⟩
      exact ⟨w₁, (h₁ w₁).mp hu₁, w₂, (h₂ w₂).mp hu₂, hlw, rfl⟩
    · rintro ⟨w₁, hw₁, w₂, hw₂, hlw, rfl⟩
      refine ⟨mapGuardedString ιT ιA w₁, (h₁ w₁).mpr hw₁,
        mapGuardedString ιT ιA w₂, (h₂ w₂).mpr hw₂, ?_, mapGuardedString_concat ιT ιA w₁ w₂⟩
      rw [mapGuardedString_last, hlw]
      rfl
  induction e generalizing w with
  | test b =>
    simp only [KATExp.map_test, guardLang_test, mem_guardLangBExp]
    constructor
    · rintro ⟨α', hα', heq⟩
      have htl : w.tail = [] := by
        have h := congrArg GuardedString.tail heq
        simpa [mapGuardedString] using h
      have hw : w = GuardedString.single w.head :=
        GuardedString.ext (by simp) (by simpa using htl)
      have hhd : ιT '' w.head = α' := by
        have h := congrArg GuardedString.head heq
        simpa [mapGuardedString] using h
      rw [← hhd, evalAtom_map_image hT] at hα'
      exact ⟨w.head, hα', hw⟩
    · rintro ⟨α, hα, rfl⟩
      exact ⟨ιT '' α, (evalAtom_map_image hT b α).mpr hα, mapGuardedString_single ιT ιA α⟩
  | act p =>
    simp only [KATExp.map_act, guardLang_act, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨α', β', heq⟩
      rcases w with ⟨α, l⟩
      cases l with
      | nil =>
        have h := congrArg GuardedString.tail heq
        simp [mapGuardedString] at h
      | cons hd tl =>
        cases tl with
        | nil =>
          have h := congrArg GuardedString.tail heq
          simp only [mapGuardedString, GuardedString.tail_step, List.map_cons, List.map_nil,
            List.cons.injEq, Prod.mk.injEq, and_true] at h
          rcases hd with ⟨a', β'⟩
          have ha : a' = p := hA h.1
          refine ⟨α, β', GuardedString.ext (by simp) (by rw [GuardedString.tail_step, ha])⟩
        | cons _ _ =>
          have h := congrArg GuardedString.tail heq
          simp [mapGuardedString] at h
    · rintro ⟨α, β, rfl⟩
      exact ⟨ιT '' α, ιT '' β, mapGuardedString_step ιT ιA α p β⟩
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [KATExp.map_add, guardLang_add, Set.mem_union, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [KATExp.map_mul, guardLang_mul]
    exact hfusion ih₁ ih₂ w
  | star e ih =>
    simp only [KATExp.map_star, guardLang_star, mem_fusionStar]
    have hpow : ∀ n u,
        mapGuardedString ιT ιA u ∈ fusionPow (guardLang (e.map ιT ιA)) n ↔
          u ∈ fusionPow (guardLang e) n := by
      intro n
      induction n with
      | zero =>
        intro u
        simp only [fusionPow_zero, mem_guardLangOne]
        constructor
        · rintro ⟨α', heq⟩
          have htl : u.tail = [] := by
            have h := congrArg GuardedString.tail heq
            simpa [mapGuardedString] using h
          exact ⟨u.head, by ext <;> simp [htl]⟩
        · rintro ⟨α, rfl⟩
          exact ⟨ιT '' α, mapGuardedString_single ιT ιA α⟩
      | succ n ihn =>
        intro u
        simp only [fusionPow_succ]
        exact hfusion ihn ih u
    exact exists_congr fun n ↦ hpow n w

/-- **Kozen–Smith Completeness Theorem for KAT (`main.tex:337`)**: for arbitrary primitive test
and action types `T` and `A`, if two KAT expressions have equal guarded languages, then they are
provably equivalent from the KAT axioms (`Figure 3`). -/
theorem kat_complete {T : Type u} {A : Type v} {e f : KATExp T A}
    (h : guardLang e = guardLang f) : KATEquiv e f := by
  classical
  let ts : Finset T := e.testSupport ∪ f.testSupport
  let as : Finset A := e.actSupport ∪ f.actSupport
  let e' : KATExp {t // t ∈ ts} {a // a ∈ as} :=
    e.restrict ts as Finset.subset_union_left Finset.subset_union_left
  let f' : KATExp {t // t ∈ ts} {a // a ∈ as} :=
    f.restrict ts as Finset.subset_union_right Finset.subset_union_right
  have he : e'.map Subtype.val Subtype.val = e :=
    KATExp.map_restrict ts as e _ _
  have hf : f'.map Subtype.val Subtype.val = f :=
    KATExp.map_restrict ts as f _ _
  have hlang' : guardLang e' = guardLang f' := by
    ext w
    rw [← mem_guardLang_map_iff Subtype.val_injective Subtype.val_injective e' w,
      ← mem_guardLang_map_iff Subtype.val_injective Subtype.val_injective f' w,
      he, hf, h]
  have heq' : KATEquiv e' f' := kat_complete_fintype hlang'
  have hmap := KATEquiv.map Subtype.val Subtype.val heq'
  rwa [he, hf] at hmap

/-- **Soundness and Completeness of KAT (`main.tex:336-337`)**: guarded-string language equivalence
coincides with provable KAT equivalence `KATEquiv`. -/
theorem guardLang_eq_iff_katEquiv {T : Type u} {A : Type v} (e f : KATExp T A) :
    guardLang e = guardLang f ↔ KATEquiv e f :=
  ⟨kat_complete, katEquiv_sound⟩

/-- **Relational Soundness and Completeness of KAT (`main.tex:263, 336-337`)**: two KAT expressions
have the same relational semantics under every interpretation `I` (at the universe `max u v`) iff
they are provably KAT-equivalent. -/
theorem forall_relSem_eq_iff_katEquiv {T : Type u} {A : Type v} (e f : KATExp T A) :
    (∀ (S : Type (max u v)) (I : RelInterp T A S), relSem I e = relSem I f) ↔ KATEquiv e f := by
  rw [← guardLang_eq_iff_forall_relSem_eq, guardLang_eq_iff_katEquiv]

end Papers.arxiv_2507_07480

end
