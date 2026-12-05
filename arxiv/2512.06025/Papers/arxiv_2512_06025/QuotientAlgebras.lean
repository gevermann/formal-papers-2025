module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, Jonas Hofer, Christian
   Sattler, "A Note About Models of Synthetic Algebraic Geometry", arXiv:2512.06025,
   https://arxiv.org/abs/2512.06025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06025.Section1Obstruction
public import Papers.arxiv_2512_06025.TermModels
public import PaperLib.RingTheory.Groebner.PrincipalNormalForm

import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Section 2.2 (Part I): Gröbner Normal Forms and Corollary 2.3

This module formalizes the levelwise quotient-algebra core of Subsection 2.2 (*A model*,
Corollary 2.3, `note.tex`, lines 286–298) of Coquand–Höfer–Sattler, *A Note About Models of
Synthetic Algebraic Geometry* (`arXiv:2512.06025`), under standard Lean axioms.

When `L` is a finitely presented algebra over a discrete field or over `ℤ` (more generally, over
any commutative principal ideal ring `R`), `L[X_1, ..., X_n] / (q_1, ..., q_m)` is finitely
presented over `R`. Using principal-ideal Gröbner normal forms
(`MonomialOrder.quotEquivPrincipalNormalForm`) and Lemma 2.2 (`lemma_2_2_initial_hset_model`), we
prove **Corollary 2.3** in both the equational-model and `CubicalRingHom`
formulations.

## Main declarations

* `FpAlgFunc`, `fpAlgLang`, `fpAlgEqTheory`, `QuotAlg`, `setInitialAlgEquivQuotAlg`:
  first-order equational theory of `L[X_1, ..., X_n] / (q_1, ..., q_m)` and its canonical
  `L`-algebra isomorphism with `MvPolynomial (Fin n) L ⧸ Ideal.span (Set.range q)`.
* `fpAlgNormalFormData`, `fpAlg_groebnerBasis_normalForm`:
  principal-ideal Gröbner `NormalFormData` for `fpAlgEqTheory L n m q` over any commutative
  principal ideal ring `R`, plus finite monic Gröbner basis agreement over a field `k`.
* `corollary_2_3_quot`, `corollary_2_3_quot_field`, `corollary_2_3_quot_int`,
  `corollary_2_3_cubicalRingHom_universal`:
  **Corollary 2.3** — `Δ(L[X_1, ..., X_n] / (q_1, ..., q_m))` is the initial
  cubical homotopy-set quotient of `(ΔL)[X_1, ..., X_n]` by `(q_1, ..., q_m)`.

## Source correspondence

* `note.tex`, Subsection 2.2, Corollary 2.3 (`lines 286–298`,
  `arXiv:2512.06025`).

## Formalization Notes

None.
-/

public section

universe v u

namespace Papers.arxiv_2512_06025

open CategoryTheory Opposite

/-! ### 1. First-Order Equational Theory of `L[X_1, ..., X_n] / (q_1, ..., q_m)` -/

/-- Function symbols of the algebraic language of `L`-algebras on `n` generators `Fin n`. -/
inductive FpAlgFunc (L : Type u) (n : ℕ) : ℕ → Type u where
  /-- Scalar constant `l ∈ L`. -/
  | const : L → FpAlgFunc L n 0
  /-- Indeterminate generator `X_i` (`i : Fin n`). -/
  | gen : Fin n → FpAlgFunc L n 0
  /-- Ring zero `0`. -/
  | zero : FpAlgFunc L n 0
  /-- Ring one `1`. -/
  | one : FpAlgFunc L n 0
  /-- Ring negation `-`. -/
  | neg : FpAlgFunc L n 1
  /-- Ring addition `+`. -/
  | add : FpAlgFunc L n 2
  /-- Ring multiplication `*`. -/
  | mul : FpAlgFunc L n 2

/-- First-order algebraic language of commutative `L`-algebras on `n` generators. -/
abbrev fpAlgLang (L : Type u) (n : ℕ) : FirstOrder.Language.{u, 0} where
  Functions := FpAlgFunc L n
  Relations _ := PEmpty

namespace FpAlgTerm

/-- Constant term for `l : L`. -/
@[expose] def const {L : Type u} {n : ℕ} {α : Type*} (l : L) : (fpAlgLang L n).Term α :=
  .func (FpAlgFunc.const l) Fin.elim0

/-- Generator term `X_i`. -/
@[expose] def gen {L : Type u} {n : ℕ} {α : Type*} (i : Fin n) : (fpAlgLang L n).Term α :=
  .func (FpAlgFunc.gen i) Fin.elim0

/-- Zero term `0`. -/
@[expose] def zero {L : Type u} {n : ℕ} {α : Type*} : (fpAlgLang L n).Term α :=
  .func FpAlgFunc.zero Fin.elim0

/-- One term `1`. -/
@[expose] def one {L : Type u} {n : ℕ} {α : Type*} : (fpAlgLang L n).Term α :=
  .func FpAlgFunc.one Fin.elim0

/-- Negation term `-t`. -/
@[expose] def neg {L : Type u} {n : ℕ} {α : Type*} (t : (fpAlgLang L n).Term α) :
    (fpAlgLang L n).Term α :=
  .func FpAlgFunc.neg fun _ ↦ t

/-- Addition term `s + t`. -/
@[expose] def add {L : Type u} {n : ℕ} {α : Type*} (s t : (fpAlgLang L n).Term α) :
    (fpAlgLang L n).Term α :=
  .func FpAlgFunc.add fun k ↦ if k.val = 0 then s else t

/-- Multiplication term `s * t`. -/
@[expose] def mul {L : Type u} {n : ℕ} {α : Type*} (s t : (fpAlgLang L n).Term α) :
    (fpAlgLang L n).Term α :=
  .func FpAlgFunc.mul fun k ↦ if k.val = 0 then s else t

/-- Iterated power of a closed term `t ^ d`. -/
def powTerm {L : Type u} {n : ℕ} (t : ClosedTerm (fpAlgLang L n)) :
    ℕ → ClosedTerm (fpAlgLang L n)
  | 0 => one
  | d + 1 => mul (powTerm t d) t

/-- Product of generator powers `∏ i < k, (s i) ^ (c i)`. -/
def prefixProdTerm {L : Type u} {n N : ℕ} (s : Fin N → ClosedTerm (fpAlgLang L n))
    (c : Fin N →₀ ℕ) : ∀ k : ℕ, k ≤ N → ClosedTerm (fpAlgLang L n)
  | 0, _ => one
  | k + 1, hk =>
    mul (prefixProdTerm s c k (Nat.le_of_succ_le hk)) (powTerm (s ⟨k, hk⟩) (c ⟨k, hk⟩))

/-- Sum of a list of closed terms in `fpAlgLang L n`. -/
def sumTerms {L : Type u} {n : ℕ} :
    List (ClosedTerm (fpAlgLang L n)) → ClosedTerm (fpAlgLang L n)
  | [] => zero
  | t :: ts => add t (sumTerms ts)

/-- Canonical closed term representing a polynomial `p : MvPolynomial (Fin N) R` via scalar map
`ι : R → L` and generator terms `s : Fin N → ClosedTerm (fpAlgLang L n)`, ordered by `Lex`. -/
noncomputable def polyViaToClosedTerm {R : Type*} [CommSemiring R] {L : Type u} {n N : ℕ}
    (ι : R → L) (s : Fin N → ClosedTerm (fpAlgLang L n))
    (p : MvPolynomial (Fin N) R) : ClosedTerm (fpAlgLang L n) :=
  let lexSet : Finset (Lex (Fin N →₀ ℕ)) := p.support.map toLex.toEmbedding
  let mons : List (Fin N →₀ ℕ) := (lexSet.sort (· ≤ ·)).map ofLex
  sumTerms (mons.map fun c ↦ mul (const (ι (p.coeff c))) (prefixProdTerm s c N le_rfl))

/-- Canonical closed term in `fpAlgLang L n` representing `p : MvPolynomial (Fin n) L`. -/
noncomputable def mvPolyToClosedTerm {L : Type u} [CommSemiring L] {n : ℕ}
    (p : MvPolynomial (Fin n) L) : ClosedTerm (fpAlgLang L n) :=
  polyViaToClosedTerm id (fun i ↦ gen i) p

end FpAlgTerm

/-- Equational axioms of commutative `L`-algebras in `fpAlgLang L n` (the eight commutative ring
laws plus preservation of `0, 1, +, -, *` by constants from `L`). -/
@[expose] def baseFpAlgAxioms (L : Type u) [CommRing L] (n : ℕ) :
    Set (FinEquation (fpAlgLang L n)) :=
  let x0 : (fpAlgLang L n).Term (Fin 3) := .var 0
  let x1 : (fpAlgLang L n).Term (Fin 3) := .var 1
  let x2 : (fpAlgLang L n).Term (Fin 3) := .var 2
  let y0 : (fpAlgLang L n).Term (Fin 2) := .var 0
  let y1 : (fpAlgLang L n).Term (Fin 2) := .var 1
  let z0 : (fpAlgLang L n).Term (Fin 1) := .var 0
  ({ ⟨3, (FpAlgTerm.add (FpAlgTerm.add x0 x1) x2, FpAlgTerm.add x0 (FpAlgTerm.add x1 x2))⟩,
     ⟨1, (FpAlgTerm.add FpAlgTerm.zero z0, z0)⟩,
     ⟨2, (FpAlgTerm.add y0 y1, FpAlgTerm.add y1 y0)⟩,
     ⟨1, (FpAlgTerm.add (FpAlgTerm.neg z0) z0, FpAlgTerm.zero)⟩,
     ⟨3, (FpAlgTerm.mul (FpAlgTerm.mul x0 x1) x2, FpAlgTerm.mul x0 (FpAlgTerm.mul x1 x2))⟩,
     ⟨1, (FpAlgTerm.mul FpAlgTerm.one z0, z0)⟩,
     ⟨2, (FpAlgTerm.mul y0 y1, FpAlgTerm.mul y1 y0)⟩,
     ⟨3, (FpAlgTerm.mul x0 (FpAlgTerm.add x1 x2),
          FpAlgTerm.add (FpAlgTerm.mul x0 x1) (FpAlgTerm.mul x0 x2))⟩,
     ⟨0, (FpAlgTerm.const (0 : L), FpAlgTerm.zero)⟩,
     ⟨0, (FpAlgTerm.const (1 : L), FpAlgTerm.one)⟩ } : Set (FinEquation (fpAlgLang L n))) ∪
  (Set.range fun p : L × L ↦
    (⟨0, (FpAlgTerm.const (p.1 + p.2),
          FpAlgTerm.add (FpAlgTerm.const p.1) (FpAlgTerm.const p.2))⟩ :
      FinEquation (fpAlgLang L n))) ∪
  (Set.range fun a : L ↦
    (⟨0, (FpAlgTerm.const (-a), FpAlgTerm.neg (FpAlgTerm.const a))⟩ :
      FinEquation (fpAlgLang L n))) ∪
  (Set.range fun p : L × L ↦
    (⟨0, (FpAlgTerm.const (p.1 * p.2),
          FpAlgTerm.mul (FpAlgTerm.const p.1) (FpAlgTerm.const p.2))⟩ :
      FinEquation (fpAlgLang L n)))

/-- First-order algebraic equational theory of the presented commutative `L`-algebra
`L[X_1, ..., X_n] / (q_1, ..., q_m)`. -/
noncomputable abbrev fpAlgEqTheory (L : Type u) [CommRing L] (n m : ℕ)
    (q : Fin m → MvPolynomial (Fin n) L) : AlgEqTheory.{u} where
  L := fpAlgLang L n
  isEmpty_relations _ := PEmpty.instIsEmpty
  axioms := baseFpAlgAxioms L n ∪ Set.range fun j : Fin m ↦
    (⟨0, ((FpAlgTerm.mvPolyToClosedTerm (q j)).relabel Empty.elim, FpAlgTerm.zero)⟩ :
      FinEquation (fpAlgLang L n))

/-- The set-theoretic quotient `L`-algebra `L[X_1, ..., X_n] / (q_1, ..., q_m)`. -/
abbrev QuotAlg (L : Type u) [CommRing L] (n m : ℕ)
    (q : Fin m → MvPolynomial (Fin n) L) : Type u :=
  MvPolynomial (Fin n) L ⧸ Ideal.span (Set.range q)

/-- Evaluate a closed term of `fpAlgLang L n` in a commutative ring `S` via a constant map
`u₀ : L → S` and generator assignment `x : Fin n → S`. -/
@[expose] def evalFpTermInRing {L : Type u} {n : ℕ} {S : Type*} [CommRing S]
    (u₀ : L → S) (x : Fin n → S) : ClosedTerm (fpAlgLang L n) → S
  | .var e => e.elim
  | .func (.const l) _ => u₀ l
  | .func (.gen i) _ => x i
  | .func .zero _ => 0
  | .func .one _ => 1
  | .func .neg ts => - evalFpTermInRing u₀ x (ts 0)
  | .func .add ts => evalFpTermInRing u₀ x (ts 0) + evalFpTermInRing u₀ x (ts 1)
  | .func .mul ts => evalFpTermInRing u₀ x (ts 0) * evalFpTermInRing u₀ x (ts 1)

private lemma evalFpTermInRing_powTerm {L : Type u} {n : ℕ} {S : Type*} [CommRing S]
    (u₀ : L → S) (x : Fin n → S) (t : ClosedTerm (fpAlgLang L n)) (d : ℕ) :
    evalFpTermInRing u₀ x (FpAlgTerm.powTerm t d) = (evalFpTermInRing u₀ x t) ^ d := by
  induction d with
  | zero => exact (pow_zero _).symm
  | succ d ih =>
    change evalFpTermInRing u₀ x (FpAlgTerm.powTerm t d) * evalFpTermInRing u₀ x t = _
    rw [ih, pow_succ]

private lemma evalFpTermInRing_prefixProd {L : Type u} {n N : ℕ} {S : Type*} [CommRing S]
    (u₀ : L → S) (x : Fin n → S) (s : Fin N → ClosedTerm (fpAlgLang L n)) (c : Fin N →₀ ℕ)
    (k : ℕ) (hk : k ≤ N) :
    evalFpTermInRing u₀ x (FpAlgTerm.prefixProdTerm s c k hk) =
      ∏ i : Fin k, (evalFpTermInRing u₀ x (s ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)) ^
        (c ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) := by
  induction k with
  | zero => simp [FpAlgTerm.prefixProdTerm, FpAlgTerm.one, evalFpTermInRing]
  | succ k ih =>
    change evalFpTermInRing u₀ x (FpAlgTerm.prefixProdTerm s c k _) *
        evalFpTermInRing u₀ x (FpAlgTerm.powTerm (s ⟨k, hk⟩) (c ⟨k, hk⟩)) = _
    rw [ih (Nat.le_of_succ_le hk), evalFpTermInRing_powTerm, Fin.prod_univ_castSucc]
    rfl

private lemma evalFpTermInRing_sumTerms {L : Type u} {n : ℕ} {S : Type*} [CommRing S]
    (u₀ : L → S) (x : Fin n → S) (ts : List (ClosedTerm (fpAlgLang L n))) :
    evalFpTermInRing u₀ x (FpAlgTerm.sumTerms ts) = (ts.map (evalFpTermInRing u₀ x)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change evalFpTermInRing u₀ x t + evalFpTermInRing u₀ x (FpAlgTerm.sumTerms ts) = _
    rw [ih, List.map_cons, List.sum_cons]

private lemma evalFpTermInRing_polyVia {R : Type*} [CommSemiring R] {L : Type u} [CommRing L]
    {n N : ℕ} {S : Type*} [CommRing S] (uHom : L →+* S) (x : Fin n → S) (ι : R →+* L)
    (s : Fin N → ClosedTerm (fpAlgLang L n)) (p : MvPolynomial (Fin N) R) :
    evalFpTermInRing uHom x (FpAlgTerm.polyViaToClosedTerm ι s p) =
      MvPolynomial.eval₂ (uHom.comp ι) (fun i ↦ evalFpTermInRing uHom x (s i)) p := by
  classical
  dsimp only [FpAlgTerm.polyViaToClosedTerm]
  rw [evalFpTermInRing_sumTerms]
  set lexSet : Finset (Lex (Fin N →₀ ℕ)) := p.support.map toLex.toEmbedding
  let g : (Fin N →₀ ℕ) → S := fun c ↦
    uHom (ι (p.coeff c)) * ∏ i : Fin N, (evalFpTermInRing uHom x (s i)) ^ (c i)
  have hmap : (((((lexSet.sort (· ≤ ·)).map ofLex).map fun c ↦
      FpAlgTerm.mul (FpAlgTerm.const (ι (p.coeff c)))
        (FpAlgTerm.prefixProdTerm s c N le_rfl))).map (evalFpTermInRing uHom x)) =
      (lexSet.sort (· ≤ ·)).map (fun z ↦ g (ofLex z)) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun z _ ↦ ?_
    change uHom (ι (p.coeff (ofLex z))) *
      evalFpTermInRing uHom x (FpAlgTerm.prefixProdTerm s (ofLex z) N le_rfl) = g (ofLex z)
    rw [evalFpTermInRing_prefixProd]
  rw [hmap]
  have hsum : ((lexSet.sort (· ≤ ·)).map (fun z ↦ g (ofLex z))).sum =
      ∑ z ∈ lexSet, g (ofLex z) := by
    rw [Finset.sum, ← lexSet.sort_eq (· ≤ ·), Multiset.map_coe, Multiset.sum_coe]
  rw [hsum, Finset.sum_map]
  change ∑ c ∈ p.support, g c = _
  rw [MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rfl

/-- Polynomial evaluation of a closed term of `fpAlgLang L n` in `MvPolynomial (Fin n) L`. -/
@[expose] noncomputable def evalTermPoly {L : Type u} [CommRing L] {n : ℕ} :
    ClosedTerm (fpAlgLang L n) → MvPolynomial (Fin n) L :=
  evalFpTermInRing MvPolynomial.C MvPolynomial.X

/-- Quotient evaluation of a closed term of `fpAlgLang L n` in `QuotAlg L n m q`. -/
@[expose] noncomputable def evalTermQuot {L : Type u} [CommRing L] {n m : ℕ}
    (q : Fin m → MvPolynomial (Fin n) L) (t : ClosedTerm (fpAlgLang L n)) : QuotAlg L n m q :=
  Ideal.Quotient.mk (Ideal.span (Set.range q)) (evalTermPoly t)

private lemma evalTermPoly_mvPolyToClosedTerm {L : Type u} [CommRing L] {n : ℕ}
    (p : MvPolynomial (Fin n) L) :
    evalTermPoly (FpAlgTerm.mvPolyToClosedTerm p) = p := by
  change evalFpTermInRing MvPolynomial.C MvPolynomial.X
    (FpAlgTerm.polyViaToClosedTerm (RingHom.id L) (fun i ↦ FpAlgTerm.gen i) p) = p
  rw [evalFpTermInRing_polyVia MvPolynomial.C MvPolynomial.X (RingHom.id L)]
  exact MvPolynomial.eval₂_eta p

private lemma subst_relabel_empty {L : Type u} {n : ℕ} (t : ClosedTerm (fpAlgLang L n))
    (σ : Fin 0 → ClosedTerm (fpAlgLang L n)) :
    (t.relabel Empty.elim).subst σ = t := by
  induction t with
  | var e => exact e.elim
  | func f ts ih =>
    simp only [FirstOrder.Language.Term.relabel, FirstOrder.Language.Term.subst]
    congr 1; funext k; exact ih k

private lemma evalTermQuot_eq_of_eqDer {L : Type u} [CommRing L] {n m : ℕ}
    (q : Fin m → MvPolynomial (Fin n) L) {t₁ t₂ : ClosedTerm (fpAlgEqTheory L n m q).L}
    (d : EqDer (fpAlgEqTheory L n m q) t₁ t₂) :
    evalTermQuot q t₁ = evalTermQuot q t₂ := by
  induction d with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | func f ts us _ ih =>
    rcases f with l | i | _ | _ | _ | _ | _
    · rfl
    · rfl
    · rfl
    · rfl
    · exact congrArg Neg.neg (ih 0)
    · exact congrArg₂ Add.add (ih 0) (ih 1)
    · exact congrArg₂ Mul.mul (ih 0) (ih 1)
  | of_axiom e he σ =>
    rcases he with hbase | ⟨j, hj⟩
    · have hpoly : evalTermPoly (e.1.subst σ) = evalTermPoly (e.2.subst σ) := by
        rcases hbase with ((hbase1 | ⟨⟨a, b⟩, hp⟩) | ⟨a, hp⟩) | ⟨⟨a, b⟩, hp⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hbase1
          rcases hbase1 with h | h | h | h | h | h | h | h | h | h
          · injection h with hk heq; subst hk; subst heq; exact add_assoc _ _ _
          · injection h with hk heq; subst hk; subst heq; exact zero_add _
          · injection h with hk heq; subst hk; subst heq; exact add_comm _ _
          · injection h with hk heq; subst hk; subst heq; exact neg_add_cancel _
          · injection h with hk heq; subst hk; subst heq; exact mul_assoc _ _ _
          · injection h with hk heq; subst hk; subst heq; exact one_mul _
          · injection h with hk heq; subst hk; subst heq; exact mul_comm _ _
          · injection h with hk heq; subst hk; subst heq; exact left_distrib _ _ _
          · injection h with hk heq; subst hk; subst heq; exact map_zero MvPolynomial.C
          · injection h with hk heq; subst hk; subst heq; exact map_one MvPolynomial.C
        · injection hp with hk heq; subst hk; subst heq
          exact map_add MvPolynomial.C a b
        · injection hp with hk heq; subst hk; subst heq
          exact map_neg MvPolynomial.C a
        · injection hp with hk heq; subst hk; subst heq
          exact map_mul MvPolynomial.C a b
      exact congrArg (Ideal.Quotient.mk _) hpoly
    · injection hj with hk heq
      subst hk; subst heq
      rw [subst_relabel_empty]
      change Ideal.Quotient.mk (Ideal.span (Set.range q))
          (evalTermPoly (FpAlgTerm.mvPolyToClosedTerm (q j))) =
        Ideal.Quotient.mk (Ideal.span (Set.range q)) 0
      rw [evalTermPoly_mvPolyToClosedTerm, map_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨j, rfl⟩

private lemma fpAlg_base_eq {L : Type u} [CommRing L] {n m : ℕ}
    {q : Fin m → MvPolynomial (Fin n) L} {k : ℕ} {lhs rhs : (fpAlgLang L n).Term (Fin k)}
    (hmem : (⟨k, (lhs, rhs)⟩ : FinEquation (fpAlgLang L n)) ∈ baseFpAlgAxioms L n)
    (σ : Fin k → ClosedTerm (fpAlgLang L n)) :
    mkSetModel (fpAlgEqTheory L n m q) (lhs.subst σ) =
      mkSetModel (fpAlgEqTheory L n m q) (rhs.subst σ) := by
  rw [mkSetModel_eq_iff]
  exact ⟨EqDer.of_axiom (T := fpAlgEqTheory L n m q) (lhs, rhs) (Set.mem_union_left _ hmem) σ⟩

private lemma subst_func0 {L : Type u} {n : ℕ} {α β : Type*} (f : FpAlgFunc L n 0)
    (ts : Fin 0 → (fpAlgLang L n).Term α) (σ : α → (fpAlgLang L n).Term β) :
    (FirstOrder.Language.Term.func (L := fpAlgLang L n) f ts).subst σ =
      FirstOrder.Language.Term.func (L := fpAlgLang L n) f Fin.elim0 :=
  congrArg (FirstOrder.Language.Term.func (L := fpAlgLang L n) f) (Subsingleton.elim _ _)

private lemma subst_const_eq {L : Type u} {n : ℕ} {α β : Type*} (a : L)
    (σ : α → (fpAlgLang L n).Term β) :
    (FpAlgTerm.const a : (fpAlgLang L n).Term α).subst σ = FpAlgTerm.const a :=
  subst_func0 (.const a) _ _

private lemma subst_zero_eq {L : Type u} {n : ℕ} {α β : Type*}
    (σ : α → (fpAlgLang L n).Term β) :
    (FpAlgTerm.zero : (fpAlgLang L n).Term α).subst σ = FpAlgTerm.zero :=
  subst_func0 .zero _ _

private lemma subst_one_eq {L : Type u} {n : ℕ} {α β : Type*}
    (σ : α → (fpAlgLang L n).Term β) :
    (FpAlgTerm.one : (fpAlgLang L n).Term α).subst σ = FpAlgTerm.one :=
  subst_func0 .one _ _

private lemma subst_neg_eq {L : Type u} {n : ℕ} {α β : Type*}
    (t : (fpAlgLang L n).Term α) (σ : α → (fpAlgLang L n).Term β) :
    (FpAlgTerm.neg t).subst σ = FpAlgTerm.neg (t.subst σ) := rfl

private lemma subst_add_eq {L : Type u} {n : ℕ} {α β : Type*}
    (s t : (fpAlgLang L n).Term α) (σ : α → (fpAlgLang L n).Term β) :
    (FpAlgTerm.add s t).subst σ = FpAlgTerm.add (s.subst σ) (t.subst σ) := by
  dsimp only [FpAlgTerm.add, FirstOrder.Language.Term.subst]
  congr 1; funext k; split_ifs <;> rfl

private lemma subst_mul_eq {L : Type u} {n : ℕ} {α β : Type*}
    (s t : (fpAlgLang L n).Term α) (σ : α → (fpAlgLang L n).Term β) :
    (FpAlgTerm.mul s t).subst σ = FpAlgTerm.mul (s.subst σ) (t.subst σ) := by
  dsimp only [FpAlgTerm.mul, FirstOrder.Language.Term.subst]
  congr 1; funext k; split_ifs <;> rfl

private lemma mem_baseFpAlgAxioms_head {L : Type u} [CommRing L] {n : ℕ}
    {e : FinEquation (fpAlgLang L n)}
    (h : e ∈ ({
      ⟨3, (FpAlgTerm.add (FpAlgTerm.add (.var 0) (.var 1)) (.var 2),
           FpAlgTerm.add (.var 0) (FpAlgTerm.add (.var 1) (.var 2)))⟩,
      ⟨1, (FpAlgTerm.add FpAlgTerm.zero (.var 0), .var 0)⟩,
      ⟨2, (FpAlgTerm.add (.var 0) (.var 1), FpAlgTerm.add (.var 1) (.var 0))⟩,
      ⟨1, (FpAlgTerm.add (FpAlgTerm.neg (.var 0)) (.var 0), FpAlgTerm.zero)⟩,
      ⟨3, (FpAlgTerm.mul (FpAlgTerm.mul (.var 0) (.var 1)) (.var 2),
           FpAlgTerm.mul (.var 0) (FpAlgTerm.mul (.var 1) (.var 2)))⟩,
      ⟨1, (FpAlgTerm.mul FpAlgTerm.one (.var 0), .var 0)⟩,
      ⟨2, (FpAlgTerm.mul (.var 0) (.var 1), FpAlgTerm.mul (.var 1) (.var 0))⟩,
      ⟨3, (FpAlgTerm.mul (.var 0) (FpAlgTerm.add (.var 1) (.var 2)),
           FpAlgTerm.add (FpAlgTerm.mul (.var 0) (.var 1)) (FpAlgTerm.mul (.var 0) (.var 2)))⟩,
      ⟨0, (FpAlgTerm.const (0 : L), FpAlgTerm.zero)⟩,
      ⟨0, (FpAlgTerm.const (1 : L), FpAlgTerm.one)⟩ } : Set (FinEquation (fpAlgLang L n)))) :
    e ∈ baseFpAlgAxioms L n :=
  Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ h))

/-- Commutative ring structure on `SetInitialModel (fpAlgEqTheory L n m q)`. -/
noncomputable instance instCommRingSetInitialFpAlg (L : Type u) [CommRing L] (n m : ℕ)
    (q : Fin m → MvPolynomial (Fin n) L) :
    CommRing (SetInitialModel (fpAlgEqTheory L n m q)) :=
  let T := fpAlgEqTheory L n m q
  let addOp : SetInitialModel T → SetInitialModel T → SetInitialModel T :=
    Quotient.lift₂ (fun a b ↦ mkSetModel T (FpAlgTerm.add a b)) fun _ _ _ _ ha hb ↦ by
      rw [mkSetModel_eq_iff]
      refine ⟨EqDer.func (T := T) FpAlgFunc.add _ _ fun k ↦ ?_⟩
      rcases k with ⟨_ | _ | _, hk⟩
      · exact Classical.choice ha
      · exact Classical.choice hb
      · omega
  let mulOp : SetInitialModel T → SetInitialModel T → SetInitialModel T :=
    Quotient.lift₂ (fun a b ↦ mkSetModel T (FpAlgTerm.mul a b)) fun _ _ _ _ ha hb ↦ by
      rw [mkSetModel_eq_iff]
      refine ⟨EqDer.func (T := T) FpAlgFunc.mul _ _ fun k ↦ ?_⟩
      rcases k with ⟨_ | _ | _, hk⟩
      · exact Classical.choice ha
      · exact Classical.choice hb
      · omega
  let negOp : SetInitialModel T → SetInitialModel T :=
    Quotient.lift (fun a ↦ mkSetModel T (FpAlgTerm.neg a)) fun _ _ ha ↦ by
      rw [mkSetModel_eq_iff]
      exact ⟨EqDer.func (T := T) FpAlgFunc.neg _ _ fun _ ↦ Classical.choice ha⟩
  mkCommRingOfLaws (mkSetModel T FpAlgTerm.zero) (mkSetModel T FpAlgTerm.one)
    addOp mulOp negOp
    (fun a b c ↦ Quotient.inductionOn₃ a b c fun s t u ↦ by
      have h := fpAlg_base_eq (q := q) (mem_baseFpAlgAxioms_head (Or.inl rfl)) ![s, t, u]
      rw [subst_add_eq, subst_add_eq, subst_add_eq, subst_add_eq] at h; exact h)
    (fun a ↦ Quotient.inductionOn a fun s ↦ by
      have h := fpAlg_base_eq (q := q)
        (mem_baseFpAlgAxioms_head (Or.inr (Or.inl rfl))) ![s]
      rw [subst_add_eq, subst_zero_eq] at h; exact h)
    (fun a b ↦ Quotient.inductionOn₂ a b fun s t ↦ by
      have h := fpAlg_base_eq (q := q)
        (mem_baseFpAlgAxioms_head (Or.inr (Or.inr (Or.inl rfl)))) ![s, t]
      rw [subst_add_eq, subst_add_eq] at h; exact h)
    (fun a ↦ Quotient.inductionOn a fun s ↦ by
      have h := fpAlg_base_eq (q := q)
        (mem_baseFpAlgAxioms_head (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) ![s]
      rw [subst_add_eq, subst_neg_eq, subst_zero_eq] at h; exact h)
    (fun a b c ↦ Quotient.inductionOn₃ a b c fun s t u ↦ by
      have h := fpAlg_base_eq (q := q)
        (mem_baseFpAlgAxioms_head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) ![s, t, u]
      rw [subst_mul_eq, subst_mul_eq, subst_mul_eq, subst_mul_eq] at h; exact h)
    (fun a ↦ Quotient.inductionOn a fun s ↦ by
      have h := fpAlg_base_eq (q := q)
        (mem_baseFpAlgAxioms_head (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) ![s]
      rw [subst_mul_eq, subst_one_eq] at h; exact h)
    (fun a b ↦ Quotient.inductionOn₂ a b fun s t ↦ by
      have h := fpAlg_base_eq (q := q) (mem_baseFpAlgAxioms_head
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) ![s, t]
      rw [subst_mul_eq, subst_mul_eq] at h; exact h)
    (fun a b c ↦ Quotient.inductionOn₃ a b c fun s t u ↦ by
      have h := fpAlg_base_eq (q := q) (mem_baseFpAlgAxioms_head
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) ![s, t, u]
      rw [subst_mul_eq, subst_add_eq, subst_add_eq, subst_mul_eq, subst_mul_eq] at h; exact h)

/-- Canonical scalar ring homomorphism `L →+* SetInitialModel (fpAlgEqTheory L n m q)`. -/
@[expose] noncomputable def setInitialConstRingHom (L : Type u) [CommRing L] (n m : ℕ)
    (q : Fin m → MvPolynomial (Fin n) L) : L →+* SetInitialModel (fpAlgEqTheory L n m q) where
  toFun l := mkSetModel (fpAlgEqTheory L n m q) (FpAlgTerm.const l)
  map_one' := by
    have h := fpAlg_base_eq (q := q) (mem_baseFpAlgAxioms_head
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))
      Fin.elim0
    rw [subst_const_eq, subst_one_eq] at h; exact h
  map_mul' a b := by
    have hmem : (⟨0, (FpAlgTerm.const (a * b),
        FpAlgTerm.mul (FpAlgTerm.const a) (FpAlgTerm.const b))⟩ :
        FinEquation (fpAlgLang L n)) ∈ baseFpAlgAxioms L n :=
      Set.mem_union_right _ ⟨(a, b), rfl⟩
    have h := fpAlg_base_eq (q := q) hmem Fin.elim0
    rw [subst_const_eq, subst_mul_eq, subst_const_eq, subst_const_eq] at h; exact h
  map_zero' := by
    have h := fpAlg_base_eq (q := q) (mem_baseFpAlgAxioms_head
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      Fin.elim0
    rw [subst_const_eq, subst_zero_eq] at h; exact h
  map_add' a b := by
    have hmem : (⟨0, (FpAlgTerm.const (a + b),
        FpAlgTerm.add (FpAlgTerm.const a) (FpAlgTerm.const b))⟩ :
        FinEquation (fpAlgLang L n)) ∈ baseFpAlgAxioms L n :=
      Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨(a, b), rfl⟩))
    have h := fpAlg_base_eq (q := q) hmem Fin.elim0
    rw [subst_const_eq, subst_add_eq, subst_const_eq, subst_const_eq] at h; exact h

/-- Canonical `L`-algebra structure on `SetInitialModel (fpAlgEqTheory L n m q)`. -/
noncomputable instance instAlgebraSetInitialFpAlg (L : Type u) [CommRing L] (n m : ℕ)
    (q : Fin m → MvPolynomial (Fin n) L) :
    Algebra L (SetInitialModel (fpAlgEqTheory L n m q)) :=
  (setInitialConstRingHom L n m q).toAlgebra

private lemma func_neg_eq {L : Type u} {n : ℕ} {α : Type*}
    (ts : Fin 1 → (fpAlgLang L n).Term α) :
    FirstOrder.Language.Term.func (L := fpAlgLang L n) FpAlgFunc.neg ts =
      FpAlgTerm.neg (ts 0) :=
  congrArg _ (funext fun k ↦ congrArg ts (Subsingleton.elim k 0))

private lemma func_add_eq {L : Type u} {n : ℕ} {α : Type*}
    (ts : Fin 2 → (fpAlgLang L n).Term α) :
    FirstOrder.Language.Term.func (L := fpAlgLang L n) FpAlgFunc.add ts =
      FpAlgTerm.add (ts 0) (ts 1) :=
  congrArg _ (funext fun k ↦ by rcases k with ⟨_ | _ | _, hk⟩ <;> first | rfl | omega)

private lemma func_mul_eq {L : Type u} {n : ℕ} {α : Type*}
    (ts : Fin 2 → (fpAlgLang L n).Term α) :
    FirstOrder.Language.Term.func (L := fpAlgLang L n) FpAlgFunc.mul ts =
      FpAlgTerm.mul (ts 0) (ts 1) :=
  congrArg _ (funext fun k ↦ by rcases k with ⟨_ | _ | _, hk⟩ <;> first | rfl | omega)

private lemma mkSetModel_eq_evalFpTermInRing {L : Type u} [CommRing L] {n m : ℕ}
    (q : Fin m → MvPolynomial (Fin n) L) (t : ClosedTerm (fpAlgLang L n)) :
    mkSetModel (fpAlgEqTheory L n m q) t =
      evalFpTermInRing (algebraMap L (SetInitialModel (fpAlgEqTheory L n m q)))
        (fun i ↦ mkSetModel (fpAlgEqTheory L n m q) (FpAlgTerm.gen i)) t := by
  let T := fpAlgEqTheory L n m q
  induction t with
  | var e => exact e.elim
  | func f ts ih =>
    rcases f with l | i | _ | _ | _ | _ | _
    · obtain rfl : ts = Fin.elim0 := Subsingleton.elim _ _; rfl
    · obtain rfl : ts = Fin.elim0 := Subsingleton.elim _ _; rfl
    · obtain rfl : ts = Fin.elim0 := Subsingleton.elim _ _; rfl
    · obtain rfl : ts = Fin.elim0 := Subsingleton.elim _ _; rfl
    · exact (congrArg (mkSetModel T) (func_neg_eq ts)).trans (congrArg Neg.neg (ih 0))
    · exact (congrArg (mkSetModel T) (func_add_eq ts)).trans (congrArg₂ Add.add (ih 0) (ih 1))
    · exact (congrArg (mkSetModel T) (func_mul_eq ts)).trans (congrArg₂ Mul.mul (ih 0) (ih 1))

/-- Canonical `L`-algebra isomorphism between the set-theoretic term quotient
`SetInitialModel (fpAlgEqTheory L n m q)` and `QuotAlg L n m q`. -/
@[expose] noncomputable def setInitialAlgEquivQuotAlg (L : Type u) [CommRing L] (n m : ℕ)
    (q : Fin m → MvPolynomial (Fin n) L) :
    SetInitialModel (fpAlgEqTheory L n m q) ≃ₐ[L] QuotAlg L n m q :=
  let T := fpAlgEqTheory L n m q
  let toQuotFun : SetInitialModel T → QuotAlg L n m q :=
    Quotient.lift (evalTermQuot q) (by intro _ _ ⟨d⟩; exact evalTermQuot_eq_of_eqDer q d)
  let toQuot : SetInitialModel T →ₐ[L] QuotAlg L n m q :=
    { toFun := toQuotFun
      map_one' := map_one (Ideal.Quotient.mk (Ideal.span (Set.range q)))
      map_mul' := fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ map_mul (Ideal.Quotient.mk _) _ _
      map_zero' := map_zero (Ideal.Quotient.mk (Ideal.span (Set.range q)))
      map_add' := fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ map_add (Ideal.Quotient.mk _) _ _
      commutes' := fun _ ↦ rfl }
  let polyToInit : MvPolynomial (Fin n) L →ₐ[L] SetInitialModel T :=
    MvPolynomial.aeval fun i ↦ mkSetModel T (FpAlgTerm.gen i)
  have hpoly_mk : ∀ p : MvPolynomial (Fin n) L,
      polyToInit p = mkSetModel T (FpAlgTerm.mvPolyToClosedTerm p) := by
    intro p
    rw [mkSetModel_eq_evalFpTermInRing]
    change MvPolynomial.aeval (fun i ↦ mkSetModel T (FpAlgTerm.gen i)) p =
      evalFpTermInRing (algebraMap L (SetInitialModel T))
        (fun i ↦ mkSetModel T (FpAlgTerm.gen i))
        (FpAlgTerm.polyViaToClosedTerm (RingHom.id L) (fun i ↦ FpAlgTerm.gen i) p)
    rw [evalFpTermInRing_polyVia (algebraMap L (SetInitialModel T)) _ (RingHom.id L)]
    simp only [RingHom.comp_id, FpAlgTerm.gen, evalFpTermInRing]
    rfl
  have hker : ∀ p ∈ Ideal.span (Set.range q), polyToInit p = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ (map_zero polyToInit)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp
    rintro _ ⟨j, rfl⟩
    rw [hpoly_mk]
    change mkSetModel T (FpAlgTerm.mvPolyToClosedTerm (q j)) = mkSetModel T FpAlgTerm.zero
    rw [mkSetModel_eq_iff]
    have hax : (⟨0, ((FpAlgTerm.mvPolyToClosedTerm (q j)).relabel Empty.elim,
        FpAlgTerm.zero)⟩ : FinEquation (fpAlgLang L n)) ∈ T.axioms :=
      Set.mem_union_right _ ⟨j, rfl⟩
    have d₀ := EqDer.of_axiom (T := T)
      ((FpAlgTerm.mvPolyToClosedTerm (q j)).relabel Empty.elim, FpAlgTerm.zero) hax Fin.elim0
    rw [subst_relabel_empty, FpAlgTerm.zero, subst_func0] at d₀
    exact ⟨d₀⟩
  let fromQuot : QuotAlg L n m q →ₐ[L] SetInitialModel T :=
    Ideal.Quotient.liftₐ (Ideal.span (Set.range q)) polyToInit hker
  have hright : fromQuot.comp toQuot = AlgHom.id L (SetInitialModel T) := by
    ext x
    refine Quotient.inductionOn x fun t ↦ ?_
    change fromQuot (evalTermQuot q t) = mkSetModel T t
    induction t with
    | var e => exact e.elim
    | func f ts ih =>
      rcases f with l | i | _ | _ | _ | _ | _
      · obtain rfl : ts = Fin.elim0 := Subsingleton.elim _ _
        exact fromQuot.commutes l
      · obtain rfl : ts = Fin.elim0 := Subsingleton.elim _ _
        exact MvPolynomial.aeval_X _ i
      · obtain rfl : ts = Fin.elim0 := Subsingleton.elim _ _
        exact map_zero fromQuot
      · obtain rfl : ts = Fin.elim0 := Subsingleton.elim _ _
        exact map_one fromQuot
      · have h0 : mkSetModel T (.func FpAlgFunc.neg ts) = - mkSetModel T (ts 0) :=
          congrArg (mkSetModel T) (func_neg_eq ts)
        change fromQuot (- evalTermQuot q (ts 0)) = _
        rw [map_neg, ih 0, h0]
      · have h0 : mkSetModel T (.func FpAlgFunc.add ts) =
            mkSetModel T (ts 0) + mkSetModel T (ts 1) :=
          congrArg (mkSetModel T) (func_add_eq ts)
        change fromQuot (evalTermQuot q (ts 0) + evalTermQuot q (ts 1)) = _
        rw [map_add, ih 0, ih 1, h0]
      · have h0 : mkSetModel T (.func FpAlgFunc.mul ts) =
            mkSetModel T (ts 0) * mkSetModel T (ts 1) :=
          congrArg (mkSetModel T) (func_mul_eq ts)
        change fromQuot (evalTermQuot q (ts 0) * evalTermQuot q (ts 1)) = _
        rw [map_mul, ih 0, ih 1, h0]
  have hleft : toQuot.comp fromQuot = AlgHom.id L (QuotAlg L n m q) := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change toQuot (polyToInit (MvPolynomial.X i)) =
      Ideal.Quotient.mk (Ideal.span (Set.range q)) (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X]
    rfl
  AlgEquiv.ofAlgHom toQuot fromQuot hleft hright

@[simp]
lemma setInitialAlgEquivQuotAlg_mk {L : Type u} [CommRing L] {n m : ℕ}
    (q : Fin m → MvPolynomial (Fin n) L) (t : ClosedTerm (fpAlgLang L n)) :
    setInitialAlgEquivQuotAlg L n m q (mkSetModel (fpAlgEqTheory L n m q) t) =
      evalTermQuot q t := rfl

/-! ### 2. Gröbner / Principal-Ideal Normal Forms and Corollary 2.3 -/

/-- When `L` is finitely presented over `R`, every presented `L`-algebra `QuotAlg L n m q` is also
finitely presented over `R`. -/
theorem quotAlg_finitePresentation (R : Type v) [CommRing R] (L : Type u) [CommRing L]
    [Algebra R L] [Algebra.FinitePresentation R L] (n m : ℕ)
    (q : Fin m → MvPolynomial (Fin n) L) :
    Algebra.FinitePresentation R (QuotAlg L n m q) := by
  classical
  have hfg : (Ideal.span (Set.range q)).FG := ⟨Finset.univ.image q, by simp⟩
  have hfpL : Algebra.FinitePresentation L (QuotAlg L n m q) :=
    Algebra.FinitePresentation.quotient hfg
  exact Algebra.FinitePresentation.trans R L (QuotAlg L n m q)

/-- Principal-ideal Gröbner `NormalFormData` for `fpAlgEqTheory L n m q` whenever `L` is a finitely
presented algebra over a commutative principal ideal ring `R` (covering both discrete fields and
`ℤ`). -/
noncomputable def fpAlgNormalFormData {R : Type v} [CommRing R] [IsPrincipalIdealRing R]
    (L : Type u) [CommRing L] [Algebra R L] [Algebra.FinitePresentation R L]
    (n m : ℕ) (q : Fin m → MvPolynomial (Fin n) L) :
    NormalFormData (fpAlgEqTheory L n m q) := by
  let T := fpAlgEqTheory L n m q
  have hfp : Algebra.FinitePresentation R (QuotAlg L n m q) :=
    quotAlg_finitePresentation R L n m q
  let N : ℕ := (Algebra.FinitePresentation.iff.mp hfp).choose
  let specN := (Algebra.FinitePresentation.iff.mp hfp).choose_spec
  let J : Ideal (MvPolynomial (Fin N) R) := specN.choose
  let eQ : (MvPolynomial (Fin N) R ⧸ J) ≃ₐ[R] QuotAlg L n m q := specN.choose_spec.choose
  let mOrd : MonomialOrder (Fin N) := MonomialOrder.lex
  let eNF := PaperLib.MonomialOrder.quotEquivPrincipalNormalForm mOrd J
  let sTerm : Fin N → ClosedTerm (fpAlgLang L n) := fun i ↦
    FpAlgTerm.mvPolyToClosedTerm
      (Quotient.out (eQ (Ideal.Quotient.mk J (MvPolynomial.X i))))
  have hs_eval : ∀ i : Fin N,
      evalTermQuot q (sTerm i) = eQ (Ideal.Quotient.mk J (MvPolynomial.X i)) := by
    intro i
    change Ideal.Quotient.mk (Ideal.span (Set.range q))
      (evalTermPoly (FpAlgTerm.mvPolyToClosedTerm _)) = _
    rw [evalTermPoly_mvPolyToClosedTerm]
    exact Quotient.out_eq (eQ (Ideal.Quotient.mk J (MvPolynomial.X i)))
  let liftPoly : MvPolynomial (Fin N) R → ClosedTerm (fpAlgLang L n) :=
    FpAlgTerm.polyViaToClosedTerm (algebraMap R L) sTerm
  have hring : ∀ t : ClosedTerm (fpAlgLang L n), evalTermQuot q t =
      evalFpTermInRing (algebraMap L (QuotAlg L n m q))
        (fun k ↦ Ideal.Quotient.mk (Ideal.span (Set.range q)) (MvPolynomial.X k)) t := by
    intro t
    induction t with
    | var e => exact e.elim
    | func f ts ih =>
      rcases f with l | k | _ | _ | _ | _ | _
      · rfl
      · rfl
      · rfl
      · rfl
      · exact (map_neg (Ideal.Quotient.mk _) _).trans (congrArg Neg.neg (ih 0))
      · exact (map_add (Ideal.Quotient.mk _) _ _).trans (congrArg₂ Add.add (ih 0) (ih 1))
      · exact (map_mul (Ideal.Quotient.mk _) _ _).trans (congrArg₂ Mul.mul (ih 0) (ih 1))
  have hlift_eval : ∀ pR : MvPolynomial (Fin N) R,
      evalTermQuot q (liftPoly pR) = eQ (Ideal.Quotient.mk J pR) := by
    intro pR
    rw [hring (liftPoly pR), evalFpTermInRing_polyVia (algebraMap L (QuotAlg L n m q)) _
      (algebraMap R L)]
    have hcomp : (algebraMap L (QuotAlg L n m q)).comp (algebraMap R L) =
        algebraMap R (QuotAlg L n m q) :=
      (IsScalarTower.algebraMap_eq R L (QuotAlg L n m q)).symm
    have hgen : (fun i ↦ evalFpTermInRing (algebraMap L (QuotAlg L n m q))
        (fun k ↦ Ideal.Quotient.mk (Ideal.span (Set.range q)) (MvPolynomial.X k)) (sTerm i)) =
        fun i ↦ eQ (Ideal.Quotient.mk J (MvPolynomial.X i)) := by
      funext i
      rw [← hs_eval i, hring (sTerm i)]
    rw [hcomp, hgen]
    let φ₁ : MvPolynomial (Fin N) R →ₐ[R] QuotAlg L n m q :=
      MvPolynomial.aeval fun i ↦ eQ (Ideal.Quotient.mk J (MvPolynomial.X i))
    let φ₂ : MvPolynomial (Fin N) R →ₐ[R] QuotAlg L n m q :=
      eQ.toAlgHom.comp (Ideal.Quotient.mkₐ R J)
    have hφ : φ₁ = φ₂ := by
      apply MvPolynomial.algHom_ext
      intro i
      exact MvPolynomial.aeval_X _ i
    exact AlgHom.congr_fun hφ pR
  let nfFun : ClosedTerm (fpAlgLang L n) → ClosedTerm (fpAlgLang L n) :=
    fun t ↦ liftPoly (eNF (eQ.symm (evalTermQuot q t))).1
  have hnf_eval : ∀ t : ClosedTerm (fpAlgLang L n),
      evalTermQuot q (nfFun t) = evalTermQuot q t := by
    intro t
    dsimp only [nfFun]
    rw [hlift_eval]
    have hmk : Ideal.Quotient.mk J (eNF (eQ.symm (evalTermQuot q t))).1 =
        eQ.symm (evalTermQuot q t) := by
      rw [← PaperLib.MonomialOrder.quotEquivPrincipalNormalForm_symm_apply mOrd J]
      exact eNF.symm_apply_apply _
    rw [hmk, eQ.apply_symm_apply]
  have hequiv_quot : ∀ t u : ClosedTerm (fpAlgLang L n),
      DerEquiv T t u ↔ evalTermQuot q t = evalTermQuot q u := by
    intro t u
    rw [← mkSetModel_eq_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ (setInitialAlgEquivQuotAlg L n m q).injective ?_⟩
    · rw [← setInitialAlgEquivQuotAlg_mk q t, ← setInitialAlgEquivQuotAlg_mk q u, h]
    · rw [setInitialAlgEquivQuotAlg_mk q t, setInitialAlgEquivQuotAlg_mk q u, h]
  refine
    { nf := nfFun
      idem := fun t ↦ congrArg (fun x ↦ liftPoly (eNF (eQ.symm x)).1) (hnf_eval t)
      equiv_iff := fun t u ↦ by
        rw [hequiv_quot]
        refine ⟨fun h ↦ by dsimp only [nfFun]; rw [h], fun h ↦ ?_⟩
        rw [← hnf_eval t, ← hnf_eval u, h]
      section_der := fun t ↦ Classical.choice ((hequiv_quot t (nfFun t)).mpr (hnf_eval t).symm) }

/-- Over any discrete field `k`, the polynomial reduction underlying `fpAlgNormalFormData` agrees
pointwise with a finite monic Gröbner basis normal form (`note.tex`, line 296). -/
theorem fpAlg_groebnerBasis_normalForm (k : Type u) [Field k] (L : Type u) [CommRing L]
    [Algebra k L] [Algebra.FinitePresentation k L] (n m : ℕ)
    (q : Fin m → MvPolynomial (Fin n) L) :
    ∃ (N : ℕ) (J : Ideal (MvPolynomial (Fin N) k))
      (_ : (MvPolynomial (Fin N) k ⧸ J) ≃ₐ[k] QuotAlg L n m q)
      (G : Finset (MvPolynomial (Fin N) k))
      (hG : (MonomialOrder.lex (σ := Fin N)).IsGroebnerBasis (G : Set (MvPolynomial (Fin N) k)) J)
      (hGu : ∀ g ∈ (G : Set (MvPolynomial (Fin N) k)), g ≠ 0 →
        IsUnit ((MonomialOrder.lex (σ := Fin N)).leadingCoeff g)),
      (∀ g ∈ G, (MonomialOrder.lex (σ := Fin N)).Monic g) ∧
      ∀ f : MvPolynomial (Fin N) k,
        hG.normalForm hGu f =
          PaperLib.MonomialOrder.principalNormalForm (MonomialOrder.lex (σ := Fin N)) J f := by
  obtain ⟨N, J, eQ, _⟩ := Algebra.FinitePresentation.iff.mp (quotAlg_finitePresentation k L n m q)
  obtain ⟨G, hG, hGu, hmonic, hnf⟩ :=
    PaperLib.MonomialOrder.exists_groebnerBasis_normalForm (MonomialOrder.lex (σ := Fin N)) J
  exact ⟨N, J, eQ, G, hG, hGu, hmonic, hnf⟩

/-- Pointwise evaluation of a function symbol of `fpAlgLang L n` on `QuotAlg L n m q`. -/
@[expose] noncomputable def quotAlgFunImpl {L : Type u} [CommRing L] {n m : ℕ}
    (q : Fin m → MvPolynomial (Fin n) L) :
    ∀ {ar : ℕ}, FpAlgFunc L n ar → (Fin ar → QuotAlg L n m q) → QuotAlg L n m q
  | 0, .const l, _ => algebraMap L (QuotAlg L n m q) l
  | 0, .gen i, _ => Ideal.Quotient.mk (Ideal.span (Set.range q)) (MvPolynomial.X i)
  | 0, .zero, _ => 0
  | 0, .one, _ => 1
  | 1, .neg, xs => - xs 0
  | 2, .add, xs => xs 0 + xs 1
  | 2, .mul, xs => xs 0 * xs 1

private lemma setInitialEquiv_funImpl {L : Type u} [CommRing L] {n m : ℕ}
    (q : Fin m → MvPolynomial (Fin n) L) {ar : ℕ} (f : FpAlgFunc L n ar)
    (xs : Fin ar → SetInitialModel (fpAlgEqTheory L n m q)) :
    setInitialAlgEquivQuotAlg L n m q (setInitialModelFun (fpAlgEqTheory L n m q) f xs) =
      quotAlgFunImpl q f (fun k ↦ setInitialAlgEquivQuotAlg L n m q (xs k)) := by
  have hxs : xs = fun k ↦ mkSetModel (fpAlgEqTheory L n m q) (Quotient.out (xs k)) :=
    funext fun k ↦ (Quotient.out_eq (xs k)).symm
  have hmk : setInitialModelFun (fpAlgEqTheory L n m q) f
      (fun k ↦ mkSetModel (fpAlgEqTheory L n m q) (Quotient.out (xs k))) =
      mkSetModel (fpAlgEqTheory L n m q) (.func f fun k ↦ Quotient.out (xs k)) :=
    setInitialModelFun_mk (fpAlgEqTheory L n m q) f _
  rw [hxs, hmk, setInitialAlgEquivQuotAlg_mk]
  have hout : ∀ k, setInitialAlgEquivQuotAlg L n m q
      (mkSetModel (fpAlgEqTheory L n m q) (Quotient.out (xs k))) =
      evalTermQuot q (Quotient.out (xs k)) := fun k ↦ setInitialAlgEquivQuotAlg_mk q _
  simp only [hout]
  rcases f with l | i | _ | _ | _ | _ | _ <;>
    simp [quotAlgFunImpl, evalTermQuot, evalTermPoly, evalFpTermInRing]
  rfl

lemma quotAlg_realizeTerm_axiom_eq {L : Type u} [CommRing L] {n m : ℕ}
    (q : Fin m → MvPolynomial (Fin n) L) (e : FinEquation (fpAlgLang L n))
    (he : e ∈ (fpAlgEqTheory L n m q).axioms) :
    realizeTerm (CubeSet.const.obj (QuotAlg L n m q))
      (fun f ↦
        { app := fun _ ↦ TypeCat.ofHom (quotAlgFunImpl q f), naturality := fun _ _ _ ↦ rfl })
      e.2.1 =
    realizeTerm (CubeSet.const.obj (QuotAlg L n m q))
      (fun f ↦
        { app := fun _ ↦ TypeCat.ofHom (quotAlgFunImpl q f), naturality := fun _ _ _ ↦ rfl })
      e.2.2 := by
  let T := fpAlgEqTheory L n m q
  let eqv := setInitialAlgEquivQuotAlg L n m q
  let qMap : ∀ {ar : ℕ}, FpAlgFunc L n ar →
      ((CubeSet.const.obj (QuotAlg L n m q)).power ar ⟶
        CubeSet.const.obj (QuotAlg L n m q)) :=
    fun f ↦ { app := fun _ ↦ TypeCat.ofHom (quotAlgFunImpl q f), naturality := fun _ _ _ ↦ rfl }
  rcases e with ⟨k, lhs, rhs⟩
  have hreal : ∀ (t : (fpAlgLang L n).Term (Fin k)) (c : Cubeᵒᵖ)
      (ys : Fin k → QuotAlg L n m q),
      (realizeTerm (CubeSet.const.obj (QuotAlg L n m q)) (@qMap) t).app c ys =
      eqv ((realizeTerm (CubeSet.const.obj (SetInitialModel T)) (setInitialFunMap T) t).app c
        (fun j ↦ eqv.symm (ys j))) := by
    intro t c ys
    induction t with
    | var j =>
      rw [realizeTerm_var, realizeTerm_var]
      exact (eqv.apply_symm_apply (ys j)).symm
    | func f ts ih =>
      rw [realizeTerm_func, realizeTerm_func]
      change quotAlgFunImpl q f (fun i ↦
          (realizeTerm (CubeSet.const.obj (QuotAlg L n m q)) (@qMap) (ts i)).app c ys) =
        eqv ((setInitialFunMap T f).app c (fun i ↦
          (realizeTerm (CubeSet.const.obj (SetInitialModel T)) (setInitialFunMap T) (ts i)).app c
            (fun j ↦ eqv.symm (ys j))))
      rw [setInitialFunMap_app, setInitialEquiv_funImpl q f]
      exact congrArg (quotAlgFunImpl q f) (funext fun i ↦ ih i)
  ext c ys
  refine Eq.trans (hreal lhs c ys) (Eq.trans ?_ (hreal rhs c ys).symm)
  have hsigma : (fun j ↦ eqv.symm (ys j)) =
      fun j ↦ mkSetModel T (Quotient.out (eqv.symm (ys j))) :=
    funext fun j ↦ (Quotient.out_eq _).symm
  rw [hsigma, realizeTerm_setInitial, realizeTerm_setInitial]
  exact congrArg eqv
    ((mkSetModel_eq_iff T _ _).mpr ⟨EqDer.of_axiom (T := T) (lhs, rhs) he _⟩)

/-- Canonical `CubicalEqModel (fpAlgEqTheory L n m q)` structure on the constant cubical set
`CubeSet.const.obj (QuotAlg L n m q)`. -/
noncomputable instance instCubicalEqModelQuotAlg (L : Type u) [CommRing L] (n m : ℕ)
    (q : Fin m → MvPolynomial (Fin n) L) :
    CubicalEqModel (fpAlgEqTheory L n m q) (CubeSet.const.obj (QuotAlg L n m q)) where
  isKan := CubeSet.instIsKanConst _
  isHSet := CubeSet.instIsHSetConst _
  funMap f :=
    { app := fun _ ↦ TypeCat.ofHom (quotAlgFunImpl q f)
      naturality := fun _ _ _ ↦ rfl }
  axiom_homotopy e he := CubeSet.Homotopy.ofEq (quotAlg_realizeTerm_axiom_eq q e he)

/-- **Corollary 2.3 (`\label{quot}`, General PID Form)** (`note.tex`, lines 286–298):
If `L` is a finitely presented algebra over a commutative principal ideal ring `R`, then
`Δ(L[X_1, ..., X_n] / (q_1, ..., q_m))` is the initial cubical homotopy-set model of
`fpAlgEqTheory L n m q`. -/
theorem corollary_2_3_quot {R : Type v} [CommRing R] [IsPrincipalIdealRing R]
    (L : Type u) [CommRing L] [Algebra R L] [Algebra.FinitePresentation R L]
    (n m : ℕ) (q : Fin m → MvPolynomial (Fin n) L)
    (A : CubeSet.{u}) [CubicalEqModel (fpAlgEqTheory L n m q) A] :
    (∃ i : CubicalEqHom (fpAlgEqTheory L n m q) (CubeSet.const.obj (QuotAlg L n m q)) A,
      Nonempty (CubeSet.Homotopy
        (CubeSet.const.map (TypeCat.ofHom fun t ↦
          setInitialAlgEquivQuotAlg L n m q
            (mkSetModel (fpAlgEqTheory L n m q)
              ((fpAlgNormalFormData (R := R) L n m q).nf t))) ≫ i.toHom)
        (evalClosedTermHom (fpAlgEqTheory L n m q) A))) ∧
    (∀ i₁ i₂ : CubicalEqHom (fpAlgEqTheory L n m q) (CubeSet.const.obj (QuotAlg L n m q)) A,
      Nonempty (CubeSet.Homotopy i₁.toHom i₂.toHom)) ∧
    (∀ {x y : A.obj (op (Cube.mk 0))} (p₁ p₂ : CubeSet.Path A x y),
      ∃ c : A.obj (op (Cube.mk 2)), ∀ j ε,
        A.map (op (Cube.face 1 j ε)) c = (parallelPathsBoundary p₁ p₂).face j ε) :=
  initial_hset_model_of_equiv (fpAlgNormalFormData (R := R) L n m q)
    (setInitialAlgEquivQuotAlg L n m q).toEquiv (fun f xs ↦ setInitialEquiv_funImpl q f xs) A

/-- **Corollary 2.3 (`\label{quot}`, Discrete Field Case)** (`note.tex`, lines 287–293):
Specialization of `corollary_2_3_quot` to any finitely presented algebra `L` over a field `k`. -/
theorem corollary_2_3_quot_field (k : Type v) [Field k] (L : Type u) [CommRing L] [Algebra k L]
    [Algebra.FinitePresentation k L] (n m : ℕ) (q : Fin m → MvPolynomial (Fin n) L)
    (A : CubeSet.{u}) [CubicalEqModel (fpAlgEqTheory L n m q) A] :
    (∃ i : CubicalEqHom (fpAlgEqTheory L n m q) (CubeSet.const.obj (QuotAlg L n m q)) A,
      Nonempty (CubeSet.Homotopy
        (CubeSet.const.map (TypeCat.ofHom fun t ↦
          setInitialAlgEquivQuotAlg L n m q
            (mkSetModel (fpAlgEqTheory L n m q)
              ((fpAlgNormalFormData (R := k) L n m q).nf t))) ≫ i.toHom)
        (evalClosedTermHom (fpAlgEqTheory L n m q) A))) ∧
    (∀ i₁ i₂ : CubicalEqHom (fpAlgEqTheory L n m q) (CubeSet.const.obj (QuotAlg L n m q)) A,
      Nonempty (CubeSet.Homotopy i₁.toHom i₂.toHom)) ∧
    (∀ {x y : A.obj (op (Cube.mk 0))} (p₁ p₂ : CubeSet.Path A x y),
      ∃ c : A.obj (op (Cube.mk 2)), ∀ j ε,
        A.map (op (Cube.face 1 j ε)) c = (parallelPathsBoundary p₁ p₂).face j ε) :=
  corollary_2_3_quot (R := k) L n m q A

/-- **Corollary 2.3 (`\label{quot}`, Integer Base Case)** (`note.tex`, lines 287–293):
Specialization of `corollary_2_3_quot` to any finitely presented `ℤ`-algebra `L`. -/
theorem corollary_2_3_quot_int (L : Type u) [CommRing L] [Algebra.FinitePresentation ℤ L]
    (n m : ℕ) (q : Fin m → MvPolynomial (Fin n) L)
    (A : CubeSet.{u}) [CubicalEqModel (fpAlgEqTheory L n m q) A] :
    (∃ i : CubicalEqHom (fpAlgEqTheory L n m q) (CubeSet.const.obj (QuotAlg L n m q)) A,
      Nonempty (CubeSet.Homotopy
        (CubeSet.const.map (TypeCat.ofHom fun t ↦
          setInitialAlgEquivQuotAlg L n m q
            (mkSetModel (fpAlgEqTheory L n m q)
              ((fpAlgNormalFormData (R := ℤ) L n m q).nf t))) ≫ i.toHom)
        (evalClosedTermHom (fpAlgEqTheory L n m q) A))) ∧
    (∀ i₁ i₂ : CubicalEqHom (fpAlgEqTheory L n m q) (CubeSet.const.obj (QuotAlg L n m q)) A,
      Nonempty (CubeSet.Homotopy i₁.toHom i₂.toHom)) ∧
    (∀ {x y : A.obj (op (Cube.mk 0))} (p₁ p₂ : CubeSet.Path A x y),
      ∃ c : A.obj (op (Cube.mk 2)), ∀ j ε,
        A.map (op (Cube.face 1 j ε)) c = (parallelPathsBoundary p₁ p₂).face j ε) :=
  corollary_2_3_quot (R := ℤ) L n m q A

/-- Evaluate a closed term of `fpAlgLang L n` on `0`-cubes of any `CubicalRingObj B` given scalar
interpretation `u₀ : L → B₀` and generator tuple `x : Fin n → B₀`. -/
@[expose] def evalFpClosedTerm {L : Type u} {n : ℕ} {B : CubeSet.{u}} (RB : CubicalRingObj B)
    (u₀ : L → B.obj (op (Cube.mk 0))) (x : Fin n → B.obj (op (Cube.mk 0))) :
    ClosedTerm (fpAlgLang L n) → B.obj (op (Cube.mk 0))
  | .var e => e.elim
  | .func (.const l) _ => u₀ l
  | .func (.gen i) _ => x i
  | .func .zero _ => RB.zeroPt
  | .func .one _ => RB.onePt
  | .func .neg ts => RB.negPt (evalFpClosedTerm RB u₀ x (ts 0))
  | .func .add ts =>
    RB.addPt (evalFpClosedTerm RB u₀ x (ts 0)) (evalFpClosedTerm RB u₀ x (ts 1))
  | .func .mul ts =>
    RB.mulPt (evalFpClosedTerm RB u₀ x (ts 0)) (evalFpClosedTerm RB u₀ x (ts 1))

/-- Induced base ring homomorphism `L →+* Quotient (pathSetoid B)` from a `CubicalRingHom`. -/
@[expose] noncomputable def quotCubicalRingBaseHom {L : Type u} [CommRing L] {B : CubeSet.{u}}
    [CubeSet.IsKan B] (RB : CubicalRingObj B)
    (u : CubicalRingHom (constCubicalRingObj L) RB) :
    let _ : CommRing (Quotient (pathSetoid B)) := RB.pathQuotientCommRing
    L →+* Quotient (pathSetoid B) :=
  let _ : CommRing (Quotient (pathSetoid B)) := RB.pathQuotientCommRing
  { toFun := fun l ↦ Quotient.mk (pathSetoid B) (u.toHom.app (op (Cube.mk 0)) l)
    map_one' := Quotient.sound u.map_one
    map_mul' := fun (a b : L) ↦ Quotient.sound (u.map_mul a b)
    map_zero' := Quotient.sound u.map_zero
    map_add' := fun (a b : L) ↦ Quotient.sound (u.map_add a b) }

private lemma quotient_evalFpClosedTerm_eq {L : Type u} [CommRing L] {n : ℕ} {B : CubeSet.{u}}
    [CubeSet.IsKan B] (RB : CubicalRingObj B)
    (u : CubicalRingHom (constCubicalRingObj L) RB)
    (x : Fin n → B.obj (op (Cube.mk 0))) (t : ClosedTerm (fpAlgLang L n)) :
    let _ : CommRing (Quotient (pathSetoid B)) := RB.pathQuotientCommRing
    Quotient.mk (pathSetoid B)
        (evalFpClosedTerm RB (fun l : L ↦ u.toHom.app (op (Cube.mk 0)) l) x t) =
      MvPolynomial.eval₂ (quotCubicalRingBaseHom RB u)
        (fun i ↦ Quotient.mk (pathSetoid B) (x i)) (evalTermPoly t) := by
  let _ : CommRing (Quotient (pathSetoid B)) := RB.pathQuotientCommRing
  let baseHom := quotCubicalRingBaseHom RB u
  let xQ : Fin n → Quotient (pathSetoid B) := fun i ↦ Quotient.mk (pathSetoid B) (x i)
  induction t with
  | var e => exact e.elim
  | func f ts ih =>
    rcases f with l | i | _ | _ | _ | _ | _
    · exact (MvPolynomial.eval₂_C baseHom xQ l).symm
    · exact (MvPolynomial.eval₂_X baseHom xQ i).symm
    · exact (MvPolynomial.eval₂_zero baseHom xQ).symm
    · exact (MvPolynomial.eval₂_one baseHom xQ).symm
    · change - Quotient.mk (pathSetoid B) _ =
        MvPolynomial.eval₂ baseHom xQ (- evalTermPoly (ts 0))
      rw [ih 0, MvPolynomial.eval₂_neg]
    · change Quotient.mk (pathSetoid B) _ + Quotient.mk (pathSetoid B) _ =
        MvPolynomial.eval₂ baseHom xQ (evalTermPoly (ts 0) + evalTermPoly (ts 1))
      rw [ih 0, ih 1, MvPolynomial.eval₂_add]
    · change Quotient.mk (pathSetoid B) _ * Quotient.mk (pathSetoid B) _ =
        MvPolynomial.eval₂ baseHom xQ (evalTermPoly (ts 0) * evalTermPoly (ts 1))
      rw [ih 0, ih 1, MvPolynomial.eval₂_mul]

/-- Canonical normal-form closed term representing an element `z : QuotAlg L n m q` via
`fpAlgNormalFormData`. -/
@[expose] noncomputable def quotAlgCanonicalTerm {R : Type v} [CommRing R] [IsPrincipalIdealRing R]
    {L : Type u} [CommRing L] [Algebra R L] [Algebra.FinitePresentation R L]
    {n m : ℕ} (q : Fin m → MvPolynomial (Fin n) L) (z : QuotAlg L n m q) :
    ClosedTerm (fpAlgLang L n) :=
  ((normalFormsEquivSetInitialModel (fpAlgNormalFormData (R := R) L n m q)).symm
    ((setInitialAlgEquivQuotAlg L n m q).symm z)).1

private lemma evalTermQuot_quotAlgCanonicalTerm {R : Type v} [CommRing R]
    [IsPrincipalIdealRing R] {L : Type u} [CommRing L] [Algebra R L]
    [Algebra.FinitePresentation R L] {n m : ℕ} (q : Fin m → MvPolynomial (Fin n) L)
    (z : QuotAlg L n m q) :
    evalTermQuot q (quotAlgCanonicalTerm (R := R) q z) = z := by
  let d := fpAlgNormalFormData (R := R) L n m q
  let eqv := setInitialAlgEquivQuotAlg L n m q
  have h1 := (normalFormsEquivSetInitialModel d).apply_symm_apply (eqv.symm z)
  rw [normalFormsEquivSetInitialModel_apply] at h1
  exact (setInitialAlgEquivQuotAlg_mk q _).symm.trans
    ((congrArg eqv h1).trans (eqv.apply_symm_apply z))

private noncomputable def inducedQuotRingHom {L : Type u} [CommRing L] {n m : ℕ}
    (q : Fin m → MvPolynomial (Fin n) L) {B : CubeSet.{u}} [CubeSet.IsKan B]
    (RB : CubicalRingObj B) (u : CubicalRingHom (constCubicalRingObj L) RB)
    (x : Fin n → B.obj (op (Cube.mk 0)))
    (hq : ∀ j : Fin m, Nonempty (CubeSet.Path B
      (evalFpClosedTerm RB (fun l : L ↦ u.toHom.app (op (Cube.mk 0)) l) x
        (FpAlgTerm.mvPolyToClosedTerm (q j))) RB.zeroPt)) :
    let _ : CommRing (Quotient (pathSetoid B)) := RB.pathQuotientCommRing
    QuotAlg L n m q →+* Quotient (pathSetoid B) := by
  let _ : CommRing (Quotient (pathSetoid B)) := RB.pathQuotientCommRing
  let polyHom : MvPolynomial (Fin n) L →+* Quotient (pathSetoid B) :=
    MvPolynomial.eval₂Hom (quotCubicalRingBaseHom RB u) fun i ↦ Quotient.mk (pathSetoid B) (x i)
  refine Ideal.Quotient.lift (Ideal.span (Set.range q)) polyHom ?_
  intro p hp
  refine Submodule.span_induction ?_ (map_zero polyHom)
    (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun a b _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
  rintro _ ⟨j, rfl⟩
  change MvPolynomial.eval₂ (quotCubicalRingBaseHom RB u)
    (fun i ↦ Quotient.mk (pathSetoid B) (x i)) (q j) = Quotient.mk (pathSetoid B) RB.zeroPt
  rw [← evalTermPoly_mvPolyToClosedTerm (q j), ← quotient_evalFpClosedTerm_eq RB u x]
  exact Quotient.sound (hq j)

private lemma quotient_evalFpClosedTerm_eq_induced {L : Type u} [CommRing L] {n m : ℕ}
    (q : Fin m → MvPolynomial (Fin n) L) {B : CubeSet.{u}} [CubeSet.IsKan B]
    (RB : CubicalRingObj B) (u : CubicalRingHom (constCubicalRingObj L) RB)
    (x : Fin n → B.obj (op (Cube.mk 0)))
    (hq : ∀ j : Fin m, Nonempty (CubeSet.Path B
      (evalFpClosedTerm RB (fun l : L ↦ u.toHom.app (op (Cube.mk 0)) l) x
        (FpAlgTerm.mvPolyToClosedTerm (q j))) RB.zeroPt))
    (t : ClosedTerm (fpAlgLang L n)) :
    let _ : CommRing (Quotient (pathSetoid B)) := RB.pathQuotientCommRing
    Quotient.mk (pathSetoid B)
        (evalFpClosedTerm RB (fun l : L ↦ u.toHom.app (op (Cube.mk 0)) l) x t) =
      inducedQuotRingHom q RB u x hq (evalTermQuot q t) :=
  quotient_evalFpClosedTerm_eq RB u x t

/-- Canonical `CubicalRingHom` out of `Δ(QuotAlg L n m q)` into any Kan cubical ring `(B, RB)`,
constructed via the principal-ideal Gröbner normal form `quotAlgCanonicalTerm`. -/
noncomputable def quotAlgCubicalRingHom {R : Type v} [CommRing R] [IsPrincipalIdealRing R]
    {L : Type u} [CommRing L] [Algebra R L] [Algebra.FinitePresentation R L]
    {n m : ℕ} (q : Fin m → MvPolynomial (Fin n) L) {B : CubeSet.{u}} [CubeSet.IsKan B]
    (RB : CubicalRingObj B) (u : CubicalRingHom (constCubicalRingObj L) RB)
    (x : Fin n → B.obj (op (Cube.mk 0)))
    (hq : ∀ j : Fin m, Nonempty (CubeSet.Path B
      (evalFpClosedTerm RB (fun l : L ↦ u.toHom.app (op (Cube.mk 0)) l) x
        (FpAlgTerm.mvPolyToClosedTerm (q j))) RB.zeroPt)) :
    CubicalRingHom (constCubicalRingObj (QuotAlg L n m q)) RB where
  toHom := constCubeHom fun z ↦
    evalFpClosedTerm RB (fun l : L ↦ u.toHom.app (op (Cube.mk 0)) l) x
      (quotAlgCanonicalTerm (R := R) q z)
  map_zero := by
    rw [constCubeHom_app_zero, ← pathSetoid_r_iff, ← Quotient.eq]
    let _ : CommRing (Quotient (pathSetoid B)) := RB.pathQuotientCommRing
    rw [quotient_evalFpClosedTerm_eq_induced q RB u x hq, evalTermQuot_quotAlgCanonicalTerm]
    exact map_zero (inducedQuotRingHom q RB u x hq)
  map_one := by
    rw [constCubeHom_app_zero, ← pathSetoid_r_iff, ← Quotient.eq]
    let _ : CommRing (Quotient (pathSetoid B)) := RB.pathQuotientCommRing
    rw [quotient_evalFpClosedTerm_eq_induced q RB u x hq, evalTermQuot_quotAlgCanonicalTerm]
    exact map_one (inducedQuotRingHom q RB u x hq)
  map_add (z₁ z₂ : QuotAlg L n m q) := by
    have hadd : (constCubicalRingObj (QuotAlg L n m q)).addPt z₁ z₂ = z₁ + z₂ := rfl
    rw [constCubeHom_app_zero, hadd, constCubeHom_app_zero, constCubeHom_app_zero,
      ← pathSetoid_r_iff, ← Quotient.eq]
    let _ : CommRing (Quotient (pathSetoid B)) := RB.pathQuotientCommRing
    change Quotient.mk (pathSetoid B) _ =
      Quotient.mk (pathSetoid B) _ + Quotient.mk (pathSetoid B) _
    rw [quotient_evalFpClosedTerm_eq_induced q RB u x hq, evalTermQuot_quotAlgCanonicalTerm,
      quotient_evalFpClosedTerm_eq_induced q RB u x hq, evalTermQuot_quotAlgCanonicalTerm,
      quotient_evalFpClosedTerm_eq_induced q RB u x hq, evalTermQuot_quotAlgCanonicalTerm]
    exact map_add (inducedQuotRingHom q RB u x hq) z₁ z₂
  map_neg (z : QuotAlg L n m q) := by
    have hneg : (constCubicalRingObj (QuotAlg L n m q)).negPt z = -z := rfl
    rw [constCubeHom_app_zero, hneg, constCubeHom_app_zero, ← pathSetoid_r_iff, ← Quotient.eq]
    let _ : CommRing (Quotient (pathSetoid B)) := RB.pathQuotientCommRing
    change Quotient.mk (pathSetoid B) _ = - Quotient.mk (pathSetoid B) _
    rw [quotient_evalFpClosedTerm_eq_induced q RB u x hq, evalTermQuot_quotAlgCanonicalTerm,
      quotient_evalFpClosedTerm_eq_induced q RB u x hq, evalTermQuot_quotAlgCanonicalTerm]
    exact map_neg (inducedQuotRingHom q RB u x hq) z
  map_mul (z₁ z₂ : QuotAlg L n m q) := by
    have hmul : (constCubicalRingObj (QuotAlg L n m q)).mulPt z₁ z₂ = z₁ * z₂ := rfl
    rw [constCubeHom_app_zero, hmul, constCubeHom_app_zero, constCubeHom_app_zero,
      ← pathSetoid_r_iff, ← Quotient.eq]
    let _ : CommRing (Quotient (pathSetoid B)) := RB.pathQuotientCommRing
    change Quotient.mk (pathSetoid B) _ =
      Quotient.mk (pathSetoid B) _ * Quotient.mk (pathSetoid B) _
    rw [quotient_evalFpClosedTerm_eq_induced q RB u x hq, evalTermQuot_quotAlgCanonicalTerm,
      quotient_evalFpClosedTerm_eq_induced q RB u x hq, evalTermQuot_quotAlgCanonicalTerm,
      quotient_evalFpClosedTerm_eq_induced q RB u x hq, evalTermQuot_quotAlgCanonicalTerm]
    exact map_mul (inducedQuotRingHom q RB u x hq) z₁ z₂

/-- `quotAlgCubicalRingHom` extends `u` up to path on constants from `L`. -/
theorem quotAlgCubicalRingHom_algebraMap {R : Type v} [CommRing R] [IsPrincipalIdealRing R]
    {L : Type u} [CommRing L] [Algebra R L] [Algebra.FinitePresentation R L]
    {n m : ℕ} (q : Fin m → MvPolynomial (Fin n) L) {B : CubeSet.{u}} [CubeSet.IsKan B]
    (RB : CubicalRingObj B) (u : CubicalRingHom (constCubicalRingObj L) RB)
    (x : Fin n → B.obj (op (Cube.mk 0)))
    (hq : ∀ j : Fin m, Nonempty (CubeSet.Path B
      (evalFpClosedTerm RB (fun l : L ↦ u.toHom.app (op (Cube.mk 0)) l) x
        (FpAlgTerm.mvPolyToClosedTerm (q j))) RB.zeroPt))
    (l : L) :
    Nonempty (CubeSet.Path B
      ((quotAlgCubicalRingHom (R := R) q RB u x hq).toHom.app (op (Cube.mk 0))
        (algebraMap L (QuotAlg L n m q) l))
      (u.toHom.app (op (Cube.mk 0)) l)) := by
  simp only [quotAlgCubicalRingHom, constCubeHom_app_zero]
  rw [← pathSetoid_r_iff, ← Quotient.eq]
  let _ : CommRing (Quotient (pathSetoid B)) := RB.pathQuotientCommRing
  rw [quotient_evalFpClosedTerm_eq_induced q RB u x hq, evalTermQuot_quotAlgCanonicalTerm]
  change MvPolynomial.eval₂ (quotCubicalRingBaseHom RB u) _ (MvPolynomial.C l) = _
  exact MvPolynomial.eval₂_C _ _ l

/-- `quotAlgCubicalRingHom` sends each generator `X_i` to `x i` up to path. -/
theorem quotAlgCubicalRingHom_X {R : Type v} [CommRing R] [IsPrincipalIdealRing R]
    {L : Type u} [CommRing L] [Algebra R L] [Algebra.FinitePresentation R L]
    {n m : ℕ} (q : Fin m → MvPolynomial (Fin n) L) {B : CubeSet.{u}} [CubeSet.IsKan B]
    (RB : CubicalRingObj B) (u : CubicalRingHom (constCubicalRingObj L) RB)
    (x : Fin n → B.obj (op (Cube.mk 0)))
    (hq : ∀ j : Fin m, Nonempty (CubeSet.Path B
      (evalFpClosedTerm RB (fun l : L ↦ u.toHom.app (op (Cube.mk 0)) l) x
        (FpAlgTerm.mvPolyToClosedTerm (q j))) RB.zeroPt))
    (i : Fin n) :
    Nonempty (CubeSet.Path B
      ((quotAlgCubicalRingHom (R := R) q RB u x hq).toHom.app (op (Cube.mk 0))
        (Ideal.Quotient.mk (Ideal.span (Set.range q)) (MvPolynomial.X i)))
      (x i)) := by
  simp only [quotAlgCubicalRingHom, constCubeHom_app_zero]
  rw [← pathSetoid_r_iff, ← Quotient.eq]
  let _ : CommRing (Quotient (pathSetoid B)) := RB.pathQuotientCommRing
  rw [quotient_evalFpClosedTerm_eq_induced q RB u x hq, evalTermQuot_quotAlgCanonicalTerm]
  change MvPolynomial.eval₂ (quotCubicalRingBaseHom RB u) _ (MvPolynomial.X i) = _
  exact MvPolynomial.eval₂_X _ _ i

/-- **Corollary 2.3 (`CubicalRingHom` Universal Property)** (`note.tex`, lines 286–293):
For any finitely presented algebra `L` over a commutative principal ideal ring `R`, any Kan
cubical ring `(B, RB)`, any `u : CubicalRingHom (constCubicalRingObj L) RB`, and any `n`-tuple
`x : Fin n → B₀` annihilating `q_1, ..., q_m` up to path in `B`, there exists a `CubicalRingHom`
`v : Δ(L[X_1, ..., X_n] / (q_1, ..., q_m)) ⟶ B` extending `u` up to path and sending `X_i` to
`x i` up to path, unique up to cubical `Homotopy`. -/
theorem corollary_2_3_cubicalRingHom_universal {R : Type v} [CommRing R] [IsPrincipalIdealRing R]
    (L : Type u) [CommRing L] [Algebra R L] [Algebra.FinitePresentation R L]
    (n m : ℕ) (q : Fin m → MvPolynomial (Fin n) L)
    {B : CubeSet.{u}} [CubeSet.IsKan B] (RB : CubicalRingObj B)
    (u : CubicalRingHom (constCubicalRingObj L) RB)
    (x : Fin n → B.obj (op (Cube.mk 0)))
    (hq : ∀ j : Fin m, Nonempty (CubeSet.Path B
      (evalFpClosedTerm RB (fun l : L ↦ u.toHom.app (op (Cube.mk 0)) l) x
        (FpAlgTerm.mvPolyToClosedTerm (q j))) RB.zeroPt)) :
    (∃ v : CubicalRingHom (constCubicalRingObj (QuotAlg L n m q)) RB,
      (∀ l : L, Nonempty (CubeSet.Path B
        (v.toHom.app (op (Cube.mk 0)) (algebraMap L (QuotAlg L n m q) l))
        (u.toHom.app (op (Cube.mk 0)) l))) ∧
      (∀ i : Fin n, Nonempty (CubeSet.Path B
        (v.toHom.app (op (Cube.mk 0))
          (Ideal.Quotient.mk (Ideal.span (Set.range q)) (MvPolynomial.X i)))
        (x i)))) ∧
    (∀ v₁ v₂ : CubicalRingHom (constCubicalRingObj (QuotAlg L n m q)) RB,
      (∀ l : L, Nonempty (CubeSet.Path B
        (v₁.toHom.app (op (Cube.mk 0)) (algebraMap L (QuotAlg L n m q) l))
        (u.toHom.app (op (Cube.mk 0)) l))) →
      (∀ i : Fin n, Nonempty (CubeSet.Path B
        (v₁.toHom.app (op (Cube.mk 0))
          (Ideal.Quotient.mk (Ideal.span (Set.range q)) (MvPolynomial.X i)))
        (x i))) →
      (∀ l : L, Nonempty (CubeSet.Path B
        (v₂.toHom.app (op (Cube.mk 0)) (algebraMap L (QuotAlg L n m q) l))
        (u.toHom.app (op (Cube.mk 0)) l))) →
      (∀ i : Fin n, Nonempty (CubeSet.Path B
        (v₂.toHom.app (op (Cube.mk 0))
          (Ideal.Quotient.mk (Ideal.span (Set.range q)) (MvPolynomial.X i)))
        (x i))) →
      Nonempty (CubeSet.Homotopy v₁.toHom v₂.toHom)) := by
  refine ⟨⟨quotAlgCubicalRingHom (R := R) q RB u x hq,
    quotAlgCubicalRingHom_algebraMap (R := R) q RB u x hq,
    quotAlgCubicalRingHom_X (R := R) q RB u x hq⟩,
    fun v₁ v₂ hl₁ hx₁ hl₂ hx₂ ↦ ?_⟩
  refine ⟨constHomotopyOfPath fun (z : QuotAlg L n m q) ↦ Classical.choice ?_⟩
  rw [← pathSetoid_r_iff, ← Quotient.eq]
  let _ : CommRing (Quotient (pathSetoid B)) := RB.pathQuotientCommRing
  let _ : Algebra L (Quotient (pathSetoid B)) :=
    @RingHom.toAlgebra L (Quotient (pathSetoid B)) _ RB.pathQuotientCommRing.toCommSemiring
      (quotCubicalRingBaseHom RB u)
  let φ₁ : QuotAlg L n m q →ₐ[L] Quotient (pathSetoid B) :=
    { toFun := fun w ↦ Quotient.mk (pathSetoid B) (v₁.toHom.app (op (Cube.mk 0)) w)
      map_one' := Quotient.sound v₁.map_one
      map_mul' := fun (a b : QuotAlg L n m q) ↦ Quotient.sound (v₁.map_mul a b)
      map_zero' := Quotient.sound v₁.map_zero
      map_add' := fun (a b : QuotAlg L n m q) ↦ Quotient.sound (v₁.map_add a b)
      commutes' := fun l ↦ Quotient.sound (hl₁ l) }
  let φ₂ : QuotAlg L n m q →ₐ[L] Quotient (pathSetoid B) :=
    { toFun := fun w ↦ Quotient.mk (pathSetoid B) (v₂.toHom.app (op (Cube.mk 0)) w)
      map_one' := Quotient.sound v₂.map_one
      map_mul' := fun (a b : QuotAlg L n m q) ↦ Quotient.sound (v₂.map_mul a b)
      map_zero' := Quotient.sound v₂.map_zero
      map_add' := fun (a b : QuotAlg L n m q) ↦ Quotient.sound (v₂.map_add a b)
      commutes' := fun l ↦ Quotient.sound (hl₂ l) }
  have hφ : φ₁ = φ₂ := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    exact (Quotient.sound (hx₁ i)).trans (Quotient.sound (hx₂ i)).symm
  exact AlgHom.congr_fun hφ z

end Papers.arxiv_2512_06025
