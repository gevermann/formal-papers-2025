module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Guilloud, Clément Pit-Claudel,
   "Verified and Optimized Implementation of Orthologic Proof Search", arXiv:2501.09418,
   https://arxiv.org/abs/2501.09418. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09418.SequentCalculus
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Cut Elimination, Subformula Property, and Cycle-Free Proof Depth Bound

This module formalizes Section 3 (`sect:cutelim`), the Subformula Property theorem (Section 5
`sect:memoization`), and the `4 n²` depth bound (Section 4 `sect:tactic`) of Guilloud and
Pit-Claudel (`arXiv:2501.09418`).

We introduce the swap-free symmetric cut-free calculus `CFProof` (where `CFProof.swap` is
size-preservingly admissible), prove cut admissibility `CFProof.cut` by double fuel induction
on `(b.size, A.size + B.size)` covering all contraction edge cases (including the
`RightOr`/`LeftOr` + `Contract` case discovered in `sect:cutelim`), and transport back to
`OLProof`.

## Main definitions

- `Papers.arxiv_2501_09418.CFProof`: Swap-free symmetric cut-free orthologic proof trees.
- `Papers.arxiv_2501_09418.Term.subterms`, `AnTerm.subterms`, `Sequent.subterms`:
  Finite subformula sets.
- `Papers.arxiv_2501_09418.OLProof.onlySubterms`: Subformula containment invariant on proofs.

## Main results

- `Papers.arxiv_2501_09418.cutElimination`: Constructive cut elimination returning
  `{ p : OLProof s // p.isCutFree }` (`sect:cutelim`).
- `Papers.arxiv_2501_09418.innerCutElim`: Single-cut elimination between cut-free proofs
  (`sect:cutelim`).
- `Papers.arxiv_2501_09418.subformula_property`: Subformula Property theorem
  (`sect:memoization`).
- `Papers.arxiv_2501_09418.exists_cutFree_depth_le`: Every provable sequent `s` with
  `n = s.subterms.card` admits a cut-free subformula-respecting proof of depth `≤ 4 * n ^ 2`
  (`sect:tactic`).
-/

public section

namespace Papers.arxiv_2501_09418

/-- Swap-free symmetric cut-free proof system for orthologic.
Every logical rule has a slot-1 (`_1`) and slot-2 (`_2`) form so that swapping the two slots
is size-preservingly admissible (`CFProof.swap`). -/
inductive CFProof : AnTerm → AnTerm → Type
  /-- Atomic identity on `(x^L, x^R)`. -/
  | hypL (n : ℕ) : CFProof (.L (.var n)) (.R (.var n))
  /-- Atomic identity on `(x^R, x^L)`. -/
  | hypR (n : ℕ) : CFProof (.R (.var n)) (.L (.var n))
  /-- Weakening in slot 2: `(Γ, N) ⊢ (Γ, Δ)`. -/
  | weakenR {g d : AnTerm} : CFProof g .N → CFProof g d
  /-- Weakening in slot 1: `(N, Δ) ⊢ (Γ, Δ)`. -/
  | weakenL {g d : AnTerm} : CFProof .N d → CFProof g d
  /-- Contraction into slot 2: `(Γ, Γ) ⊢ (Γ, N)`. -/
  | contractR {g : AnTerm} : CFProof g g → CFProof g .N
  /-- Contraction into slot 1: `(Δ, Δ) ⊢ (N, Δ)`. -/
  | contractL {d : AnTerm} : CFProof d d → CFProof .N d
  /-- Left meet (1st) in slot 1. -/
  | andL1_1 {a b : Term} {d : AnTerm} : CFProof (.L a) d → CFProof (.L (.meet a b)) d
  /-- Left meet (2nd) in slot 1. -/
  | andL2_1 {a b : Term} {d : AnTerm} : CFProof (.L b) d → CFProof (.L (.meet a b)) d
  /-- Left join in slot 1. -/
  | orL_1 {a b : Term} {d : AnTerm} :
      CFProof (.L a) d → CFProof (.L b) d → CFProof (.L (.join a b)) d
  /-- Left negation in slot 1. -/
  | notL_1 {a : Term} {d : AnTerm} : CFProof (.R a) d → CFProof (.L (.not a)) d
  /-- Right join (1st) in slot 1. -/
  | orR1_1 {a b : Term} {d : AnTerm} : CFProof (.R a) d → CFProof (.R (.join a b)) d
  /-- Right join (2nd) in slot 1. -/
  | orR2_1 {a b : Term} {d : AnTerm} : CFProof (.R b) d → CFProof (.R (.join a b)) d
  /-- Right meet in slot 1. -/
  | andR_1 {a b : Term} {d : AnTerm} :
      CFProof (.R a) d → CFProof (.R b) d → CFProof (.R (.meet a b)) d
  /-- Right negation in slot 1. -/
  | notR_1 {a : Term} {d : AnTerm} : CFProof (.L a) d → CFProof (.R (.not a)) d
  /-- Left meet (1st) in slot 2. -/
  | andL1_2 {a b : Term} {g : AnTerm} : CFProof g (.L a) → CFProof g (.L (.meet a b))
  /-- Left meet (2nd) in slot 2. -/
  | andL2_2 {a b : Term} {g : AnTerm} : CFProof g (.L b) → CFProof g (.L (.meet a b))
  /-- Left join in slot 2. -/
  | orL_2 {a b : Term} {g : AnTerm} :
      CFProof g (.L a) → CFProof g (.L b) → CFProof g (.L (.join a b))
  /-- Left negation in slot 2. -/
  | notL_2 {a : Term} {g : AnTerm} : CFProof g (.R a) → CFProof g (.L (.not a))
  /-- Right join (1st) in slot 2. -/
  | orR1_2 {a b : Term} {g : AnTerm} : CFProof g (.R a) → CFProof g (.R (.join a b))
  /-- Right join (2nd) in slot 2. -/
  | orR2_2 {a b : Term} {g : AnTerm} : CFProof g (.R b) → CFProof g (.R (.join a b))
  /-- Right meet in slot 2. -/
  | andR_2 {a b : Term} {g : AnTerm} :
      CFProof g (.R a) → CFProof g (.R b) → CFProof g (.R (.meet a b))
  /-- Right negation in slot 2. -/
  | notR_2 {a : Term} {g : AnTerm} : CFProof g (.L a) → CFProof g (.R (.not a))

namespace CFProof

/-- Number of nodes in a `CFProof` tree. -/
@[expose]
def size : {g d : AnTerm} → CFProof g d → ℕ
  | _, _, .hypL _ => 1
  | _, _, .hypR _ => 1
  | _, _, .weakenR p => 1 + p.size
  | _, _, .weakenL p => 1 + p.size
  | _, _, .contractR p => 1 + p.size
  | _, _, .contractL p => 1 + p.size
  | _, _, .andL1_1 p => 1 + p.size
  | _, _, .andL2_1 p => 1 + p.size
  | _, _, .orL_1 p q => 1 + p.size + q.size
  | _, _, .notL_1 p => 1 + p.size
  | _, _, .orR1_1 p => 1 + p.size
  | _, _, .orR2_1 p => 1 + p.size
  | _, _, .andR_1 p q => 1 + p.size + q.size
  | _, _, .notR_1 p => 1 + p.size
  | _, _, .andL1_2 p => 1 + p.size
  | _, _, .andL2_2 p => 1 + p.size
  | _, _, .orL_2 p q => 1 + p.size + q.size
  | _, _, .notL_2 p => 1 + p.size
  | _, _, .orR1_2 p => 1 + p.size
  | _, _, .orR2_2 p => 1 + p.size
  | _, _, .andR_2 p q => 1 + p.size + q.size
  | _, _, .notR_2 p => 1 + p.size

@[simp] theorem size_hypL (n : ℕ) : (CFProof.hypL n).size = 1 := rfl
@[simp] theorem size_hypR (n : ℕ) : (CFProof.hypR n).size = 1 := rfl
@[simp] theorem size_weakenR {g d : AnTerm} (p : CFProof g .N) :
    (CFProof.weakenR (d := d) p).size = 1 + p.size := rfl
@[simp] theorem size_weakenL {g d : AnTerm} (p : CFProof .N d) :
    (CFProof.weakenL (g := g) p).size = 1 + p.size := rfl
@[simp] theorem size_contractR {g : AnTerm} (p : CFProof g g) :
    (CFProof.contractR p).size = 1 + p.size := rfl
@[simp] theorem size_contractL {d : AnTerm} (p : CFProof d d) :
    (CFProof.contractL p).size = 1 + p.size := rfl
@[simp] theorem size_andL1_1 {a b : Term} {d : AnTerm} (p : CFProof (.L a) d) :
    (CFProof.andL1_1 (b := b) p).size = 1 + p.size := rfl
@[simp] theorem size_andL2_1 {a b : Term} {d : AnTerm} (p : CFProof (.L b) d) :
    (CFProof.andL2_1 (a := a) p).size = 1 + p.size := rfl
@[simp] theorem size_orL_1 {a b : Term} {d : AnTerm}
    (p : CFProof (.L a) d) (q : CFProof (.L b) d) :
    (CFProof.orL_1 p q).size = 1 + p.size + q.size := rfl
@[simp] theorem size_notL_1 {a : Term} {d : AnTerm} (p : CFProof (.R a) d) :
    (CFProof.notL_1 p).size = 1 + p.size := rfl
@[simp] theorem size_orR1_1 {a b : Term} {d : AnTerm} (p : CFProof (.R a) d) :
    (CFProof.orR1_1 (b := b) p).size = 1 + p.size := rfl
@[simp] theorem size_orR2_1 {a b : Term} {d : AnTerm} (p : CFProof (.R b) d) :
    (CFProof.orR2_1 (a := a) p).size = 1 + p.size := rfl
@[simp] theorem size_andR_1 {a b : Term} {d : AnTerm}
    (p : CFProof (.R a) d) (q : CFProof (.R b) d) :
    (CFProof.andR_1 p q).size = 1 + p.size + q.size := rfl
@[simp] theorem size_notR_1 {a : Term} {d : AnTerm} (p : CFProof (.L a) d) :
    (CFProof.notR_1 p).size = 1 + p.size := rfl
@[simp] theorem size_andL1_2 {a b : Term} {g : AnTerm} (p : CFProof g (.L a)) :
    (CFProof.andL1_2 (b := b) p).size = 1 + p.size := rfl
@[simp] theorem size_andL2_2 {a b : Term} {g : AnTerm} (p : CFProof g (.L b)) :
    (CFProof.andL2_2 (a := a) p).size = 1 + p.size := rfl
@[simp] theorem size_orL_2 {a b : Term} {g : AnTerm}
    (p : CFProof g (.L a)) (q : CFProof g (.L b)) :
    (CFProof.orL_2 p q).size = 1 + p.size + q.size := rfl
@[simp] theorem size_notL_2 {a : Term} {g : AnTerm} (p : CFProof g (.R a)) :
    (CFProof.notL_2 p).size = 1 + p.size := rfl
@[simp] theorem size_orR1_2 {a b : Term} {g : AnTerm} (p : CFProof g (.R a)) :
    (CFProof.orR1_2 (b := b) p).size = 1 + p.size := rfl
@[simp] theorem size_orR2_2 {a b : Term} {g : AnTerm} (p : CFProof g (.R b)) :
    (CFProof.orR2_2 (a := a) p).size = 1 + p.size := rfl
@[simp] theorem size_andR_2 {a b : Term} {g : AnTerm}
    (p : CFProof g (.R a)) (q : CFProof g (.R b)) :
    (CFProof.andR_2 p q).size = 1 + p.size + q.size := rfl
@[simp] theorem size_notR_2 {a : Term} {g : AnTerm} (p : CFProof g (.L a)) :
    (CFProof.notR_2 p).size = 1 + p.size := rfl

/-- Every `CFProof` has positive size. -/
theorem size_pos {g d : AnTerm} (p : CFProof g d) : 0 < p.size := by
  cases p <;> simp only [size] <;> omega

/-- Admissible slot-swap on `CFProof`, preserving proof size identically. -/
def swap : {g d : AnTerm} → CFProof g d → CFProof d g
  | _, _, .hypL n => .hypR n
  | _, _, .hypR n => .hypL n
  | _, _, .weakenR p => .weakenL p.swap
  | _, _, .weakenL p => .weakenR p.swap
  | _, _, .contractR p => .contractL p.swap
  | _, _, .contractL p => .contractR p.swap
  | _, _, .andL1_1 p => .andL1_2 p.swap
  | _, _, .andL2_1 p => .andL2_2 p.swap
  | _, _, .orL_1 p q => .orL_2 p.swap q.swap
  | _, _, .notL_1 p => .notL_2 p.swap
  | _, _, .orR1_1 p => .orR1_2 p.swap
  | _, _, .orR2_1 p => .orR2_2 p.swap
  | _, _, .andR_1 p q => .andR_2 p.swap q.swap
  | _, _, .notR_1 p => .notR_2 p.swap
  | _, _, .andL1_2 p => .andL1_1 p.swap
  | _, _, .andL2_2 p => .andL2_1 p.swap
  | _, _, .orL_2 p q => .orL_1 p.swap q.swap
  | _, _, .notL_2 p => .notL_1 p.swap
  | _, _, .orR1_2 p => .orR1_1 p.swap
  | _, _, .orR2_2 p => .orR2_1 p.swap
  | _, _, .andR_2 p q => .andR_1 p.swap q.swap
  | _, _, .notR_2 p => .notR_1 p.swap

/-- `CFProof.swap` preserves proof size exactly. -/
@[simp]
theorem size_swap {g d : AnTerm} (p : CFProof g d) : p.swap.size = p.size := by
  induction p <;> simp only [swap, size, *]

/-- Translate any `CFProof` into a cut-free `OLProof`. -/
def toOLProof : {g d : AnTerm} → CFProof g d → OLProof (g, d)
  | _, _, .hypL n => .hyp n
  | _, _, .hypR n => .swap (.hyp n)
  | _, _, .weakenR p => .weaken p.toOLProof
  | _, _, .weakenL p => .swap (.weaken (.swap p.toOLProof))
  | _, _, .contractR p => .contract p.toOLProof
  | _, _, .contractL p => .swap (.contract p.toOLProof)
  | _, _, .andL1_1 p => .leftAnd1 p.toOLProof
  | _, _, .andL2_1 p => .leftAnd2 p.toOLProof
  | _, _, .orL_1 p q => .leftOr p.toOLProof q.toOLProof
  | _, _, .notL_1 p => .leftNot p.toOLProof
  | _, _, .orR1_1 p => .swap (.rightOr1 (.swap p.toOLProof))
  | _, _, .orR2_1 p => .swap (.rightOr2 (.swap p.toOLProof))
  | _, _, .andR_1 p q => .swap (.rightAnd (.swap p.toOLProof) (.swap q.toOLProof))
  | _, _, .notR_1 p => .swap (.rightNot (.swap p.toOLProof))
  | _, _, .andL1_2 p => .swap (.leftAnd1 (.swap p.toOLProof))
  | _, _, .andL2_2 p => .swap (.leftAnd2 (.swap p.toOLProof))
  | _, _, .orL_2 p q => .swap (.leftOr (.swap p.toOLProof) (.swap q.toOLProof))
  | _, _, .notL_2 p => .swap (.leftNot (.swap p.toOLProof))
  | _, _, .orR1_2 p => .rightOr1 p.toOLProof
  | _, _, .orR2_2 p => .rightOr2 p.toOLProof
  | _, _, .andR_2 p q => .rightAnd p.toOLProof q.toOLProof
  | _, _, .notR_2 p => .rightNot p.toOLProof

/-- Every `OLProof` obtained via `CFProof.toOLProof` is cut-free. -/
theorem toOLProof_isCutFree {g d : AnTerm} (p : CFProof g d) : p.toOLProof.isCutFree := by
  induction p with
  | hypL _ | hypR _ => trivial
  | orL_1 _ _ ih1 ih2 | andR_1 _ _ ih1 ih2 | orL_2 _ _ ih1 ih2 | andR_2 _ _ ih1 ih2 =>
    exact ⟨ih1, ih2⟩
  | _ => exact ‹_›

/-- Principal introduction of `R b` in slot 2, storing its immediate premise(s) and their
size bound relative to the parent proof. -/
private inductive PrinR (g : AnTerm) : Term → ℕ → Type
  | orR1 {a b : Term} {k : ℕ} (p : CFProof g (.R a)) (hk : p.size < k) : PrinR g (.join a b) k
  | orR2 {a b : Term} {k : ℕ} (p : CFProof g (.R b)) (hk : p.size < k) : PrinR g (.join a b) k
  | andR {a b : Term} {k : ℕ} (p : CFProof g (.R a)) (q : CFProof g (.R b))
      (hp : p.size < k) (hq : q.size < k) : PrinR g (.meet a b) k
  | notR {a : Term} {k : ℕ} (p : CFProof g (.L a)) (hk : p.size < k) : PrinR g (.not a) k

/-- Principal introduction of `L b` in slot 1, storing its immediate premise(s) and their
size bound relative to the parent proof. -/
private inductive PrinL : Term → AnTerm → ℕ → Type
  | andL1 {a b : Term} {d : AnTerm} {k : ℕ} (p : CFProof (.L a) d) (hk : p.size < k) :
      PrinL (.meet a b) d k
  | andL2 {a b : Term} {d : AnTerm} {k : ℕ} (p : CFProof (.L b) d) (hk : p.size < k) :
      PrinL (.meet a b) d k
  | orL {a b : Term} {d : AnTerm} {k : ℕ} (p : CFProof (.L a) d) (q : CFProof (.L b) d)
      (hp : p.size < k) (hq : q.size < k) : PrinL (.join a b) d k
  | notL {a : Term} {d : AnTerm} {k : ℕ} (p : CFProof (.R a) d) (hk : p.size < k) :
      PrinL (.not a) d k

/-- Classify a proof of `(L b, L b)`: either it arises from weakening (yielding a strictly
smaller proof of `(L b, N)`), or it introduces `L b` logically (yielding a `PrinL` whose
premises have strictly smaller size). -/
private def unwrapContractR {b : Term} (B0 : CFProof (.L b) (.L b)) :
    Sum { B' : CFProof (.L b) .N // B'.size < B0.size } (PrinL b (.L b) B0.size) :=
  match B0 with
  | .weakenR B' => .inl ⟨B', by simp [size]⟩
  | .weakenL B' => .inl ⟨B'.swap, by simp [size]⟩
  | .andL1_1 B1 => .inr (.andL1 B1 (by simp [size]))
  | .andL2_1 B2 => .inr (.andL2 B2 (by simp [size]))
  | .orL_1 B1 B2 => .inr (.orL B1 B2 (by simp [size]; omega) (by simp [size]))
  | .notL_1 B1 => .inr (.notL B1 (by simp [size]))
  | .andL1_2 B1 => .inr (.andL1 B1.swap (by simp [size]))
  | .andL2_2 B2 => .inr (.andL2 B2.swap (by simp [size]))
  | .orL_2 B1 B2 => .inr (.orL B1.swap B2.swap (by simp [size]; omega) (by simp [size]))
  | .notL_2 B1 => .inr (.notL B1.swap (by simp [size]))

/-- Classify a proof of `(R b, R b)`: either it arises from weakening (yielding a strictly
smaller proof of `(N, R b)`), or it introduces `R b` logically (yielding a `PrinR` whose
premises have strictly smaller size). -/
private def unwrapContractL {b : Term} (A0 : CFProof (.R b) (.R b)) :
    Sum { A' : CFProof .N (.R b) // A'.size < A0.size } (PrinR (.R b) b A0.size) :=
  match A0 with
  | .weakenL A' => .inl ⟨A', by simp [size]⟩
  | .weakenR A' => .inl ⟨A'.swap, by simp [size]⟩
  | .orR1_2 A1 => .inr (.orR1 A1 (by simp [size]))
  | .orR2_2 A2 => .inr (.orR2 A2 (by simp [size]))
  | .andR_2 A1 A2 => .inr (.andR A1 A2 (by simp [size]; omega) (by simp [size]))
  | .notR_2 A1 => .inr (.notR A1 (by simp [size]))
  | .orR1_1 A1 => .inr (.orR1 A1.swap (by simp [size]))
  | .orR2_1 A2 => .inr (.orR2 A2.swap (by simp [size]))
  | .andR_1 A1 A2 => .inr (.andR A1.swap A2.swap (by simp [size]; omega) (by simp [size]))
  | .notR_1 A1 => .inr (.notR A1.swap (by simp [size]))

/-- Principal-vs-principal cut reduction using `cutLt` on strictly smaller subformulas. -/
private def cutPrincipal {g d : AnTerm} {b : Term} {kA kB : ℕ}
    (cutLt : ∀ (b' : Term), b'.size < b.size →
      ∀ {g' d' : AnTerm}, CFProof g' (.R b') → CFProof (.L b') d' → CFProof g' d')
    (pA : PrinR g b kA) (pB : PrinL b d kB) : CFProof g d :=
  match pA, pB with
  | .orR1 A1 _, .orL B1 _ _ _ => cutLt _ (by simp; omega) A1 B1
  | .orR2 A2 _, .orL _ B2 _ _ => cutLt _ (by simp) A2 B2
  | .andR A1 _ _ _, .andL1 B1 _ => cutLt _ (by simp; omega) A1 B1
  | .andR _ A2 _ _, .andL2 B2 _ => cutLt _ (by simp) A2 B2
  | .notR A1 _, .notL B1 _ => (cutLt _ (by simp) B1.swap A1.swap).swap

/-- Core helper for `cutPrinContract`, decoupled from `B0`. -/
private def cutPrinContractCore {g : AnTerm} {b : Term} {kA kB : ℕ}
    (cutLt : ∀ (b' : Term), b'.size < b.size →
      ∀ {g' d' : AnTerm}, CFProof g' (.R b') → CFProof (.L b') d' → CFProof g' d')
    (A : CFProof g (.R b)) (pA : PrinR g b kA) (pB : PrinL b (.L b) kB)
    (cutSame : ∀ {g' d' : AnTerm} (A' : CFProof g' (.R b)) (B' : CFProof (.L b) d'),
      A'.size + B'.size < A.size + (1 + kB) → CFProof g' d') : CFProof g .N :=
  match pA, pB with
  | .orR1 A1 _, .orL B1 _ h1 _ =>
    let hP := cutSame A B1.swap (by simp only [size_swap]; omega)
    .contractR (cutLt _ (by simp; omega) A1 hP.swap)
  | .orR2 A2 _, .orL _ B2 _ h2 =>
    let hP := cutSame A B2.swap (by simp only [size_swap]; omega)
    .contractR (cutLt _ (by simp) A2 hP.swap)
  | .andR A1 _ _ _, .andL1 B1 h1 =>
    let hP := cutSame A B1.swap (by simp only [size_swap]; omega)
    .contractR (cutLt _ (by simp; omega) A1 hP.swap)
  | .andR _ A2 _ _, .andL2 B2 h2 =>
    let hP := cutSame A B2.swap (by simp only [size_swap]; omega)
    .contractR (cutLt _ (by simp) A2 hP.swap)
  | .notR A1 _, .notL B1 h1 =>
    let hP := cutSame A B1.swap (by simp only [size_swap]; omega)
    .contractR (cutLt _ (by simp) hP A1.swap)

/-- Principal `R b` against contracted `(L b, L b)` (`sect:cutelim` contraction edge case). -/
private def cutPrinContract {g : AnTerm} {b : Term} {kA : ℕ}
    (cutLt : ∀ (b' : Term), b'.size < b.size →
      ∀ {g' d' : AnTerm}, CFProof g' (.R b') → CFProof (.L b') d' → CFProof g' d')
    (A : CFProof g (.R b)) (pA : PrinR g b kA) (B0 : CFProof (.L b) (.L b))
    (cutSame : ∀ {g' d' : AnTerm} (A' : CFProof g' (.R b)) (B' : CFProof (.L b) d'),
      A'.size + B'.size < A.size + (1 + B0.size) → CFProof g' d') : CFProof g .N :=
  match unwrapContractR B0 with
  | .inl ⟨B', hlt⟩ => cutSame A B' (by omega)
  | .inr pB => cutPrinContractCore cutLt A pA pB cutSame

/-- Core helper for `cutContractPrin`, decoupled from `A0`. -/
private def cutContractPrinCore {d : AnTerm} {b : Term} {kA kB : ℕ}
    (cutLt : ∀ (b' : Term), b'.size < b.size →
      ∀ {g' d' : AnTerm}, CFProof g' (.R b') → CFProof (.L b') d' → CFProof g' d')
    (pA : PrinR (.R b) b kA) (B : CFProof (.L b) d) (pB : PrinL b d kB)
    (cutSame : ∀ {g' d' : AnTerm} (A' : CFProof g' (.R b)) (B' : CFProof (.L b) d'),
      A'.size + B'.size < (1 + kA) + B.size → CFProof g' d') : CFProof .N d :=
  match pA, pB with
  | .orR1 A1 h1, .orL B1 _ _ _ =>
    let hP := cutSame A1.swap B (by simp only [size_swap]; omega)
    .contractL (cutLt _ (by simp; omega) hP.swap B1)
  | .orR2 A2 h2, .orL _ B2 _ _ =>
    let hP := cutSame A2.swap B (by simp only [size_swap]; omega)
    .contractL (cutLt _ (by simp) hP.swap B2)
  | .andR A1 _ h1 _, .andL1 B1 _ =>
    let hP := cutSame A1.swap B (by simp only [size_swap]; omega)
    .contractL (cutLt _ (by simp; omega) hP.swap B1)
  | .andR _ A2 _ h2, .andL2 B2 _ =>
    let hP := cutSame A2.swap B (by simp only [size_swap]; omega)
    .contractL (cutLt _ (by simp) hP.swap B2)
  | .notR A1 h1, .notL B1 _ =>
    let hP := cutSame A1.swap B (by simp only [size_swap]; omega)
    .contractL (cutLt _ (by simp) B1.swap hP)

/-- Mirror contraction case: contracted `(R b, R b)` against principal `L b`. -/
private def cutContractPrin {d : AnTerm} {b : Term} {kB : ℕ}
    (cutLt : ∀ (b' : Term), b'.size < b.size →
      ∀ {g' d' : AnTerm}, CFProof g' (.R b') → CFProof (.L b') d' → CFProof g' d')
    (A0 : CFProof (.R b) (.R b)) (B : CFProof (.L b) d) (pB : PrinL b d kB)
    (cutSame : ∀ {g' d' : AnTerm} (A' : CFProof g' (.R b)) (B' : CFProof (.L b) d'),
      A'.size + B'.size < (1 + A0.size) + B.size → CFProof g' d') : CFProof .N d :=
  match unwrapContractL A0 with
  | .inl ⟨A', hlt⟩ => cutSame A' B (by omega)
  | .inr pA => cutContractPrinCore cutLt pA B pB cutSame

/-- Core helper for `cutContractContract`, decoupled from `A0` and `B0`. -/
private def cutContractContractCore {b : Term} {kA kB : ℕ}
    (cutLt : ∀ (b' : Term), b'.size < b.size →
      ∀ {g' d' : AnTerm}, CFProof g' (.R b') → CFProof (.L b') d' → CFProof g' d')
    (A : CFProof .N (.R b)) (B : CFProof (.L b) .N)
    (hA : A.size = 1 + kA) (hB : B.size = 1 + kB)
    (pA : PrinR (.R b) b kA) (pB : PrinL b (.L b) kB)
    (cutSame : ∀ {g' d' : AnTerm} (A' : CFProof g' (.R b)) (B' : CFProof (.L b) d'),
      A'.size + B'.size < (1 + kA) + (1 + kB) → CFProof g' d') : CFProof .N .N :=
  match pA, pB with
  | .orR1 A1 h1, .orL B1 _ h2 _ =>
    let hP := cutSame A1.swap B (by simp only [size_swap, hB]; omega)
    let hQ := cutSame A B1.swap (by simp only [size_swap, hA]; omega)
    cutLt _ (by simp; omega) hP.swap hQ.swap
  | .orR2 A2 h1, .orL _ B2 _ h2 =>
    let hP := cutSame A2.swap B (by simp only [size_swap, hB]; omega)
    let hQ := cutSame A B2.swap (by simp only [size_swap, hA]; omega)
    cutLt _ (by simp) hP.swap hQ.swap
  | .andR A1 _ h1 _, .andL1 B1 h2 =>
    let hP := cutSame A1.swap B (by simp only [size_swap, hB]; omega)
    let hQ := cutSame A B1.swap (by simp only [size_swap, hA]; omega)
    cutLt _ (by simp; omega) hP.swap hQ.swap
  | .andR _ A2 _ h1, .andL2 B2 h2 =>
    let hP := cutSame A2.swap B (by simp only [size_swap, hB]; omega)
    let hQ := cutSame A B2.swap (by simp only [size_swap, hA]; omega)
    cutLt _ (by simp) hP.swap hQ.swap
  | .notR A1 h1, .notL B1 h2 =>
    let hP := cutSame A1.swap B (by simp only [size_swap, hB]; omega)
    let hQ := cutSame A B1.swap (by simp only [size_swap, hA]; omega)
    cutLt _ (by simp) hQ hP

/-- Double-contraction case: contracted `(R b, R b)` against contracted `(L b, L b)`. -/
private def cutContractContract {b : Term}
    (cutLt : ∀ (b' : Term), b'.size < b.size →
      ∀ {g' d' : AnTerm}, CFProof g' (.R b') → CFProof (.L b') d' → CFProof g' d')
    (A0 : CFProof (.R b) (.R b)) (B0 : CFProof (.L b) (.L b))
    (cutSame : ∀ {g' d' : AnTerm} (A' : CFProof g' (.R b)) (B' : CFProof (.L b) d'),
      A'.size + B'.size < (1 + A0.size) + (1 + B0.size) → CFProof g' d') : CFProof .N .N :=
  match unwrapContractL A0 with
  | .inl ⟨A', hlt⟩ => cutSame A' (.contractR B0) (by simp only [size]; omega)
  | .inr pA =>
    match unwrapContractR B0 with
    | .inl ⟨B', hlt⟩ => cutSame (.contractL A0) B' (by simp only [size]; omega)
    | .inr pB =>
      cutContractContractCore cutLt (.contractL A0) (.contractR B0) rfl rfl pA pB cutSame

/-- Classification of an active left-cut proof `A : CFProof g (R b)`: either principal on `R b`
or a left contraction `contractL A0` (forcing `g = N`). -/
private inductive ActiveA : (g : AnTerm) → (b : Term) → CFProof g (.R b) → Type
  | prin {g : AnTerm} {b : Term} (A : CFProof g (.R b)) : PrinR g b A.size → ActiveA g b A
  | contractL {b : Term} (A0 : CFProof (.R b) (.R b)) : ActiveA .N b (.contractL A0)

/-- Dispatch on `B : CFProof (L b) d` when `A : CFProof g (R b)` is already active. -/
private def cutDispatchB {g d : AnTerm} {b : Term}
    (cutLt : ∀ (b' : Term), b'.size < b.size →
      ∀ {g' d' : AnTerm}, CFProof g' (.R b') → CFProof (.L b') d' → CFProof g' d')
    (A : CFProof g (.R b)) (hA : ActiveA g b A) (B : CFProof (.L b) d)
    (cutSame : ∀ {g' d' : AnTerm} (A' : CFProof g' (.R b)) (B' : CFProof (.L b) d'),
      A'.size + B'.size < A.size + B.size → CFProof g' d') : CFProof g d :=
  match B with
  | .hypL _ => A
  | .weakenL B' => .weakenL B'
  | .weakenR B' => .weakenR (cutSame A B' (by simp only [size]; omega))
  | .andL1_2 B' => .andL1_2 (cutSame A B' (by simp only [size]; omega))
  | .andL2_2 B' => .andL2_2 (cutSame A B' (by simp only [size]; omega))
  | .orL_2 B1 B2 =>
    .orL_2 (cutSame A B1 (by simp only [size]; omega)) (cutSame A B2 (by simp only [size]; omega))
  | .notL_2 B' => .notL_2 (cutSame A B' (by simp only [size]; omega))
  | .orR1_2 B' => .orR1_2 (cutSame A B' (by simp only [size]; omega))
  | .orR2_2 B' => .orR2_2 (cutSame A B' (by simp only [size]; omega))
  | .andR_2 B1 B2 =>
    .andR_2 (cutSame A B1 (by simp only [size]; omega)) (cutSame A B2 (by simp only [size]; omega))
  | .notR_2 B' => .notR_2 (cutSame A B' (by simp only [size]; omega))
  | .contractR B0 =>
    match hA with
    | .prin _ pA =>
      cutPrinContract cutLt _ pA B0
        (fun A' B' hlt ↦ cutSame A' B' (by simp only [size]; omega))
    | .contractL A0 =>
      cutContractContract cutLt A0 B0
        (fun A' B' hlt ↦ cutSame A' B' (by simp only [size]; omega))
  | .andL1_1 B1 =>
    match hA with
    | .prin _ pA => cutPrincipal cutLt pA (.andL1 (k := B1.size + 1) B1 (by omega))
    | .contractL A0 =>
      cutContractPrin cutLt A0 (.andL1_1 B1) (.andL1 (k := B1.size + 1) B1 (by omega))
        (fun A' B' hlt ↦ cutSame A' B' (by simp only [size] at hlt ⊢; omega))
  | .andL2_1 B2 =>
    match hA with
    | .prin _ pA => cutPrincipal cutLt pA (.andL2 (k := B2.size + 1) B2 (by omega))
    | .contractL A0 =>
      cutContractPrin cutLt A0 (.andL2_1 B2) (.andL2 (k := B2.size + 1) B2 (by omega))
        (fun A' B' hlt ↦ cutSame A' B' (by simp only [size] at hlt ⊢; omega))
  | .orL_1 B1 B2 =>
    match hA with
    | .prin _ pA =>
      cutPrincipal cutLt pA
        (.orL (k := 1 + B1.size + B2.size) B1 B2 (by omega) (by omega))
    | .contractL A0 =>
      cutContractPrin cutLt A0 (.orL_1 B1 B2)
        (.orL (k := 1 + B1.size + B2.size) B1 B2 (by omega) (by omega))
        (fun A' B' hlt ↦ cutSame A' B' (by simp only [size] at hlt ⊢; omega))
  | .notL_1 B1 =>
    match hA with
    | .prin _ pA => cutPrincipal cutLt pA (.notL (k := B1.size + 1) B1 (by omega))
    | .contractL A0 =>
      cutContractPrin cutLt A0 (.notL_1 B1) (.notL (k := B1.size + 1) B1 (by omega))
        (fun A' B' hlt ↦ cutSame A' B' (by simp only [size] at hlt ⊢; omega))

/-- Inner fuel recursion on `fuelSize` for eliminating a single cut of fixed formula `b`,
given `cutLt` for strictly smaller cut formulas. -/
private def cutSizeAux (b : Term)
    (cutLt : ∀ (b' : Term), b'.size < b.size →
      ∀ {g' d' : AnTerm}, CFProof g' (.R b') → CFProof (.L b') d' → CFProof g' d') :
    ∀ (fuelSize : ℕ) {g d : AnTerm} (A : CFProof g (.R b)) (B : CFProof (.L b) d),
      A.size + B.size ≤ fuelSize → CFProof g d
  | 0, _, _, A, _, hsz => by
    have := A.size_pos
    omega
  | fuelSize + 1, _, _, A, B, hsz =>
    match A with
    | .hypL _ => B
    | .weakenR A' => .weakenR A'
    | .weakenL A' =>
      .weakenL (cutSizeAux b cutLt fuelSize A' B (by simp only [size] at hsz; omega))
    | .andL1_1 A' =>
      .andL1_1 (cutSizeAux b cutLt fuelSize A' B (by simp only [size] at hsz; omega))
    | .andL2_1 A' =>
      .andL2_1 (cutSizeAux b cutLt fuelSize A' B (by simp only [size] at hsz; omega))
    | .orL_1 A1 A2 =>
      .orL_1
        (cutSizeAux b cutLt fuelSize A1 B (by simp only [size] at hsz; omega))
        (cutSizeAux b cutLt fuelSize A2 B (by simp only [size] at hsz; omega))
    | .notL_1 A' =>
      .notL_1 (cutSizeAux b cutLt fuelSize A' B (by simp only [size] at hsz; omega))
    | .orR1_1 A' =>
      .orR1_1 (cutSizeAux b cutLt fuelSize A' B (by simp only [size] at hsz; omega))
    | .orR2_1 A' =>
      .orR2_1 (cutSizeAux b cutLt fuelSize A' B (by simp only [size] at hsz; omega))
    | .andR_1 A1 A2 =>
      .andR_1
        (cutSizeAux b cutLt fuelSize A1 B (by simp only [size] at hsz; omega))
        (cutSizeAux b cutLt fuelSize A2 B (by simp only [size] at hsz; omega))
    | .notR_1 A' =>
      .notR_1 (cutSizeAux b cutLt fuelSize A' B (by simp only [size] at hsz; omega))
    | .contractL A0 =>
      cutDispatchB cutLt (.contractL A0) (.contractL A0) B
        (fun A' B' hlt ↦ cutSizeAux b cutLt fuelSize A' B' (by omega))
    | .orR1_2 A1 =>
      cutDispatchB cutLt (.orR1_2 A1) (.prin _ (.orR1 A1 (by simp only [size]; omega))) B
        (fun A' B' hlt ↦ cutSizeAux _ cutLt fuelSize A' B' (by omega))
    | .orR2_2 A2 =>
      cutDispatchB cutLt (.orR2_2 A2) (.prin _ (.orR2 A2 (by simp only [size]; omega))) B
        (fun A' B' hlt ↦ cutSizeAux _ cutLt fuelSize A' B' (by omega))
    | .andR_2 A1 A2 =>
      cutDispatchB cutLt (.andR_2 A1 A2)
        (.prin _ (.andR A1 A2 (by simp only [size]; omega) (by simp only [size]; omega))) B
        (fun A' B' hlt ↦ cutSizeAux _ cutLt fuelSize A' B' (by omega))
    | .notR_2 A1 =>
      cutDispatchB cutLt (.notR_2 A1) (.prin _ (.notR A1 (by simp only [size]; omega))) B
        (fun A' B' hlt ↦ cutSizeAux _ cutLt fuelSize A' B' (by omega))

/-- Outer fuel recursion on `fuelB` (bound on `b.size`) proving cut admissibility in `CFProof`. -/
private def cutFuelAux : ∀ (fuelB : ℕ) (b : Term), b.size ≤ fuelB →
    ∀ {g d : AnTerm}, CFProof g (.R b) → CFProof (.L b) d → CFProof g d
  | 0, b, hb, _, _, _, _ => by
    have := b.size_pos
    omega
  | fuelB + 1, b, hb, _, _, A, B =>
    cutSizeAux b (fun b' hlt ↦ cutFuelAux fuelB b' (by omega)) (A.size + B.size) A B le_rfl

/-- Cut admissibility on `CFProof`: any two cut-free proofs of `(g, b^R)` and `(b^L, d)` combine
constructively into a cut-free proof of `(g, d)`. -/
def cut {b : Term} {g d : AnTerm} (A : CFProof g (.R b)) (B : CFProof (.L b) d) : CFProof g d :=
  cutFuelAux b.size b le_rfl A B

end CFProof

/-- Translate an arbitrary `OLProof` (possibly containing cuts) into a cut-free `CFProof`
by structural recursion, eliminating every `OLProof.cut` via `CFProof.cut`. -/
def OLProof.toCFProof : {s : Sequent} → OLProof s → CFProof s.1 s.2
  | _, .hyp n => .hypL n
  | _, .weaken p => .weakenR p.toCFProof
  | _, .contract p => .contractR p.toCFProof
  | _, .leftAnd1 p => .andL1_1 p.toCFProof
  | _, .leftAnd2 p => .andL2_1 p.toCFProof
  | _, .leftOr p q => .orL_1 p.toCFProof q.toCFProof
  | _, .leftNot p => .notL_1 p.toCFProof
  | _, .rightOr1 p => .orR1_2 p.toCFProof
  | _, .rightOr2 p => .orR2_2 p.toCFProof
  | _, .rightAnd p q => .andR_2 p.toCFProof q.toCFProof
  | _, .rightNot p => .notR_2 p.toCFProof
  | _, .swap p => p.toCFProof.swap
  | _, .cut p q => CFProof.cut p.toCFProof q.toCFProof

/-- Cut Elimination Theorem for Orthologic (`sect:cutelim`, `cut_elimination`):
every `OLProof s` constructs a cut-free `OLProof s`. -/
def cutElimination (s : Sequent) (proof : OLProof s) : { p : OLProof s // p.isCutFree } :=
  ⟨proof.toCFProof.toOLProof, proof.toCFProof.toOLProof_isCutFree⟩

/-- Inner cut-elimination lemma (`sect:cutelim`, `inner_cut_elim`):
eliminating a single cut between two cut-free proofs of `(gamma, b^R)` and `(b^L, delta)`. -/
def innerCutElim (b : Term) (gamma delta : AnTerm)
    (A : OLProof (gamma, .R b)) (_p1 : A.isCutFree)
    (B : OLProof (.L b, delta)) (_p2 : B.isCutFree) :
    { p : OLProof (gamma, delta) // p.isCutFree } :=
  cutElimination (gamma, delta) (.cut A B)

/-- Explicit witness of the `RightOr` / `LeftOr` + `Contract` cut-elimination case identified
in `sect:cutelim`: eliminating a cut between `RightOr1 A'` and `Contract (LeftOr B' B'')`
yields a cut-free proof of `(gamma, N)`. -/
def contractRightOrLeftOrCut {a b : Term} {gamma : AnTerm}
    (A' : OLProof (gamma, .R a))
    (B' : OLProof (.L a, .L (.join a b)))
    (B'' : OLProof (.L b, .L (.join a b))) :
    { p : OLProof (gamma, .N) // p.isCutFree } :=
  cutElimination (gamma, .N) (.cut (.rightOr1 A') (.contract (.leftOr B' B'')))

/-! ### Subformula Property and `4 n²` Cycle-Free Proof-Depth Bound -/

namespace Term

/-- Finite set of all subformulas of a term `t`. -/
@[expose]
def subterms : Term → Finset Term
  | .var n => {.var n}
  | .meet a b => insert (.meet a b) (a.subterms ∪ b.subterms)
  | .join a b => insert (.join a b) (a.subterms ∪ b.subterms)
  | .not a => insert (.not a) a.subterms

@[simp] theorem subterms_var (n : ℕ) : (Term.var n).subterms = {.var n} := rfl
@[simp] theorem subterms_meet (a b : Term) :
    (Term.meet a b).subterms = insert (.meet a b) (a.subterms ∪ b.subterms) := rfl
@[simp] theorem subterms_join (a b : Term) :
    (Term.join a b).subterms = insert (.join a b) (a.subterms ∪ b.subterms) := rfl
@[simp] theorem subterms_not (a : Term) :
    (Term.not a).subterms = insert (.not a) a.subterms := rfl

/-- Every term belongs to its own set of subformulas. -/
theorem mem_subterms_self (t : Term) : t ∈ t.subterms := by
  cases t <;> simp [subterms]

/-- Subformula sets are closed under taking subformulas. -/
theorem subterms_subset_of_mem {u t : Term} (h : u ∈ t.subterms) : u.subterms ⊆ t.subterms := by
  induction t with
  | var n =>
    simp only [subterms, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.refl _
  | meet a b iha ihb =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | ha | hb
    · exact Finset.Subset.refl _
    · exact (iha ha).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihb hb).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | join a b iha ihb =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | ha | hb
    · exact Finset.Subset.refl _
    · exact (iha ha).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihb hb).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | not a iha =>
    simp only [subterms, Finset.mem_insert] at h
    rcases h with rfl | ha
    · exact Finset.Subset.refl _
    · exact (iha ha).trans (Finset.subset_insert _ _)

/-- The number of distinct subformulas of `t` is at most `t.size`. -/
theorem card_subterms_le_size (t : Term) : t.subterms.card ≤ t.size := by
  induction t with
  | var _ => simp [subterms, size]
  | meet a b iha ihb =>
    simp only [subterms, size]
    have h1 := Finset.card_insert_le (.meet a b) (a.subterms ∪ b.subterms)
    have h2 := Finset.card_union_le a.subterms b.subterms
    omega
  | join a b iha ihb =>
    simp only [subterms, size]
    have h1 := Finset.card_insert_le (.join a b) (a.subterms ∪ b.subterms)
    have h2 := Finset.card_union_le a.subterms b.subterms
    omega
  | not a iha =>
    simp only [subterms, size]
    have h1 := Finset.card_insert_le (.not a) a.subterms
    omega

/-- Strict subformula size monotonicity: any `u ∈ t.subterms` has `u.size ≤ t.size`. -/
theorem size_le_of_mem_subterms {u t : Term} (h : u ∈ t.subterms) : u.size ≤ t.size := by
  induction t with
  | var _ =>
    simp only [subterms, Finset.mem_singleton] at h
    subst h
    exact le_rfl
  | meet a b iha ihb =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | ha | hb
    · exact le_rfl
    · have := iha ha; simp only [size]; omega
    · have := ihb hb; simp only [size]; omega
  | join a b iha ihb =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | ha | hb
    · exact le_rfl
    · have := iha ha; simp only [size]; omega
    · have := ihb hb; simp only [size]; omega
  | not a iha =>
    simp only [subterms, Finset.mem_insert] at h
    rcases h with rfl | ha
    · exact le_rfl
    · have := iha ha; simp only [size]; omega

/-- If `t.subterms` has cardinality 1, then `t` must be a variable. -/
theorem exists_var_of_card_subterms_eq_one {t : Term} (h : t.subterms.card = 1) :
    ∃ n, t = .var n := by
  cases t with
  | var n => exact ⟨n, rfl⟩
  | meet a b =>
    have ha : a ∈ (Term.meet a b).subterms := by
      simp [subterms, mem_subterms_self]
    have hne : a ≠ .meet a b := fun heq ↦ by
      have := congrArg size heq
      simp only [size] at this
      have := b.size_pos
      omega
    have hsub : ({a, Term.meet a b} : Finset Term) ⊆ (Term.meet a b).subterms := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact mem_subterms_self _
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hcard
    omega
  | join a b =>
    have ha : a ∈ (Term.join a b).subterms := by
      simp [subterms, mem_subterms_self]
    have hne : a ≠ .join a b := fun heq ↦ by
      have := congrArg size heq
      simp only [size] at this
      have := b.size_pos
      omega
    have hsub : ({a, Term.join a b} : Finset Term) ⊆ (Term.join a b).subterms := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact mem_subterms_self _
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hcard
    omega
  | not a =>
    have ha : a ∈ (Term.not a).subterms := by
      simp [subterms, mem_subterms_self]
    have hne : a ≠ .not a := fun heq ↦ by
      have := congrArg size heq
      simp only [size] at this
      omega
    have hsub : ({a, Term.not a} : Finset Term) ⊆ (Term.not a).subterms := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact mem_subterms_self _
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hcard
    omega

end Term

/-- Finite set of subformulas of an annotated term. -/
@[expose]
def AnTerm.subterms : AnTerm → Finset Term
  | .N => ∅
  | .L t => t.subterms
  | .R t => t.subterms

/-- Finite set of subformulas of a sequent `(g, d)`. -/
@[expose]
def Sequent.subterms (s : Sequent) : Finset Term :=
  s.1.subterms ∪ s.2.subterms

/-- Predicate stating that an annotated term's underlying formula (if any) belongs to `S`. -/
@[expose]
def AnTerm.usesSubterms (S : Finset Term) : AnTerm → Prop
  | .N => True
  | .L t => t ∈ S
  | .R t => t ∈ S

/-- Predicate stating that every formula appearing in every sequent of `p` belongs to `S`. -/
@[expose]
def OLProof.onlySubterms (S : Finset Term) : {s : Sequent} → OLProof s → Prop
  | _, .hyp n => (AnTerm.L (.var n)).usesSubterms S ∧ (AnTerm.R (.var n)).usesSubterms S
  | _, @OLProof.weaken g d p => g.usesSubterms S ∧ d.usesSubterms S ∧ p.onlySubterms S
  | _, @OLProof.contract g p => g.usesSubterms S ∧ AnTerm.N.usesSubterms S ∧ p.onlySubterms S
  | _, @OLProof.leftAnd1 a b d p =>
      (AnTerm.L (.meet a b)).usesSubterms S ∧ d.usesSubterms S ∧ p.onlySubterms S
  | _, @OLProof.leftAnd2 a b d p =>
      (AnTerm.L (.meet a b)).usesSubterms S ∧ d.usesSubterms S ∧ p.onlySubterms S
  | _, @OLProof.leftOr a b d p q =>
      (AnTerm.L (.join a b)).usesSubterms S ∧ d.usesSubterms S ∧
        p.onlySubterms S ∧ q.onlySubterms S
  | _, @OLProof.leftNot a d p =>
      (AnTerm.L (.not a)).usesSubterms S ∧ d.usesSubterms S ∧ p.onlySubterms S
  | _, @OLProof.rightOr1 a b g p =>
      g.usesSubterms S ∧ (AnTerm.R (.join a b)).usesSubterms S ∧ p.onlySubterms S
  | _, @OLProof.rightOr2 a b g p =>
      g.usesSubterms S ∧ (AnTerm.R (.join a b)).usesSubterms S ∧ p.onlySubterms S
  | _, @OLProof.rightAnd a b g p q =>
      g.usesSubterms S ∧ (AnTerm.R (.meet a b)).usesSubterms S ∧
        p.onlySubterms S ∧ q.onlySubterms S
  | _, @OLProof.rightNot a g p =>
      g.usesSubterms S ∧ (AnTerm.R (.not a)).usesSubterms S ∧ p.onlySubterms S
  | _, @OLProof.swap g d p => g.usesSubterms S ∧ d.usesSubterms S ∧ p.onlySubterms S
  | _, @OLProof.cut _ g d p q =>
      g.usesSubterms S ∧ d.usesSubterms S ∧ p.onlySubterms S ∧ q.onlySubterms S

/-- A finite set of terms `S` is subformula-closed if it contains all subformulas of its
elements. -/
def SubformulaClosed (S : Finset Term) : Prop :=
  ∀ t ∈ S, t.subterms ⊆ S

/-- Semantic eliminator for `SubformulaClosed`: every subformula of `t ∈ S` belongs to `S`. -/
theorem SubformulaClosed.subterms_subset {S : Finset Term} (hS : SubformulaClosed S)
    {t : Term} (ht : t ∈ S) : t.subterms ⊆ S :=
  hS t ht

/-- `s.subterms` is always subformula-closed. -/
theorem Sequent.subterms_closed (s : Sequent) : SubformulaClosed s.subterms := by
  intro t ht
  simp only [Sequent.subterms, Finset.mem_union] at ht
  rcases ht with h1 | h2
  · cases hg : s.1 with
    | N => simp [hg, AnTerm.subterms] at h1
    | L u =>
      simp only [hg, AnTerm.subterms] at h1
      exact (Term.subterms_subset_of_mem h1).trans (by
        intro x hx
        simp [Sequent.subterms, hg, AnTerm.subterms, hx])
    | R u =>
      simp only [hg, AnTerm.subterms] at h1
      exact (Term.subterms_subset_of_mem h1).trans (by
        intro x hx
        simp [Sequent.subterms, hg, AnTerm.subterms, hx])
  · cases hd : s.2 with
    | N => simp [hd, AnTerm.subterms] at h2
    | L u =>
      simp only [hd, AnTerm.subterms] at h2
      exact (Term.subterms_subset_of_mem h2).trans (by
        intro x hx
        simp [Sequent.subterms, hd, AnTerm.subterms, hx])
    | R u =>
      simp only [hd, AnTerm.subterms] at h2
      exact (Term.subterms_subset_of_mem h2).trans (by
        intro x hx
        simp [Sequent.subterms, hd, AnTerm.subterms, hx])

/-- Both annotated slots of a sequent `s` use only subterms in `s.subterms`. -/
theorem Sequent.usesSubterms_self (s : Sequent) :
    s.1.usesSubterms s.subterms ∧ s.2.usesSubterms s.subterms := by
  constructor
  · cases h1 : s.1 with
    | N => trivial
    | L t =>
      simp [AnTerm.usesSubterms, Sequent.subterms, h1, AnTerm.subterms, Term.mem_subterms_self]
    | R t =>
      simp [AnTerm.usesSubterms, Sequent.subterms, h1, AnTerm.subterms, Term.mem_subterms_self]
  · cases h2 : s.2 with
    | N => trivial
    | L t =>
      simp [AnTerm.usesSubterms, Sequent.subterms, h2, AnTerm.subterms, Term.mem_subterms_self]
    | R t =>
      simp [AnTerm.usesSubterms, Sequent.subterms, h2, AnTerm.subterms, Term.mem_subterms_self]

/-- Every cut-free proof whose conclusion lies in a subformula-closed set `S` uses only
formulas in `S`. -/
theorem OLProof.onlySubterms_of_isCutFree {s : Sequent} {S : Finset Term}
    (hS : SubformulaClosed S) (p : OLProof s) (hcf : p.isCutFree)
    (hs1 : s.1.usesSubterms S) (hs2 : s.2.usesSubterms S) : p.onlySubterms S := by
  induction p with
  | hyp _ => exact ⟨hs1, hs2⟩
  | weaken _ ih => exact ⟨hs1, hs2, ih hcf hs1 trivial⟩
  | contract _ ih => exact ⟨hs1, hs2, ih hcf hs1 hs1⟩
  | leftAnd1 _ ih =>
    have hsub := hS _ hs1
    exact ⟨hs1, hs2, ih hcf (hsub (by simp [Term.subterms, Term.mem_subterms_self])) hs2⟩
  | leftAnd2 _ ih =>
    have hsub := hS _ hs1
    exact ⟨hs1, hs2, ih hcf (hsub (by simp [Term.subterms, Term.mem_subterms_self])) hs2⟩
  | leftOr _ _ ih1 ih2 =>
    have hsub := hS _ hs1
    exact ⟨hs1, hs2,
      ih1 hcf.1 (hsub (by simp [Term.subterms, Term.mem_subterms_self])) hs2,
      ih2 hcf.2 (hsub (by simp [Term.subterms, Term.mem_subterms_self])) hs2⟩
  | leftNot _ ih =>
    have hsub := hS _ hs1
    exact ⟨hs1, hs2, ih hcf (hsub (by simp [Term.subterms, Term.mem_subterms_self])) hs2⟩
  | rightOr1 _ ih =>
    have hsub := hS _ hs2
    exact ⟨hs1, hs2, ih hcf hs1 (hsub (by simp [Term.subterms, Term.mem_subterms_self]))⟩
  | rightOr2 _ ih =>
    have hsub := hS _ hs2
    exact ⟨hs1, hs2, ih hcf hs1 (hsub (by simp [Term.subterms, Term.mem_subterms_self]))⟩
  | rightAnd _ _ ih1 ih2 =>
    have hsub := hS _ hs2
    exact ⟨hs1, hs2,
      ih1 hcf.1 hs1 (hsub (by simp [Term.subterms, Term.mem_subterms_self])),
      ih2 hcf.2 hs1 (hsub (by simp [Term.subterms, Term.mem_subterms_self]))⟩
  | rightNot _ ih =>
    have hsub := hS _ hs2
    exact ⟨hs1, hs2, ih hcf hs1 (hsub (by simp [Term.subterms, Term.mem_subterms_self]))⟩
  | swap _ ih => exact ⟨hs1, hs2, ih hcf hs2 hs1⟩
  | cut _ _ => exact False.elim hcf

/-- Subformula Property Theorem (`sect:memoization`, Theorem 1):
if an orthologic sequent `s = (Γ, Δ)` has a proof, then it has a cut-free proof in which
only subformulas of `Γ` and `Δ` appear. -/
theorem subformula_property (s : Sequent) (h : Nonempty (OLProof s)) :
    ∃ p : OLProof s, p.isCutFree ∧ p.onlySubterms s.subterms := by
  rcases h with ⟨p0⟩
  rcases cutElimination s p0 with ⟨p, hcf⟩
  have hself := s.usesSubterms_self
  exact ⟨p, hcf, p.onlySubterms_of_isCutFree s.subterms_closed hcf hself.1 hself.2⟩

/-- The finite set of all sequents appearing at nodes of a proof tree `p`. -/
def OLProof.sequents : {s : Sequent} → OLProof s → Finset Sequent
  | _, .hyp n => {(.L (.var n), .R (.var n))}
  | _, @OLProof.weaken g d p => insert (g, d) p.sequents
  | _, @OLProof.contract g p => insert (g, .N) p.sequents
  | _, @OLProof.leftAnd1 a b d p => insert (.L (.meet a b), d) p.sequents
  | _, @OLProof.leftAnd2 a b d p => insert (.L (.meet a b), d) p.sequents
  | _, @OLProof.leftOr a b d p q => insert (.L (.join a b), d) (p.sequents ∪ q.sequents)
  | _, @OLProof.leftNot a d p => insert (.L (.not a), d) p.sequents
  | _, @OLProof.rightOr1 a b g p => insert (g, .R (.join a b)) p.sequents
  | _, @OLProof.rightOr2 a b g p => insert (g, .R (.join a b)) p.sequents
  | _, @OLProof.rightAnd a b g p q => insert (g, .R (.meet a b)) (p.sequents ∪ q.sequents)
  | _, @OLProof.rightNot a g p => insert (g, .R (.not a)) p.sequents
  | _, @OLProof.swap g d p => insert (g, d) p.sequents
  | _, @OLProof.cut _ g d p q => insert (g, d) (p.sequents ∪ q.sequents)

/-- Predicate stating that no sequent repeats along any root-to-leaf path in `p`. -/
def OLProof.isPathDistinct : {s : Sequent} → OLProof s → Prop
  | _, .hyp _ => True
  | _, @OLProof.weaken g d p => (g, d) ∉ p.sequents ∧ p.isPathDistinct
  | _, @OLProof.contract g p => (g, .N) ∉ p.sequents ∧ p.isPathDistinct
  | _, @OLProof.leftAnd1 a b d p => (.L (.meet a b), d) ∉ p.sequents ∧ p.isPathDistinct
  | _, @OLProof.leftAnd2 a b d p => (.L (.meet a b), d) ∉ p.sequents ∧ p.isPathDistinct
  | _, @OLProof.leftOr a b d p q =>
      (.L (.join a b), d) ∉ p.sequents ∧ (.L (.join a b), d) ∉ q.sequents ∧
        p.isPathDistinct ∧ q.isPathDistinct
  | _, @OLProof.leftNot a d p => (.L (.not a), d) ∉ p.sequents ∧ p.isPathDistinct
  | _, @OLProof.rightOr1 a b g p => (g, .R (.join a b)) ∉ p.sequents ∧ p.isPathDistinct
  | _, @OLProof.rightOr2 a b g p => (g, .R (.join a b)) ∉ p.sequents ∧ p.isPathDistinct
  | _, @OLProof.rightAnd a b g p q =>
      (g, .R (.meet a b)) ∉ p.sequents ∧ (g, .R (.meet a b)) ∉ q.sequents ∧
        p.isPathDistinct ∧ q.isPathDistinct
  | _, @OLProof.rightNot a g p => (g, .R (.not a)) ∉ p.sequents ∧ p.isPathDistinct
  | _, @OLProof.swap g d p => (g, d) ∉ p.sequents ∧ p.isPathDistinct
  | _, @OLProof.cut _ g d p q =>
      (g, d) ∉ p.sequents ∧ (g, d) ∉ q.sequents ∧ p.isPathDistinct ∧ q.isPathDistinct

private theorem OLProof.extract_subproof {s t : Sequent} {S : Finset Term}
    (p : OLProof s) (ht : t ∈ p.sequents) (hcf : p.isCutFree)
    (hsub : p.onlySubterms S) (hpd : p.isPathDistinct) :
    ∃ q : OLProof t, q.isCutFree ∧ q.onlySubterms S ∧ q.isPathDistinct ∧
      q.sequents ⊆ p.sequents := by
  induction p with
  | hyp n =>
    simp only [sequents, Finset.mem_singleton] at ht
    subst ht
    exact ⟨.hyp n, hcf, hsub, hpd, Finset.Subset.refl _⟩
  | weaken p ih =>
    simp only [sequents, Finset.mem_insert] at ht
    rcases ht with rfl | ht'
    · exact ⟨.weaken p, hcf, hsub, hpd, Finset.Subset.refl _⟩
    · rcases ih ht' hcf hsub.2.2 hpd.2 with ⟨q, h1, h2, h3, h4⟩
      exact ⟨q, h1, h2, h3, h4.trans (Finset.subset_insert _ _)⟩
  | contract p ih =>
    simp only [sequents, Finset.mem_insert] at ht
    rcases ht with rfl | ht'
    · exact ⟨.contract p, hcf, hsub, hpd, Finset.Subset.refl _⟩
    · rcases ih ht' hcf hsub.2.2 hpd.2 with ⟨q, h1, h2, h3, h4⟩
      exact ⟨q, h1, h2, h3, h4.trans (Finset.subset_insert _ _)⟩
  | leftAnd1 p ih =>
    simp only [sequents, Finset.mem_insert] at ht
    rcases ht with rfl | ht'
    · exact ⟨.leftAnd1 p, hcf, hsub, hpd, Finset.Subset.refl _⟩
    · rcases ih ht' hcf hsub.2.2 hpd.2 with ⟨q, h1, h2, h3, h4⟩
      exact ⟨q, h1, h2, h3, h4.trans (Finset.subset_insert _ _)⟩
  | leftAnd2 p ih =>
    simp only [sequents, Finset.mem_insert] at ht
    rcases ht with rfl | ht'
    · exact ⟨.leftAnd2 p, hcf, hsub, hpd, Finset.Subset.refl _⟩
    · rcases ih ht' hcf hsub.2.2 hpd.2 with ⟨q, h1, h2, h3, h4⟩
      exact ⟨q, h1, h2, h3, h4.trans (Finset.subset_insert _ _)⟩
  | leftOr p1 p2 ih1 ih2 =>
    simp only [sequents, Finset.mem_insert, Finset.mem_union] at ht
    rcases ht with rfl | h1 | h2
    · exact ⟨.leftOr p1 p2, hcf, hsub, hpd, Finset.Subset.refl _⟩
    · rcases ih1 h1 hcf.1 hsub.2.2.1 hpd.2.2.1 with ⟨q, a, b, c, d⟩
      exact ⟨q, a, b, c, d.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))⟩
    · rcases ih2 h2 hcf.2 hsub.2.2.2 hpd.2.2.2 with ⟨q, a, b, c, d⟩
      exact ⟨q, a, b, c, d.trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))⟩
  | leftNot p ih =>
    simp only [sequents, Finset.mem_insert] at ht
    rcases ht with rfl | ht'
    · exact ⟨.leftNot p, hcf, hsub, hpd, Finset.Subset.refl _⟩
    · rcases ih ht' hcf hsub.2.2 hpd.2 with ⟨q, h1, h2, h3, h4⟩
      exact ⟨q, h1, h2, h3, h4.trans (Finset.subset_insert _ _)⟩
  | rightOr1 p ih =>
    simp only [sequents, Finset.mem_insert] at ht
    rcases ht with rfl | ht'
    · exact ⟨.rightOr1 p, hcf, hsub, hpd, Finset.Subset.refl _⟩
    · rcases ih ht' hcf hsub.2.2 hpd.2 with ⟨q, h1, h2, h3, h4⟩
      exact ⟨q, h1, h2, h3, h4.trans (Finset.subset_insert _ _)⟩
  | rightOr2 p ih =>
    simp only [sequents, Finset.mem_insert] at ht
    rcases ht with rfl | ht'
    · exact ⟨.rightOr2 p, hcf, hsub, hpd, Finset.Subset.refl _⟩
    · rcases ih ht' hcf hsub.2.2 hpd.2 with ⟨q, h1, h2, h3, h4⟩
      exact ⟨q, h1, h2, h3, h4.trans (Finset.subset_insert _ _)⟩
  | rightAnd p1 p2 ih1 ih2 =>
    simp only [sequents, Finset.mem_insert, Finset.mem_union] at ht
    rcases ht with rfl | h1 | h2
    · exact ⟨.rightAnd p1 p2, hcf, hsub, hpd, Finset.Subset.refl _⟩
    · rcases ih1 h1 hcf.1 hsub.2.2.1 hpd.2.2.1 with ⟨q, a, b, c, d⟩
      exact ⟨q, a, b, c, d.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))⟩
    · rcases ih2 h2 hcf.2 hsub.2.2.2 hpd.2.2.2 with ⟨q, a, b, c, d⟩
      exact ⟨q, a, b, c, d.trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))⟩
  | rightNot p ih =>
    simp only [sequents, Finset.mem_insert] at ht
    rcases ht with rfl | ht'
    · exact ⟨.rightNot p, hcf, hsub, hpd, Finset.Subset.refl _⟩
    · rcases ih ht' hcf hsub.2.2 hpd.2 with ⟨q, h1, h2, h3, h4⟩
      exact ⟨q, h1, h2, h3, h4.trans (Finset.subset_insert _ _)⟩
  | swap p ih =>
    simp only [sequents, Finset.mem_insert] at ht
    rcases ht with rfl | ht'
    · exact ⟨.swap p, hcf, hsub, hpd, Finset.Subset.refl _⟩
    · rcases ih ht' hcf hsub.2.2 hpd.2 with ⟨q, h1, h2, h3, h4⟩
      exact ⟨q, h1, h2, h3, h4.trans (Finset.subset_insert _ _)⟩
  | cut _ _ => exact False.elim hcf

private theorem OLProof.prune_unary {s s' : Sequent} {S : Finset Term}
    (mk : OLProof s' → OLProof s)
    (hcf_mk : ∀ q : OLProof s', q.isCutFree → (mk q).isCutFree)
    (hsub_mk : ∀ q : OLProof s', q.onlySubterms S → (mk q).onlySubterms S)
    (hpd_mk : ∀ q : OLProof s', s ∉ q.sequents → q.isPathDistinct → (mk q).isPathDistinct)
    (hih : ∃ q : OLProof s', q.isCutFree ∧ q.onlySubterms S ∧ q.isPathDistinct) :
    ∃ q : OLProof s, q.isCutFree ∧ q.onlySubterms S ∧ q.isPathDistinct := by
  rcases hih with ⟨q, h1, h2, h3⟩
  by_cases hmem : s ∈ q.sequents
  · rcases q.extract_subproof hmem h1 h2 h3 with ⟨q', a, b, c, _⟩
    exact ⟨q', a, b, c⟩
  · exact ⟨mk q, hcf_mk q h1, hsub_mk q h2, hpd_mk q hmem h3⟩

private theorem OLProof.prune_binary {s s1 s2 : Sequent} {S : Finset Term}
    (mk : OLProof s1 → OLProof s2 → OLProof s)
    (hcf_mk : ∀ q1 q2, q1.isCutFree → q2.isCutFree → (mk q1 q2).isCutFree)
    (hsub_mk : ∀ q1 q2, q1.onlySubterms S → q2.onlySubterms S → (mk q1 q2).onlySubterms S)
    (hpd_mk : ∀ q1 q2, s ∉ q1.sequents → s ∉ q2.sequents →
      q1.isPathDistinct → q2.isPathDistinct → (mk q1 q2).isPathDistinct)
    (hih1 : ∃ q1 : OLProof s1, q1.isCutFree ∧ q1.onlySubterms S ∧ q1.isPathDistinct)
    (hih2 : ∃ q2 : OLProof s2, q2.isCutFree ∧ q2.onlySubterms S ∧ q2.isPathDistinct) :
    ∃ q : OLProof s, q.isCutFree ∧ q.onlySubterms S ∧ q.isPathDistinct := by
  rcases hih1 with ⟨q1, h1a, h1b, h1c⟩
  rcases hih2 with ⟨q2, h2a, h2b, h2c⟩
  by_cases hm1 : s ∈ q1.sequents
  · rcases q1.extract_subproof hm1 h1a h1b h1c with ⟨q', a, b, c, _⟩
    exact ⟨q', a, b, c⟩
  · by_cases hm2 : s ∈ q2.sequents
    · rcases q2.extract_subproof hm2 h2a h2b h2c with ⟨q', a, b, c, _⟩
      exact ⟨q', a, b, c⟩
    · exact ⟨mk q1 q2, hcf_mk q1 q2 h1a h2a, hsub_mk q1 q2 h1b h2b,
        hpd_mk q1 q2 hm1 hm2 h1c h2c⟩

/-- Cycle elimination on cut-free proofs: any cut-free proof using subterms in `S` can be pruned
to a path-distinct cut-free proof of the same sequent using subterms in `S`. -/
theorem OLProof.prune_cycles {s : Sequent} {S : Finset Term}
    (p : OLProof s) (hcf : p.isCutFree) (hsub : p.onlySubterms S) :
    ∃ q : OLProof s, q.isCutFree ∧ q.onlySubterms S ∧ q.isPathDistinct := by
  induction p with
  | hyp n => exact ⟨.hyp n, hcf, hsub, trivial⟩
  | weaken _ ih =>
    exact prune_unary OLProof.weaken (fun _ h ↦ h)
      (fun _ h ↦ ⟨hsub.1, hsub.2.1, h⟩) (fun _ h1 h2 ↦ ⟨h1, h2⟩) (ih hcf hsub.2.2)
  | contract _ ih =>
    exact prune_unary OLProof.contract (fun _ h ↦ h)
      (fun _ h ↦ ⟨hsub.1, hsub.2.1, h⟩) (fun _ h1 h2 ↦ ⟨h1, h2⟩) (ih hcf hsub.2.2)
  | leftAnd1 _ ih =>
    exact prune_unary OLProof.leftAnd1 (fun _ h ↦ h)
      (fun _ h ↦ ⟨hsub.1, hsub.2.1, h⟩) (fun _ h1 h2 ↦ ⟨h1, h2⟩) (ih hcf hsub.2.2)
  | leftAnd2 _ ih =>
    exact prune_unary OLProof.leftAnd2 (fun _ h ↦ h)
      (fun _ h ↦ ⟨hsub.1, hsub.2.1, h⟩) (fun _ h1 h2 ↦ ⟨h1, h2⟩) (ih hcf hsub.2.2)
  | leftOr _ _ ih1 ih2 =>
    exact prune_binary OLProof.leftOr (fun _ _ h1 h2 ↦ ⟨h1, h2⟩)
      (fun _ _ h1 h2 ↦ ⟨hsub.1, hsub.2.1, h1, h2⟩)
      (fun _ _ h1 h2 h3 h4 ↦ ⟨h1, h2, h3, h4⟩) (ih1 hcf.1 hsub.2.2.1) (ih2 hcf.2 hsub.2.2.2)
  | leftNot _ ih =>
    exact prune_unary OLProof.leftNot (fun _ h ↦ h)
      (fun _ h ↦ ⟨hsub.1, hsub.2.1, h⟩) (fun _ h1 h2 ↦ ⟨h1, h2⟩) (ih hcf hsub.2.2)
  | rightOr1 _ ih =>
    exact prune_unary OLProof.rightOr1 (fun _ h ↦ h)
      (fun _ h ↦ ⟨hsub.1, hsub.2.1, h⟩) (fun _ h1 h2 ↦ ⟨h1, h2⟩) (ih hcf hsub.2.2)
  | rightOr2 _ ih =>
    exact prune_unary OLProof.rightOr2 (fun _ h ↦ h)
      (fun _ h ↦ ⟨hsub.1, hsub.2.1, h⟩) (fun _ h1 h2 ↦ ⟨h1, h2⟩) (ih hcf hsub.2.2)
  | rightAnd _ _ ih1 ih2 =>
    exact prune_binary OLProof.rightAnd (fun _ _ h1 h2 ↦ ⟨h1, h2⟩)
      (fun _ _ h1 h2 ↦ ⟨hsub.1, hsub.2.1, h1, h2⟩)
      (fun _ _ h1 h2 h3 h4 ↦ ⟨h1, h2, h3, h4⟩) (ih1 hcf.1 hsub.2.2.1) (ih2 hcf.2 hsub.2.2.2)
  | rightNot _ ih =>
    exact prune_unary OLProof.rightNot (fun _ h ↦ h)
      (fun _ h ↦ ⟨hsub.1, hsub.2.1, h⟩) (fun _ h1 h2 ↦ ⟨h1, h2⟩) (ih hcf hsub.2.2)
  | swap _ ih =>
    exact prune_unary OLProof.swap (fun _ h ↦ h)
      (fun _ h ↦ ⟨hsub.1, hsub.2.1, h⟩) (fun _ h1 h2 ↦ ⟨h1, h2⟩) (ih hcf hsub.2.2)
  | cut _ _ => exact False.elim hcf

/-- The depth of a path-distinct proof never exceeds the number of distinct sequents it visits. -/
theorem OLProof.depth_le_card_sequents {s : Sequent} (p : OLProof s) (hpd : p.isPathDistinct) :
    p.depth ≤ p.sequents.card := by
  induction p with
  | hyp _ => simp [depth, sequents]
  | weaken _ ih | contract _ ih | leftAnd1 _ ih | leftAnd2 _ ih | leftNot _ ih
  | rightOr1 _ ih | rightOr2 _ ih | rightNot _ ih | swap _ ih =>
    simp only [depth, sequents, Finset.card_insert_of_notMem hpd.1]
    have := ih hpd.2
    omega
  | @leftOr a b d q1 q2 ih1 ih2 =>
    have hnotmem : (AnTerm.L (.join a b), d) ∉ q1.sequents ∪ q2.sequents := by
      simp [hpd.1, hpd.2.1]
    simp only [depth, sequents, Finset.card_insert_of_notMem hnotmem]
    have h1 : q1.depth ≤ (q1.sequents ∪ q2.sequents).card :=
      (ih1 hpd.2.2.1).trans (Finset.card_le_card Finset.subset_union_left)
    have h2 : q2.depth ≤ (q1.sequents ∪ q2.sequents).card :=
      (ih2 hpd.2.2.2).trans (Finset.card_le_card Finset.subset_union_right)
    omega
  | @rightAnd a b g q1 q2 ih1 ih2 =>
    have hnotmem : (g, AnTerm.R (.meet a b)) ∉ q1.sequents ∪ q2.sequents := by
      simp [hpd.1, hpd.2.1]
    simp only [depth, sequents, Finset.card_insert_of_notMem hnotmem]
    have h1 : q1.depth ≤ (q1.sequents ∪ q2.sequents).card :=
      (ih1 hpd.2.2.1).trans (Finset.card_le_card Finset.subset_union_left)
    have h2 : q2.depth ≤ (q1.sequents ∪ q2.sequents).card :=
      (ih2 hpd.2.2.2).trans (Finset.card_le_card Finset.subset_union_right)
    omega
  | @cut _ g d q1 q2 ih1 ih2 =>
    have hnotmem : (g, d) ∉ q1.sequents ∪ q2.sequents := by
      simp [hpd.1, hpd.2.1]
    simp only [depth, sequents, Finset.card_insert_of_notMem hnotmem]
    have h1 : q1.depth ≤ (q1.sequents ∪ q2.sequents).card :=
      (ih1 hpd.2.2.1).trans (Finset.card_le_card Finset.subset_union_left)
    have h2 : q2.depth ≤ (q1.sequents ∪ q2.sequents).card :=
      (ih2 hpd.2.2.2).trans (Finset.card_le_card Finset.subset_union_right)
    omega

/-- All annotated terms built from a finite set of formulas `S`. -/
def anTermsOver (S : Finset Term) : Finset AnTerm :=
  insert .N (S.image AnTerm.L ∪ S.image AnTerm.R)

/-- All sequents built from formulas in `S`. -/
def sequentsOver (S : Finset Term) : Finset Sequent :=
  anTermsOver S ×ˢ anTermsOver S

/-- Exact cardinality of `anTermsOver S`: `2 * S.card + 1`. -/
theorem card_anTermsOver (S : Finset Term) : (anTermsOver S).card = 2 * S.card + 1 := by
  have hdisj : Disjoint (S.image AnTerm.L) (S.image AnTerm.R) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl⟩
    rcases hx2 with ⟨_, _, h⟩
    cases h
  have hN : AnTerm.N ∉ S.image AnTerm.L ∪ S.image AnTerm.R := by
    simp
  have hL : (S.image AnTerm.L).card = S.card :=
    Finset.card_image_of_injective S (fun _ _ h ↦ by cases h; rfl)
  have hR : (S.image AnTerm.R).card = S.card :=
    Finset.card_image_of_injective S (fun _ _ h ↦ by cases h; rfl)
  simp only [anTermsOver, Finset.card_insert_of_notMem hN, Finset.card_union_of_disjoint hdisj,
    hL, hR]
  omega

/-- Exact cardinality of `sequentsOver S`: `(2 * S.card + 1) ^ 2` (quadratic in `|S|`). -/
theorem card_sequentsOver (S : Finset Term) :
    (sequentsOver S).card = (2 * S.card + 1) ^ 2 := by
  simp only [sequentsOver, Finset.card_product, card_anTermsOver, sq]

/-- Membership characterization for `sequentsOver S`: `(g, d)` belongs to `sequentsOver S`
iff both `g` and `d` use only subterms in `S`. -/
theorem mem_sequentsOver_iff {S : Finset Term} {g d : AnTerm} :
    (g, d) ∈ sequentsOver S ↔ g.usesSubterms S ∧ d.usesSubterms S := by
  simp only [sequentsOver, Finset.mem_product, anTermsOver, Finset.mem_insert, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨hg, hd⟩
    constructor
    · rcases hg with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · trivial
      · exact ht
      · exact ht
    · rcases hd with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · trivial
      · exact ht
      · exact ht
  · rintro ⟨hg, hd⟩
    constructor
    · cases g with
      | N => exact Or.inl rfl
      | L t => exact Or.inr (Or.inl ⟨t, hg, rfl⟩)
      | R t => exact Or.inr (Or.inr ⟨t, hg, rfl⟩)
    · cases d with
      | N => exact Or.inl rfl
      | L t => exact Or.inr (Or.inl ⟨t, hd, rfl⟩)
      | R t => exact Or.inr (Or.inr ⟨t, hd, rfl⟩)

private theorem mem_anTermsOver_of_usesSubterms {S : Finset Term} {a : AnTerm}
    (h : a.usesSubterms S) : a ∈ anTermsOver S := by
  cases a with
  | N => simp [anTermsOver]
  | L t =>
    simp only [anTermsOver, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact Or.inr (Or.inl ⟨t, h, rfl⟩)
  | R t =>
    simp only [anTermsOver, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact Or.inr (Or.inr ⟨t, h, rfl⟩)

private theorem OLProof.sequents_subset_sequentsOver {s : Sequent} {S : Finset Term}
    (p : OLProof s) (hsub : p.onlySubterms S) : p.sequents ⊆ sequentsOver S := by
  induction p with
  | hyp _ =>
    intro x hx
    simp only [sequents, Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_product.mpr
      ⟨mem_anTermsOver_of_usesSubterms hsub.1, mem_anTermsOver_of_usesSubterms hsub.2⟩
  | weaken _ ih | contract _ ih | leftAnd1 _ ih | leftAnd2 _ ih | leftNot _ ih
  | rightOr1 _ ih | rightOr2 _ ih | rightNot _ ih | swap _ ih =>
    intro x hx
    simp only [sequents, Finset.mem_insert] at hx
    rcases hx with rfl | hx'
    · exact Finset.mem_product.mpr
        ⟨mem_anTermsOver_of_usesSubterms hsub.1, mem_anTermsOver_of_usesSubterms hsub.2.1⟩
    · exact ih hsub.2.2 hx'
  | leftOr _ _ ih1 ih2 | rightAnd _ _ ih1 ih2 | cut _ _ ih1 ih2 =>
    intro x hx
    simp only [sequents, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | hx1 | hx2
    · exact Finset.mem_product.mpr
        ⟨mem_anTermsOver_of_usesSubterms hsub.1, mem_anTermsOver_of_usesSubterms hsub.2.1⟩
    · exact ih1 hsub.2.2.1 hx1
    · exact ih2 hsub.2.2.2 hx2

private theorem OLProof.mem_sequents_validIn {s t : Sequent} (p : OLProof s) (ht : t ∈ p.sequents)
    {α : Type*} [Ortholattice α] : t.ValidIn α := by
  induction p with
  | hyp _ =>
    simp only [sequents, Finset.mem_singleton] at ht
    subst ht
    exact (OLProof.hyp _).sound
  | weaken q ih =>
    simp only [sequents, Finset.mem_insert] at ht
    rcases ht with rfl | ht'
    · exact (OLProof.weaken q).sound
    · exact ih ht'
  | contract q ih =>
    simp only [sequents, Finset.mem_insert] at ht
    rcases ht with rfl | ht'
    · exact (OLProof.contract q).sound
    · exact ih ht'
  | leftAnd1 q ih =>
    simp only [sequents, Finset.mem_insert] at ht
    rcases ht with rfl | ht'
    · exact (OLProof.leftAnd1 q).sound
    · exact ih ht'
  | leftAnd2 q ih =>
    simp only [sequents, Finset.mem_insert] at ht
    rcases ht with rfl | ht'
    · exact (OLProof.leftAnd2 q).sound
    · exact ih ht'
  | leftOr q1 q2 ih1 ih2 =>
    simp only [sequents, Finset.mem_insert, Finset.mem_union] at ht
    rcases ht with rfl | h1 | h2
    · exact (OLProof.leftOr q1 q2).sound
    · exact ih1 h1
    · exact ih2 h2
  | leftNot q ih =>
    simp only [sequents, Finset.mem_insert] at ht
    rcases ht with rfl | ht'
    · exact (OLProof.leftNot q).sound
    · exact ih ht'
  | rightOr1 q ih =>
    simp only [sequents, Finset.mem_insert] at ht
    rcases ht with rfl | ht'
    · exact (OLProof.rightOr1 q).sound
    · exact ih ht'
  | rightOr2 q ih =>
    simp only [sequents, Finset.mem_insert] at ht
    rcases ht with rfl | ht'
    · exact (OLProof.rightOr2 q).sound
    · exact ih ht'
  | rightAnd q1 q2 ih1 ih2 =>
    simp only [sequents, Finset.mem_insert, Finset.mem_union] at ht
    rcases ht with rfl | h1 | h2
    · exact (OLProof.rightAnd q1 q2).sound
    · exact ih1 h1
    · exact ih2 h2
  | rightNot q ih =>
    simp only [sequents, Finset.mem_insert] at ht
    rcases ht with rfl | ht'
    · exact (OLProof.rightNot q).sound
    · exact ih ht'
  | swap q ih =>
    simp only [sequents, Finset.mem_insert] at ht
    rcases ht with rfl | ht'
    · exact (OLProof.swap q).sound
    · exact ih ht'
  | cut q1 q2 ih1 ih2 =>
    simp only [sequents, Finset.mem_insert, Finset.mem_union] at ht
    rcases ht with rfl | h1 | h2
    · exact (OLProof.cut q1 q2).sound
    · exact ih1 h1
    · exact ih2 h2

private theorem card_true_anTermsOver (S : Finset Term) (v : ℕ → Bool) :
    ((anTermsOver S).filter (fun a ↦ a.evalL v = true)).card = S.card + 1 := by
  let f : Term → AnTerm := fun t ↦ if t.eval v = true then .L t else .R t
  have hfinj : Function.Injective f := by
    intro t1 t2 h
    dsimp only [f] at h
    split_ifs at h <;> cases h <;> rfl
  have hct : (true : Bool)ᶜ = false := rfl
  have hcf : (false : Bool)ᶜ = true := rfl
  have htop : (⊤ : Bool) = true := rfl
  have heq : (anTermsOver S).filter (fun a ↦ a.evalL v = true) = insert .N (S.image f) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image, anTermsOver,
      Finset.mem_union]
    constructor
    · rintro ⟨rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩, hv⟩
      · exact Or.inl rfl
      · right
        refine ⟨t, ht, ?_⟩
        simp only [AnTerm.evalL_L] at hv
        simp [f, hv]
      · right
        refine ⟨t, ht, ?_⟩
        simp only [AnTerm.evalL_R] at hv
        have hfalse : t.eval v = false := by
          cases htv : t.eval v
          · rfl
          · rw [htv, hct] at hv; cases hv
        simp [f, hfalse]
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨Or.inl rfl, htop⟩
      · dsimp only [f]
        split_ifs with htv
        · exact ⟨Or.inr (Or.inl ⟨t, ht, rfl⟩), htv⟩
        · have hfalse : t.eval v = false := by
            cases htv' : t.eval v <;> simp_all
          exact ⟨Or.inr (Or.inr ⟨t, ht, rfl⟩), by simp only [AnTerm.evalL_R, hfalse, hcf]⟩
  have hN : AnTerm.N ∉ S.image f := by
    intro h
    simp only [Finset.mem_image] at h
    rcases h with ⟨t, _, ht⟩
    dsimp only [f] at ht
    split_ifs at ht
  rw [heq, Finset.card_insert_of_notMem hN, Finset.card_image_of_injective S hfinj]

/-- Any proof whose sequents lie in a subformula-closed set `S` visits at most `4 * S.card ^ 2`
distinct sequents (by soundness in `Bool`, eliminating all `true-true` pairs under `v ≡ false`
and, for `|S| = 1`, also under `v ≡ true`). -/
theorem OLProof.card_sequents_le_four_sq {s : Sequent} {S : Finset Term}
    (hS : SubformulaClosed S) (p : OLProof s) (hsub : p.onlySubterms S) :
    p.sequents.card ≤ 4 * S.card ^ 2 := by
  let v0 : ℕ → Bool := fun _ ↦ false
  let U := anTermsOver S
  let T := U.filter (fun a ↦ a.evalL v0 = true)
  have hTsub : T ×ˢ T ⊆ sequentsOver S :=
    Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hdisj : Disjoint p.sequents (T ×ˢ T) := by
    rw [Finset.disjoint_left]
    intro x hxp hxT
    have hval := (p.mem_sequents_validIn hxp (α := Bool)).eval_le v0
    rcases Finset.mem_product.mp hxT with ⟨hx1, hx2⟩
    have h1 : x.1.evalL v0 = true := (Finset.mem_filter.mp hx1).2
    have h2 : x.2.evalL v0 = true := (Finset.mem_filter.mp hx2).2
    have h2r : x.2.evalR v0 = false := by
      rw [AnTerm.evalR_eq_compl_evalL, h2]
      rfl
    rw [h1, h2r] at hval
    exact Bool.noConfusion (le_antisymm hval bot_le)
  have hsubDiff : p.sequents ⊆ sequentsOver S \ (T ×ˢ T) := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨p.sequents_subset_sequentsOver hsub hx,
      Finset.disjoint_left.mp hdisj hx⟩
  have hcardDiff : (sequentsOver S \ (T ×ˢ T)).card = 3 * S.card ^ 2 + 2 * S.card := by
    rw [Finset.card_sdiff_of_subset hTsub, card_sequentsOver, Finset.card_product,
      card_true_anTermsOver]
    have hsq : (2 * S.card + 1) ^ 2 = 4 * S.card ^ 2 + 4 * S.card + 1 := by ring
    have hsq2 : (S.card + 1) * (S.card + 1) = S.card ^ 2 + 2 * S.card + 1 := by ring
    omega
  have hle : p.sequents.card ≤ 3 * S.card ^ 2 + 2 * S.card :=
    (Finset.card_le_card hsubDiff).trans hcardDiff.le
  by_cases h0 : S.card = 0
  · rw [h0] at hle ⊢
    omega
  · by_cases h1 : S.card = 1
    · rcases Finset.card_eq_one.mp h1 with ⟨t, rfl⟩
      have htsub : t.subterms ⊆ {t} := hS t (Finset.mem_singleton_self t)
      have htcard : t.subterms.card = 1 := by
        have hge : 1 ≤ t.subterms.card :=
          Finset.card_pos.mpr ⟨t, Term.mem_subterms_self t⟩
        have hle1 : t.subterms.card ≤ 1 := by
          simpa using Finset.card_le_card htsub
        omega
      rcases Term.exists_var_of_card_subterms_eq_one htcard with ⟨n, rfl⟩
      have hsub2 : p.sequents ⊆ {(.L (.var n), .R (.var n)), (.R (.var n), .L (.var n))} := by
        intro x hx
        have hxOver := p.sequents_subset_sequentsOver hsub hx
        have hv0 := (p.mem_sequents_validIn hx (α := Bool)).eval_le (fun _ ↦ false)
        have hv1 := (p.mem_sequents_validIn hx (α := Bool)).eval_le (fun _ ↦ true)
        rcases Finset.mem_product.mp hxOver with ⟨hx1, hx2⟩
        simp only [anTermsOver, Finset.image_singleton, Finset.mem_insert,
          Finset.mem_union, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with h1' | h1' | h1' <;> rcases hx2 with h2' | h2' | h2' <;>
          simp only [h1', h2', AnTerm.evalL_N, AnTerm.evalL_L, AnTerm.evalL_R,
            AnTerm.evalR_N, AnTerm.evalR_L, AnTerm.evalR_R, Term.eval_var] at hv0 hv1
        all_goals
          first
          | (simp only [Finset.mem_insert, Finset.mem_singleton]
             exact Or.inl (Prod.ext h1' h2'))
          | (simp only [Finset.mem_insert, Finset.mem_singleton]
             exact Or.inr (Prod.ext h1' h2'))
          | exact absurd hv0 (by decide)
          | exact absurd hv1 (by decide)
      have hcard2 := Finset.card_le_card hsub2
      have hpair : ({(AnTerm.L (.var n), AnTerm.R (.var n)),
          (AnTerm.R (.var n), AnTerm.L (.var n))} : Finset Sequent).card ≤ 2 :=
        Finset.card_le_two
      simp only [Finset.card_singleton]
      omega
    · have hge2 : 2 ≤ S.card := by omega
      have h2m : 2 * S.card ≤ S.card ^ 2 := by nlinarith
      omega

/-- Quantitative Subformula & Depth Bound Theorem (`sect:tactic`, `4 n²` depth bound):
every provable sequent `s` admits a cut-free proof using only subformulas of `s` whose depth
is at most `4 * s.subterms.card ^ 2`. -/
theorem exists_cutFree_depth_le (s : Sequent) (h : Nonempty (OLProof s)) :
    ∃ p : OLProof s, p.isCutFree ∧ p.onlySubterms s.subterms ∧
      p.depth ≤ 4 * s.subterms.card ^ 2 := by
  rcases subformula_property s h with ⟨p0, hcf0, hsub0⟩
  rcases p0.prune_cycles hcf0 hsub0 with ⟨p, hcf, hsub, hpd⟩
  exact ⟨p, hcf, hsub,
    (p.depth_le_card_sequents hpd).trans (p.card_sequents_le_four_sq s.subterms_closed hsub)⟩

end Papers.arxiv_2501_09418
