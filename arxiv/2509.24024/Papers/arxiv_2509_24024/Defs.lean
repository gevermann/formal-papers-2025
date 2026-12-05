module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Lin, Pablo Barcelo, "The Role of
   Logic and Automata in Understanding Transformers", arXiv:2509.24024,
   https://arxiv.org/abs/2509.24024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Computability.Language
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.Count
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formal Models of Transformers

Core definitions from Section 2 (`main.tex:234-450`, `arXiv:2509.24024`) of Lin and Barcelo,
*The Role of Logic and Automata in Understanding Transformers*:

- Inductive piecewise linear functions (`PiecewiseLinear r s`, `main.tex:295-313`),
- Weight normalizers (`softmax`, `uhaLeft`, `uhaRight`, `aha`, `main.tex:355-399`),
- Bilinear attention layers (`AttentionLayer`, `main.tex:323-353`) and piecewise-linear-score
  attention layers (`PLAttentionLayer`, used for the repaired AHAT masking simulation),
- Strict future masking (`j < i`, `main.tex:409-423`) and arbitrary/finite-image/zero position
  embeddings (`PositionEmbedding`, `noPE`, `HasFiniteImage`, `main.tex:425-441`),
- Transformer stacks, language acceptance (`accepts`, `main.tex:254-273`), and uniform AHAT
  (`IsUniform`, `main.tex:723-735`),
- Parikh images (`parikh`), permutation-invariant languages, and semialgebraic Parikh images
  (`HasSemialgebraicParikh`, via `TauCeti.IsSemialgebraic`, `main.tex:682-690`).

## Formalization conventions
- At `main.tex:306`, the inductive `(Affine)` clause writes `f ∘ g : ℝ^r → ℝ^t` for
  `f : ℝ^r → ℝ^s` and `g : ℝ^s → ℝ^t`; this denotes post-composition `g ∘ f`.
- At `main.tex:439`, the PE list has `n + 2` entries for `n + 1` positions; we index positions
  by `Fin (n + 1)` with `p i (n + 1)` for `i : Fin (n + 1)`.
- For `uha`, we define both the paper's literal leftmost tie-breaking (`uhaLeft`,
  `main.tex:391-394`) and rightmost tie-breaking (`uhaRight`, Yang–Chiang–Angluin 2024).
-/

public section

namespace Papers.arxiv_2509_24024

/-! ### Piecewise linear functions (`main.tex:295-313`) -/

/-- Inductive syntax of piecewise linear functions `ℝ^r → ℝ^s` (`main.tex:298-313`):
identity (`id`), post-composition with an affine map `x ↦ A x + c` (`affine`), and
coordinatewise `ReLU` (`relu`). -/
inductive PiecewiseLinear : ℕ → ℕ → Type
  /-- Identity function `ℝ^r → ℝ^r`. -/
  | id (r : ℕ) : PiecewiseLinear r r
  /-- Post-composition of `f : ℝ^r → ℝ^s` with an affine map `x ↦ A x + c : ℝ^s → ℝ^t`. -/
  | affine {r s t : ℕ} (f : PiecewiseLinear r s)
      (A : Fin t → Fin s → ℝ) (c : Fin t → ℝ) : PiecewiseLinear r t
  /-- Coordinatewise `ReLU` applied to coordinate `i` of `f : ℝ^r → ℝ^s`. -/
  | relu {r s : ℕ} (f : PiecewiseLinear r s) (i : Fin s) : PiecewiseLinear r s

namespace PiecewiseLinear

/-- Semantic evaluation of a piecewise linear function `f : PiecewiseLinear r s` on `Fin r → ℝ`. -/
def eval : {r s : ℕ} → PiecewiseLinear r s → (Fin r → ℝ) → (Fin s → ℝ)
  | _, _, .id _ => fun x => x
  | _, _, .affine f A c => fun x j => (∑ k, A j k * f.eval x k) + c j
  | _, _, .relu f i => fun x => Function.update (f.eval x) i (max 0 (f.eval x i))

@[simp]
theorem eval_id (r : ℕ) (x : Fin r → ℝ) : (PiecewiseLinear.id r).eval x = x := by
  simp [eval]

@[simp]
theorem eval_affine {r s t : ℕ} (f : PiecewiseLinear r s)
    (A : Fin t → Fin s → ℝ) (c : Fin t → ℝ) (x : Fin r → ℝ) (j : Fin t) :
    (f.affine A c).eval x j = (∑ k, A j k * f.eval x k) + c j := by
  simp [eval]

@[simp]
theorem eval_relu {r s : ℕ} (f : PiecewiseLinear r s) (i : Fin s) (x : Fin r → ℝ) :
    (f.relu i).eval x = Function.update (f.eval x) i (max 0 (f.eval x i)) := by
  simp [eval]

/-- Composition of two piecewise linear functions (`g ∘ f`). -/
def comp {r s t : ℕ} (g : PiecewiseLinear s t) (f : PiecewiseLinear r s) :
    PiecewiseLinear r t :=
  match g with
  | .id _ => f
  | .affine g' A c => (g'.comp f).affine A c
  | .relu g' i => (g'.comp f).relu i

@[simp]
theorem eval_comp {r s t : ℕ} (g : PiecewiseLinear s t) (f : PiecewiseLinear r s)
    (x : Fin r → ℝ) : (g.comp f).eval x = g.eval (f.eval x) := by
  induction g with
  | id => simp [comp]
  | affine g' A c ih =>
    funext j
    simp [comp, ih]
  | relu g' i ih =>
    simp [comp, ih]

/-- Single affine map `x ↦ A x + c` as a piecewise linear function. -/
def ofAffine {r s : ℕ} (A : Fin s → Fin r → ℝ) (c : Fin s → ℝ) : PiecewiseLinear r s :=
  (PiecewiseLinear.id r).affine A c

@[simp]
theorem eval_ofAffine {r s : ℕ} (A : Fin s → Fin r → ℝ) (c : Fin s → ℝ)
    (x : Fin r → ℝ) (j : Fin s) :
    (ofAffine A c).eval x j = (∑ k, A j k * x k) + c j := by
  simp [ofAffine]

/-- Linear map `x ↦ A x` as a piecewise linear function. -/
def ofLinear {r s : ℕ} (A : Fin s → Fin r → ℝ) : PiecewiseLinear r s :=
  ofAffine A 0

@[simp]
theorem eval_ofLinear {r s : ℕ} (A : Fin s → Fin r → ℝ) (x : Fin r → ℝ) (j : Fin s) :
    (ofLinear A).eval x j = ∑ k, A j k * x k := by
  simp [ofLinear]

/-- Constant map `x ↦ c` as a piecewise linear function. -/
def const {r s : ℕ} (c : Fin s → ℝ) : PiecewiseLinear r s :=
  ofAffine (fun _ _ => 0) c

@[simp]
theorem eval_const {r s : ℕ} (c : Fin s → ℝ) (x : Fin r → ℝ) :
    (const c).eval x = c := by
  funext j
  simp [const]

/-- Zero map `ℝ^r → ℝ^s`. -/
def zero (r s : ℕ) : PiecewiseLinear r s := const 0

@[simp]
theorem eval_zero (r s : ℕ) (x : Fin r → ℝ) : (zero r s).eval x = 0 := by
  simp [zero]

/-- Apply `ReLU` to every coordinate in a list of indices. -/
def reluList {r s : ℕ} (f : PiecewiseLinear r s) : List (Fin s) → PiecewiseLinear r s
  | [] => f
  | i :: is => (f.reluList is).relu i

theorem eval_reluList_mem {r s : ℕ} (f : PiecewiseLinear r s) (l : List (Fin s))
    (x : Fin r → ℝ) (j : Fin s) :
    (f.reluList l).eval x j = if j ∈ l then max 0 (f.eval x j) else f.eval x j := by
  induction l with
  | nil => simp [reluList]
  | cons i is ih =>
    simp only [reluList, eval_relu, List.mem_cons]
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, true_or, ↓reduceIte, ih]
      split_ifs
      · exact max_eq_right (le_max_left 0 _)
      · rfl
    · simp [hji, ih]

/-- Apply `ReLU` to every coordinate of `f`. -/
def reluAll {r s : ℕ} (f : PiecewiseLinear r s) : PiecewiseLinear r s :=
  f.reluList (List.finRange s)

@[simp]
theorem eval_reluAll {r s : ℕ} (f : PiecewiseLinear r s) (x : Fin r → ℝ) (j : Fin s) :
    (f.reluAll).eval x j = max 0 (f.eval x j) := by
  simp [reluAll, eval_reluList_mem, List.mem_finRange]

/-- Concatenate two vectors `u : Fin s₁ → ℝ` and `v : Fin s₂ → ℝ` into `Fin (s₁ + s₂) → ℝ`. -/
@[expose]
def appendVec {s₁ s₂ : ℕ} (u : Fin s₁ → ℝ) (v : Fin s₂ → ℝ) : Fin (s₁ + s₂) → ℝ :=
  Fin.addCases u v

@[simp]
theorem appendVec_castAdd {s₁ s₂ : ℕ} (u : Fin s₁ → ℝ) (v : Fin s₂ → ℝ) (i : Fin s₁) :
    appendVec u v (Fin.castAdd s₂ i) = u i := by
  simp [appendVec]

@[simp]
theorem appendVec_natAdd {s₁ s₂ : ℕ} (u : Fin s₁ → ℝ) (v : Fin s₂ → ℝ) (j : Fin s₂) :
    appendVec u v (Fin.natAdd s₁ j) = v j := by
  simp [appendVec]

/-- Left projection `Fin (s₁ + s₂) → Fin s₁`. -/
@[expose]
def fstVec {s₁ s₂ : ℕ} (w : Fin (s₁ + s₂) → ℝ) : Fin s₁ → ℝ :=
  fun i => w (Fin.castAdd s₂ i)

/-- Right projection `Fin (s₁ + s₂) → Fin s₂`. -/
@[expose]
def sndVec {s₁ s₂ : ℕ} (w : Fin (s₁ + s₂) → ℝ) : Fin s₂ → ℝ :=
  fun j => w (Fin.natAdd s₁ j)

@[simp]
theorem fstVec_appendVec {s₁ s₂ : ℕ} (u : Fin s₁ → ℝ) (v : Fin s₂ → ℝ) :
    fstVec (appendVec u v) = u := by
  funext i; simp [fstVec]

@[simp]
theorem sndVec_appendVec {s₁ s₂ : ℕ} (u : Fin s₁ → ℝ) (v : Fin s₂ → ℝ) :
    sndVec (appendVec u v) = v := by
  funext j; simp [sndVec]

@[simp]
theorem appendVec_fst_snd {s₁ s₂ : ℕ} (w : Fin (s₁ + s₂) → ℝ) :
    appendVec (fstVec w) (sndVec w) = w := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [fstVec, sndVec]

private def liftLeft (s₁ : ℕ) :
    {a b : ℕ} → PiecewiseLinear a b → PiecewiseLinear (a + s₁) (b + s₁)
  | a, _, .id _ => .id (a + s₁)
  | _, _, .affine h' A c =>
    (liftLeft s₁ h').affine
      (fun j k =>
        Fin.addCases
          (fun j₁ => Fin.addCases (fun k₁ => A j₁ k₁) (fun _ => 0) k)
          (fun j₂ => Fin.addCases (fun _ => 0) (fun k₂ => if j₂ = k₂ then 1 else 0) k)
          j)
      (Fin.addCases c (fun _ => 0))
  | _, _, .relu h' i => (liftLeft s₁ h').relu (Fin.castAdd s₁ i)

private def embedGraph :
    {a b : ℕ} → PiecewiseLinear a b → PiecewiseLinear a (a + b)
  | a, _, .id _ =>
    ofLinear (fun j k =>
      Fin.addCases (fun j₁ => if j₁ = k then 1 else 0)
        (fun j₂ => if j₂ = k then 1 else 0) j)
  | a, _, .affine h' A c =>
    (embedGraph h').affine
      (fun j k =>
        Fin.addCases
          (fun j₁ => Fin.addCases (fun k₁ => if j₁ = k₁ then 1 else 0) (fun _ => 0) k)
          (fun j₂ => Fin.addCases (fun _ => 0) (fun k₂ => A j₂ k₂) k)
          j)
      (Fin.addCases (fun _ => 0) c)
  | a, _, .relu h' i => (embedGraph h').relu (Fin.natAdd a i)

private theorem addCases_addNat {a : ℕ} {β : Sort*} (f g : Fin a → β) (j : Fin a) :
    Fin.addCases (m := a) (n := a) f g (j.addNat a) = g j := by
  have h : j.addNat a = Fin.natAdd a j := Fin.ext (by simp [Nat.add_comm])
  rw [h, Fin.addCases_right]

private theorem appendVec_addNat {a : ℕ} (u v : Fin a → ℝ) (j : Fin a) :
    appendVec u v (j.addNat a) = v j :=
  addCases_addNat u v j

private theorem eval_embedGraph {a b : ℕ} (h : PiecewiseLinear a b) (y : Fin a → ℝ) :
    (embedGraph h).eval y = appendVec y (h.eval y) := by
  induction h with
  | id =>
    funext j
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · simp [embedGraph, appendVec, Fin.addCases_left]
    · simp [embedGraph, appendVec, addCases_addNat]
  | affine h' A c ih =>
    funext j
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
      simp [embedGraph, ih, Fin.sum_univ_add, appendVec, Fin.addCases_left, Fin.addCases_right]
  | relu h' i ih =>
    funext j
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · have hne : Fin.castAdd _ j₁ ≠ Fin.natAdd a i := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      simp [embedGraph, ih, Function.update_of_ne hne, appendVec]
    · by_cases hji : j₂ = i
      · subst hji
        simp [embedGraph, ih, appendVec]
      · have hne : Fin.natAdd a j₂ ≠ Fin.natAdd a i := by
          intro heq
          exact hji (Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
        simp [embedGraph, ih, Function.update_of_ne hne,
          Function.update_of_ne hji, appendVec]

private theorem eval_liftLeft (s₁ : ℕ) {a b : ℕ} (h : PiecewiseLinear a b)
    (y : Fin a → ℝ) (z : Fin s₁ → ℝ) :
    (liftLeft s₁ h).eval (appendVec y z) = appendVec (h.eval y) z := by
  induction h with
  | id => simp [liftLeft]
  | affine h' A c ih =>
    funext j
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
      simp [liftLeft, ih, Fin.sum_univ_add, appendVec, Fin.addCases_left, Fin.addCases_right]
  | relu h' i ih =>
    funext j
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · by_cases hji : j₁ = i
      · subst hji
        simp [liftLeft, ih, appendVec]
      · have hne : Fin.castAdd s₁ j₁ ≠ Fin.castAdd s₁ i := by
          intro heq
          exact hji (Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
        simp [liftLeft, ih, Function.update_of_ne hne,
          Function.update_of_ne hji, appendVec]
    · have hne : Fin.natAdd _ j₂ ≠ Fin.castAdd s₁ i := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      simp [liftLeft, ih, Function.update_of_ne hne, appendVec]

/-- Direct sum (concatenation) of two piecewise linear functions `ℝ^r → ℝ^s₁` and `ℝ^r → ℝ^s₂`
into `ℝ^(s₁ + s₂)`. -/
def prod {r s₁ s₂ : ℕ} (f : PiecewiseLinear r s₁) (g : PiecewiseLinear r s₂) :
    PiecewiseLinear r (s₁ + s₂) :=
  let swap : PiecewiseLinear (s₂ + s₁) (s₁ + s₂) :=
    ofLinear (fun j k =>
      Fin.addCases
        (fun j₁ => Fin.addCases (fun _ => 0) (fun k₂ => if j₁ = k₂ then 1 else 0) k)
        (fun j₂ => Fin.addCases (fun k₁ => if j₂ = k₁ then 1 else 0) (fun _ => 0) k)
        j)
  swap.comp ((liftLeft s₁ g).comp (embedGraph f))

/-- Evaluation of `PiecewiseLinear.prod f g` concatenates `f.eval x` and `g.eval x`. -/
@[simp]
theorem eval_prod {r s₁ s₂ : ℕ} (f : PiecewiseLinear r s₁) (g : PiecewiseLinear r s₂)
    (x : Fin r → ℝ) : (f.prod g).eval x = appendVec (f.eval x) (g.eval x) := by
  simp only [prod, eval_comp, eval_embedGraph, eval_liftLeft]
  funext j
  refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
    simp [Fin.sum_univ_add, appendVec, Fin.addCases_left, Fin.addCases_right]

/-- Coordinate projection `ℝ^r → ℝ^1`. -/
def proj {r : ℕ} (i : Fin r) : PiecewiseLinear r 1 :=
  ofLinear (fun _ k => if k = i then 1 else 0)

@[simp]
theorem eval_proj {r : ℕ} (i : Fin r) (x : Fin r → ℝ) :
    (proj i).eval x = fun _ => x i := by
  funext j; simp [proj]

/-- First block projection `ℝ^(r₁ + r₂) → ℝ^r₁`. -/
def fst (r₁ r₂ : ℕ) : PiecewiseLinear (r₁ + r₂) r₁ :=
  ofLinear (fun j k => if k = Fin.castAdd r₂ j then 1 else 0)

@[simp]
theorem eval_fst (r₁ r₂ : ℕ) (w : Fin (r₁ + r₂) → ℝ) :
    (fst r₁ r₂).eval w = fstVec w := by
  funext j; simp [fst, fstVec]

/-- Second block projection `ℝ^(r₁ + r₂) → ℝ^r₂`. -/
def snd (r₁ r₂ : ℕ) : PiecewiseLinear (r₁ + r₂) r₂ :=
  ofLinear (fun j k => if k = Fin.natAdd r₁ j then 1 else 0)

@[simp]
theorem eval_snd (r₁ r₂ : ℕ) (w : Fin (r₁ + r₂) → ℝ) :
    (snd r₁ r₂).eval w = sndVec w := by
  funext j; simp [snd, sndVec]

/-- Sum of two piecewise linear functions of the same codomain. -/
def add {r s : ℕ} (f g : PiecewiseLinear r s) : PiecewiseLinear r s :=
  (ofLinear (fun j k =>
    Fin.addCases (fun k₁ => if k₁ = j then 1 else 0)
      (fun k₂ => if k₂ = j then 1 else 0) k)).comp (f.prod g)

@[simp]
theorem eval_add {r s : ℕ} (f g : PiecewiseLinear r s) (x : Fin r → ℝ) (j : Fin s) :
    (f.add g).eval x j = f.eval x j + g.eval x j := by
  simp [add, Fin.sum_univ_add, Fin.addCases_left, addCases_addNat, appendVec_addNat]

/-- Scalar multiple of a piecewise linear function. -/
def smul {r s : ℕ} (a : ℝ) (f : PiecewiseLinear r s) : PiecewiseLinear r s :=
  f.affine (fun j k => if j = k then a else 0) 0

@[simp]
theorem eval_smul {r s : ℕ} (a : ℝ) (f : PiecewiseLinear r s) (x : Fin r → ℝ) (j : Fin s) :
    (f.smul a).eval x j = a * f.eval x j := by
  simp [smul]

/-- Coordinatewise maximum `max(f x, g x) = f x + ReLU(g x - f x)`. -/
def maxPL {r s : ℕ} (f g : PiecewiseLinear r s) : PiecewiseLinear r s :=
  f.add ((g.add (f.smul (-1))).reluAll)

@[simp]
theorem eval_maxPL {r s : ℕ} (f g : PiecewiseLinear r s) (x : Fin r → ℝ) (j : Fin s) :
    (f.maxPL g).eval x j = max (f.eval x j) (g.eval x j) := by
  simp only [maxPL, eval_add, eval_reluAll, eval_smul, neg_one_mul]
  rcases le_total (f.eval x j) (g.eval x j) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]; ring
  · rw [max_eq_left h, max_eq_left (by linarith)]; ring

/-- Coordinatewise minimum `min(f x, g x) = -max(-f x, -g x)`. -/
def minPL {r s : ℕ} (f g : PiecewiseLinear r s) : PiecewiseLinear r s :=
  ((f.smul (-1)).maxPL (g.smul (-1))).smul (-1)

@[simp]
theorem eval_minPL {r s : ℕ} (f g : PiecewiseLinear r s) (x : Fin r → ℝ) (j : Fin s) :
    (f.minPL g).eval x j = min (f.eval x j) (g.eval x j) := by
  simp only [minPL, eval_smul, eval_maxPL, neg_one_mul]
  rcases le_total (f.eval x j) (g.eval x j) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

/-- Gate a vector `v : ℝ^r` by a nonnegative penalty scalar `b : ℝ`:
`ReLU(v - b) - ReLU(-v - b)` equals `v` when `b = 0` and equals `0` when `|v_j| ≤ b`. -/
def gateByPenalty (r : ℕ) : PiecewiseLinear (r + 1) r :=
  let posPart : PiecewiseLinear (r + 1) r :=
    (ofLinear (fun j k =>
      Fin.addCases (fun k₁ => if k₁ = j then (1 : ℝ) else 0) (fun _ => -1) k)).reluAll
  let negPart : PiecewiseLinear (r + 1) r :=
    (ofLinear (fun j k =>
      Fin.addCases (fun k₁ => if k₁ = j then (-1 : ℝ) else 0) (fun _ => -1) k)).reluAll
  posPart.add (negPart.smul (-1))

theorem eval_gateByPenalty_zero (r : ℕ) (v : Fin r → ℝ) :
    (gateByPenalty r).eval (appendVec v (fun _ => 0)) = v := by
  funext j
  simp only [gateByPenalty, eval_add, eval_smul, eval_reluAll, eval_ofLinear,
    Fin.sum_univ_add, appendVec_castAdd, appendVec_natAdd, Fin.addCases_left, Fin.addCases_right,
    Fin.sum_univ_one, mul_zero, add_zero, ite_mul, one_mul, neg_one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rcases le_total 0 (v j) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

theorem eval_gateByPenalty_bound (r : ℕ) (v : Fin r → ℝ) (B : ℝ)
    (hB : ∀ j, |v j| ≤ B) :
    (gateByPenalty r).eval (appendVec v (fun _ => B)) = 0 := by
  funext j
  have hj := abs_le.mp (hB j)
  simp only [gateByPenalty, eval_add, eval_smul, eval_reluAll, eval_ofLinear,
    Fin.sum_univ_add, appendVec_castAdd, appendVec_natAdd, Fin.addCases_left, Fin.addCases_right,
    Fin.sum_univ_one, ite_mul, one_mul, neg_one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

/-- The number of inductive constructors in a `PiecewiseLinear` expression. -/
def size : {r s : ℕ} → PiecewiseLinear r s → ℕ
  | _, _, .id _ => 0
  | _, _, .affine f _ _ => f.size + 1
  | _, _, .relu f _ => f.size + 1

end PiecewiseLinear

/-! ### Weight normalizers (`main.tex:355-399`) -/

/-- A weight normalizer maps any finite sequence of scores `Fin n → ℝ` to weights `Fin n → ℝ`. -/
abbrev WeightNormalizer := ∀ {n : ℕ}, (Fin n → ℝ) → (Fin n → ℝ)

/-- Softmax weight normalizer (`main.tex:361-365`):
`softmax(x)_i = exp(x_i) / ∑_j exp(x_j)`. -/
@[expose]
noncomputable def softmax : WeightNormalizer :=
  fun {n} x i => Real.exp (x i) / ∑ j : Fin n, Real.exp (x j)

/-- Unique hard attention with **leftmost** tie-breaking (`main.tex:391-394`):
`uhaLeft(x)_i = 1` iff `i` is the smallest index achieving `max_j x_j`, else `0`. -/
@[expose]
noncomputable def uhaLeft : WeightNormalizer := by
  classical
  exact fun {n} x i =>
    if (∀ j : Fin n, x j ≤ x i) ∧ (∀ j : Fin n, j < i → x j < x i) then 1 else 0

/-- Unique hard attention with **rightmost** tie-breaking (Yang–Chiang–Angluin 2024):
`uhaRight(x)_i = 1` iff `i` is the largest index achieving `max_j x_j`, else `0`. -/
@[expose]
noncomputable def uhaRight : WeightNormalizer := by
  classical
  exact fun {n} x i =>
    if (∀ j : Fin n, x j ≤ x i) ∧ (∀ j : Fin n, i < j → x j < x i) then 1 else 0

/-- Average hard attention (`main.tex:395-399`):
`aha(x)_i = 1 / |P|` if `x_i` is maximal in `x`, else `0`, where `P = argmax x`. -/
@[expose]
noncomputable def aha : WeightNormalizer := by
  classical
  exact fun {n} x i =>
    let P := Finset.univ.filter (fun j : Fin n => ∀ k : Fin n, x k ≤ x j)
    if i ∈ P then (1 : ℝ) / (P.card : ℝ) else 0

theorem softmax_const {n : ℕ} (hn : 0 < n) (c : ℝ) (i : Fin n) :
    softmax (fun _ : Fin n => c) i = (1 : ℝ) / (n : ℝ) := by
  simp only [softmax, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hne : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hne, hn0]

theorem aha_const {n : ℕ} (c : ℝ) (i : Fin n) :
    aha (fun _ : Fin n => c) i = (1 : ℝ) / (n : ℝ) := by
  classical
  simp [aha]

theorem softmax_eq_aha_of_const {n : ℕ} (c : ℝ) :
    softmax (fun _ : Fin n => c) = aha (fun _ : Fin n => c) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · funext i; exact Fin.elim0 i
  · funext i
    rw [softmax_const hn c i, aha_const c i]

/-- Every nonempty `Fin n → ℝ` has a unique leftmost maximizer. -/
theorem existsUnique_leftmost_max {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃! i : Fin n, (∀ j : Fin n, x j ≤ x i) ∧ (∀ j : Fin n, j < i → x j < x i) := by
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ x hne
  let S := Finset.univ.filter (fun j : Fin n => ∀ k : Fin n, x k ≤ x j)
  have hSne : S.Nonempty :=
    ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => hm k (Finset.mem_univ _)⟩⟩
  let i₀ := S.min' hSne
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hSne
  have hi₀_max : ∀ k : Fin n, x k ≤ x i₀ := (Finset.mem_filter.mp hi₀_mem).2
  refine ⟨i₀, ⟨hi₀_max, fun j hj => ?_⟩, fun i ⟨hmax, hlt⟩ => ?_⟩
  · by_contra hge
    push Not at hge
    have hj_mem : j ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => (hi₀_max k).trans hge⟩
    exact (not_le_of_gt hj) (Finset.min'_le S j hj_mem)
  · by_contra hne_i
    rcases lt_or_gt_of_ne hne_i with hlt' | hgt'
    · have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax⟩
      exact (not_le_of_gt hlt') (Finset.min'_le S i hi_mem)
    · exact (not_le_of_gt (hlt i₀ hgt')) (hi₀_max i)

/-- Every nonempty `Fin n → ℝ` has a unique rightmost maximizer. -/
theorem existsUnique_rightmost_max {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃! i : Fin n, (∀ j : Fin n, x j ≤ x i) ∧ (∀ j : Fin n, i < j → x j < x i) := by
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ x hne
  let S := Finset.univ.filter (fun j : Fin n => ∀ k : Fin n, x k ≤ x j)
  have hSne : S.Nonempty :=
    ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => hm k (Finset.mem_univ _)⟩⟩
  let i₀ := S.max' hSne
  have hi₀_mem : i₀ ∈ S := Finset.max'_mem S hSne
  have hi₀_max : ∀ k : Fin n, x k ≤ x i₀ := (Finset.mem_filter.mp hi₀_mem).2
  refine ⟨i₀, ⟨hi₀_max, fun j hj => ?_⟩, fun i ⟨hmax, hlt⟩ => ?_⟩
  · by_contra hge
    push Not at hge
    have hj_mem : j ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => (hi₀_max k).trans hge⟩
    exact (not_le_of_gt hj) (Finset.le_max' S j hj_mem)
  · by_contra hne_i
    rcases lt_or_gt_of_ne hne_i with hlt' | hgt'
    · exact (not_le_of_gt (hlt i₀ hlt')) (hi₀_max i)
    · have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax⟩
      exact (not_le_of_gt hgt') (Finset.le_max' S i hi_mem)

/-- Under `uhaLeft`, the weighted sum over `Fin n` equals the vector at the leftmost maximizer. -/
theorem sum_uhaLeft_smul {n r : ℕ} (x : Fin n → ℝ) (v : Fin n → Fin r → ℝ) (i₀ : Fin n)
    (hmax : ∀ j : Fin n, x j ≤ x i₀) (hleft : ∀ j : Fin n, j < i₀ → x j < x i₀) :
    (fun c => ∑ j : Fin n, uhaLeft x j * v j c) = v i₀ := by
  classical
  funext c
  have huniq : ∀ j : Fin n,
      ((∀ k, x k ≤ x j) ∧ (∀ k, k < j → x k < x j)) ↔ j = i₀ := by
    intro j
    constructor
    · rintro ⟨hm, hl⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (not_le_of_gt (hleft j hlt)) (hm i₀)
      · exact (not_le_of_gt (hl i₀ hgt)) (hmax j)
    · rintro rfl; exact ⟨hmax, hleft⟩
  simp [uhaLeft, huniq]

/-- Under `uhaRight`, the weighted sum over `Fin n` equals the vector at the rightmost maximizer. -/
theorem sum_uhaRight_smul {n r : ℕ} (x : Fin n → ℝ) (v : Fin n → Fin r → ℝ) (i₀ : Fin n)
    (hmax : ∀ j : Fin n, x j ≤ x i₀) (hright : ∀ j : Fin n, i₀ < j → x j < x i₀) :
    (fun c => ∑ j : Fin n, uhaRight x j * v j c) = v i₀ := by
  classical
  funext c
  have huniq : ∀ j : Fin n,
      ((∀ k, x k ≤ x j) ∧ (∀ k, j < k → x k < x j)) ↔ j = i₀ := by
    intro j
    constructor
    · rintro ⟨hm, hr⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (not_le_of_gt (hr i₀ hlt)) (hmax j)
      · exact (not_le_of_gt (hright j hgt)) (hm i₀)
    · rintro rfl; exact ⟨hmax, hright⟩
  simp [uhaRight, huniq]

/-- Under `aha`, if `i₀` is the unique strict maximizer, the weighted sum equals `v i₀`. -/
theorem sum_aha_smul_unique {n r : ℕ} (x : Fin n → ℝ) (v : Fin n → Fin r → ℝ) (i₀ : Fin n)
    (huniq : ∀ j : Fin n, j ≠ i₀ → x j < x i₀) :
    (fun c => ∑ j : Fin n, aha x j * v j c) = v i₀ := by
  classical
  funext c
  have hP : Finset.univ.filter (fun j : Fin n => ∀ k : Fin n, x k ≤ x j) = {i₀} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hne
      exact (not_le_of_gt (huniq j hne)) (h i₀)
    · intro h k
      rw [h]
      by_cases hk : k = i₀
      · rw [hk]
      · exact le_of_lt (huniq k hk)
  simp [aha, hP]

/-! ### Attention layers (`main.tex:323-353`, `409-423`, `723-735`) -/

/-- Dot product in `ℝ^r`. -/
@[expose]
def dot {r : ℕ} (u v : Fin r → ℝ) : ℝ := ∑ k : Fin r, u k * v k

@[simp]
theorem dot_zero_left {r : ℕ} (v : Fin r → ℝ) : dot 0 v = 0 := by simp [dot]

@[simp]
theorem dot_zero_right {r : ℕ} (u : Fin r → ℝ) : dot u 0 = 0 := by simp [dot]

theorem dot_comm {r : ℕ} (u v : Fin r → ℝ) : dot u v = dot v u := by
  simp only [dot, mul_comm]

theorem dot_appendVec {r₁ r₂ : ℕ} (u₁ v₁ : Fin r₁ → ℝ) (u₂ v₂ : Fin r₂ → ℝ) :
    dot (PiecewiseLinear.appendVec u₁ u₂) (PiecewiseLinear.appendVec v₁ v₂) =
      dot u₁ v₁ + dot u₂ v₂ := by
  simp [dot, Fin.sum_univ_add]

/-- A bilinear attention layer (`main.tex:330-346`) consists of piecewise linear maps
`A, B : ℝ^r → ℝ^r` and `C : ℝ^(r+r) → ℝ^s`. -/
structure AttentionLayer (r s : ℕ) where
  /-- Query piecewise linear transformation `A : ℝ^r → ℝ^r`. -/
  A : PiecewiseLinear r r
  /-- Key piecewise linear transformation `B : ℝ^r → ℝ^r`. -/
  B : PiecewiseLinear r r
  /-- Output piecewise linear transformation `C : ℝ^(r + r) → ℝ^s`. -/
  C : PiecewiseLinear (r + r) s

/-- Attention score `⟨A x_i, B x_j⟩` of a bilinear attention layer. -/
@[expose]
def AttentionLayer.score {r s : ℕ} (L : AttentionLayer r s) (u v : Fin r → ℝ) : ℝ :=
  dot (L.A.eval u) (L.B.eval v)

/-- Uniform attention layer (`main.tex:724-729`): there exists a constant `c` such that
`⟨A x, B y⟩ = c` for all `x, y ∈ ℝ^r`. -/
@[expose]
def AttentionLayer.IsUniform {r s : ℕ} (L : AttentionLayer r s) : Prop :=
  ∃ c : ℝ, ∀ u v : Fin r → ℝ, L.score u v = c

/-- Masking mode for an attention layer. -/
inductive MaskMode : Type
  /-- No masking: attend to all positions `j ∈ Fin n`. -/
  | unmasked
  /-- Strict future masking (`main.tex:411-423`): attend only to positions `j < i`. -/
  | futureMasked
  deriving DecidableEq

/-- Evaluate a bilinear attention layer with weight normalizer `wt` and masking mode `m`
on a sequence `x : Fin n → Fin r → ℝ`. For strict future masking at `i = 0`, the empty sum
is `0 ∈ ℝ^r`. -/
@[expose]
def AttentionLayer.eval {r s : ℕ} (L : AttentionLayer r s) (wt : WeightNormalizer)
    (m : MaskMode) {n : ℕ} (x : Fin n → Fin r → ℝ) : Fin n → Fin s → ℝ :=
  match m with
  | .unmasked =>
    fun i =>
      let w : Fin n → ℝ := wt (fun j => L.score (x i) (x j))
      let v : Fin r → ℝ := fun c => ∑ j : Fin n, w j * x j c
      L.C.eval (PiecewiseLinear.appendVec (x i) v)
  | .futureMasked =>
    fun i =>
      let scores : Fin i.val → ℝ := fun j => L.score (x i) (x ⟨j.val, j.isLt.trans i.isLt⟩)
      let w : Fin i.val → ℝ := wt scores
      let v : Fin r → ℝ := fun c =>
        ∑ j : Fin i.val, w j * x ⟨j.val, j.isLt.trans i.isLt⟩ c
      L.C.eval (PiecewiseLinear.appendVec (x i) v)

/-- A generalized attention layer whose scoring function augments the bilinear inner product
`⟨A u, B v⟩` with a piecewise linear pairwise bias `bias(u, v)` (used for the Case-1 repair of
Proposition 1 for AHAT). -/
structure PLAttentionLayer (r s : ℕ) where
  /-- Query piecewise linear transformation `A : ℝ^r → ℝ^r`. -/
  A : PiecewiseLinear r r
  /-- Key piecewise linear transformation `B : ℝ^r → ℝ^r`. -/
  B : PiecewiseLinear r r
  /-- Pairwise piecewise linear score bias `bias : ℝ^(r + r) → ℝ^1`. -/
  bias : PiecewiseLinear (r + r) 1
  /-- Output piecewise linear transformation `C : ℝ^(r + r) → ℝ^s`. -/
  C : PiecewiseLinear (r + r) s

/-- Score of a generalized piecewise-linear-bias attention layer:
`⟨A u, B v⟩ + bias(u, v)_0`. -/
@[expose]
def PLAttentionLayer.score {r s : ℕ} (L : PLAttentionLayer r s) (u v : Fin r → ℝ) : ℝ :=
  dot (L.A.eval u) (L.B.eval v) + L.bias.eval (PiecewiseLinear.appendVec u v) 0

/-- Evaluate a piecewise-linear-score attention layer. -/
@[expose]
def PLAttentionLayer.eval {r s : ℕ} (L : PLAttentionLayer r s) (wt : WeightNormalizer)
    (m : MaskMode) {n : ℕ} (x : Fin n → Fin r → ℝ) : Fin n → Fin s → ℝ :=
  match m with
  | .unmasked =>
    fun i =>
      let w : Fin n → ℝ := wt (fun j => L.score (x i) (x j))
      let v : Fin r → ℝ := fun c => ∑ j : Fin n, w j * x j c
      L.C.eval (PiecewiseLinear.appendVec (x i) v)
  | .futureMasked =>
    fun i =>
      let scores : Fin i.val → ℝ := fun j => L.score (x i) (x ⟨j.val, j.isLt.trans i.isLt⟩)
      let w : Fin i.val → ℝ := wt scores
      let v : Fin r → ℝ := fun c =>
        ∑ j : Fin i.val, w j * x ⟨j.val, j.isLt.trans i.isLt⟩ c
      L.C.eval (PiecewiseLinear.appendVec (x i) v)

/-! ### Well-typed layer stacks and Transformers (`main.tex:242-273`, `425-441`) -/

/-- Well-typed stack of bilinear attention layers with per-layer masking modes. -/
inductive LayerStack : ℕ → ℕ → Type
  /-- Empty (identity) layer stack. -/
  | nil (d : ℕ) : LayerStack d d
  /-- Append an attention layer with masking mode `m` to the end of a stack. -/
  | snoc {d r s : ℕ} (prev : LayerStack d r) (layer : AttentionLayer r s)
      (mode : MaskMode) : LayerStack d s

namespace LayerStack

/-- Depth (number of attention layers) of a `LayerStack`. -/
@[expose]
def depth : {d s : ℕ} → LayerStack d s → ℕ
  | _, _, .nil _ => 0
  | _, _, .snoc prev _ _ => prev.depth + 1

/-- Evaluate a `LayerStack` with weight normalizer `wt`. -/
@[expose]
def eval {d s : ℕ} (st : LayerStack d s) (wt : WeightNormalizer)
    {n : ℕ} (x : Fin n → Fin d → ℝ) : Fin n → Fin s → ℝ :=
  match st with
  | .nil _ => x
  | .snoc prev layer mode => layer.eval wt mode (prev.eval wt x)

@[simp]
theorem eval_nil {d n : ℕ} (wt : WeightNormalizer) (x : Fin n → Fin d → ℝ) :
    (LayerStack.nil d).eval wt x = x := by
  rfl

@[simp]
theorem eval_snoc {d r s n : ℕ} (prev : LayerStack d r) (layer : AttentionLayer r s)
    (mode : MaskMode) (wt : WeightNormalizer) (x : Fin n → Fin d → ℝ) :
    (prev.snoc layer mode).eval wt x = layer.eval wt mode (prev.eval wt x) := by
  rfl

/-- Concatenate two well-typed layer stacks (`st₂` after `st₁`). -/
@[expose]
def append {d : ℕ} : {r s : ℕ} → LayerStack d r → LayerStack r s → LayerStack d s
  | _, _, st₁, .nil _ => st₁
  | _, _, st₁, .snoc prev layer mode => (append st₁ prev).snoc layer mode

@[simp]
theorem eval_append {d r s : ℕ} (st₁ : LayerStack d r) (st₂ : LayerStack r s)
    (wt : WeightNormalizer) {n : ℕ} (x : Fin n → Fin d → ℝ) :
    (st₁.append st₂).eval wt x = st₂.eval wt (st₁.eval wt x) := by
  induction st₂ with
  | nil => simp [append]
  | snoc prev layer mode ih =>
    simp [append, ih]

/-- All layers in the stack use masking mode `m`. -/
@[expose]
def AllMode (m : MaskMode) : {d s : ℕ} → LayerStack d s → Prop
  | _, _, .nil _ => True
  | _, _, .snoc prev _ mode => prev.AllMode m ∧ mode = m

/-- All layers in the stack are uniform (`main.tex:724-729`). -/
@[expose]
def AllUniform : {d s : ℕ} → LayerStack d s → Prop
  | _, _, .nil _ => True
  | _, _, .snoc prev layer _ => prev.AllUniform ∧ layer.IsUniform

theorem AllMode.append {m : MaskMode} {d r s : ℕ} {st₁ : LayerStack d r} {st₂ : LayerStack r s}
    (h₁ : st₁.AllMode m) (h₂ : st₂.AllMode m) : (st₁.append st₂).AllMode m := by
  induction st₂ with
  | nil => simpa [LayerStack.append] using h₁
  | snoc prev layer mode ih =>
    simp only [LayerStack.append, AllMode] at h₂ ⊢
    exact ⟨ih h₂.1, h₂.2⟩

theorem AllUniform.append {d r s : ℕ} {st₁ : LayerStack d r} {st₂ : LayerStack r s}
    (h₁ : st₁.AllUniform) (h₂ : st₂.AllUniform) : (st₁.append st₂).AllUniform := by
  induction st₂ with
  | nil => simpa [LayerStack.append] using h₁
  | snoc prev layer mode ih =>
    simp only [LayerStack.append, AllUniform] at h₂ ⊢
    exact ⟨ih h₂.1, h₂.2⟩

/-- Lift a pure piecewise linear map `f : ℝ^r → ℝ^s` into a single uniform attention layer
(ignoring the attention vector `v`). -/
def ofPL {r s : ℕ} (f : PiecewiseLinear r s) (m : MaskMode := .unmasked) :
    LayerStack r s :=
  (LayerStack.nil r).snoc
    { A := PiecewiseLinear.zero r r
      B := PiecewiseLinear.zero r r
      C := f.comp (PiecewiseLinear.fst r r) } m

@[simp]
theorem eval_ofPL {r s : ℕ} (f : PiecewiseLinear r s) (m : MaskMode)
    (wt : WeightNormalizer) {n : ℕ} (x : Fin n → Fin r → ℝ) :
    (ofPL f m).eval wt x = fun i => f.eval (x i) := by
  cases m <;> funext i <;> simp [ofPL, AttentionLayer.eval]

theorem allUniform_ofPL {r s : ℕ} (f : PiecewiseLinear r s) (m : MaskMode) :
    (ofPL f m).AllUniform := by
  simp only [ofPL, AllUniform]
  exact ⟨trivial, ⟨0, fun _ _ => by simp [AttentionLayer.score]⟩⟩

end LayerStack

/-- Well-typed stack of piecewise-linear-score attention layers. -/
inductive PLLayerStack : ℕ → ℕ → Type
  | nil (d : ℕ) : PLLayerStack d d
  | snoc {d r s : ℕ} (prev : PLLayerStack d r) (layer : PLAttentionLayer r s)
      (mode : MaskMode) : PLLayerStack d s

/-- Evaluate a `PLLayerStack`. -/
@[expose]
def PLLayerStack.eval {d s : ℕ} (st : PLLayerStack d s) (wt : WeightNormalizer)
    {n : ℕ} (x : Fin n → Fin d → ℝ) : Fin n → Fin s → ℝ :=
  match st with
  | .nil _ => x
  | .snoc prev layer mode => layer.eval wt mode (prev.eval wt x)

/-- All layers in a `PLLayerStack` have masking mode `m`. -/
@[expose]
def PLLayerStack.AllMode (m : MaskMode) : {d s : ℕ} → PLLayerStack d s → Prop
  | _, _, .nil _ => True
  | _, _, .snoc prev _ mode => prev.AllMode m ∧ mode = m

/-- A position embedding `p : ℕ × ℕ → ℝ^d` (`main.tex:425-428`). -/
abbrev PositionEmbedding (d : ℕ) := ℕ → ℕ → (Fin d → ℝ)

/-- Zero (NoPE) position embedding (`main.tex:402-407`). -/
@[expose]
def noPE (d : ℕ) : PositionEmbedding d := fun _ _ => 0

/-- A position embedding has finite image (`main.tex:526`). -/
@[expose]
def PositionEmbedding.HasFiniteImage {d : ℕ} (p : PositionEmbedding d) : Prop :=
  (Set.range (Function.uncurry p)).Finite

/-- A bilinear transformer over finite alphabet `α` (`main.tex:254-273`, `425-441`).
Tokens in `α_EOS` are modeled by `Option α` (`some a` for `a ∈ α`, `none` for `EOS`). -/
structure Transformer (α : Type*) (d s : ℕ) where
  /-- Well-typed stack of attention layers. -/
  layers : LayerStack d s
  /-- Token embedding `em : α_EOS → ℝ^d`. -/
  tokenEm : Option α → (Fin d → ℝ)
  /-- Position embedding `p : ℕ × ℕ → ℝ^d`. -/
  pe : PositionEmbedding d
  /-- Acceptance readout vector `t ∈ ℝ^s`. -/
  acceptVec : Fin s → ℝ

/-- Input vector sequence of length `w.length + 1` produced by `tokenEm` + `pe` on `w · EOS`. -/
@[expose]
def Transformer.inputSeq {α : Type*} {d s : ℕ} (T : Transformer α d s) (w : List α) :
    Fin (w.length + 1) → Fin d → ℝ :=
  fun i =>
    let tok : Option α := if h : i.val < w.length then some (w[i.val]'h) else none
    fun c => T.tokenEm tok c + T.pe i.val (w.length + 1) c

/-- Output sequence of `T` under weight normalizer `wt`. -/
@[expose]
def Transformer.eval {α : Type*} {d s : ℕ} (T : Transformer α d s) (wt : WeightNormalizer)
    (w : List α) : Fin (w.length + 1) → Fin s → ℝ :=
  T.layers.eval wt (T.inputSeq w)

/-- Language accepted by `T` under weight normalizer `wt` (`main.tex:263-273`):
`w ∈ L` iff `⟨t, v⟩ > 0` where `v` is the output vector at position `|w|` (`EOS`). -/
@[expose]
def Transformer.accepts {α : Type*} {d s : ℕ} (T : Transformer α d s)
    (wt : WeightNormalizer) : Language α :=
  { w | 0 < dot T.acceptVec (T.eval wt w (Fin.last w.length)) }

/-- A piecewise-linear-score transformer (used for the Case-1 repair of Proposition 1 for AHAT). -/
structure PLTransformer (α : Type*) (d s : ℕ) where
  /-- Well-typed stack of piecewise-linear-score attention layers. -/
  layers : PLLayerStack d s
  /-- Token embedding `em : α_EOS → ℝ^d`. -/
  tokenEm : Option α → (Fin d → ℝ)
  /-- Position embedding `p : ℕ × ℕ → ℝ^d`. -/
  pe : PositionEmbedding d
  /-- Acceptance readout vector `t ∈ ℝ^s`. -/
  acceptVec : Fin s → ℝ

/-- Input sequence of a `PLTransformer`. -/
@[expose]
def PLTransformer.inputSeq {α : Type*} {d s : ℕ} (T : PLTransformer α d s) (w : List α) :
    Fin (w.length + 1) → Fin d → ℝ :=
  fun i =>
    let tok : Option α := if h : i.val < w.length then some (w[i.val]'h) else none
    fun c => T.tokenEm tok c + T.pe i.val (w.length + 1) c

/-- Language accepted by a `PLTransformer`. -/
@[expose]
def PLTransformer.accepts {α : Type*} {d s : ℕ} (T : PLTransformer α d s)
    (wt : WeightNormalizer) : Language α :=
  { w | 0 < dot T.acceptVec (T.layers.eval wt (T.inputSeq w) (Fin.last w.length)) }

/-! ### Formal Transformer Language Classes -/

/-- Languages recognized by unmasked UHAT (leftmost tie-breaking) with arbitrary PEs. -/
@[expose]
def InUHAT_PE {α : Type*} (L : Language α) : Prop :=
  ∃ (d s : ℕ) (T : Transformer α d s),
    T.layers.AllMode .unmasked ∧ T.accepts uhaLeft = L

/-- Languages recognized by strict-future-masked UHAT (literal leftmost tie-breaking) with PEs. -/
@[expose]
def InMaskedUHAT_PE {α : Type*} (L : Language α) : Prop :=
  ∃ (d s : ℕ) (T : Transformer α d s),
    T.layers.AllMode .futureMasked ∧ T.accepts uhaLeft = L

/-- Languages recognized by strict-future-masked UHAT (rightmost tie-breaking) with PEs. -/
@[expose]
def InRightMaskedUHAT_PE {α : Type*} (L : Language α) : Prop :=
  ∃ (d s : ℕ) (T : Transformer α d s),
    T.layers.AllMode .futureMasked ∧ T.accepts uhaRight = L

/-- Languages recognized by strict-future-masked UHAT (literal leftmost) with finite-image PEs. -/
@[expose]
def InLeftMaskedUHAT_FinitePE {α : Type*} (L : Language α) : Prop :=
  ∃ (d s : ℕ) (T : Transformer α d s),
    T.layers.AllMode .futureMasked ∧ T.pe.HasFiniteImage ∧ T.accepts uhaLeft = L

/-- Languages recognized by strict-future-masked UHAT (rightmost) with finite-image PEs. -/
@[expose]
def InRightMaskedUHAT_FinitePE {α : Type*} (L : Language α) : Prop :=
  ∃ (d s : ℕ) (T : Transformer α d s),
    T.layers.AllMode .futureMasked ∧ T.pe.HasFiniteImage ∧ T.accepts uhaRight = L

/-- Languages recognized by strict-future-masked NoPE-UHAT (literal leftmost tie-breaking). -/
@[expose]
def InLeftMaskedNoPE_UHAT {α : Type*} (L : Language α) : Prop :=
  ∃ (d s : ℕ) (T : Transformer α d s),
    T.layers.AllMode .futureMasked ∧ T.pe = noPE d ∧ T.accepts uhaLeft = L

/-- Languages recognized by strict-future-masked NoPE-UHAT (rightmost tie-breaking). -/
@[expose]
def InRightMaskedNoPE_UHAT {α : Type*} (L : Language α) : Prop :=
  ∃ (d s : ℕ) (T : Transformer α d s),
    T.layers.AllMode .futureMasked ∧ T.pe = noPE d ∧ T.accepts uhaRight = L

/-- Languages recognized by unmasked AHAT with arbitrary PEs. -/
@[expose]
def InAHAT_PE {α : Type*} (L : Language α) : Prop :=
  ∃ (d s : ℕ) (T : Transformer α d s),
    T.layers.AllMode .unmasked ∧ T.accepts aha = L

/-- Languages recognized by strict-future-masked AHAT with arbitrary PEs. -/
@[expose]
def InMaskedAHAT_PE {α : Type*} (L : Language α) : Prop :=
  ∃ (d s : ℕ) (T : Transformer α d s),
    T.layers.AllMode .futureMasked ∧ T.accepts aha = L

/-- Languages recognized by AHAT with arbitrary PEs allowing both unmasked and
strict-future-masked layers (as used in Barcelo–Kozachinskiy–Lin–Podolskii 2024). -/
@[expose]
def InMixedAHAT_PE {α : Type*} (L : Language α) : Prop :=
  ∃ (d s : ℕ) (T : Transformer α d s), T.accepts aha = L

/-- Languages recognized by unmasked piecewise-linear-score AHAT with arbitrary PEs. -/
@[expose]
def InPLAHAT_PE {α : Type*} (L : Language α) : Prop :=
  ∃ (d s : ℕ) (T : PLTransformer α d s),
    T.layers.AllMode .unmasked ∧ T.accepts aha = L

/-- Languages recognized by strict-future-masked NoPE-AHAT. -/
@[expose]
def InMaskedNoPE_AHAT {α : Type*} (L : Language α) : Prop :=
  ∃ (d s : ℕ) (T : Transformer α d s),
    T.layers.AllMode .futureMasked ∧ T.pe = noPE d ∧ T.accepts aha = L

/-- Languages recognized by unmasked NoPE-AHAT (`main.tex:678-681`). -/
@[expose]
def InNoPE_AHAT {α : Type*} (L : Language α) : Prop :=
  ∃ (d s : ℕ) (T : Transformer α d s),
    T.layers.AllMode .unmasked ∧ T.pe = noPE d ∧ T.accepts aha = L

/-- Languages recognized by uniform AHAT (`AHAT[U]`, `main.tex:729-735`). -/
@[expose]
def InAHAT_U {α : Type*} (L : Language α) : Prop :=
  ∃ (d s : ℕ) (T : Transformer α d s),
    T.layers.AllUniform ∧ T.accepts aha = L

/-- Languages recognized by unmasked NoPE uniform AHAT. -/
@[expose]
def InNoPE_AHAT_U {α : Type*} (L : Language α) : Prop :=
  ∃ (d s : ℕ) (T : Transformer α d s),
    T.layers.AllMode .unmasked ∧ T.layers.AllUniform ∧ T.pe = noPE d ∧ T.accepts aha = L

/-- Languages recognized by SMAT (`main.tex:366-367`, `733-744`). -/
@[expose]
def InSMAT {α : Type*} (L : Language α) : Prop :=
  ∃ (d s : ℕ) (T : Transformer α d s), T.accepts softmax = L

/-- Languages recognized by unmasked SMAT with PEs. -/
@[expose]
def InUnmaskedSMAT_PE {α : Type*} (L : Language α) : Prop :=
  ∃ (d s : ℕ) (T : Transformer α d s),
    T.layers.AllMode .unmasked ∧ T.accepts softmax = L

/-- Languages recognized by unmasked NoPE-SMAT. -/
@[expose]
def InNoPE_SMAT {α : Type*} (L : Language α) : Prop :=
  ∃ (d s : ℕ) (T : Transformer α d s),
    T.layers.AllMode .unmasked ∧ T.pe = noPE d ∧ T.accepts softmax = L

/-! ### Parikh images and permutation invariance (`main.tex:404-406`, `678-696`) -/

/-- Parikh vector of a word `w : List α` (`main.tex:682-685`): counts occurrences of each symbol. -/
@[expose]
def parikh {α : Type*} [DecidableEq α] (w : List α) : α → ℕ :=
  fun a => w.count a

/-- Parikh image `𝒫(L) ⊆ ℕ^α` of a language `L`. -/
@[expose]
def parikhImage {α : Type*} [DecidableEq α] (L : Language α) : Set (α → ℕ) :=
  parikh '' (L : Set (List α))

/-- A language `L` is permutation-invariant (`main.tex:404-406`) iff membership is preserved
under arbitrary reorderings (`List.Perm`). -/
@[expose]
def IsPermutationInvariant {α : Type*} (L : Language α) : Prop :=
  ∀ w₁ w₂ : List α, w₁.Perm w₂ → (w₁ ∈ L ↔ w₂ ∈ L)

/-- A subset `R ⊆ (α → ℕ)` is semialgebraic (`main.tex:688-690`) iff it is the restriction to `ℕ^α`
of a real semialgebraic set `S ⊆ (α → ℝ)` (`TauCeti.IsSemialgebraic`). -/
@[expose]
def IsSemialgebraicNat {α : Type*} (R : Set (α → ℕ)) : Prop :=
  ∃ S : Set (α → ℝ), TauCeti.IsSemialgebraic S ∧
    ∀ v : α → ℕ, v ∈ R ↔ (fun a => (v a : ℝ)) ∈ S

/-- A language `L` has semialgebraic Parikh image (`main.tex:678-681`). -/
@[expose]
def HasSemialgebraicParikh {α : Type*} [DecidableEq α] (L : Language α) : Prop :=
  IsSemialgebraicNat (parikhImage L)

theorem parikh_perm_iff {α : Type*} [DecidableEq α] {w₁ w₂ : List α} :
    parikh w₁ = parikh w₂ ↔ w₁.Perm w₂ := by
  constructor
  · intro h
    exact List.perm_iff_count.mpr (fun a => congrFun h a)
  · intro h
    funext a
    exact h.count_eq a

/-- Every vector `v : α → ℕ` over a finite alphabet is realized as `parikh w` for some word `w`. -/
theorem exists_word_parikh {α : Type*} [Finite α] [DecidableEq α] (v : α → ℕ) :
    ∃ w : List α, parikh w = v := by
  have := Fintype.ofFinite α
  refine ⟨(Finset.univ : Finset α).toList.flatMap (fun a => List.replicate (v a) a), ?_⟩
  funext b
  have haux : ∀ l : List α, l.Nodup →
      (l.flatMap (fun a => List.replicate (v a) a)).count b = if b ∈ l then v b else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
      simp only [List.flatMap_cons, List.count_append, List.count_replicate, ih ht, List.mem_cons]
      by_cases hba : b = a
      · subst hba
        simp [ha]
      · simp [hba, Ne.symm hba]
  have hmem : b ∈ (Finset.univ : Finset α).toList := Finset.mem_toList.mpr (Finset.mem_univ b)
  simp [parikh, haux _ (Finset.nodup_toList _), hmem]

/-! ### Semantic evaluation and projection API -/

theorem softmax_eq_div {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    softmax x i = Real.exp (x i) / ∑ j : Fin n, Real.exp (x j) := rfl

theorem aha_eq_ite {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    aha x i = by
      classical
      exact
        let P := Finset.univ.filter (fun j : Fin n => ∀ k : Fin n, x k ≤ x j)
        if i ∈ P then (1 : ℝ) / (P.card : ℝ) else 0 := rfl

theorem dot_eq_sum {r : ℕ} (u v : Fin r → ℝ) :
    dot u v = ∑ k : Fin r, u k * v k := rfl

theorem AttentionLayer.score_eq_dot {r s : ℕ} (L : AttentionLayer r s) (u v : Fin r → ℝ) :
    L.score u v = dot (L.A.eval u) (L.B.eval v) := rfl

theorem AttentionLayer.eval_unmasked {r s n : ℕ} (L : AttentionLayer r s) (wt : WeightNormalizer)
    (x : Fin n → Fin r → ℝ) (i : Fin n) :
    L.eval wt .unmasked x i =
      L.C.eval (PiecewiseLinear.appendVec (x i)
        (fun c => ∑ j : Fin n, wt (fun j' => L.score (x i) (x j')) j * x j c)) := rfl

theorem AttentionLayer.eval_futureMasked {r s n : ℕ} (L : AttentionLayer r s)
    (wt : WeightNormalizer) (x : Fin n → Fin r → ℝ) (i : Fin n) :
    L.eval wt .futureMasked x i =
      L.C.eval (PiecewiseLinear.appendVec (x i)
        (fun c => ∑ j : Fin i.val,
          wt (fun j' : Fin i.val => L.score (x i) (x ⟨j'.val, j'.isLt.trans i.isLt⟩)) j *
            x ⟨j.val, j.isLt.trans i.isLt⟩ c)) := rfl

theorem PLAttentionLayer.score_eq_add {r s : ℕ} (L : PLAttentionLayer r s) (u v : Fin r → ℝ) :
    L.score u v = dot (L.A.eval u) (L.B.eval v) +
      L.bias.eval (PiecewiseLinear.appendVec u v) 0 := rfl

theorem PLAttentionLayer.eval_unmasked {r s n : ℕ} (L : PLAttentionLayer r s)
    (wt : WeightNormalizer) (x : Fin n → Fin r → ℝ) (i : Fin n) :
    L.eval wt .unmasked x i =
      L.C.eval (PiecewiseLinear.appendVec (x i)
        (fun c => ∑ j : Fin n, wt (fun j' => L.score (x i) (x j')) j * x j c)) := rfl

theorem PLAttentionLayer.eval_futureMasked {r s n : ℕ} (L : PLAttentionLayer r s)
    (wt : WeightNormalizer) (x : Fin n → Fin r → ℝ) (i : Fin n) :
    L.eval wt .futureMasked x i =
      L.C.eval (PiecewiseLinear.appendVec (x i)
        (fun c => ∑ j : Fin i.val,
          wt (fun j' : Fin i.val => L.score (x i) (x ⟨j'.val, j'.isLt.trans i.isLt⟩)) j *
            x ⟨j.val, j.isLt.trans i.isLt⟩ c)) := rfl

theorem LayerStack.allMode_nil (m : MaskMode) (d : ℕ) :
    (LayerStack.nil d).AllMode m ↔ True := by simp [LayerStack.AllMode]

theorem LayerStack.allMode_snoc {d r s : ℕ} (m : MaskMode) (prev : LayerStack d r)
    (layer : AttentionLayer r s) (mode : MaskMode) :
    (prev.snoc layer mode).AllMode m ↔ prev.AllMode m ∧ mode = m := by simp [LayerStack.AllMode]

theorem LayerStack.allUniform_nil (d : ℕ) :
    (LayerStack.nil d).AllUniform ↔ True := by simp [LayerStack.AllUniform]

theorem LayerStack.allUniform_snoc {d r s : ℕ} (prev : LayerStack d r)
    (layer : AttentionLayer r s) (mode : MaskMode) :
    (prev.snoc layer mode).AllUniform ↔ prev.AllUniform ∧ layer.IsUniform := by
  simp [LayerStack.AllUniform]

theorem PLLayerStack.eval_nil {d n : ℕ} (wt : WeightNormalizer) (x : Fin n → Fin d → ℝ) :
    (PLLayerStack.nil d).eval wt x = x := rfl

theorem PLLayerStack.eval_snoc {d r s n : ℕ} (prev : PLLayerStack d r)
    (layer : PLAttentionLayer r s) (mode : MaskMode) (wt : WeightNormalizer)
    (x : Fin n → Fin d → ℝ) :
    (prev.snoc layer mode).eval wt x = layer.eval wt mode (prev.eval wt x) := rfl

theorem PLLayerStack.allMode_nil (m : MaskMode) (d : ℕ) :
    (PLLayerStack.nil d).AllMode m ↔ True := by simp [PLLayerStack.AllMode]

theorem PLLayerStack.allMode_snoc {d r s : ℕ} (m : MaskMode) (prev : PLLayerStack d r)
    (layer : PLAttentionLayer r s) (mode : MaskMode) :
    (prev.snoc layer mode).AllMode m ↔ prev.AllMode m ∧ mode = m := by simp [PLLayerStack.AllMode]

theorem noPE_eq_zero (d i n : ℕ) : noPE d i n = 0 := rfl

theorem Transformer.inputSeq_eq_add {α : Type*} {d s : ℕ} (T : Transformer α d s) (w : List α)
    (i : Fin (w.length + 1)) (c : Fin d) :
    T.inputSeq w i c =
      T.tokenEm (if h : i.val < w.length then some (w[i.val]'h) else none) c +
        T.pe i.val (w.length + 1) c := rfl

theorem Transformer.eval_eq_layers {α : Type*} {d s : ℕ} (T : Transformer α d s)
    (wt : WeightNormalizer) (w : List α) :
    T.eval wt w = T.layers.eval wt (T.inputSeq w) := rfl

theorem Transformer.mem_accepts_iff {α : Type*} {d s : ℕ} (T : Transformer α d s)
    (wt : WeightNormalizer) (w : List α) :
    w ∈ T.accepts wt ↔ 0 < dot T.acceptVec (T.eval wt w (Fin.last w.length)) := Iff.rfl

theorem PLTransformer.inputSeq_eq_add {α : Type*} {d s : ℕ} (T : PLTransformer α d s) (w : List α)
    (i : Fin (w.length + 1)) (c : Fin d) :
    T.inputSeq w i c =
      T.tokenEm (if h : i.val < w.length then some (w[i.val]'h) else none) c +
        T.pe i.val (w.length + 1) c := rfl

theorem parikh_eq_count {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    parikh w a = w.count a := rfl

end Papers.arxiv_2509_24024
