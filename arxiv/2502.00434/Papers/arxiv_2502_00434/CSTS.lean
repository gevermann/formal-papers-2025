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

public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2502_00434.STS

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Layered Complete OBDDs and Commutative State Transition Systems

Formalization of layered complete OBDDs, symmetrization (`lemma:commutative`), periodic modulo
patterns (`moduloPattern`), the width-1 counterexample to `OBDDtoSTS`, the repaired `OBDDtoSTS`
simulation theorem for width `w ≥ 2`, and the literal-symmetric corollary from de Colnet, Szeider,
and Zhang (`arXiv:2502.00434`).

## Main declarations

- `Papers.«arxiv-2502.00434».LayeredNode`, `Papers.«arxiv-2502.00434».LayeredOBDD`: layered complete
  OBDDs with `LayeredOBDD.width`, `LayeredOBDD.step`, `LayeredOBDD.evalFrom`, `LayeredOBDD.eval`,
  `LayeredOBDD.reach`, `LayeredOBDD.IsCommutative`, and input-flip `LayeredOBDD.flip`.
- `Papers.«arxiv-2502.00434».LayeredOBDD.exists_commutative_of_isSymmetric`: symmetrization of a
  bounded-width layered complete OBDD computing a symmetric Boolean function (`lemma:commutative`).
- `Papers.«arxiv-2502.00434».LayeredOBDD.exists_moduloPattern`,
  `Papers.«arxiv-2502.00434».LayeredOBDD.exists_moduloPattern_pos`: modulo periodicity of
  unary-binary prefix transitions in commutative layered OBDDs (`moduloPattern`).
- `Papers.«arxiv-2502.00434».exists_symmetric_obdd_width_one_no_one_state_csts`: counterexample
  showing that `f(x₀) = x₀` has a width-1 OBDD yet no 1-state CSTS.
- `Papers.«arxiv-2502.00434».exists_csts_of_isSymmetric_obdd`,
  `Papers.«arxiv-2502.00434».exists_csts_modFlip_of_isLiteralSymmetric_obdd`: simulation of
  symmetric and literal-symmetric width-`w` (`2 ≤ w`) OBDDs by CSTSs with `≤ (w + 1) ^ 2 / 4`
  states.

## Source correspondence

- `lemma:commutative` (`arXiv:2502.00434`): `LayeredOBDD.exists_commutative_of_isSymmetric`.
- `moduloPattern` (`arXiv:2502.00434`): `LayeredOBDD.exists_moduloPattern`,
  `LayeredOBDD.exists_moduloPattern_pos`.
- `OBDDtoSTS` (`arXiv:2502.00434`): `exists_csts_of_isSymmetric_obdd`,
  `exists_csts_modFlip_of_isLiteralSymmetric_obdd`.

## Formalization notes

- In `OBDDtoSTS` (`arXiv:2502.00434`), the bound `⌊(w + 1)^2 / 4⌋` fails at width `w = 1` for
  `f(x₀) = x₀` (`exists_symmetric_obdd_width_one_no_one_state_csts`), and the product-state
  construction requires tracking `0`-counts in `[0, b]` and `1`-counts in `[0, a + m - 1]` with
  acceptance determined by length-`n` evaluation; `exists_csts_of_isSymmetric_obdd` assumes `2 ≤ w`.
-/

public section

namespace Papers.arxiv_2502_00434

/-! ## Section 1: Layered Complete OBDDs -/

section LayeredOBDD

/-- Node type at layer `i : Fin (n + 1)` of a layered complete OBDD with layer widths `w`:
decision nodes `Fin (w i)` for `i < n`, and sink values `Bool` for `i = n`. -/
@[expose] def LayeredNode {n : ℕ} (w : Fin n → ℕ) (i : Fin (n + 1)) : Type :=
  if h : i.val < n then Fin (w ⟨i.val, h⟩) else Bool

/-- Equivalence between layer `i.castSucc` nodes and `Fin (w i)`. -/
def LayeredNode.equivFin {n : ℕ} {w : Fin n → ℕ} (i : Fin n) :
    LayeredNode w i.castSucc ≃ Fin (w i) :=
  Equiv.cast (by simp [LayeredNode, i.isLt])

/-- Equivalence between sink-layer (`Fin.last n`) nodes and `Bool`. -/
def LayeredNode.equivBool {n : ℕ} {w : Fin n → ℕ} :
    LayeredNode w (Fin.last n) ≃ Bool :=
  Equiv.cast (by simp [LayeredNode])

/-- Cast equivalence between `LayeredNode` types at equal layer indices. -/
def LayeredNode.cast {n : ℕ} {w : Fin n → ℕ} {i j : Fin (n + 1)} (h : i = j) :
    LayeredNode w i ≃ LayeredNode w j :=
  Equiv.cast (congrArg (LayeredNode w) h)

@[simp] lemma LayeredNode.cast_rfl {n : ℕ} {w : Fin n → ℕ} {i : Fin (n + 1)} (u : LayeredNode w i) :
    LayeredNode.cast rfl u = u := by rfl
lemma LayeredNode.cast_self {n : ℕ} {w : Fin n → ℕ} {i : Fin (n + 1)} (h : i = i)
    (u : LayeredNode w i) : LayeredNode.cast h u = u := by rfl
@[simp] lemma LayeredNode.cast_cast {n : ℕ} {w : Fin n → ℕ} {i j k : Fin (n + 1)}
    (hij : i = j) (hjk : j = k) (u : LayeredNode w i) :
    LayeredNode.cast hjk (LayeredNode.cast hij u) = LayeredNode.cast (hij.trans hjk) u := by
  subst hij; subst hjk; rfl
private lemma fin_eq_castSucc_or_last {n : ℕ} (i : Fin (n + 1)) :
    (∃ j : Fin n, i = j.castSucc) ∨ i = Fin.last n :=
  if h : i.val < n then Or.inl ⟨⟨i.val, h⟩, Fin.ext rfl⟩
  else Or.inr (Fin.ext (by simp [Fin.val_last]; omega))

/-- A complete ordered binary decision diagram (OBDD) over `n` Boolean variables, organized into
decision layers `0, 1, ..., n - 1` and sink layer `n`. -/
structure LayeredOBDD (n : ℕ) where
  /-- Number of decision nodes at each variable layer `i : Fin n`. -/
  levelWidth : Fin n → ℕ
  /-- Root node at layer `0`. -/
  root : LayeredNode levelWidth 0
  /-- `0`-edge transition from layer `i` to layer `i + 1`. -/
  f0 : (i : Fin n) → Fin (levelWidth i) → LayeredNode levelWidth i.succ
  /-- `1`-edge transition from layer `i` to layer `i + 1`. -/
  f1 : (i : Fin n) → Fin (levelWidth i) → LayeredNode levelWidth i.succ

/-- Width of a layered OBDD, defined as the maximum layer width across all `n` variable layers. -/
def LayeredOBDD.width {n : ℕ} (D : LayeredOBDD n) : ℕ := Finset.univ.sup D.levelWidth
lemma LayeredOBDD.levelWidth_le_width {n : ℕ} (D : LayeredOBDD n) (i : Fin n) :
    D.levelWidth i ≤ D.width := Finset.le_sup (Finset.mem_univ i)

/-- Single-bit transition from decision node `u` at layer `i` along bit `b`. -/
def LayeredOBDD.step {n : ℕ} (D : LayeredOBDD n) (i : Fin n) (b : Bool)
    (u : Fin (D.levelWidth i)) : LayeredNode D.levelWidth i.succ :=
  if b then D.f1 i u else D.f0 i u
@[simp, grind =] lemma LayeredOBDD.step_false {n : ℕ} (D : LayeredOBDD n) (i : Fin n)
    (u : Fin (D.levelWidth i)) : D.step i false u = D.f0 i u := by rfl
@[simp, grind =] lemma LayeredOBDD.step_true {n : ℕ} (D : LayeredOBDD n) (i : Fin n)
    (u : Fin (D.levelWidth i)) : D.step i true u = D.f1 i u := by rfl

/-- Single-bit transition taking `u` directly as a `LayeredNode D.levelWidth i.castSucc`. -/
def LayeredOBDD.stepNode {n : ℕ} (D : LayeredOBDD n) (i : Fin n) (b : Bool)
    (u : LayeredNode D.levelWidth i.castSucc) : LayeredNode D.levelWidth i.succ :=
  D.step i b (LayeredNode.equivFin i u)
private lemma stepNode_cast {n : ℕ} (D : LayeredOBDD n) {i j : Fin n} (h : i = j) (b : Bool)
    (u : LayeredNode D.levelWidth i.castSucc) :
    D.stepNode j b (LayeredNode.cast (congrArg Fin.castSucc h) u) =
      LayeredNode.cast (congrArg Fin.succ h) (D.stepNode i b u) := by subst h; rfl

/-- Evaluate a layered OBDD `D` starting from node `u` at layer `i` on the remaining coordinates
`i, i + 1, ..., n - 1` of `x`. -/
def LayeredOBDD.evalFrom {n : ℕ} (D : LayeredOBDD n) (i : Fin (n + 1))
    (u : LayeredNode D.levelWidth i) (x : Fin n → Bool) : Bool :=
  if h : i.val < n then
    let i' : Fin n := ⟨i.val, h⟩
    D.evalFrom i'.succ (D.stepNode i' (x i') (LayeredNode.cast (Fin.ext rfl) u)) x
  else
    LayeredNode.equivBool (LayeredNode.cast (Fin.ext (by simp [Fin.val_last]; omega)) u)
termination_by n - i.val
decreasing_by simp only [Fin.val_succ]; omega

@[simp] lemma LayeredOBDD.evalFrom_last {n : ℕ} (D : LayeredOBDD n)
    (u : LayeredNode D.levelWidth (Fin.last n)) (x : Fin n → Bool) :
    D.evalFrom (Fin.last n) u x = LayeredNode.equivBool u := by
  rw [LayeredOBDD.evalFrom.eq_1]
  simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, LayeredNode.cast_self]
@[simp] lemma LayeredOBDD.evalFrom_castSucc {n : ℕ} (D : LayeredOBDD n) (i : Fin n)
    (u : LayeredNode D.levelWidth i.castSucc) (x : Fin n → Bool) :
    D.evalFrom i.castSucc u x = D.evalFrom i.succ (D.stepNode i (x i) u) x := by
  rw [LayeredOBDD.evalFrom.eq_1]
  simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte, LayeredNode.cast_self]

/-- `evalFrom` depends only on the suffix coordinates `j ≥ i`. -/
lemma LayeredOBDD.evalFrom_congr {n : ℕ} (D : LayeredOBDD n) (i : Fin (n + 1))
    (u : LayeredNode D.levelWidth i) {x y : Fin n → Bool}
    (hxy : ∀ j : Fin n, i.val ≤ j.val → x j = y j) : D.evalFrom i u x = D.evalFrom i u y := by
  suffices h : ∀ (k : ℕ) (i : Fin (n + 1)) (_hk : n - i.val = k)
      (u : LayeredNode D.levelWidth i),
      (∀ j : Fin n, i.val ≤ j.val → x j = y j) → D.evalFrom i u x = D.evalFrom i u y from
    h (n - i.val) i rfl u hxy
  intro k; induction k with
  | zero =>
    intro i hk u _; have hi : i = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
    subst hi; simp only [LayeredOBDD.evalFrom_last]
  | succ k ih =>
    intro i hk u hcongr; rcases fin_eq_castSucc_or_last i with ⟨i', rfl⟩ | rfl
    · rw [D.evalFrom_castSucc, D.evalFrom_castSucc, hcongr i' (Nat.le_refl _)]
      exact ih i'.succ (by simp [Fin.val_succ] at hk ⊢; omega) _
        fun j hj ↦ hcongr j (by simp [Fin.val_succ] at hj ⊢; omega)
    · simp only [Fin.val_last, Nat.sub_self] at hk; omega

/-- Evaluate a layered OBDD `D` on a Boolean input `x : Fin n → Bool`. -/
def LayeredOBDD.eval {n : ℕ} (D : LayeredOBDD n) (x : Fin n → Bool) : Bool := D.evalFrom 0 D.root x

/-- Extended transition function of `D` starting from node `u` at layer `i` along list `l`. -/
def LayeredOBDD.reachFrom {n : ℕ} (D : LayeredOBDD n) (i : Fin (n + 1))
    (u : LayeredNode D.levelWidth i) (l : List Bool) (hl : i.val + l.length ≤ n) :
    LayeredNode D.levelWidth ⟨i.val + l.length, Nat.lt_succ_of_le hl⟩ :=
  match l with
  | [] => LayeredNode.cast (by ext; simp) u
  | b :: l =>
    let idx : Fin n := ⟨i.val, by simp only [List.length_cons] at hl; omega⟩
    let v : LayeredNode D.levelWidth idx.succ :=
      D.stepNode idx b (LayeredNode.cast (by ext; rfl) u)
    have hl' : idx.succ.val + l.length ≤ n := by
      simp only [idx, Fin.val_succ]; simp only [List.length_cons] at hl; omega
    LayeredNode.cast (by ext; simp [idx, Nat.add_assoc, Nat.add_comm 1 l.length])
      (D.reachFrom idx.succ v l hl')

@[simp] lemma LayeredOBDD.reachFrom_nil {n : ℕ} (D : LayeredOBDD n) (i : Fin (n + 1))
    (u : LayeredNode D.levelWidth i) (hl : i.val + ([] : List Bool).length ≤ n) :
    D.reachFrom i u [] hl = LayeredNode.cast (by ext; simp) u := by rfl
lemma LayeredOBDD.reachFrom_cons {n : ℕ} (D : LayeredOBDD n) (i : Fin (n + 1))
    (u : LayeredNode D.levelWidth i) (b : Bool) (l : List Bool)
    (hl : i.val + (b :: l).length ≤ n) :
    D.reachFrom i u (b :: l) hl =
      let idx : Fin n := ⟨i.val, by simp only [List.length_cons] at hl; omega⟩
      LayeredNode.cast (by ext; simp [idx, Nat.add_assoc, Nat.add_comm 1 l.length])
        (D.reachFrom idx.succ (D.stepNode idx b (LayeredNode.cast (by ext; rfl) u)) l
          (by simp only [idx, Fin.val_succ]; simp only [List.length_cons] at hl; omega)) := by rfl
private lemma reachFrom_cast {n : ℕ} (D : LayeredOBDD n) {i j : Fin (n + 1)} (h : i = j)
    (u : LayeredNode D.levelWidth i) (l : List Bool)
    (hi : i.val + l.length ≤ n) (hj : j.val + l.length ≤ n) :
    D.reachFrom j (LayeredNode.cast h u) l hj =
      LayeredNode.cast (by ext; simp [h]) (D.reachFrom i u l hi) := by subst h; rfl
private lemma reachFrom_cast_idx {n : ℕ} (D : LayeredOBDD n) {i j : Fin (n + 1)} (h : i = j)
    (u : LayeredNode D.levelWidth i) (l : List Bool)
    (hi : i.val + l.length ≤ n) (hj : j.val + l.length ≤ n) :
    D.reachFrom i u l hi =
      LayeredNode.cast (by ext; simp [h]) (D.reachFrom j (LayeredNode.cast h u) l hj) := by
  subst h; rfl
private lemma reachFrom_list_congr {n : ℕ} (D : LayeredOBDD n) (i : Fin (n + 1))
    (u : LayeredNode D.levelWidth i) {l₁ l₂ : List Bool} (hl : l₁ = l₂)
    (h₁ : i.val + l₁.length ≤ n) (h₂ : i.val + l₂.length ≤ n) :
    D.reachFrom i u l₁ h₁ = LayeredNode.cast (by subst hl; rfl) (D.reachFrom i u l₂ h₂) := by
  subst hl; rfl

lemma LayeredOBDD.reachFrom_append {n : ℕ} (D : LayeredOBDD n) (i : Fin (n + 1))
    (u : LayeredNode D.levelWidth i) (l₁ l₂ : List Bool)
    (hl : i.val + (l₁ ++ l₂).length ≤ n) :
    D.reachFrom i u (l₁ ++ l₂) hl =
      LayeredNode.cast (by ext; simp [Nat.add_assoc])
        (D.reachFrom ⟨i.val + l₁.length, by simp only [List.length_append] at hl; omega⟩
          (D.reachFrom i u l₁ (by simp only [List.length_append] at hl; omega))
          l₂ (by simp only [List.length_append] at hl; dsimp; omega)) := by
  induction l₁ generalizing i u with
  | nil =>
    simp only [List.nil_append, LayeredOBDD.reachFrom_nil]
    exact reachFrom_cast_idx D (Fin.ext (by simp) : i = ⟨i.val + ([] : List Bool).length, _⟩)
      u l₂ hl (by simp only [List.length_nil, Nat.add_zero] at hl ⊢; exact hl)
  | cons b l₁ ih =>
    simp only [List.cons_append, LayeredOBDD.reachFrom_cons]
    have hl' : (⟨i.val, by simp only [List.length_cons, List.length_append] at hl; omega⟩ :
        Fin n).succ.val + (l₁ ++ l₂).length ≤ n := by
      simp only [Fin.val_succ, List.length_cons, List.length_append] at hl ⊢; omega
    have ih' := ih _ (D.stepNode _ b (LayeredNode.cast (by ext; rfl) u)) hl'
    rw [ih']
    have hfin : (⟨(⟨i.val, by simp only [List.length_cons, List.length_append] at hl; omega⟩ :
        Fin n).succ.val + l₁.length, by simp only [List.length_append] at hl'; omega⟩ :
        Fin (n + 1)) = ⟨i.val + (b :: l₁).length, by
        simp only [List.length_cons, List.length_append] at hl ⊢; omega⟩ := by
      ext; simp [Nat.add_assoc, Nat.add_comm 1 l₁.length]
    rw [reachFrom_cast D hfin _ l₂
      (by simp only [Fin.val_succ, List.length_append] at hl' ⊢; omega)
      (by simp only [List.length_cons, List.length_append] at hl ⊢; omega)]
    simp only [LayeredNode.cast_cast]

/-- Extended transition function `δ_D` of a layered OBDD `D` starting from `D.root`. -/
def LayeredOBDD.reach {n : ℕ} (D : LayeredOBDD n) (l : List Bool) (hl : l.length ≤ n) :
    LayeredNode D.levelWidth ⟨l.length, Nat.lt_succ_of_le hl⟩ :=
  LayeredNode.cast (by ext; simp)
    (D.reachFrom 0 D.root l (by simp only [Fin.val_zero, Nat.zero_add]; exact hl))

lemma LayeredOBDD.reach_eq_reachFrom {n : ℕ} (D : LayeredOBDD n) (l : List Bool)
    (hl : l.length ≤ n) :
    D.reach l hl =
      LayeredNode.cast (by ext; simp)
        (D.reachFrom 0 D.root l (by simp only [Fin.val_zero, Nat.zero_add]; exact hl)) := by rfl

@[simp]
lemma LayeredOBDD.reach_nil {n : ℕ} (D : LayeredOBDD n) (hl : ([] : List Bool).length ≤ n) :
    D.reach [] hl = D.root := by
  rw [LayeredOBDD.reach_eq_reachFrom, LayeredOBDD.reachFrom_nil, LayeredNode.cast_cast]
  rfl

private lemma reach_list_congr {n : ℕ} (D : LayeredOBDD n) {l₁ l₂ : List Bool} (hl : l₁ = l₂)
    (h₁ : l₁.length ≤ n) (h₂ : l₂.length ≤ n) :
    D.reach l₁ h₁ = LayeredNode.cast (by subst hl; rfl) (D.reach l₂ h₂) := by
  subst hl; rfl

lemma LayeredOBDD.reach_append {n : ℕ} (D : LayeredOBDD n) (l₁ l₂ : List Bool)
    (hl : (l₁ ++ l₂).length ≤ n) :
    D.reach (l₁ ++ l₂) hl =
      LayeredNode.cast (by ext; simp)
        (D.reachFrom
          ⟨l₁.length, Nat.lt_succ_of_le (by simp only [List.length_append] at hl; omega)⟩
          (D.reach l₁ (by simp only [List.length_append] at hl; omega))
          l₂ (by simp only [List.length_append] at hl; dsimp; omega)) := by
  simp only [LayeredOBDD.reach_eq_reachFrom]
  rw [LayeredOBDD.reachFrom_append]
  rw [reachFrom_cast D (Fin.ext (by simp)) _ l₂
    (by simp only [Fin.val_zero, Nat.zero_add]; simp [List.length_append] at hl; omega)
    (by simp [List.length_append] at hl; omega)]
  simp only [LayeredNode.cast_cast]

lemma LayeredOBDD.reach_append_singleton {n : ℕ} (D : LayeredOBDD n) (l : List Bool) (b : Bool)
    (hl : (l ++ [b]).length ≤ n) :
    D.reach (l ++ [b]) hl =
      let idx : Fin n :=
        ⟨l.length, by simp only [List.length_append, List.length_singleton] at hl; omega⟩
      LayeredNode.cast (by ext; dsimp [idx]; simp)
        (D.stepNode idx b (LayeredNode.cast (by ext; rfl) (D.reach l
          (by simp only [List.length_append, List.length_singleton] at hl; omega)))) := by
  rw [D.reach_append l [b] hl, LayeredOBDD.reachFrom_cons]
  dsimp only
  rw [LayeredOBDD.reachFrom_nil]
  simp only [LayeredNode.cast_cast]

private lemma drop_ofFn_succ {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (List.ofFn x).drop i.val = x i :: (List.ofFn x).drop (i.val + 1) := by
  have hlt : i.val < (List.ofFn x).length := by simp [i.isLt]
  rw [List.drop_eq_getElem_cons hlt]; simp

/-- Relating `D.evalFrom` to `D.reachFrom` on the remaining suffix of `List.ofFn x`. -/
lemma LayeredOBDD.evalFrom_eq_reachFrom {n : ℕ} (D : LayeredOBDD n) (i : Fin (n + 1))
    (u : LayeredNode D.levelWidth i) (x : Fin n → Bool) :
    D.evalFrom i u x =
      LayeredNode.equivBool
        (LayeredNode.cast (by ext; simp [Fin.val_last]; omega)
          (D.reachFrom i u ((List.ofFn x).drop i.val)
            (by simp only [List.length_drop, List.length_ofFn]; omega))) := by
  suffices h : ∀ (k : ℕ) (i : Fin (n + 1)) (_hk : i.val + k = n)
      (u : LayeredNode D.levelWidth i),
      D.evalFrom i u x =
        LayeredNode.equivBool (LayeredNode.cast (by ext; simp [Fin.val_last]; omega)
          (D.reachFrom i u ((List.ofFn x).drop i.val)
            (by simp only [List.length_drop, List.length_ofFn]; omega))) from
    h (n - i.val) i (by omega) u
  intro k
  induction k with
  | zero =>
    intro i hk u
    have hi : i = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
    subst hi; simp only [LayeredOBDD.evalFrom_last]
    have hdrop : (List.ofFn x).drop (Fin.last n).val = [] :=
      List.drop_eq_nil_of_le (by simp [Fin.val_last])
    rw [reachFrom_list_congr D (Fin.last n) u hdrop _ (by simp [Fin.val_last]),
      LayeredOBDD.reachFrom_nil]
    simp only [LayeredNode.cast_cast, LayeredNode.cast_self]
  | succ k ih =>
    intro i hk u
    rcases fin_eq_castSucc_or_last i with ⟨i', rfl⟩ | rfl
    · rw [D.evalFrom_castSucc]
      have hdrop : (List.ofFn x).drop i'.castSucc.val =
          x i' :: (List.ofFn x).drop i'.succ.val := by simpa using drop_ofFn_succ x i'
      have hlen2 : i'.castSucc.val + (x i' :: (List.ofFn x).drop i'.succ.val).length ≤ n := by
        simp only [List.length_cons, List.length_drop, List.length_ofFn, Fin.val_castSucc,
          Fin.val_succ]; omega
      rw [reachFrom_list_congr D i'.castSucc u hdrop _ hlen2, LayeredOBDD.reachFrom_cons]
      have ih' := ih i'.succ (by simp [Fin.val_succ] at hk ⊢; omega) (D.stepNode i' (x i') u)
      rw [ih']; dsimp only
      simp only [LayeredNode.cast_cast]
      have hid : (⟨i'.castSucc.val, by
          simp only [List.length_cons, List.length_drop, List.length_ofFn, Fin.val_castSucc,
            Fin.val_succ] at hlen2 ⊢; omega⟩ : Fin n) = i' := Fin.ext rfl
      have hrf : D.reachFrom i'.succ (D.stepNode i' (x i') u) ((List.ofFn x).drop i'.succ.val)
            (by simp only [List.length_drop, List.length_ofFn, Fin.val_succ]; omega) =
          LayeredNode.cast (by ext; simp)
            (D.reachFrom (⟨i'.castSucc.val, by
              simp only [List.length_cons, List.length_drop, List.length_ofFn, Fin.val_castSucc,
                Fin.val_succ] at hlen2 ⊢; omega⟩ : Fin n).succ
              (D.stepNode ⟨i'.castSucc.val, by
                simp only [List.length_cons, List.length_drop, List.length_ofFn, Fin.val_castSucc,
                  Fin.val_succ] at hlen2 ⊢; omega⟩ (x i') (LayeredNode.cast (by ext; rfl) u))
              ((List.ofFn x).drop i'.succ.val)
              (by simp only [Fin.val_succ, Fin.val_castSucc, List.length_drop, List.length_ofFn]
                  omega)) := by
        have hstep : D.stepNode ⟨i'.castSucc.val, by
            simp only [List.length_cons, List.length_drop, List.length_ofFn, Fin.val_castSucc,
              Fin.val_succ] at hlen2 ⊢; omega⟩ (x i') (LayeredNode.cast (by ext; rfl) u) =
            D.stepNode i' (x i') u := by rfl
        rw [hstep]
        exact reachFrom_cast_idx D (congrArg Fin.succ hid.symm) _ _ _ _
      rw [hrf]; simp only [LayeredNode.cast_cast]
    · simp only [Fin.val_last] at hk; omega

/-- Evaluation `D.eval x` equals the sink reached by `D.reach (List.ofFn x)`. -/
theorem LayeredOBDD.eval_eq_reach {n : ℕ} (D : LayeredOBDD n) (x : Fin n → Bool) :
    D.eval x =
      LayeredNode.equivBool
        (LayeredNode.cast (by ext; simp [Fin.val_last]) (D.reach (List.ofFn x) (by simp))) := by
  rw [LayeredOBDD.eval, D.evalFrom_eq_reachFrom 0 D.root x, LayeredOBDD.reach_eq_reachFrom]
  congr 1; simp only [LayeredNode.cast_cast]
  have hdrop : (List.ofFn x).drop (0 : Fin (n + 1)).val = List.ofFn x := by simp
  rw [reachFrom_list_congr D 0 D.root hdrop _ (by simp)]
  simp only [LayeredNode.cast_cast]

/-- A layered OBDD `D` is commutative when at every layer `i` with `i + 1 < n` and every node
`u` at layer `i`, taking `0` then `1` reaches the same node at layer `i + 2` as taking `1` then
`0`. -/
def LayeredOBDD.IsCommutative {n : ℕ} (D : LayeredOBDD n) : Prop :=
  ∀ (i : Fin n) (hi : i.val + 1 < n) (u : Fin (D.levelWidth i)),
    D.stepNode ⟨i.val + 1, hi⟩ true (D.f0 i u) =
      D.stepNode ⟨i.val + 1, hi⟩ false (D.f1 i u)

lemma LayeredOBDD.IsCommutative.stepNode_comm {n : ℕ} {D : LayeredOBDD n}
    (hcomm : D.IsCommutative) (i : Fin n) (hi : i.val + 1 < n) (b₁ b₂ : Bool)
    (u : LayeredNode D.levelWidth i.castSucc) :
    D.stepNode ⟨i.val + 1, hi⟩ b₂ (D.stepNode i b₁ u) =
      D.stepNode ⟨i.val + 1, hi⟩ b₁ (D.stepNode i b₂ u) := by
  cases b₁ <;> cases b₂
  · rfl
  · exact hcomm i hi (LayeredNode.equivFin i u)
  · exact (hcomm i hi (LayeredNode.equivFin i u)).symm
  · rfl

private lemma reachFrom_castSucc_cons {n : ℕ} (D : LayeredOBDD n) (i0 : Fin n)
    (u : LayeredNode D.levelWidth i0.castSucc) (b : Bool) (l : List Bool)
    (hl : i0.castSucc.val + (b :: l).length ≤ n) :
    D.reachFrom i0.castSucc u (b :: l) hl =
      LayeredNode.cast (Fin.ext (by simp [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 l.length]))
        (D.reachFrom i0.succ (D.stepNode i0 b u) l
          (by simp only [Fin.val_succ, Fin.val_castSucc, List.length_cons] at hl ⊢; omega)) := by
  rw [LayeredOBDD.reachFrom_cons]; dsimp only
  have hid : (⟨i0.castSucc.val, i0.isLt⟩ : Fin n) = i0 := Fin.ext rfl
  have hs : D.stepNode ⟨i0.castSucc.val, i0.isLt⟩ b (LayeredNode.cast (by ext; rfl) u) =
      D.stepNode i0 b u := by rfl
  rw [hs, reachFrom_cast_idx D (congrArg Fin.succ hid) _ l _
    (by simp only [Fin.val_succ, Fin.val_castSucc, List.length_cons] at hl ⊢; omega)]
  simp only [LayeredNode.cast_self]

private lemma reachFrom_cons_cons_swap {n : ℕ} {D : LayeredOBDD n} (hcomm : D.IsCommutative)
    (i : Fin (n + 1)) (u : LayeredNode D.levelWidth i) (b₁ b₂ : Bool) (l : List Bool)
    (h₁ : i.val + (b₂ :: b₁ :: l).length ≤ n) (h₂ : i.val + (b₁ :: b₂ :: l).length ≤ n) :
    D.reachFrom i u (b₂ :: b₁ :: l) h₁ =
      LayeredNode.cast (by ext; simp) (D.reachFrom i u (b₁ :: b₂ :: l) h₂) := by
  have hi : i.val < n := by simp only [List.length_cons] at h₁; omega
  have hi1 : i.val + 1 < n := by simp only [List.length_cons] at h₁; omega
  obtain ⟨i0, rfl⟩ : ∃ i0 : Fin n, i = i0.castSucc := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  let i1 : Fin n := ⟨i0.val + 1, hi1⟩
  have hi01 : i0.succ = i1.castSucc := Fin.ext rfl
  have hl1 : i0.succ.val + (b₁ :: l).length ≤ n := by
    simp only [Fin.val_succ, List.length_cons, Fin.val_castSucc] at h₁ ⊢; omega
  have hl2 : i0.succ.val + (b₂ :: l).length ≤ n := by
    simp only [Fin.val_succ, List.length_cons, Fin.val_castSucc] at h₂ ⊢; omega
  rw [reachFrom_castSucc_cons, reachFrom_castSucc_cons]
  rw [reachFrom_cast_idx D hi01 (D.stepNode i0 b₂ u) (b₁ :: l) hl1 (hi01 ▸ hl1),
    reachFrom_cast_idx D hi01 (D.stepNode i0 b₁ u) (b₂ :: l) hl2 (hi01 ▸ hl2)]
  rw [reachFrom_castSucc_cons, reachFrom_castSucc_cons]
  have hsw : D.stepNode i1 b₁ (LayeredNode.cast hi01 (D.stepNode i0 b₂ u)) =
      D.stepNode i1 b₂ (LayeredNode.cast hi01 (D.stepNode i0 b₁ u)) :=
    hcomm.stepNode_comm i0 hi1 b₂ b₁ u
  simp only [LayeredNode.cast_cast]
  rw [hsw]

/-- In a commutative layered OBDD, `reachFrom` is invariant under list permutations. -/
theorem LayeredOBDD.IsCommutative.reachFrom_perm {n : ℕ} {D : LayeredOBDD n}
    (hcomm : D.IsCommutative) (i : Fin (n + 1)) (u : LayeredNode D.levelWidth i)
    {l₁ l₂ : List Bool} (hp : l₁.Perm l₂)
    (h₁ : i.val + l₁.length ≤ n) (h₂ : i.val + l₂.length ≤ n) :
    D.reachFrom i u l₁ h₁ =
      LayeredNode.cast (by ext; simp [hp.length_eq]) (D.reachFrom i u l₂ h₂) := by
  induction hp generalizing i u with
  | nil => rfl
  | @cons b l₁ l₂ hp ih =>
    simp only [LayeredOBDD.reachFrom_cons]
    let idx : Fin n := ⟨i.val, by simp only [List.length_cons] at h₁; omega⟩
    have ih' := ih idx.succ (D.stepNode idx b (LayeredNode.cast (by ext; rfl) u))
      (by simp only [idx, Fin.val_succ, List.length_cons] at h₁ ⊢; omega)
      (by simp only [idx, Fin.val_succ, List.length_cons] at h₂ ⊢; omega)
    rw [ih']; simp only [LayeredNode.cast_cast]; rfl
  | @swap b₁ b₂ l => exact reachFrom_cons_cons_swap hcomm i u b₁ b₂ l h₁ h₂
  | @trans l₁ l₂ l₃ hp₁ hp₂ ih₁ ih₂ =>
    have hmid : i.val + l₂.length ≤ n := by rw [← hp₁.length_eq]; exact h₁
    rw [ih₁ i u h₁ hmid, ih₂ i u hmid h₂]; simp only [LayeredNode.cast_cast]

/-- In a commutative layered OBDD, `reach` is invariant under list permutations. -/
theorem LayeredOBDD.IsCommutative.reach_perm {n : ℕ} {D : LayeredOBDD n}
    (hcomm : D.IsCommutative) {l₁ l₂ : List Bool} (hp : l₁.Perm l₂)
    (h₁ : l₁.length ≤ n) (h₂ : l₂.length ≤ n) :
    D.reach l₁ h₁ = LayeredNode.cast (by ext; simp [hp.length_eq]) (D.reach l₂ h₂) := by
  simp only [LayeredOBDD.reach_eq_reachFrom]
  rw [hcomm.reachFrom_perm 0 D.root hp
    (by simp only [Fin.val_zero, Nat.zero_add]; exact h₁)
    (by simp only [Fin.val_zero, Nat.zero_add]; exact h₂)]
  simp only [LayeredNode.cast_cast]

/-- Flipping input bits of a layered OBDD `D` according to `φ` by swapping `f0` and `f1` at
flipped layers. -/
@[expose] def LayeredOBDD.flip {n : ℕ} (D : LayeredOBDD n) (φ : Fin n → Bool) : LayeredOBDD n where
  levelWidth := D.levelWidth
  root := D.root
  f0 i u := if φ i then D.f1 i u else D.f0 i u
  f1 i u := if φ i then D.f0 i u else D.f1 i u

@[simp]
lemma LayeredOBDD.flip_width {n : ℕ} (D : LayeredOBDD n) (φ : Fin n → Bool) :
    (D.flip φ).width = D.width := by rfl

lemma LayeredOBDD.flip_stepNode {n : ℕ} (D : LayeredOBDD n) (φ : Fin n → Bool) (i : Fin n)
    (b : Bool) (u : LayeredNode D.levelWidth i.castSucc) :
    (D.flip φ).stepNode i b u = D.stepNode i (xor b (φ i)) u := by
  dsimp only [LayeredOBDD.stepNode, LayeredOBDD.step, LayeredOBDD.flip]
  cases b <;> cases hφ : φ i <;> simp

/-- Evaluating `D.flip φ` on `x` agrees with evaluating `D` on `flipAssignment φ x`. -/
theorem LayeredOBDD.flip_eval {n : ℕ} (D : LayeredOBDD n) (φ x : Fin n → Bool) :
    (D.flip φ).eval x = D.eval (flipAssignment φ x) := by
  suffices h : ∀ (k : ℕ) (i : Fin (n + 1)) (_hk : n - i.val = k)
      (u : LayeredNode D.levelWidth i),
      (D.flip φ).evalFrom i u x = D.evalFrom i u (flipAssignment φ x) from
    h n 0 (by simp) D.root
  intro k
  induction k with
  | zero =>
    intro i hk u
    have hi : i = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
    subst hi
    have hL := LayeredOBDD.evalFrom_last (D.flip φ) u x
    rw [hL, LayeredOBDD.evalFrom_last]; rfl
  | succ k ih =>
    intro i hk u
    rcases fin_eq_castSucc_or_last i with ⟨i', rfl⟩ | rfl
    · have hL := LayeredOBDD.evalFrom_castSucc (D.flip φ) i' u x
      rw [hL, LayeredOBDD.evalFrom_castSucc, LayeredOBDD.flip_stepNode, flipAssignment_apply]
      exact ih i'.succ (by simp [Fin.val_succ] at hk ⊢; omega) _
    · simp only [Fin.val_last, Nat.sub_self] at hk; omega

end LayeredOBDD

/-! ## Section 2: Lemma `lemma:commutative` (line 552) -/

section CommutativeLemma

private def IsReachableNode {n : ℕ} (D : LayeredOBDD n) (i : Fin (n + 1))
    (u : LayeredNode D.levelWidth i) : Prop :=
  ∃ (l : List Bool) (hl : l.length = i.val),
    u = LayeredNode.cast (Fin.ext hl) (D.reach l (hl ▸ Nat.le_of_lt_succ i.isLt))

private lemma isReachableNode_root {n : ℕ} (D : LayeredOBDD n) : IsReachableNode D 0 D.root :=
  ⟨[], rfl, by rw [LayeredOBDD.reach_nil]; rfl⟩

private lemma isReachableNode_stepNode {n : ℕ} (D : LayeredOBDD n) {i : Fin n}
    {u : LayeredNode D.levelWidth i.castSucc} (hu : IsReachableNode D i.castSucc u) (b : Bool) :
    IsReachableNode D i.succ (D.stepNode i b u) := by
  rcases hu with ⟨l, hl, rfl⟩
  have hl' : (l ++ [b]).length = i.succ.val := by
    simp only [List.length_append, List.length_singleton, Fin.val_succ]
    simp only [Fin.val_castSucc] at hl; omega
  refine ⟨l ++ [b], hl', ?_⟩
  rw [D.reach_append_singleton l b (hl' ▸ Nat.le_of_lt_succ i.succ.isLt)]; dsimp only
  have hid : (⟨l.length, by have := i.isLt; simp only [Fin.val_castSucc] at hl; omega⟩ :
      Fin n) = i := Fin.ext hl
  rw [stepNode_cast D hid]; simp only [LayeredNode.cast_cast, LayeredNode.cast_self]

private lemma isReachableNode_cast {n : ℕ} (D : LayeredOBDD n) {i j : Fin (n + 1)} (h : i = j)
    {u : LayeredNode D.levelWidth i} (hu : IsReachableNode D i u) :
    IsReachableNode D j (LayeredNode.cast h u) := by
  subst h; exact hu

private def nodeSetoid {n : ℕ} (D : LayeredOBDD n) (i : Fin (n + 1)) :
    Setoid {u : LayeredNode D.levelWidth i // IsReachableNode D i u} where
  r u v := ∀ x : Fin n → Bool, D.evalFrom i u.1 x = D.evalFrom i v.1 x
  iseqv :=
    { refl := fun _ _ ↦ rfl
      symm := fun h x ↦ (h x).symm
      trans := fun h1 h2 x ↦ (h1 x).trans (h2 x) }

private lemma nodeSetoid_stepNode {n : ℕ} (D : LayeredOBDD n) (i : Fin n) (b : Bool)
    {u v : {w : LayeredNode D.levelWidth i.castSucc // IsReachableNode D i.castSucc w}}
    (huv : (nodeSetoid D i.castSucc).r u v) :
    (nodeSetoid D i.succ).r
      ⟨D.stepNode i b u.1, isReachableNode_stepNode D u.2 b⟩
      ⟨D.stepNode i b v.1, isReachableNode_stepNode D v.2 b⟩ := by
  intro x
  let x' : Fin n → Bool := Function.update x i b
  have hx' : x' i = b := Function.update_self i b x
  have hcongr : ∀ j : Fin n, i.succ.val ≤ j.val → x j = x' j := fun j hj ↦ by
    have hne : j ≠ i := fun h ↦ by subst h; simp [Fin.val_succ] at hj
    exact (Function.update_of_ne hne b x).symm
  calc
    D.evalFrom i.succ (D.stepNode i b u.1) x
        = D.evalFrom i.succ (D.stepNode i (x' i) u.1) x' := by
            rw [hx']; exact D.evalFrom_congr i.succ _ hcongr
    _ = D.evalFrom i.castSucc u.1 x' := (D.evalFrom_castSucc i u.1 x').symm
    _ = D.evalFrom i.castSucc v.1 x' := huv x'
    _ = D.evalFrom i.succ (D.stepNode i (x' i) v.1) x' := D.evalFrom_castSucc i v.1 x'
    _ = D.evalFrom i.succ (D.stepNode i b v.1) x := by
            rw [hx']; exact D.evalFrom_congr i.succ _ (fun j hj ↦ (hcongr j hj).symm)

private lemma evalFrom_reachable_eq {n : ℕ} (D : LayeredOBDD n) {f : (Fin n → Bool) → Bool}
    (heval : ∀ x, D.eval x = f x) {i : Fin (n + 1)} {u : LayeredNode D.levelWidth i}
    (l : List Bool) (hl : l.length = i.val)
    (hu_eq : u = LayeredNode.cast (Fin.ext hl) (D.reach l (hl ▸ Nat.le_of_lt_succ i.isLt)))
    (x : Fin n → Bool) :
    D.evalFrom i u x =
      f (fun j : Fin n ↦ if h : j.val < i.val then l[j.val]'(by rw [hl]; exact h) else x j) := by
  let z : Fin n → Bool := fun j ↦
    if h : j.val < i.val then l[j.val]'(by rw [hl]; exact h) else x j
  have hcongr : ∀ j : Fin n, i.val ≤ j.val → x j = z j := fun j hj ↦ by
    dsimp only [z]; split_ifs with hlt
    · omega
    · rfl
  rw [D.evalFrom_congr i u hcongr, ← heval z, D.evalFrom_eq_reachFrom i u z, D.eval_eq_reach z]
  congr 1
  have hdrop : List.ofFn z = l ++ (List.ofFn z).drop i.val := by
    refine List.ext_getElem (by simp [hl]; have := i.isLt; omega) fun k hk1 _ ↦ ?_
    by_cases hki : k < l.length
    · have hki' : k < i.val := by omega
      rw [List.getElem_append_left hki, List.getElem_ofFn]; simp [z, hki']
    · have hge : l.length ≤ k := Nat.le_of_not_lt hki
      rw [List.getElem_append_right hge, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
      congr 1; ext; dsimp; omega
  have hlen_z : (l ++ (List.ofFn z).drop i.val).length ≤ n := by rw [← hdrop, List.length_ofFn]
  rw [reach_list_congr D hdrop (by simp) hlen_z, D.reach_append l ((List.ofFn z).drop i.val) hlen_z]
  simp only [LayeredNode.cast_cast]
  have hu_cast : LayeredNode.cast (Fin.ext hl).symm u =
      D.reach l (hl ▸ Nat.le_of_lt_succ i.isLt) := by
    rw [hu_eq, LayeredNode.cast_cast, LayeredNode.cast_self]
  have hlen1 : i.val + ((List.ofFn z).drop i.val).length ≤ n := by
    simp only [List.length_drop, List.length_ofFn]; have := i.isLt; omega
  have hlen2 : (⟨l.length, Nat.lt_succ_of_le (hl ▸ Nat.le_of_lt_succ i.isLt)⟩ : Fin (n + 1)).val +
      ((List.ofFn z).drop i.val).length ≤ n := by
    simp only [List.length_drop, List.length_ofFn]; omega
  rw [reachFrom_cast_idx D (Fin.ext hl).symm u ((List.ofFn z).drop i.val) hlen1 hlen2, hu_cast]
  simp only [LayeredNode.cast_cast]

private lemma stepNode_comm_setoid_of_isSymmetric {n : ℕ} (D : LayeredOBDD n)
    {f : (Fin n → Bool) → Bool} (hsym : IsSymmetric f) (heval : ∀ x, D.eval x = f x)
    (i : Fin n) (hi : i.val + 1 < n)
    (u : {w : LayeredNode D.levelWidth i.castSucc // IsReachableNode D i.castSucc w}) :
    (nodeSetoid D ⟨i.val + 2, Nat.succ_lt_succ hi⟩).r
      ⟨D.stepNode ⟨i.val + 1, hi⟩ true (D.stepNode i false u.1),
        show IsReachableNode D (⟨i.val + 1, hi⟩ : Fin n).succ _ from
          isReachableNode_stepNode D (isReachableNode_cast D
            (Fin.ext rfl : i.succ = (⟨i.val + 1, hi⟩ : Fin n).castSucc)
            (isReachableNode_stepNode D u.2 false)) true⟩
      ⟨D.stepNode ⟨i.val + 1, hi⟩ false (D.stepNode i true u.1),
        show IsReachableNode D (⟨i.val + 1, hi⟩ : Fin n).succ _ from
          isReachableNode_stepNode D (isReachableNode_cast D
            (Fin.ext rfl : i.succ = (⟨i.val + 1, hi⟩ : Fin n).castSucc)
            (isReachableNode_stepNode D u.2 true)) false⟩ := by
  intro x
  rcases u with ⟨u_val, l, hl, hu_eq⟩
  let i1 : Fin n := ⟨i.val + 1, hi⟩
  let i2 : Fin (n + 1) := ⟨i.val + 2, Nat.succ_lt_succ hi⟩
  let y01 : Fin n → Bool := Function.update (Function.update x i1 true) i false
  let y10 : Fin n → Bool := Function.update (Function.update x i1 false) i true
  have hne : i ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i1] at this
  have hcongr01 : ∀ j : Fin n, i2.val ≤ j.val → x j = y01 j := fun j hj ↦ by
    have hj0 : j ≠ i := fun h ↦ by subst h; simp [i2] at hj
    have hj1 : j ≠ i1 := fun h ↦ by subst h; simp [i1, i2] at hj
    simp only [y01, Function.update_of_ne hj0, Function.update_of_ne hj1]
  have hcongr10 : ∀ j : Fin n, i2.val ≤ j.val → x j = y10 j := fun j hj ↦ by
    have hj0 : j ≠ i := fun h ↦ by subst h; simp [i2] at hj
    have hj1 : j ≠ i1 := fun h ↦ by subst h; simp [i1, i2] at hj
    simp only [y10, Function.update_of_ne hj0, Function.update_of_ne hj1]
  let z01 : Fin n → Bool := fun j ↦
    if h : j.val < i.val then l[j.val]'(by rw [hl]; exact h) else y01 j
  let z10 : Fin n → Bool := fun j ↦
    if h : j.val < i.val then l[j.val]'(by rw [hl]; exact h) else y10 j
  have hswap : z01 ∘ Equiv.swap i i1 = z10 := by
    ext j; simp only [Function.comp_apply]
    by_cases hj : j = i
    · subst hj; rw [Equiv.swap_apply_left j i1]; dsimp only [z01, z10]
      have h1 : ¬ i1.val < j.val := by dsimp [i1]; omega
      simp [h1, y01, y10, hne.symm]
    · by_cases hj1 : j = i1
      · subst hj1; rw [Equiv.swap_apply_right i i1]; dsimp only [z01, z10]
        have h1 : ¬ i1.val < i.val := by dsimp [i1]; omega
        simp [h1, y01, y10, hne.symm]
      · rw [Equiv.swap_apply_of_ne_of_ne hj hj1]; dsimp only [z01, z10]
        by_cases hji : j.val < i.val
        · simp [hji]
        · simp [hji, y01, y10, hj, hj1]
  have hz01_eq : D.evalFrom i2 (D.stepNode i1 true (D.stepNode i false u_val)) x = f z01 := by
    have hc1 : ∀ j : Fin n, i2.val ≤ j.val → x j = z01 j := fun j hj ↦ by
      dsimp only [z01]
      have hnot : ¬ j.val < i.val := by dsimp [i2] at hj; omega
      simp [hnot, hcongr01 j hj]
    have hz_i : z01 i = false := by
      dsimp only [z01]; simp [y01]
    have hz_i1 : z01 i1 = true := by
      dsimp only [z01]; have hnot : ¬ i1.val < i.val := by dsimp [i1]; omega
      simp [hnot, y01, hne.symm]
    rw [D.evalFrom_congr i2 _ hc1]
    change D.evalFrom i1.succ (D.stepNode i1 true (D.stepNode i false u_val)) z01 = f z01
    rw [← hz_i1, ← D.evalFrom_castSucc]
    change D.evalFrom i.succ (D.stepNode i false u_val) z01 = f z01
    rw [← hz_i, ← D.evalFrom_castSucc, evalFrom_reachable_eq D heval l hl hu_eq z01]
    simp only [Fin.val_castSucc]; congr 1; ext j; dsimp only [z01]; split_ifs <;> rfl
  have hz10_eq : D.evalFrom i2 (D.stepNode i1 false (D.stepNode i true u_val)) x = f z10 := by
    have hc1 : ∀ j : Fin n, i2.val ≤ j.val → x j = z10 j := fun j hj ↦ by
      dsimp only [z10]
      have hnot : ¬ j.val < i.val := by dsimp [i2] at hj; omega
      simp [hnot, hcongr10 j hj]
    have hz_i : z10 i = true := by
      dsimp only [z10]; simp [y10]
    have hz_i1 : z10 i1 = false := by
      dsimp only [z10]; have hnot : ¬ i1.val < i.val := by dsimp [i1]; omega
      simp [hnot, y10, hne.symm]
    rw [D.evalFrom_congr i2 _ hc1]
    change D.evalFrom i1.succ (D.stepNode i1 false (D.stepNode i true u_val)) z10 = f z10
    rw [← hz_i1, ← D.evalFrom_castSucc]
    change D.evalFrom i.succ (D.stepNode i true u_val) z10 = f z10
    rw [← hz_i, ← D.evalFrom_castSucc, evalFrom_reachable_eq D heval l hl hu_eq z10]
    simp only [Fin.val_castSucc]; congr 1; ext j; dsimp only [z10]; split_ifs <;> rfl
  rw [hz01_eq, hz10_eq, ← hswap]
  exact (hsym (Equiv.swap i i1) z01).symm

/-- `lemma:commutative`: any symmetric Boolean function computed by a layered complete OBDD `D`
is computed by a commutative layered complete OBDD of width at most `D.width`. -/
theorem LayeredOBDD.exists_commutative_of_isSymmetric {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hsym : IsSymmetric f) (D : LayeredOBDD n) (heval : ∀ x, D.eval x = f x) :
    ∃ D' : LayeredOBDD n, D'.IsCommutative ∧ D'.width ≤ D.width ∧ ∀ x, D'.eval x = f x := by
  classical
  have hfin : ∀ i : Fin (n + 1),
      Finite {w : LayeredNode D.levelWidth i // IsReachableNode D i w} := fun i ↦ by
    rcases fin_eq_castSucc_or_last i with ⟨i', rfl⟩ | rfl
    · have : Finite (LayeredNode D.levelWidth i'.castSucc) :=
        Finite.of_equiv _ (LayeredNode.equivFin i').symm
      exact Subtype.finite
    · have : Finite (LayeredNode D.levelWidth (Fin.last n)) :=
        Finite.of_equiv _ LayeredNode.equivBool.symm
      exact Subtype.finite
  let qType (i : Fin n) : Type := Quotient (nodeSetoid D i.castSucc)
  have hqFin : ∀ i : Fin n, Finite (qType i) := fun i ↦
    have := hfin i.castSucc; Quotient.finite (nodeSetoid D i.castSucc)
  let w' : Fin n → ℕ := fun i ↦ Nat.card (qType i)
  let eqv (i : Fin n) : qType i ≃ Fin (w' i) :=
    have := hqFin i; Finite.equivFin (qType i)
  let mkNodeFin (i : Fin n)
      (u : {w : LayeredNode D.levelWidth i.castSucc // IsReachableNode D i.castSucc w}) :
      LayeredNode w' i.castSucc :=
    (LayeredNode.equivFin i).symm (eqv i (Quotient.mk (nodeSetoid D i.castSucc) u))
  let mkNode (i : Fin (n + 1)) (u : {w : LayeredNode D.levelWidth i // IsReachableNode D i w}) :
      LayeredNode w' i :=
    if h : i.val < n then
      have hi : (⟨i.val, h⟩ : Fin n).castSucc = i := Fin.ext rfl
      LayeredNode.cast hi
        (mkNodeFin ⟨i.val, h⟩ ⟨LayeredNode.cast hi.symm u.1, isReachableNode_cast D hi.symm u.2⟩)
    else
      have hi : i = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
      LayeredNode.cast hi.symm (LayeredNode.equivBool.symm
        (LayeredNode.equivBool (LayeredNode.cast hi u.1)))
  have mkNode_castSucc (i : Fin n)
      (u : {w : LayeredNode D.levelWidth i.castSucc // IsReachableNode D i.castSucc w}) :
      mkNode i.castSucc u = mkNodeFin i u := by
    dsimp only [mkNode]
    simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte, LayeredNode.cast_self]
  have mkNode_last (u : {w : LayeredNode D.levelWidth (Fin.last n) //
      IsReachableNode D (Fin.last n) w}) :
      mkNode (Fin.last n) u = LayeredNode.equivBool.symm (LayeredNode.equivBool u.1) := by
    dsimp only [mkNode]
    simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, LayeredNode.cast_self]
  have mkNode_eq_iff (i : Fin (n + 1))
      (u v : {w : LayeredNode D.levelWidth i // IsReachableNode D i w}) :
      mkNode i u = mkNode i v ↔ (nodeSetoid D i).r u v := by
    rcases fin_eq_castSucc_or_last i with ⟨i', rfl⟩ | rfl
    · rw [mkNode_castSucc, mkNode_castSucc]
      dsimp only [mkNodeFin]
      rw [Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq, Quotient.eq (r := nodeSetoid D i'.castSucc)]
    · rw [mkNode_last, mkNode_last, Equiv.apply_eq_iff_eq]
      constructor
      · intro h x; simpa only [LayeredOBDD.evalFrom_last] using h
      · intro h; simpa only [LayeredOBDD.evalFrom_last] using h (fun _ ↦ false)
  let step' (i : Fin n) (b : Bool) (u' : Fin (w' i)) : LayeredNode w' i.succ :=
    Quotient.liftOn ((eqv i).symm u')
      (fun u ↦ mkNode i.succ ⟨D.stepNode i b u.1, isReachableNode_stepNode D u.2 b⟩)
      (fun _ _ huv ↦ (mkNode_eq_iff i.succ _ _).mpr (nodeSetoid_stepNode D i b huv))
  let D' : LayeredOBDD n :=
    { levelWidth := w'
      root := mkNode 0 ⟨D.root, isReachableNode_root D⟩
      f0 := fun i u' ↦ step' i false u'
      f1 := fun i u' ↦ step' i true u' }
  have hstepNode' (i : Fin n) (b : Bool)
      (u : {w : LayeredNode D.levelWidth i.castSucc // IsReachableNode D i.castSucc w}) :
      D'.stepNode i b (mkNode i.castSucc u) =
        mkNode i.succ ⟨D.stepNode i b u.1, isReachableNode_stepNode D u.2 b⟩ := by
    rw [mkNode_castSucc]
    cases b <;>
      dsimp only [LayeredOBDD.stepNode, LayeredOBDD.step, D', mkNodeFin, step'] <;>
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] <;>
      rfl
  refine ⟨D', ?_, ?_, ?_⟩
  · intro i hi u'
    let u := ((eqv i).symm u').out
    have hu_eq : Quotient.mk (nodeSetoid D i.castSucc) u = (eqv i).symm u' := Quotient.out_eq _
    have hf0 : D'.f0 i u' =
        mkNode i.succ ⟨D.stepNode i false u.1, isReachableNode_stepNode D u.2 false⟩ := by
      change step' i false u' = _; dsimp only [step']; rw [← hu_eq]; rfl
    have hf1 : D'.f1 i u' =
        mkNode i.succ ⟨D.stepNode i true u.1, isReachableNode_stepNode D u.2 true⟩ := by
      change step' i true u' = _; dsimp only [step']; rw [← hu_eq]; rfl
    rw [hf0, hf1]
    let i1 : Fin n := ⟨i.val + 1, hi⟩
    change D'.stepNode i1 true (mkNode i1.castSucc ⟨D.stepNode i false u.1,
        isReachableNode_stepNode D u.2 false⟩) =
      D'.stepNode i1 false (mkNode i1.castSucc ⟨D.stepNode i true u.1,
        isReachableNode_stepNode D u.2 true⟩)
    rw [hstepNode', hstepNode', mkNode_eq_iff]
    exact stepNode_comm_setoid_of_isSymmetric D hsym heval i hi u
  · refine Finset.sup_le fun i _ ↦ ?_
    have hle1 : w' i ≤ Nat.card {w : LayeredNode D.levelWidth i.castSucc //
        IsReachableNode D i.castSucc w} :=
      have := hfin i.castSucc
      Nat.card_le_card_of_surjective (Quotient.mk (nodeSetoid D i.castSucc)) Quotient.exists_rep
    have hle2 : Nat.card {w : LayeredNode D.levelWidth i.castSucc //
        IsReachableNode D i.castSucc w} ≤ D.levelWidth i := by
      have : Finite (LayeredNode D.levelWidth i.castSucc) :=
        Finite.of_equiv _ (LayeredNode.equivFin i).symm
      calc
        Nat.card {w : LayeredNode D.levelWidth i.castSucc // IsReachableNode D i.castSucc w}
            ≤ Nat.card (LayeredNode D.levelWidth i.castSucc) :=
              Nat.card_le_card_of_injective _ Subtype.val_injective
        _ = Nat.card (Fin (D.levelWidth i)) := Nat.card_congr (LayeredNode.equivFin i)
        _ = D.levelWidth i := Nat.card_fin _
    exact (hle1.trans hle2).trans (D.levelWidth_le_width i)
  · intro x
    rw [← heval x, LayeredOBDD.eval, LayeredOBDD.eval]
    suffices h : ∀ (k : ℕ) (i : Fin (n + 1)) (_hk : i.val + k = n)
        (u : {w : LayeredNode D.levelWidth i // IsReachableNode D i w}),
        D'.evalFrom i (mkNode i u) x = D.evalFrom i u.1 x from
      h n 0 (by simp) ⟨D.root, isReachableNode_root D⟩
    intro k
    induction k with
    | zero =>
      intro i hk u
      have hlast : i = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
      subst hlast
      rw [mkNode_last, LayeredOBDD.evalFrom_last, LayeredOBDD.evalFrom_last, Equiv.apply_symm_apply]
    | succ k ih =>
      intro i hk u
      rcases fin_eq_castSucc_or_last i with ⟨i', rfl⟩ | rfl
      · rw [LayeredOBDD.evalFrom_castSucc, LayeredOBDD.evalFrom_castSucc, hstepNode']
        exact ih i'.succ (by simp [Fin.val_succ] at hk ⊢; omega)
          ⟨D.stepNode i' (x i') u.1, isReachableNode_stepNode D u.2 (x i')⟩
      · simp only [Fin.val_last] at hk; omega

end CommutativeLemma

/-! ## Section 3: Lemma `moduloPattern` (line 560) -/

section ModuloPattern

private lemma reach_cast_eq_of_perm {n : ℕ} (D : LayeredOBDD n) (hcomm : D.IsCommutative)
    {l₁ l₂ : List Bool} (hp : l₁.Perm l₂) (h₁ : l₁.length ≤ n) (h₂ : l₂.length ≤ n)
    (heq₁ : l₁.length = n) (heq₂ : l₂.length = n) :
    LayeredNode.cast (Fin.ext (by simp [heq₁, Fin.val_last]) : _ = Fin.last n) (D.reach l₁ h₁) =
      LayeredNode.cast (Fin.ext (by simp [heq₂, Fin.val_last]) : _ = Fin.last n)
        (D.reach l₂ h₂) := by
  rw [hcomm.reach_perm hp h₁ h₂]; simp only [LayeredNode.cast_cast]

private lemma perm_interleave (A X B Y : List Bool) :
    ((A ++ X) ++ (B ++ Y)).Perm ((A ++ B) ++ (X ++ Y)) := by
  rw [List.append_assoc, List.append_assoc]
  exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)

/-- Refinement of `moduloPattern` when `w < n`, producing a strictly positive period `1 ≤ m`. -/
theorem LayeredOBDD.exists_moduloPattern_pos {n w : ℕ} {D : LayeredOBDD n}
    (hcomm : D.IsCommutative) (hwidth : D.width ≤ w) (hwn : w < n) :
    ∃ a b m : ℕ, 1 ≤ m ∧ a + m + b = w ∧
      ∀ x x' y y' : ℕ, (hxy : x + y = n) → (hx'y' : x' + y' = n) →
        a ≤ x → a ≤ x' → b ≤ y → b ≤ y' → x ≡ x' [MOD m] →
        LayeredNode.cast (Fin.ext (by simp [hxy, Fin.val_last]) : _ = Fin.last n)
            (D.reach (List.replicate x true ++ List.replicate y false) (by simp [hxy])) =
          LayeredNode.cast (Fin.ext (by simp [hx'y', Fin.val_last]) : _ = Fin.last n)
            (D.reach (List.replicate x' true ++ List.replicate y' false) (by simp [hx'y'])) := by
  let wIdx : Fin n := ⟨w, hwn⟩
  let f : Fin (w + 1) → Fin (D.levelWidth wIdx) := fun k ↦
    LayeredNode.equivFin wIdx
      (LayeredNode.cast (Fin.ext (by have := k.isLt; simp [wIdx]; omega))
        (D.reach (List.replicate k.val true ++ List.replicate (w - k.val) false)
          (by have := k.isLt; simp; omega)))
  have hcard : Fintype.card (Fin (D.levelWidth wIdx)) < Fintype.card (Fin (w + 1)) := by
    simp only [Fintype.card_fin]
    exact lt_of_le_of_lt ((D.levelWidth_le_width wIdx).trans hwidth) (Nat.lt_succ_self w)
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hlt : k₁.val < k₂.val generalizing k₁ k₂
  · have hlt' : k₂.val < k₁.val :=
      lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h ↦ hne (Fin.ext h).symm)
    exact this k₂ k₁ hne.symm heq.symm hlt'
  have hk1 : k₁.val ≤ w := Nat.lt_succ_iff.mp k₁.isLt
  have hk2 : k₂.val ≤ w := Nat.lt_succ_iff.mp k₂.isLt
  let a := k₁.val
  let m := k₂.val - k₁.val
  let b := w - k₂.val
  have hm : 1 ≤ m := by omega
  have hamb : a + m + b = w := by omega
  have hreach_eq :
      D.reach (List.replicate (a + m) true ++ List.replicate b false) (by simp [a, m, b]; omega) =
        LayeredNode.cast (Fin.ext (by simp [a, m, b]; omega))
          (D.reach (List.replicate a true ++ List.replicate (m + b) false)
            (by simp [a, m, b]; omega)) := by
    have h1 := ((LayeredNode.equivFin wIdx).injective heq).symm
    have hk1_sub : w - k₁.val = m + b := by dsimp [m, b]; omega
    have hk2_val : k₂.val = a + m := by dsimp [a, m]; omega
    have hL : List.replicate (a + m) true ++ List.replicate b false =
        List.replicate k₂.val true ++ List.replicate (w - k₂.val) false := by rw [← hk2_val]
    have hR : List.replicate a true ++ List.replicate (m + b) false =
        List.replicate k₁.val true ++ List.replicate (w - k₁.val) false := by rw [← hk1_sub]
    have hlenL : (List.replicate k₂.val true ++ List.replicate (w - k₂.val) false).length = w := by
      simp [Nat.add_sub_of_le hk2]
    have hlenR : (List.replicate k₁.val true ++ List.replicate (w - k₁.val) false).length = w := by
      simp [Nat.add_sub_of_le hk1]
    have h1' :
        LayeredNode.cast (Fin.ext (by dsimp [wIdx]; exact hlenL) : _ = wIdx.castSucc)
            (D.reach (List.replicate k₂.val true ++ List.replicate (w - k₂.val) false)
              (by omega)) =
          LayeredNode.cast (Fin.ext (by dsimp [wIdx]; exact hlenR) : _ = wIdx.castSucc)
            (D.reach (List.replicate k₁.val true ++ List.replicate (w - k₁.val) false)
              (by omega)) := h1
    rw [reach_list_congr D hL.symm (by omega) (by simp [a, m, b]; omega),
      reach_list_congr D hR.symm (by omega) (by simp [a, m, b]; omega)] at h1'
    simp only [LayeredNode.cast_cast] at h1'
    have h1'' := congrArg (LayeredNode.cast (Fin.ext (by dsimp [wIdx]; simp [a, m, b]; omega) :
      wIdx.castSucc = ⟨(List.replicate (a + m) true ++ List.replicate b false).length,
        Nat.lt_succ_of_le (by simp [a, m, b]; omega)⟩)) h1'
    simpa only [LayeredNode.cast_cast, LayeredNode.cast_self] using h1''
  have hstep_shift : ∀ x y : ℕ, (hxy : x + y = n) → (hxam : a + m ≤ x) → (hyb : b ≤ y) →
      LayeredNode.cast (Fin.ext (by simp [hxy, Fin.val_last]) : _ = Fin.last n)
          (D.reach (List.replicate x true ++ List.replicate y false) (by simp [hxy])) =
        LayeredNode.cast (Fin.ext (by simp [Fin.val_last]; omega) : _ = Fin.last n)
          (D.reach (List.replicate (x - m) true ++ List.replicate (y + m) false)
            (by simp; omega)) := by
    intro x y hxy hxam hyb
    have hperm1 :
        (List.replicate x true ++ List.replicate y false).Perm
          ((List.replicate (a + m) true ++ List.replicate b false) ++
            (List.replicate (x - (a + m)) true ++ List.replicate (y - b) false)) := by
      have hx_split : List.replicate x true =
          List.replicate (a + m) true ++ List.replicate (x - (a + m)) true := by
        rw [← List.replicate_add, show (a + m) + (x - (a + m)) = x by omega]
      have hy_split : List.replicate y false =
          List.replicate b false ++ List.replicate (y - b) false := by
        rw [← List.replicate_add, show b + (y - b) = y by omega]
      rw [hx_split, hy_split]; exact perm_interleave _ _ _ _
    have hperm2 :
        ((List.replicate a true ++ List.replicate (m + b) false) ++
            (List.replicate (x - (a + m)) true ++ List.replicate (y - b) false)).Perm
          (List.replicate (x - m) true ++ List.replicate (y + m) false) := by
      have hx_split : List.replicate (x - m) true =
          List.replicate a true ++ List.replicate (x - (a + m)) true := by
        rw [← List.replicate_add, show a + (x - (a + m)) = x - m by omega]
      have hy_split : List.replicate (y + m) false =
          List.replicate (m + b) false ++ List.replicate (y - b) false := by
        rw [← List.replicate_add, show (m + b) + (y - b) = y + m by omega]
      rw [hx_split, hy_split]; exact (perm_interleave _ _ _ _).symm
    have hlen1 :
        ((List.replicate (a + m) true ++ List.replicate b false) ++
          (List.replicate (x - (a + m)) true ++ List.replicate (y - b) false)).length ≤ n := by
      simp; omega
    have hlen2 :
        ((List.replicate a true ++ List.replicate (m + b) false) ++
          (List.replicate (x - (a + m)) true ++ List.replicate (y - b) false)).length ≤ n := by
      simp; omega
    calc
      LayeredNode.cast (Fin.ext (by simp [hxy, Fin.val_last]) : _ = Fin.last n)
          (D.reach (List.replicate x true ++ List.replicate y false) (by simp [hxy]))
          = LayeredNode.cast (Fin.ext (by simp [Fin.val_last]; omega) : _ = Fin.last n)
              (D.reach ((List.replicate (a + m) true ++ List.replicate b false) ++
                (List.replicate (x - (a + m)) true ++ List.replicate (y - b) false)) hlen1) :=
            reach_cast_eq_of_perm D hcomm hperm1 (by simp [hxy]) hlen1 (by simp [hxy])
              (by simp; omega)
      _ = LayeredNode.cast (Fin.ext (by simp [Fin.val_last]; omega) : _ = Fin.last n)
            (D.reach ((List.replicate a true ++ List.replicate (m + b) false) ++
              (List.replicate (x - (a + m)) true ++ List.replicate (y - b) false)) hlen2) := by
          rw [D.reach_append (List.replicate (a + m) true ++ List.replicate b false)
              (List.replicate (x - (a + m)) true ++ List.replicate (y - b) false) hlen1,
            D.reach_append (List.replicate a true ++ List.replicate (m + b) false)
              (List.replicate (x - (a + m)) true ++ List.replicate (y - b) false) hlen2]
          simp only [LayeredNode.cast_cast]
          rw [hreach_eq, reachFrom_cast D (Fin.ext (by simp [a, m, b]; omega)) _ _
            (by simp; omega) (by simp; omega)]
          simp only [LayeredNode.cast_cast]
      _ = LayeredNode.cast (Fin.ext (by simp [Fin.val_last]; omega) : _ = Fin.last n)
            (D.reach (List.replicate (x - m) true ++ List.replicate (y + m) false)
              (by simp; omega)) :=
          reach_cast_eq_of_perm D hcomm hperm2 hlen2 (by simp; omega)
            (by simp; omega) (by simp; omega)
  have hreduce : ∀ (q : ℕ) (x y : ℕ), (hxy : x + y = n) → a ≤ x → b ≤ y →
      (x - a) / m = q →
      LayeredNode.cast (Fin.ext (by simp [hxy, Fin.val_last]) : _ = Fin.last n)
          (D.reach (List.replicate x true ++ List.replicate y false) (by simp [hxy])) =
        LayeredNode.cast (Fin.ext (by
            simp [Fin.val_last]; have := Nat.mod_le (x - a) m; omega) : _ = Fin.last n)
          (D.reach (List.replicate (a + (x - a) % m) true ++
            List.replicate (n - (a + (x - a) % m)) false)
            (by have := Nat.mod_le (x - a) m; simp; omega)) := by
    intro q
    induction q with
    | zero =>
      intro x y hxy hax hby hdiv
      have hx_lt : x - a < m := by
        by_contra hge
        have hpos : 0 < (x - a) / m := Nat.div_pos (Nat.le_of_not_lt hge) (by omega)
        omega
      have hrem : (x - a) % m = x - a := Nat.mod_eq_of_lt hx_lt
      have heq_l : List.replicate x true ++ List.replicate y false =
          List.replicate (a + (x - a) % m) true ++
            List.replicate (n - (a + (x - a) % m)) false := by
        rw [hrem, show a + (x - a) = x by omega, show n - x = y by omega]
      rw [reach_list_congr D heq_l _ (by have := Nat.mod_le (x - a) m; simp; omega)]
      simp only [LayeredNode.cast_cast]
    | succ q ih =>
      intro x y hxy hax hby hdiv
      have hxam : a + m ≤ x := by
        by_contra hlt'
        have : (x - a) / m = 0 := Nat.div_eq_of_lt (by omega)
        omega
      have hshift := hstep_shift x y hxy hxam hby
      have hsub : x - m - a + m = x - a := by omega
      have hdiv' : (x - m - a) / m = q := by
        have := Nat.add_div_right (x - m - a) (by omega : 0 < m)
        rw [hsub] at this; omega
      have hmod' : (x - m - a) % m = (x - a) % m := by
        have := Nat.add_mod_right (x - m - a) m
        rw [hsub] at this; exact this.symm
      have ih' := ih (x - m) (y + m) (by omega) (by omega) (by omega) hdiv'
      rw [hshift, ih']
      have heq_l :
          List.replicate (a + (x - m - a) % m) true ++
            List.replicate (n - (a + (x - m - a) % m)) false =
          List.replicate (a + (x - a) % m) true ++
            List.replicate (n - (a + (x - a) % m)) false := by rw [hmod']
      rw [reach_list_congr D heq_l _ (by have := Nat.mod_le (x - a) m; simp; omega)]
      simp only [LayeredNode.cast_cast]
  refine ⟨a, b, m, hm, hamb, ?_⟩
  intro x x' y y' hxy hx'y' hax hax' hby hby' hmod
  have h1 := hreduce ((x - a) / m) x y hxy hax hby rfl
  have h2 := hreduce ((x' - a) / m) x' y' hx'y' hax' hby' rfl
  have hmod_sub : (x - a) % m = (x' - a) % m := by
    have hmeq : (x - a) + a ≡ (x' - a) + a [MOD m] := by
      simpa [Nat.sub_add_cancel hax, Nat.sub_add_cancel hax'] using hmod
    exact Nat.ModEq.add_right_cancel' a hmeq
  rw [h1, h2]
  have heq_l :
      List.replicate (a + (x - a) % m) true ++ List.replicate (n - (a + (x - a) % m)) false =
        List.replicate (a + (x' - a) % m) true ++
          List.replicate (n - (a + (x' - a) % m)) false := by rw [hmod_sub]
  rw [reach_list_congr D heq_l _ (by have := Nat.mod_le (x' - a) m; simp; omega)]
  simp only [LayeredNode.cast_cast]

/-- `moduloPattern`: any commutative layered OBDD `D` of width at most `w` admits `a + m + b = w`
(with `1 ≤ m` whenever `w < n`) such that `D.reach (1^x 0^y)` depends only on `x mod m` in the
regime `x ≥ a, y ≥ b, x + y = n`. -/
theorem LayeredOBDD.exists_moduloPattern {n w : ℕ} {D : LayeredOBDD n}
    (hcomm : D.IsCommutative) (hwidth : D.width ≤ w) :
    ∃ a b m : ℕ, a + m + b = w ∧ (w < n → 1 ≤ m) ∧
      ∀ x x' y y' : ℕ, (hxy : x + y = n) → (hx'y' : x' + y' = n) →
        a ≤ x → a ≤ x' → b ≤ y → b ≤ y' → x ≡ x' [MOD m] →
        LayeredNode.cast (Fin.ext (by simp [hxy, Fin.val_last]) : _ = Fin.last n)
            (D.reach (List.replicate x true ++ List.replicate y false) (by simp [hxy])) =
          LayeredNode.cast (Fin.ext (by simp [hx'y', Fin.val_last]) : _ = Fin.last n)
            (D.reach (List.replicate x' true ++ List.replicate y' false) (by simp [hx'y'])) := by
  by_cases hwn : w < n
  · obtain ⟨a, b, m, hm, hamb, hpat⟩ := D.exists_moduloPattern_pos hcomm hwidth hwn
    exact ⟨a, b, m, hamb, fun _ ↦ hm, hpat⟩
  · have hnw : n ≤ w := Nat.le_of_not_lt hwn
    refine ⟨n, 0, w - n, by omega, fun h ↦ absurd h hwn, ?_⟩
    intro x x' y y' hxy hx'y' hnx hnx' _ _ _
    have hx : x = n := by omega
    have hx' : x' = n := by omega
    have hy : y = 0 := by omega
    have hy' : y' = 0 := by omega
    subst hx; subst hx'; subst hy; subst hy'
    rfl

end ModuloPattern

/-! ## Section 4: Lemma `OBDDtoSTS` (line 570) and Width-1 Counterexample -/

section OBDDtoSTS

/-- Counterexample showing `OBDDtoSTS` fails at width `w = 1`: `f(x₀) = x₀` is symmetric and has a
layered complete OBDD of width `1`, yet no 1-state STS describes `f`. -/
theorem exists_symmetric_obdd_width_one_no_one_state_csts :
    ∃ (f : (Fin 1 → Bool) → Bool) (D : LayeredOBDD 1),
      IsSymmetric f ∧ D.width = 1 ∧ (∀ x, D.eval x = f x) ∧
      ¬ ∃ (m : ℕ) (A : STS (Fin m)), m ≤ (1 + 1) ^ 2 / 4 ∧ A.IsCommutative ∧ A.Describes f := by
  let f : (Fin 1 → Bool) → Bool := fun x ↦ x 0
  let D : LayeredOBDD 1 :=
    { levelWidth := fun _ ↦ 1
      root := (LayeredNode.equivFin 0).symm 0
      f0 := fun i _ ↦ LayeredNode.cast (Fin.ext (by simp [Subsingleton.elim i 0]))
        (LayeredNode.equivBool.symm false)
      f1 := fun i _ ↦ LayeredNode.cast (Fin.ext (by simp [Subsingleton.elim i 0]))
        (LayeredNode.equivBool.symm true) }
  refine ⟨f, D, ?_, ?_, ?_, ?_⟩
  · intro σ x; have h0 : σ 0 = 0 := Subsingleton.elim (σ 0) 0; simp [f, h0]
  · simp [D, LayeredOBDD.width]
  · intro x
    rw [LayeredOBDD.eval]
    change D.evalFrom (0 : Fin 1).castSucc D.root x = f x
    rw [D.evalFrom_castSucc]
    change D.evalFrom (Fin.last 1) _ x = f x
    rw [D.evalFrom_last]
    cases h0 : x 0 <;>
      simp [D, f, LayeredOBDD.stepNode, LayeredOBDD.step, h0]
  · rintro ⟨m, A, hm, _, hdesc⟩
    have hm1 : m ≤ 1 := Nat.le_trans hm (by decide)
    have : Subsingleton (Fin m) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    have hfalse : A.delta (List.ofFn (fun _ : Fin 1 ↦ false)) ∉ A.accepting :=
      (hdesc (fun _ ↦ false)).not.mpr (by decide)
    have htrue := (hdesc (fun _ ↦ true)).mpr rfl
    have heq : A.delta (List.ofFn (fun _ : Fin 1 ↦ false)) =
        A.delta (List.ofFn (fun _ : Fin 1 ↦ true)) := Subsingleton.elim _ _
    rw [heq] at hfalse
    exact hfalse htrue

private lemma mul_le_sq_add_div_four (u v : ℕ) : u * v ≤ (u + v) ^ 2 / 4 := by
  refine (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr ?_
  wlog huv : u ≤ v
  · rw [Nat.mul_comm u v, Nat.add_comm u v]; exact this v u (Nat.le_of_not_ge huv)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  have h1 : (u + (u + d)) ^ 2 = (u * (u + d)) * 4 + d * d := by
    simp only [sq, Nat.add_mul, Nat.mul_add, Nat.mul_comm d u]; omega
  omega

private lemma exists_csts_fin_two_of_isSymmetric {f : (Fin 2 → Bool) → Bool}
    (hsym : IsSymmetric f) :
    ∃ (m : ℕ) (A : STS (Fin m)), m ≤ 2 ∧ A.IsCommutative ∧ A.Describes f := by
  let x0 : Fin 2 → Bool := fun _ ↦ false
  let x1 : Fin 2 → Bool := fun i ↦ decide (i = 0)
  let x2 : Fin 2 → Bool := fun _ ↦ true
  let b0 := f x0; let b1 := f x1; let b2 := f x2
  have hf_val : ∀ x : Fin 2 → Bool,
      f x = if (List.ofFn x).count true = 0 then b0
        else if (List.ofFn x).count true = 1 then b1 else b2 := by
    intro x
    have hc : (List.ofFn x).count true ≤ 2 := by
      simpa using List.count_le_length (a := true) (l := List.ofFn x)
    rcases Nat.lt_or_eq_of_le hc with h2 | h2
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with h1 | h1
      · have h0 : (List.ofFn x).count true = 0 := by omega
        have h0' : (List.ofFn x0).count true = 0 := by decide
        simp only [h0, ↓reduceIte]; exact hsym.eq_of_count_eq (h0.trans h0'.symm)
      · have h1' : (List.ofFn x1).count true = 1 := by decide
        simp only [h1, ↓reduceIte]; exact hsym.eq_of_count_eq (h1.trans h1'.symm)
    · have h2' : (List.ofFn x2).count true = 2 := by decide
      simp only [h2]; exact hsym.eq_of_count_eq (h2.trans h2'.symm)
  by_cases h01 : b0 = b1
  · by_cases h12 : b1 = b2
    · let A : STS (Fin 2) :=
        { f0 := id, f1 := id, start := 0, accepting := if b0 then Set.univ else ∅ }
      refine ⟨2, A, le_rfl, fun _ ↦ rfl, fun x ↦ ?_⟩
      have h1 : A.IsOneOnly := fun _ ↦ rfl
      have hiter : ∀ k, A.f1^[k] 0 = 0 := fun k ↦ by
        induction k with | zero => rfl | succ k ih => simp [A, Function.iterate_succ_apply', ih]
      rw [h1.delta_eq_iterate, hiter, hf_val x]
      cases hb0 : b0 <;> simp [A, ← h01, ← h12, hb0]
    · let A : STS (Fin 2) :=
        { f0 := fun _ ↦ 1, f1 := id, start := 0, accepting := {if b2 then 0 else 1} }
      refine ⟨2, A, le_rfl, fun _ ↦ rfl, fun x ↦ ?_⟩
      have hA : A.IsZeroOnly := fun _ ↦ rfl
      have hiter : ∀ k, A.f0^[k] 0 = if k = 0 then (0 : Fin 2) else 1 := fun k ↦ by
        cases k <;> simp [A, Function.iterate_succ_apply']
      rw [hA.delta_eq_iterate, hiter, hf_val x]
      have hc : (List.ofFn x).count true ≤ 2 := by
        simpa using List.count_le_length (a := true) (l := List.ofFn x)
      have hsum := count_ofFn_true_add_false x
      rcases (by omega : (List.ofFn x).count true = 0 ∨ (List.ofFn x).count true = 1 ∨
          (List.ofFn x).count true = 2) with h | h | h
      · have hf : (List.ofFn x).count false ≠ 0 := by omega
        simp only [A, Set.mem_singleton_iff, hf, ↓reduceIte, h, h01]
        cases hb1 : b1 <;> cases hb2 : b2 <;> simp_all
      · have hf : (List.ofFn x).count false ≠ 0 := by omega
        simp only [A, Set.mem_singleton_iff, hf, ↓reduceIte, h]
        cases hb1 : b1 <;> cases hb2 : b2 <;> simp_all
      · have hf : (List.ofFn x).count false = 0 := by omega
        simp only [A, Set.mem_singleton_iff, hf, ↓reduceIte, h]
        cases hb2 : b2 <;> simp
  · by_cases h12 : b1 = b2
    · let A : STS (Fin 2) :=
        { f0 := id, f1 := fun _ ↦ 1, start := 0, accepting := {if b1 then 1 else 0} }
      refine ⟨2, A, le_rfl, fun _ ↦ rfl, fun x ↦ ?_⟩
      have hA : A.IsOneOnly := fun _ ↦ rfl
      have hiter : ∀ k, A.f1^[k] 0 = if k = 0 then (0 : Fin 2) else 1 := fun k ↦ by
        cases k <;> simp [A, Function.iterate_succ_apply']
      rw [hA.delta_eq_iterate, hiter, hf_val x]
      have hc : (List.ofFn x).count true ≤ 2 := by
        simpa using List.count_le_length (a := true) (l := List.ofFn x)
      rcases (by omega : (List.ofFn x).count true = 0 ∨ (List.ofFn x).count true = 1 ∨
          (List.ofFn x).count true = 2) with h | h | h
      · simp only [A, Set.mem_singleton_iff, h, ↓reduceIte]
        cases hb0 : b0 <;> cases hb1 : b1 <;> simp_all
      · simp only [A, Set.mem_singleton_iff, h, ↓reduceIte]; cases hb1 : b1 <;> simp
      · simp only [A, Set.mem_singleton_iff, h, ← h12]; cases hb1 : b1 <;> simp
    · have hb02 : b0 = b2 := by cases hb0 : b0 <;> cases hb1 : b1 <;> cases hb2 : b2 <;> simp_all
      refine ⟨2, xorCSTS b1, le_rfl, xorCSTS_isCommutative b1, fun x ↦ ?_⟩
      rw [xorCSTS_mem_accepting_iff, xorCSTS_delta, hf_val x]
      have hc : (List.ofFn x).count true ≤ 2 := by
        simpa using List.count_le_length (a := true) (l := List.ofFn x)
      rcases (by omega : (List.ofFn x).count true = 0 ∨ (List.ofFn x).count true = 1 ∨
          (List.ofFn x).count true = 2) with h | h | h
      · simp only [h, Nat.zero_mod, zero_ne_one, ↓reduceIte, hb02]
        cases hb1 : b1 <;> cases hb2 : b2 <;> simp_all
      · simp only [h, Nat.mod_eq_of_lt (by omega : 1 < 2), ↓reduceIte]; cases hb1 : b1 <;> simp
      · simp only [h, Nat.mod_self, zero_ne_one, ↓reduceIte, hb02]
        cases hb1 : b1 <;> cases hb2 : b2 <;> simp_all

private lemma exists_csts_counter_of_isSymmetric {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hsym : IsSymmetric f) :
    ∃ (A : STS (Fin (n + 1))), A.IsCommutative ∧ A.Describes f := by
  let A : STS (Fin (n + 1)) :=
    { f0 := id
      f1 s := ⟨min (s.val + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩
      start := 0
      accepting := {s | f (fun k : Fin n ↦ decide (k.val < s.val)) = true} }
  have h1 : A.IsOneOnly := fun _ ↦ rfl
  refine ⟨A, (STS.IsOneSided.isCommutative (Or.inl h1)), fun x ↦ ?_⟩
  rw [h1.delta_eq_iterate]
  have hiter : ∀ k : ℕ, (A.f1^[k] 0).val = min k n := fun k ↦ by
    induction k with
    | zero => simp [A]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change min ((A.f1^[k] 0).val + 1) n = min (k + 1) n; rw [ih]; omega
  have hc_le : (List.ofFn x).count true ≤ n := by
    simpa using List.count_le_length (a := true) (l := List.ofFn x)
  have hd_val : (A.f1^[(List.ofFn x).count true] 0).val = (List.ofFn x).count true := by
    rw [hiter, min_eq_left hc_le]
  let y : Fin n → Bool := fun k ↦ decide (k.val < (A.f1^[(List.ofFn x).count true] 0).val)
  have hy_count : (List.ofFn y).count true = (List.ofFn x).count true := by
    rw [count_ofFn_true_eq_card]
    have hfilt : (Finset.univ.filter fun k : Fin n ↦ y k = true) =
        Finset.univ.filter fun k : Fin n ↦ k.val < (List.ofFn x).count true := by
      ext k; simp [y, hd_val]
    rw [hfilt]
    have hbi : (Finset.univ.filter fun k : Fin n ↦ k.val < (List.ofFn x).count true).card =
        (Finset.range ((List.ofFn x).count true)).card := by
      refine Finset.card_bij (fun k _ ↦ k.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_range.mpr hk
      · intro r hr; have hr' := Finset.mem_range.mp hr
        exact ⟨⟨r, lt_of_lt_of_le hr' hc_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩, rfl⟩
    rw [hbi, Finset.card_range]
  have hmem : A.f1^[(List.ofFn x).count true] 0 ∈ A.accepting ↔ f y = true := by rfl
  rw [hmem, hsym.eq_of_count_eq hy_count.symm]

private lemma sts_delta_congr_accepting {S : Type*} (f0 f1 : S → S) (start : S) (T₁ T₂ : Set S)
    (l : List Bool) :
    (STS.mk f0 f1 start T₁).delta l = (STS.mk f0 f1 start T₂).delta l := by
  induction l using List.reverseRecOn with
  | nil => simp only [STS.delta_nil]
  | append_singleton l b ih =>
    cases b <;> simp only [STS.delta_append_singleton_false, STS.delta_append_singleton_true, ih]

/-- `OBDDtoSTS`: for `2 ≤ w`, any symmetric Boolean function computed by a layered complete OBDD
of width at most `w` is described by a CSTS with at most `(w + 1) ^ 2 / 4` states. -/
theorem exists_csts_of_isSymmetric_obdd {n w : ℕ} (hw2 : 2 ≤ w) {f : (Fin n → Bool) → Bool}
    (hsym : IsSymmetric f) (D : LayeredOBDD n) (heval : ∀ x, D.eval x = f x)
    (hwidth : D.width ≤ w) :
    ∃ (m : ℕ) (A : STS (Fin m)), m ≤ (w + 1) ^ 2 / 4 ∧ A.IsCommutative ∧ A.Describes f := by
  by_cases hwn : w < n
  · obtain ⟨D', hcomm', hwidth', heval'⟩ := D.exists_commutative_of_isSymmetric hsym heval
    obtain ⟨a, b, m, hm, hamb, hpat⟩ :=
      D'.exists_moduloPattern_pos hcomm' (hwidth'.trans hwidth) hwn
    let Sprod := Fin (b + 1) × Fin (a + m)
    have hm_pos : 0 < a + m := by omega
    let f0Prod : Sprod → Sprod := fun (i, j) ↦
      (⟨min (i.val + 1) b, Nat.lt_succ_of_le (min_le_right _ _)⟩, j)
    let f1Prod : Sprod → Sprod := fun (i, j) ↦
      (i, if hj : j.val + 1 < a + m then ⟨j.val + 1, hj⟩ else ⟨a, by omega⟩)
    let Acore : STS Sprod :=
      { f0 := f0Prod, f1 := f1Prod, start := (0, ⟨0, hm_pos⟩), accepting := ∅ }
    let Aprod : STS Sprod :=
      { f0 := f0Prod, f1 := f1Prod, start := (0, ⟨0, hm_pos⟩),
        accepting := {s | ∃ x : Fin n → Bool, Acore.delta (List.ofFn x) = s ∧ f x = true} }
    have hcommProd : Aprod.IsCommutative := fun (_, _) ↦ rfl
    have hdeltaProd : ∀ l : List Bool,
        Aprod.delta l =
          (⟨min (l.count false) b, Nat.lt_succ_of_le (min_le_right _ _)⟩,
           ⟨if l.count true < a then l.count true else a + (l.count true - a) % m, by
              split_ifs with hlt
              · omega
              · have := Nat.mod_lt (l.count true - a) (by omega : 0 < m); omega⟩) := by
      intro l
      rw [hcommProd.delta_eq_iterate]
      have hf0_iter : ∀ z (s : Sprod),
          Aprod.f0^[z] s = (⟨min (s.1.val + z) b, Nat.lt_succ_of_le (min_le_right _ _)⟩, s.2) := by
        intro z; induction z with
        | zero => intro s; ext <;> [exact (min_eq_left (Nat.lt_succ_iff.mp s.1.isLt)).symm; rfl]
        | succ z ih =>
          intro s; rw [Function.iterate_succ_apply', ih]
          ext <;> [simp only [Aprod, f0Prod]; rfl]; omega
      have hf1_iter : ∀ o (s : Sprod),
          (Aprod.f1^[o] (s.1, ⟨0, hm_pos⟩)).1 = s.1 ∧
          (Aprod.f1^[o] (s.1, ⟨0, hm_pos⟩)).2.val =
            if o < a then o else a + (o - a) % m := by
        intro o s
        have hstep1 : ∀ t : Sprod, (Aprod.f1 t).1 = t.1 := fun (_, _) ↦ rfl
        have hstep2 : ∀ t : Sprod, (Aprod.f1 t).2.val =
            if t.2.val + 1 < a + m then t.2.val + 1 else a := fun (_, j) ↦ by
          dsimp only [Aprod, f1Prod]; split_ifs <;> rfl
        induction o with
        | zero =>
          simp only [Function.iterate_zero_apply, Nat.zero_sub, Nat.zero_mod, Nat.add_zero,
            true_and]
          by_cases ha : 0 < a <;> simp [ha, show ¬ 0 < a → a = 0 by omega]
        | succ o ih =>
          rcases ih with ⟨ih1, ih2⟩
          rw [Function.iterate_succ_apply', hstep1, hstep2, ih1, ih2]
          refine ⟨rfl, ?_⟩
          by_cases ho : o < a
          · by_cases ho1 : o + 1 < a
            · simp [ho, ho1, show o + 1 < a + m by omega]
            · have hoa : o + 1 = a := by omega
              simp [ho, hoa]
          · have hoa : a ≤ o := Nat.le_of_not_lt ho
            have ho1 : ¬ o + 1 < a := by omega
            simp only [ho, ↓reduceIte, ho1]
            have hrem_lt : (o - a) % m < m := Nat.mod_lt _ (by omega)
            by_cases hwrap : a + (o - a) % m + 1 < a + m
            · have hr1 : (o - a) % m + 1 < m := by omega
              have hmod : (o + 1 - a) % m = (o - a) % m + 1 := by
                have h1 : o + 1 - a = (o - a) + 1 := by omega
                have h2 : (o - a + 1) % m = ((o - a) % m + 1 % m) % m := Nat.add_mod _ _ _
                by_cases hm1 : m = 1
                · subst hm1; omega
                · rw [h1, h2, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt hr1]
              simp [hr1, hmod, Nat.add_assoc]
            · have hr1 : (o - a) % m + 1 = m := by omega
              have h1 : o + 1 - a = (o - a) + 1 := by omega
              have hmod : (o + 1 - a) % m = 0 := by
                rw [h1, Nat.add_mod]
                by_cases hm1 : m = 1
                · subst hm1; simp [Nat.mod_one]
                · rw [Nat.mod_eq_of_lt (by omega : 1 < m), hr1, Nat.mod_self]
              simp [hwrap, hmod]
      have hf0 := hf0_iter (l.count false) Aprod.start
      have hs_eta : Aprod.f0^[l.count false] Aprod.start =
          ((Aprod.f0^[l.count false] Aprod.start).1, ⟨0, hm_pos⟩) := Prod.ext rfl (by rw [hf0])
      have hf1 := hf1_iter (l.count true) (Aprod.f0^[l.count false] Aprod.start)
      ext
      · rw [hs_eta, hf1.1, hf0]; simp [Aprod]
      · rw [hs_eta, hf1.2]
    have hdescProd : Aprod.Describes f := by
      intro x; constructor
      · rintro ⟨x', hx'delta, hx'true⟩
        have hx'eq : Acore.delta (List.ofFn x') = Aprod.delta (List.ofFn x') :=
          sts_delta_congr_accepting f0Prod f1Prod (0, ⟨0, hm_pos⟩) ∅ _ _
        have hdelta_eq : Aprod.delta (List.ofFn x) = Aprod.delta (List.ofFn x') := by
          rw [← hx'eq, hx'delta]
        rw [hdeltaProd, hdeltaProd] at hdelta_eq
        have hz_eq : min ((List.ofFn x).count false) b = min ((List.ofFn x').count false) b := by
          simpa using congrArg (fun p ↦ p.1.val) hdelta_eq
        have ho_eq :
            (if (List.ofFn x).count true < a then (List.ofFn x).count true
              else a + ((List.ofFn x).count true - a) % m) =
            (if (List.ofFn x').count true < a then (List.ofFn x').count true
              else a + ((List.ofFn x').count true - a) % m) := by
          simpa using congrArg (fun p ↦ p.2.val) hdelta_eq
        have hsum := count_ofFn_true_add_false x
        have hsum' := count_ofFn_true_add_false x'
        by_cases hzb : min ((List.ofFn x).count false) b < b
        · have hz1 : (List.ofFn x).count false = min ((List.ofFn x).count false) b := by omega
          have hz2 : (List.ofFn x').count false = min ((List.ofFn x').count false) b := by omega
          have ho : (List.ofFn x).count true = (List.ofFn x').count true := by omega
          rw [hsym.eq_of_count_eq ho, hx'true]
        · have hbx : b ≤ (List.ofFn x).count false := by omega
          have hbx' : b ≤ (List.ofFn x').count false := by omega
          by_cases hoa : (List.ofFn x).count true < a
          · have hoa' : (List.ofFn x').count true < a := by
              by_contra hge; simp only [hoa, ↓reduceIte, hge] at ho_eq; omega
            simp only [hoa, hoa', ↓reduceIte] at ho_eq
            rw [hsym.eq_of_count_eq ho_eq, hx'true]
          · have hax : a ≤ (List.ofFn x).count true := Nat.le_of_not_lt hoa
            have hoa' : ¬ (List.ofFn x').count true < a := fun hlt' ↦ by
              simp only [hoa, hlt', ↓reduceIte] at ho_eq; omega
            have hax' : a ≤ (List.ofFn x').count true := Nat.le_of_not_lt hoa'
            simp only [hoa, hoa', ↓reduceIte, Nat.add_left_cancel_iff] at ho_eq
            have hmod : (List.ofFn x).count true ≡ (List.ofFn x').count true [MOD m] := by
              simpa [Nat.sub_add_cancel hax, Nat.sub_add_cancel hax'] using
                Nat.ModEq.add_right a ho_eq
            have hpat_eq := hpat _ _ _ _ hsum hsum' hax hax' hbx hbx' hmod
            let y : Fin n → Bool := fun k ↦ decide (k.val < (List.ofFn x).count true)
            let y' : Fin n → Bool := fun k ↦ decide (k.val < (List.ofFn x').count true)
            have mk_list_eq : ∀ (z : Fin n → Bool) (c : ℕ),
                c + (List.ofFn z).count false = n →
                (List.ofFn (fun k : Fin n ↦ decide (k.val < c))).count true = c ∧
                List.ofFn (fun k : Fin n ↦ decide (k.val < c)) =
                  List.replicate c true ++
                    List.replicate ((List.ofFn z).count false) false := by
              intro z c hc
              have hc_le : c ≤ n := by omega
              refine ⟨?_, ?_⟩
              · rw [count_ofFn_true_eq_card]
                have hbi : (Finset.univ.filter fun k : Fin n ↦
                    decide (k.val < c) = true).card = (Finset.range c).card := by
                  refine Finset.card_bij (fun k _ ↦ k.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
                  · intro k hk
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                      decide_eq_true_eq] at hk
                    exact Finset.mem_range.mpr hk
                  · intro r hr; have hr' := Finset.mem_range.mp hr
                    exact ⟨⟨r, lt_of_lt_of_le hr' hc_le⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hr'⟩, rfl⟩
                rw [hbi, Finset.card_range]
              · refine List.ext_getElem (by simp; omega) fun k hk1 _ ↦ ?_
                simp only [List.length_ofFn] at hk1
                by_cases hkc : k < c
                · simp [hkc, List.getElem_append_left]
                · rw [List.getElem_append_right (by simp; omega)]; simp [hkc]
            obtain ⟨hcy, hly⟩ := mk_list_eq x ((List.ofFn x).count true) hsum
            obtain ⟨hcy', hly'⟩ := mk_list_eq x' ((List.ofFn x').count true) hsum'
            have heval_y : f x = LayeredNode.equivBool
                (LayeredNode.cast (Fin.ext (by simp [hsum, Fin.val_last]) : _ = Fin.last n)
                  (D'.reach (List.replicate ((List.ofFn x).count true) true ++
                    List.replicate ((List.ofFn x).count false) false) (by simp [hsum]))) := by
              rw [hsym.eq_of_count_eq hcy.symm, ← heval' y, D'.eval_eq_reach y,
                reach_list_congr D' hly (by simp) (by simp [hsum])]
              simp only [LayeredNode.cast_cast]
            have heval_y' : f x' = LayeredNode.equivBool
                (LayeredNode.cast (Fin.ext (by simp [hsum', Fin.val_last]) : _ = Fin.last n)
                  (D'.reach (List.replicate ((List.ofFn x').count true) true ++
                    List.replicate ((List.ofFn x').count false) false) (by simp [hsum']))) := by
              rw [hsym.eq_of_count_eq hcy'.symm, ← heval' y', D'.eval_eq_reach y',
                reach_list_congr D' hly' (by simp) (by simp [hsum'])]
              simp only [LayeredNode.cast_cast]
            rw [heval_y, hpat_eq, ← heval_y', hx'true]
      · intro hx
        exact ⟨x, sts_delta_congr_accepting f0Prod f1Prod (0, ⟨0, hm_pos⟩) ∅ _ _, hx⟩
    have hbound : (b + 1) * (a + m) ≤ (w + 1) ^ 2 / 4 := by
      have h := mul_le_sq_add_div_four (b + 1) (a + m)
      have hsum : (b + 1) + (a + m) = w + 1 := by omega
      rwa [hsum] at h
    let e : Sprod ≃ Fin ((b + 1) * (a + m)) := finProdFinEquiv
    exact ⟨(b + 1) * (a + m), Aprod.equiv e, hbound,
      Aprod.equiv_isCommutative e hcommProd, Aprod.equiv_describes e hdescProd⟩
  · have hnw : n ≤ w := Nat.le_of_not_lt hwn
    by_cases hw2_n2 : w = 2 ∧ n = 2
    · rcases hw2_n2 with ⟨rfl, rfl⟩
      obtain ⟨m, A, hm, hcomm, hdesc⟩ := exists_csts_fin_two_of_isSymmetric hsym
      exact ⟨m, A, hm.trans (by decide), hcomm, hdesc⟩
    · obtain ⟨A, hcomm, hdesc⟩ := exists_csts_counter_of_isSymmetric hsym
      refine ⟨n + 1, A, ?_, hcomm, hdesc⟩
      by_cases hw2' : w = 2
      · subst hw2'; have hn1 : n ≤ 1 := by omega
        exact (Nat.succ_le_succ hn1).trans (by decide)
      · have hw3 : 3 ≤ w := by omega
        have h4 : (w + 1) * 4 ≤ (w + 1) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul_left (w + 1) (by omega)
        have hw1_le : w + 1 ≤ (w + 1) ^ 2 / 4 :=
          (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr h4
        exact (Nat.succ_le_succ hnw).trans hw1_le

/-- Literal-symmetric version of `OBDDtoSTS`: for `2 ≤ w`, any literal-symmetric Boolean
function computed by a layered complete OBDD of width at most `w` has CSTS state size at most
`(w + 1) ^ 2 / 4`. -/
theorem exists_csts_modFlip_of_isLiteralSymmetric_obdd {n w : ℕ} (hw2 : 2 ≤ w)
    {f : (Fin n → Bool) → Bool} (hlsym : IsLiteralSymmetric f) (D : LayeredOBDD n)
    (heval : ∀ x, D.eval x = f x) (hwidth : D.width ≤ w) :
    HasStateSizeLe f ((w + 1) ^ 2 / 4) := by
  rcases hlsym with ⟨φ, hsym⟩
  let g : (Fin n → Bool) → Bool := fun x ↦ f (flipAssignment φ x)
  have heval' : ∀ x, (D.flip φ).eval x = g x := fun x ↦ by rw [D.flip_eval, heval]
  obtain ⟨m, A, hm, hcomm, hdesc⟩ :=
    exists_csts_of_isSymmetric_obdd hw2 hsym (D.flip φ) heval' (by simpa using hwidth)
  exact ⟨m, A, hm, hcomm, ⟨φ, hdesc⟩⟩

end OBDDtoSTS

/-! ## Section 5: Concrete Nontrivial Witness -/

section OBDDWitnesses

/-- Concrete 3-variable width-2 layered OBDD computing `x₀ ⊕ x₁ ⊕ x₂ = 1`. -/
def xor3OBDD : LayeredOBDD 3 where
  levelWidth i := if i = 0 then 1 else 2
  root := (LayeredNode.equivFin 0).symm 0
  f0 | 0, _ => (LayeredNode.equivFin 1).symm 0 | 1, s => (LayeredNode.equivFin 2).symm s
     | 2, s => LayeredNode.equivBool.symm (decide (s = 1))
  f1 | 0, _ => (LayeredNode.equivFin 1).symm 1
     | 1, s => (LayeredNode.equivFin 2).symm (if s = 0 then 1 else 0)
     | 2, s => LayeredNode.equivBool.symm (decide (s = 0))

/-- Concrete 3-variable width-2 OBDD witness for parity `x₀ ⊕ x₁ ⊕ x₂ = 1`, exercising
`exists_csts_of_isSymmetric_obdd` and `exists_csts_modFlip_of_isLiteralSymmetric_obdd`. -/
theorem witness_obdd_xor_three :
    let f : (Fin 3 → Bool) → Bool := fun x ↦ xor (x 0) (xor (x 1) (x 2))
    let φ : Fin 3 → Bool := fun i ↦ decide (i = 0)
    IsSymmetric f ∧ xor3OBDD.width = 2 ∧ (∀ x, xor3OBDD.eval x = f x) ∧
      HasStateSizeLe (fun x ↦ f (flipAssignment φ x)) 2 := by
  let f : (Fin 3 → Bool) → Bool := fun x ↦ xor (x 0) (xor (x 1) (x 2))
  let φ : Fin 3 → Bool := fun i ↦ decide (i = 0)
  have hsym : IsSymmetric f := fun σ x ↦ by
    have hc := (Equiv.Perm.ofFn_comp_perm σ x).count_eq true
    have hp : ∀ y : Fin 3 → Bool, f y = decide ((List.ofFn y).count true % 2 = 1) := fun y ↦ by
      cases h0 : y 0 <;> cases h1 : y 1 <;> cases h2 : y 2 <;>
        simp [f, h0, h1, h2, List.ofFn_succ]
    rw [hp (x ∘ σ), hp x, hc]
  have hw : xor3OBDD.width = 2 := by simp [xor3OBDD, LayeredOBDD.width, Fin.univ_succ]
  have heval : ∀ x, xor3OBDD.eval x = f x := fun x ↦ by
    let D := xor3OBDD; rw [LayeredOBDD.eval]
    change D.evalFrom (0 : Fin 3).castSucc D.root x = f x; rw [D.evalFrom_castSucc]
    change D.evalFrom (1 : Fin 3).castSucc _ x = f x; rw [D.evalFrom_castSucc]
    change D.evalFrom (2 : Fin 3).castSucc _ x = f x; rw [D.evalFrom_castSucc]
    change D.evalFrom (Fin.last 3) _ x = f x; rw [D.evalFrom_last]
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      · simp only [D, xor3OBDD, f, LayeredOBDD.stepNode, LayeredOBDD.step, h0, h1, h2]
        decide
  have hlsym : IsLiteralSymmetric (fun x ↦ f (flipAssignment φ x)) :=
    ⟨φ, by simpa only [flipAssignment_flipAssignment] using hsym⟩
  exact ⟨hsym, hw, heval, exists_csts_modFlip_of_isLiteralSymmetric_obdd (w := 2) le_rfl hlsym
    (xor3OBDD.flip φ) (fun x ↦ by rw [xor3OBDD.flip_eval, heval]) hw.le⟩
end OBDDWitnesses
end Papers.arxiv_2502_00434
end
