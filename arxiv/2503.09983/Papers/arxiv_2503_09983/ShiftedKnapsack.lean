module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. M. Buchinskiy, M. V. Kotov, A. V.
   Treier, "On tropical knapsack-type problems", arXiv:2503.09983,
   https://arxiv.org/abs/2503.09983, DOI: https://doi.org/10.1142/S021819672650027X. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09983.Languages

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Order.Basic

/-!
# Extended Tropical Matrix Algebras and the Shifted Tropical Knapsack Problem

This module formalizes the extended tropical matrix algebras $\mathcal{R}_{\max,+}^k$ and
$\mathcal{Q}_{\max,+}^k$ and the shifted tropical knapsack problem
$\mathbf{SKP}(\mathcal{R}_{\max,+}^k)$ from Buchinskiy, Kotov, and Treier, *On tropical
knapsack-type problems* (`arXiv:2503.09983`), in Lean under standard Lean axioms, together with
the tropical negation isomorphism $\mathcal{R}_{\max,+}^k \simeq \mathcal{Q}_{\max,+}^k$ and
non-commuting $2 \times 2$ separation witnesses.

## Main declarations

- **Extended max-plus matrices ($\mathcal{R}_{\max,+}^k$)**: `MaxPlusIntMat`, `addMaxPlusIntMat`,
  `mulMaxPlusIntMat`, `idMaxPlusIntMat`, `powMaxPlusIntMat`, `shiftMaxPlusIntMat`,
  `evalProdMaxPlusIntMat`, `evalSubprod_maxPlusIntMat_eq_some`, `sspMaxPlusInt`, `kpMaxPlusInt`,
  `skpMaxPlusInt`, `sspMaxPlusInt_subset_kpMaxPlusInt`, `kpMaxPlusInt_subset_skpMaxPlusInt`,
  `toMaxPlusIntMat`, `toMaxPlusIntMat_mulMaxPlus`, `toMaxPlusIntMat_powMaxPlus`.
- **Extended min-plus matrices ($\mathcal{Q}_{\max,+}^k$) & tropical negation**: `MinPlusIntMat`,
  `addMinPlusIntMat`, `mulMinPlusIntMat`, `idMinPlusIntMat`, `powMinPlusIntMat`,
  `evalProdMinPlusIntMat`, `sspMinPlusInt`, `kpMinPlusInt`, `tropNegInt`,
  `equivMaxPlusMinPlusIntMat`, `equivTropInstMaxPlusMinPlusInt`.
- **Dimension-$2$ hierarchy separation**: `exists_skpMaxPlusInt_not_kpMaxPlusInt`,
  `sspMaxPlusInt_ssubset_kpMaxPlusInt_two`, `kpMaxPlusInt_ssubset_skpMaxPlusInt_two`,
  `skpMaxPlusInt_ssubset_univ_two`.

## Source correspondence

- Macros `\RP` ($\mathcal{R}_{\max,+}^k$) and `\QP` ($\mathcal{Q}_{\max,+}^k$), `main.tex` lines
  33–34; tropical max-plus and min-plus semirings, Section 2, lines 199–209.
- Section 6, extended max-plus algebra $\mathcal{R}_{\max,+}^k$ (lines 930–936), extended min-plus
  algebra $\mathcal{Q}_{\max,+}^k$ (lines 938–942), and shifted tropical knapsack problem
  $\mathbf{SKP}(\mathcal{R}_{\max,+}^k)$ (lines 944–953).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_09983

/-! ### Extended Integer Max-Plus Matrix Algebra $\mathcal{R}_{\max,+}^k$ -/

/-- Square $k \times k$ matrices over $\underline{\mathbb{Z}} = \mathbb{Z} \cup \{-\infty\}$
($\mathcal{R}_{\max,+}^k$). -/
abbrev MaxPlusIntMat (k : ℕ) : Type := Matrix (Fin k) (Fin k) (WithBot ℤ)

/-- Entrywise tropical (`max`) addition on `MaxPlusIntMat k`. -/
def addMaxPlusIntMat {k : ℕ} (A B : MaxPlusIntMat k) : MaxPlusIntMat k :=
  Matrix.of fun i j ↦ max (A i j) (B i j)
lemma addMaxPlusIntMat_def {k : ℕ} (A B : MaxPlusIntMat k) :
    addMaxPlusIntMat A B = Matrix.of fun i j ↦ max (A i j) (B i j) := by rfl
@[simp, grind =] lemma addMaxPlusIntMat_apply {k : ℕ} (A B : MaxPlusIntMat k) (i j : Fin k) :
    addMaxPlusIntMat A B i j = max (A i j) (B i j) := by rfl

/-- Tropical max-plus matrix multiplication $(A \otimes B)_{ij} = \sup_l (A_{il} + B_{lj})$. -/
def mulMaxPlusIntMat {k : ℕ} (A B : MaxPlusIntMat k) : MaxPlusIntMat k :=
  Matrix.of fun i j ↦ Finset.univ.sup fun l ↦ A i l + B l j
lemma mulMaxPlusIntMat_def {k : ℕ} (A B : MaxPlusIntMat k) :
    mulMaxPlusIntMat A B = Matrix.of fun i j ↦ Finset.univ.sup fun l ↦ A i l + B l j := by rfl
@[simp, grind =] lemma mulMaxPlusIntMat_apply {k : ℕ} (A B : MaxPlusIntMat k) (i j : Fin k) :
    mulMaxPlusIntMat A B i j = Finset.univ.sup fun l ↦ A i l + B l j := by rfl

/-- Tropical max-plus identity matrix on `MaxPlusIntMat k` ($0$ on diagonal, `⊥` off diagonal). -/
def idMaxPlusIntMat (k : ℕ) : MaxPlusIntMat k :=
  Matrix.of fun i j ↦ if i = j then (0 : WithBot ℤ) else ⊥
lemma idMaxPlusIntMat_def (k : ℕ) :
    idMaxPlusIntMat k = Matrix.of fun i j ↦ if i = j then (0 : WithBot ℤ) else ⊥ := by rfl
@[simp, grind =] lemma idMaxPlusIntMat_apply (k : ℕ) (i j : Fin k) :
    idMaxPlusIntMat k i j = if i = j then (0 : WithBot ℤ) else ⊥ := by rfl

/-- Non-negative integer tropical matrix powers $W^{\otimes x}$ on `MaxPlusIntMat k`. -/
def powMaxPlusIntMat {k : ℕ} (W : MaxPlusIntMat k) : ℕ → MaxPlusIntMat k
  | 0 => idMaxPlusIntMat k
  | x + 1 => mulMaxPlusIntMat (powMaxPlusIntMat W x) W
lemma powMaxPlusIntMat_def {k : ℕ} (W : MaxPlusIntMat k) (x : ℕ) :
    powMaxPlusIntMat W x =
      match x with | 0 => idMaxPlusIntMat k | y + 1 => mulMaxPlusIntMat (powMaxPlusIntMat W y) W :=
  by cases x <;> rfl
@[simp, grind =] lemma powMaxPlusIntMat_zero {k : ℕ} (W : MaxPlusIntMat k) :
    powMaxPlusIntMat W 0 = idMaxPlusIntMat k := by rfl
@[simp, grind =] lemma powMaxPlusIntMat_succ {k : ℕ} (W : MaxPlusIntMat k) (x : ℕ) :
    powMaxPlusIntMat W (x + 1) = mulMaxPlusIntMat (powMaxPlusIntMat W x) W := by rfl

/-- Tropical integer scalar shift $(s \otimes A)_{ij} = s + A_{ij}$ on `MaxPlusIntMat k`. -/
def shiftMaxPlusIntMat {k : ℕ} (s : ℤ) (A : MaxPlusIntMat k) : MaxPlusIntMat k :=
  Matrix.of fun i j ↦ (s : WithBot ℤ) + A i j
lemma shiftMaxPlusIntMat_def {k : ℕ} (s : ℤ) (A : MaxPlusIntMat k) :
    shiftMaxPlusIntMat s A = Matrix.of fun i j ↦ (s : WithBot ℤ) + A i j := by rfl
@[simp, grind =] lemma shiftMaxPlusIntMat_apply {k : ℕ} (s : ℤ) (A : MaxPlusIntMat k)
    (i j : Fin k) : shiftMaxPlusIntMat s A i j = (s : WithBot ℤ) + A i j := by rfl

private lemma withBot_add_mono {a b c d : WithBot ℤ} (hab : a ≤ b) (hcd : c ≤ d) :
    a + c ≤ b + d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [← WithBot.coe_add]
  omega

private lemma withBot_add_max_left (a b c : WithBot ℤ) : a + max b c = max (a + b) (a + c) := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, max_eq_right (withBot_add_mono le_rfl h)]
  · rw [max_eq_left h, max_eq_left (withBot_add_mono le_rfl h)]

private lemma withBot_add_sup {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (c : WithBot ℤ) (f : ι → WithBot ℤ) : c + s.sup f = s.sup fun l ↦ c + f l := by
  obtain ⟨l₀, hl₀, hsup⟩ := Finset.exists_mem_eq_sup s hs f
  rw [hsup]
  refine le_antisymm (Finset.le_sup (f := fun l ↦ c + f l) hl₀) (Finset.sup_le fun l hl ↦ ?_)
  exact withBot_add_mono le_rfl (hsup ▸ Finset.le_sup hl)

/-- Commutativity of tropical matrix addition on `MaxPlusIntMat k`. -/
theorem addMaxPlusIntMat_comm {k : ℕ} (A B : MaxPlusIntMat k) :
    addMaxPlusIntMat A B = addMaxPlusIntMat B A := by ext i j; simp [max_comm]

/-- Associativity of tropical matrix addition on `MaxPlusIntMat k`. -/
theorem addMaxPlusIntMat_assoc {k : ℕ} (A B C : MaxPlusIntMat k) :
    addMaxPlusIntMat (addMaxPlusIntMat A B) C = addMaxPlusIntMat A (addMaxPlusIntMat B C) := by
  ext i j; simp [max_assoc]

/-- Idempotence of tropical matrix addition on `MaxPlusIntMat k`. -/
@[simp, grind =] theorem addMaxPlusIntMat_idem {k : ℕ} (A : MaxPlusIntMat k) :
    addMaxPlusIntMat A A = A := by ext i j; simp

/-- Associativity of tropical max-plus matrix multiplication on `MaxPlusIntMat k`. -/
theorem mulMaxPlusIntMat_assoc {k : ℕ} (A B C : MaxPlusIntMat k) :
    mulMaxPlusIntMat (mulMaxPlusIntMat A B) C = mulMaxPlusIntMat A (mulMaxPlusIntMat B C) := by
  ext i j
  have hs : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [mulMaxPlusIntMat_apply]
  calc (Finset.univ.sup fun m ↦ (Finset.univ.sup fun l ↦ A i l + B l m) + C m j)
    _ = Finset.univ.sup fun m ↦ Finset.univ.sup fun l ↦ A i l + B l m + C m j := by
        congr 1; ext m; rw [add_comm _ (C m j), withBot_add_sup hs]
        congr 1; ext l; exact add_comm (C m j) _
    _ = Finset.univ.sup fun l ↦ Finset.univ.sup fun m ↦ A i l + (B l m + C m j) := by
        rw [Finset.sup_comm]; congr 1; ext l; congr 1; ext m; exact add_assoc _ _ _
    _ = Finset.univ.sup fun l ↦ A i l + Finset.univ.sup fun m ↦ B l m + C m j := by
        congr 1; ext l; exact (withBot_add_sup hs (A i l) _).symm

/-- Left distributivity of `mulMaxPlusIntMat` over `addMaxPlusIntMat`. -/
theorem mulMaxPlusIntMat_addMaxPlusIntMat {k : ℕ} (A B C : MaxPlusIntMat k) :
    mulMaxPlusIntMat A (addMaxPlusIntMat B C) =
      addMaxPlusIntMat (mulMaxPlusIntMat A B) (mulMaxPlusIntMat A C) := by
  ext i j; simp only [mulMaxPlusIntMat_apply, addMaxPlusIntMat_apply, withBot_add_max_left]
  exact Finset.sup_sup

/-- Right distributivity of `mulMaxPlusIntMat` over `addMaxPlusIntMat`. -/
theorem addMaxPlusIntMat_mulMaxPlusIntMat {k : ℕ} (A B C : MaxPlusIntMat k) :
    mulMaxPlusIntMat (addMaxPlusIntMat A B) C =
      addMaxPlusIntMat (mulMaxPlusIntMat A C) (mulMaxPlusIntMat B C) := by
  ext i j
  have hmax : ∀ l, max (A i l) (B i l) + C l j = max (A i l + C l j) (B i l + C l j) := fun l ↦ by
    rw [add_comm _ (C l j), withBot_add_max_left, add_comm (C l j), add_comm (C l j)]
  simp only [mulMaxPlusIntMat_apply, addMaxPlusIntMat_apply, hmax]; exact Finset.sup_sup

/-- Left multiplicative identity law for `idMaxPlusIntMat` on `MaxPlusIntMat k`. -/
@[simp, grind =] theorem idMaxPlusIntMat_mul {k : ℕ} (A : MaxPlusIntMat k) :
    mulMaxPlusIntMat (idMaxPlusIntMat k) A = A := by
  ext i j; simp only [mulMaxPlusIntMat_apply, idMaxPlusIntMat_apply]
  refine le_antisymm (Finset.sup_le fun l _ ↦ by by_cases h : i = l <;> simp [h]) ?_
  simpa using Finset.le_sup (f := fun l ↦ (if i = l then (0 : WithBot ℤ) else ⊥) + A l j)
    (Finset.mem_univ i)

/-- Right multiplicative identity law for `idMaxPlusIntMat` on `MaxPlusIntMat k`. -/
@[simp, grind =] theorem mul_idMaxPlusIntMat {k : ℕ} (A : MaxPlusIntMat k) :
    mulMaxPlusIntMat A (idMaxPlusIntMat k) = A := by
  ext i j; simp only [mulMaxPlusIntMat_apply, idMaxPlusIntMat_apply]
  refine le_antisymm (Finset.sup_le fun l _ ↦ by by_cases h : l = j <;> simp [h]) ?_
  simpa using Finset.le_sup (f := fun l ↦ A i l + if l = j then (0 : WithBot ℤ) else ⊥)
    (Finset.mem_univ j)

/-- Exponent-addition law $W^{\otimes (x + y)} = W^{\otimes x} \otimes W^{\otimes y}$ on
`MaxPlusIntMat k`. -/
theorem powMaxPlusIntMat_add {k : ℕ} (W : MaxPlusIntMat k) (x y : ℕ) :
    powMaxPlusIntMat W (x + y) =
      mulMaxPlusIntMat (powMaxPlusIntMat W x) (powMaxPlusIntMat W y) := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Nat.add_succ, powMaxPlusIntMat_succ, ih, mulMaxPlusIntMat_assoc, ← powMaxPlusIntMat_succ]

/-- Shifting by $0 \in \mathbb{Z}$ acts as the identity on `MaxPlusIntMat k`. -/
@[simp, grind =] theorem shiftMaxPlusIntMat_zero {k : ℕ} (A : MaxPlusIntMat k) :
    shiftMaxPlusIntMat 0 A = A := by ext i j; simp

/-- Additive action law $(s + t) \otimes A = s \otimes (t \otimes A)$ for integer shifts. -/
theorem shiftMaxPlusIntMat_add {k : ℕ} (s t : ℤ) (A : MaxPlusIntMat k) :
    shiftMaxPlusIntMat (s + t) A = shiftMaxPlusIntMat s (shiftMaxPlusIntMat t A) := by
  ext i j; simp [WithBot.coe_add, add_assoc]

/-- Left linearity of tropical matrix multiplication with respect to integer scalar shifts. -/
theorem shiftMaxPlusIntMat_mul_left {k : ℕ} (s : ℤ) (A B : MaxPlusIntMat k) :
    mulMaxPlusIntMat (shiftMaxPlusIntMat s A) B =
      shiftMaxPlusIntMat s (mulMaxPlusIntMat A B) := by
  ext i j
  have hs : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [mulMaxPlusIntMat_apply, shiftMaxPlusIntMat_apply, add_assoc, withBot_add_sup hs]

/-- Right linearity of tropical matrix multiplication with respect to integer scalar shifts. -/
theorem shiftMaxPlusIntMat_mul_right {k : ℕ} (s : ℤ) (A B : MaxPlusIntMat k) :
    mulMaxPlusIntMat A (shiftMaxPlusIntMat s B) =
      shiftMaxPlusIntMat s (mulMaxPlusIntMat A B) := by
  ext i j
  have hs : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [mulMaxPlusIntMat_apply, shiftMaxPlusIntMat_apply, withBot_add_sup hs]
  congr 1; ext l; rw [← add_assoc, add_comm (A i l), add_assoc]

/-! ### Monoid Products, Knapsack / Shifted Knapsack & $\mathcal{M}_{\max,+}^k$ Embedding -/

/-- Monoid tropical product $W_1^{\otimes x_1} \otimes \cdots \otimes W_n^{\otimes x_n}$ over
`MaxPlusIntMat k`, defaulting empty products to `idMaxPlusIntMat k`. -/
def evalProdMaxPlusIntMat {k : ℕ} (ws : List (MaxPlusIntMat k)) (exps : List ℕ) :
    MaxPlusIntMat k :=
  (List.zipWith powMaxPlusIntMat ws exps).foldr mulMaxPlusIntMat (idMaxPlusIntMat k)
lemma evalProdMaxPlusIntMat_def {k : ℕ} (ws : List (MaxPlusIntMat k)) (exps : List ℕ) :
    evalProdMaxPlusIntMat ws exps =
      (List.zipWith powMaxPlusIntMat ws exps).foldr mulMaxPlusIntMat (idMaxPlusIntMat k) := by rfl
@[simp, grind =] lemma evalProdMaxPlusIntMat_nil_left {k : ℕ} (exps : List ℕ) :
    evalProdMaxPlusIntMat ([] : List (MaxPlusIntMat k)) exps = idMaxPlusIntMat k := by rfl
@[simp, grind =] lemma evalProdMaxPlusIntMat_nil_right {k : ℕ} (ws : List (MaxPlusIntMat k)) :
    evalProdMaxPlusIntMat ws [] = idMaxPlusIntMat k := by cases ws <;> simp [evalProdMaxPlusIntMat]
@[simp, grind =] lemma evalProdMaxPlusIntMat_cons_cons {k : ℕ} (w : MaxPlusIntMat k)
    (ws : List (MaxPlusIntMat k)) (x : ℕ) (exps : List ℕ) :
    evalProdMaxPlusIntMat (w :: ws) (x :: exps) =
      mulMaxPlusIntMat (powMaxPlusIntMat w x) (evalProdMaxPlusIntMat ws exps) := by rfl

private lemma evalProdMaxPlusIntMat_eq_id_of_sum_eq_zero {k : ℕ}
    (ws : List (MaxPlusIntMat k)) (exps : List ℕ) (hz : exps.sum = 0) :
    evalProdMaxPlusIntMat ws exps = idMaxPlusIntMat k := by
  induction ws generalizing exps with
  | nil => simp
  | cons w ws ih =>
    cases exps with
    | nil => simp
    | cons x xs =>
      simp only [List.sum_cons, Nat.add_eq_zero_iff] at hz
      rcases hz with ⟨rfl, hxs⟩; simp [ih xs hxs]

/-- Whenever `exps.length = ws.length` and `1 ≤ exps.sum`, `evalSubprod` agrees with
`evalProdMaxPlusIntMat`. -/
theorem evalSubprod_maxPlusIntMat_eq_some {k : ℕ}
    {ws : List (MaxPlusIntMat k)} {exps : List ℕ}
    (hlen : exps.length = ws.length) (hpos : 1 ≤ exps.sum) :
    evalSubprod mulMaxPlusIntMat powMaxPlusIntMat ws exps =
      some (evalProdMaxPlusIntMat ws exps) := by
  induction ws generalizing exps with
  | nil => cases exps <;> simp_all
  | cons w ws ih =>
    cases exps with
    | nil => simp at hlen
    | cons x xs =>
      have hlen' : xs.length = ws.length := by simpa using hlen
      cases x with
      | zero => simpa using ih hlen' (by simpa using hpos)
      | succ y =>
        by_cases hxs : xs.sum = 0
        · have hrep : xs = List.replicate ws.length 0 :=
            List.eq_replicate_iff.mpr ⟨hlen', fun z hz ↦
              Nat.eq_zero_of_le_zero ((List.le_sum_of_mem hz).trans (by omega))⟩
          rw [evalSubprod_cons_succ, hrep, evalSubprod_replicate_zero,
            evalProdMaxPlusIntMat_cons_cons,
            evalProdMaxPlusIntMat_eq_id_of_sum_eq_zero ws _ (hrep ▸ hxs), mul_idMaxPlusIntMat]
        · rw [evalSubprod_cons_succ, ih hlen' (Nat.pos_of_ne_zero hxs),
            evalProdMaxPlusIntMat_cons_cons]

/-- Subset-sum decision language $\mathbf{SSP}(\mathcal{R}_{\max,+}^k)$ on `MaxPlusIntMat k`. -/
def sspMaxPlusInt (k : ℕ) : Set (TropInst (MaxPlusIntMat k)) :=
  {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
    evalProdMaxPlusIntMat I.weights exps = I.target}
lemma sspMaxPlusInt_def (k : ℕ) :
    sspMaxPlusInt k = {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
      evalProdMaxPlusIntMat I.weights exps = I.target} := by rfl
@[simp, grind =] lemma mem_sspMaxPlusInt_iff {k : ℕ} {I : TropInst (MaxPlusIntMat k)} :
    I ∈ sspMaxPlusInt k ↔ ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
      evalProdMaxPlusIntMat I.weights exps = I.target := by rfl

/-- Knapsack decision language $\mathbf{KP}(\mathcal{R}_{\max,+}^k)$ on `MaxPlusIntMat k`. -/
def kpMaxPlusInt (k : ℕ) : Set (TropInst (MaxPlusIntMat k)) :=
  {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧
    evalProdMaxPlusIntMat I.weights exps = I.target}
lemma kpMaxPlusInt_def (k : ℕ) :
    kpMaxPlusInt k = {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧
      evalProdMaxPlusIntMat I.weights exps = I.target} := by rfl
@[simp, grind =] lemma mem_kpMaxPlusInt_iff {k : ℕ} {I : TropInst (MaxPlusIntMat k)} :
    I ∈ kpMaxPlusInt k ↔ ∃ exps : List ℕ, exps.length = I.weights.length ∧
      evalProdMaxPlusIntMat I.weights exps = I.target := by rfl

/-- Shifted tropical knapsack decision language $\mathbf{SKP}(\mathcal{R}_{\max,+}^k)$ deciding
whether $s \otimes W_1^{\otimes x_1} \otimes \cdots \otimes W_n^{\otimes x_n} = C$ for some
$s \in \mathbb{Z}$ and $x_1, \dots, x_n \in \mathbb{N}$. -/
def skpMaxPlusInt (k : ℕ) : Set (TropInst (MaxPlusIntMat k)) :=
  {I | ∃ (s : ℤ) (exps : List ℕ), exps.length = I.weights.length ∧
    shiftMaxPlusIntMat s (evalProdMaxPlusIntMat I.weights exps) = I.target}
lemma skpMaxPlusInt_def (k : ℕ) :
    skpMaxPlusInt k = {I | ∃ (s : ℤ) (exps : List ℕ), exps.length = I.weights.length ∧
      shiftMaxPlusIntMat s (evalProdMaxPlusIntMat I.weights exps) = I.target} := by rfl
@[simp, grind =] lemma mem_skpMaxPlusInt_iff {k : ℕ} {I : TropInst (MaxPlusIntMat k)} :
    I ∈ skpMaxPlusInt k ↔ ∃ (s : ℤ) (exps : List ℕ), exps.length = I.weights.length ∧
      shiftMaxPlusIntMat s (evalProdMaxPlusIntMat I.weights exps) = I.target := by rfl

/-- Subset-sum instances in $\mathbf{SSP}(\mathcal{R}_{\max,+}^k)$ lie in
$\mathbf{KP}(\mathcal{R}_{\max,+}^k)$. -/
theorem sspMaxPlusInt_subset_kpMaxPlusInt (k : ℕ) : sspMaxPlusInt k ⊆ kpMaxPlusInt k :=
  fun _ ⟨exps, hlen, _, hev⟩ ↦ ⟨exps, hlen, hev⟩

/-- Inclusion $\mathbf{KP}(\mathcal{R}_{\max,+}^k) \subseteq \mathbf{SKP}(\mathcal{R}_{\max,+}^k)$
via zero shift $s = 0$. -/
theorem kpMaxPlusInt_subset_skpMaxPlusInt (k : ℕ) : kpMaxPlusInt k ⊆ skpMaxPlusInt k :=
  fun _ ⟨exps, hlen, hev⟩ ↦ ⟨0, exps, hlen, by simp [hev]⟩

/-- Canonical entrywise inclusion of $\mathcal{M}_{\max,+}^k$ into $\mathcal{R}_{\max,+}^k$. -/
def toMaxPlusIntMat {k : ℕ} (A : MaxPlusMat k) : MaxPlusIntMat k :=
  Matrix.of fun i j ↦ ((A i j : ℤ) : WithBot ℤ)
lemma toMaxPlusIntMat_def {k : ℕ} (A : MaxPlusMat k) :
    toMaxPlusIntMat A = Matrix.of fun i j ↦ ((A i j : ℤ) : WithBot ℤ) := by rfl
@[simp, grind =] lemma toMaxPlusIntMat_apply {k : ℕ} (A : MaxPlusMat k) (i j : Fin k) :
    toMaxPlusIntMat A i j = ((A i j : ℤ) : WithBot ℤ) := by rfl

/-- Injectivity of the canonical embedding `toMaxPlusIntMat`. -/
theorem toMaxPlusIntMat_injective (k : ℕ) :
    Function.Injective (toMaxPlusIntMat (k := k)) := by
  intro A B h; ext i j; simpa [toMaxPlusIntMat_apply] using congrFun (congrFun h i) j

/-- `toMaxPlusIntMat` preserves tropical matrix addition (`max`). -/
theorem toMaxPlusIntMat_addMaxPlus {k : ℕ} (A B : MaxPlusMat k) :
    toMaxPlusIntMat (addMaxPlus A B) =
      addMaxPlusIntMat (toMaxPlusIntMat A) (toMaxPlusIntMat B) := by
  ext i j; rcases le_total (A i j) (B i j) with h | h
  · have h' : ((A i j : ℤ) : WithBot ℤ) ≤ ((B i j : ℤ) : WithBot ℤ) := by exact_mod_cast h
    simp [max_eq_right h, max_eq_right h']
  · have h' : ((B i j : ℤ) : WithBot ℤ) ≤ ((A i j : ℤ) : WithBot ℤ) := by exact_mod_cast h
    simp [max_eq_left h, max_eq_left h']

/-- `toMaxPlusIntMat` preserves `mulMaxPlus` for `1 ≤ k` (`[NeZero k]`). -/
theorem toMaxPlusIntMat_mulMaxPlus {k : ℕ} [NeZero k] (A B : MaxPlusMat k) :
    toMaxPlusIntMat (mulMaxPlus A B) =
      mulMaxPlusIntMat (toMaxPlusIntMat A) (toMaxPlusIntMat B) := by
  ext i j; simp only [toMaxPlusIntMat_apply, mulMaxPlus_apply, mulMaxPlusIntMat_apply]
  obtain ⟨l₀, hl₀, hsup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun l : Fin k ↦ A i l + B l j)
  rw [hsup]; refine le_antisymm ?_ (Finset.sup_le fun l hl ↦ ?_)
  · rw [Nat.cast_add, WithBot.coe_add]
    exact Finset.le_sup (f := fun l ↦ ((A i l : ℤ) : WithBot ℤ) + ((B l j : ℤ) : WithBot ℤ)) hl₀
  · rw [← WithBot.coe_add, ← Nat.cast_add]
    exact_mod_cast (hsup ▸ Finset.le_sup' (fun l' : Fin k ↦ A i l' + B l' j) hl)

/-- `toMaxPlusIntMat` preserves positive tropical matrix powers $A^{\otimes x}$ (`1 ≤ x`). -/
theorem toMaxPlusIntMat_powMaxPlus {k : ℕ} [NeZero k] (A : MaxPlusMat k) {x : ℕ} (hx : 1 ≤ x) :
    toMaxPlusIntMat (powMaxPlus A x) = powMaxPlusIntMat (toMaxPlusIntMat A) x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hx
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show d + 1 + 1 = d + 2 by omega, powMaxPlus_add_two, toMaxPlusIntMat_mulMaxPlus,
      ih (by omega), ← powMaxPlusIntMat_succ]

/-! ### Extended Integer Min-Plus Matrix Algebra $\mathcal{Q}_{\max,+}^k$ & Negation Isomorphism -/

/-- Square $k \times k$ matrices over $\overline{\mathbb{Z}} = \mathbb{Z} \cup \{+\infty\}$
($\mathcal{Q}_{\max,+}^k$). -/
abbrev MinPlusIntMat (k : ℕ) : Type := Matrix (Fin k) (Fin k) (WithTop ℤ)

/-- Entrywise tropical (`min`) addition on `MinPlusIntMat k`. -/
def addMinPlusIntMat {k : ℕ} (A B : MinPlusIntMat k) : MinPlusIntMat k :=
  Matrix.of fun i j ↦ min (A i j) (B i j)
lemma addMinPlusIntMat_def {k : ℕ} (A B : MinPlusIntMat k) :
    addMinPlusIntMat A B = Matrix.of fun i j ↦ min (A i j) (B i j) := by rfl
@[simp, grind =] lemma addMinPlusIntMat_apply {k : ℕ} (A B : MinPlusIntMat k) (i j : Fin k) :
    addMinPlusIntMat A B i j = min (A i j) (B i j) := by rfl

/-- Tropical min-plus matrix multiplication $(A \otimes B)_{ij} = \inf_l (A_{il} + B_{lj})$. -/
def mulMinPlusIntMat {k : ℕ} (A B : MinPlusIntMat k) : MinPlusIntMat k :=
  Matrix.of fun i j ↦ Finset.univ.inf fun l ↦ A i l + B l j
lemma mulMinPlusIntMat_def {k : ℕ} (A B : MinPlusIntMat k) :
    mulMinPlusIntMat A B = Matrix.of fun i j ↦ Finset.univ.inf fun l ↦ A i l + B l j := by rfl
@[simp, grind =] lemma mulMinPlusIntMat_apply {k : ℕ} (A B : MinPlusIntMat k) (i j : Fin k) :
    mulMinPlusIntMat A B i j = Finset.univ.inf fun l ↦ A i l + B l j := by rfl

/-- Tropical min-plus identity matrix on `MinPlusIntMat k` ($0$ on diagonal, `⊤` off diagonal). -/
def idMinPlusIntMat (k : ℕ) : MinPlusIntMat k :=
  Matrix.of fun i j ↦ if i = j then (0 : WithTop ℤ) else ⊤
lemma idMinPlusIntMat_def (k : ℕ) :
    idMinPlusIntMat k = Matrix.of fun i j ↦ if i = j then (0 : WithTop ℤ) else ⊤ := by rfl
@[simp, grind =] lemma idMinPlusIntMat_apply (k : ℕ) (i j : Fin k) :
    idMinPlusIntMat k i j = if i = j then (0 : WithTop ℤ) else ⊤ := by rfl

/-- Non-negative integer tropical matrix powers $W^{\otimes x}$ on `MinPlusIntMat k`. -/
def powMinPlusIntMat {k : ℕ} (W : MinPlusIntMat k) : ℕ → MinPlusIntMat k
  | 0 => idMinPlusIntMat k
  | x + 1 => mulMinPlusIntMat (powMinPlusIntMat W x) W
lemma powMinPlusIntMat_def {k : ℕ} (W : MinPlusIntMat k) (x : ℕ) :
    powMinPlusIntMat W x =
      match x with | 0 => idMinPlusIntMat k | y + 1 => mulMinPlusIntMat (powMinPlusIntMat W y) W :=
  by cases x <;> rfl
@[simp, grind =] lemma powMinPlusIntMat_zero {k : ℕ} (W : MinPlusIntMat k) :
    powMinPlusIntMat W 0 = idMinPlusIntMat k := by rfl
@[simp, grind =] lemma powMinPlusIntMat_succ {k : ℕ} (W : MinPlusIntMat k) (x : ℕ) :
    powMinPlusIntMat W (x + 1) = mulMinPlusIntMat (powMinPlusIntMat W x) W := by rfl

/-- Monoid tropical product $W_1^{\otimes x_1} \otimes \cdots \otimes W_n^{\otimes x_n}$ over
`MinPlusIntMat k`, defaulting empty products to `idMinPlusIntMat k`. -/
def evalProdMinPlusIntMat {k : ℕ} (ws : List (MinPlusIntMat k)) (exps : List ℕ) :
    MinPlusIntMat k :=
  (List.zipWith powMinPlusIntMat ws exps).foldr mulMinPlusIntMat (idMinPlusIntMat k)
lemma evalProdMinPlusIntMat_def {k : ℕ} (ws : List (MinPlusIntMat k)) (exps : List ℕ) :
    evalProdMinPlusIntMat ws exps =
      (List.zipWith powMinPlusIntMat ws exps).foldr mulMinPlusIntMat (idMinPlusIntMat k) := by rfl
@[simp, grind =] lemma evalProdMinPlusIntMat_nil_left {k : ℕ} (exps : List ℕ) :
    evalProdMinPlusIntMat ([] : List (MinPlusIntMat k)) exps = idMinPlusIntMat k := by rfl
@[simp, grind =] lemma evalProdMinPlusIntMat_nil_right {k : ℕ} (ws : List (MinPlusIntMat k)) :
    evalProdMinPlusIntMat ws [] = idMinPlusIntMat k := by cases ws <;> simp [evalProdMinPlusIntMat]
@[simp, grind =] lemma evalProdMinPlusIntMat_cons_cons {k : ℕ} (w : MinPlusIntMat k)
    (ws : List (MinPlusIntMat k)) (x : ℕ) (exps : List ℕ) :
    evalProdMinPlusIntMat (w :: ws) (x :: exps) =
      mulMinPlusIntMat (powMinPlusIntMat w x) (evalProdMinPlusIntMat ws exps) := by rfl

/-- Subset-sum decision language $\mathbf{SSP}(\mathcal{Q}_{\max,+}^k)$ on `MinPlusIntMat k`. -/
def sspMinPlusInt (k : ℕ) : Set (TropInst (MinPlusIntMat k)) :=
  {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
    evalProdMinPlusIntMat I.weights exps = I.target}
lemma sspMinPlusInt_def (k : ℕ) :
    sspMinPlusInt k = {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
      evalProdMinPlusIntMat I.weights exps = I.target} := by rfl
@[simp, grind =] lemma mem_sspMinPlusInt_iff {k : ℕ} {I : TropInst (MinPlusIntMat k)} :
    I ∈ sspMinPlusInt k ↔ ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
      evalProdMinPlusIntMat I.weights exps = I.target := by rfl

/-- Knapsack decision language $\mathbf{KP}(\mathcal{Q}_{\max,+}^k)$ on `MinPlusIntMat k`. -/
def kpMinPlusInt (k : ℕ) : Set (TropInst (MinPlusIntMat k)) :=
  {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧
    evalProdMinPlusIntMat I.weights exps = I.target}
lemma kpMinPlusInt_def (k : ℕ) :
    kpMinPlusInt k = {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧
      evalProdMinPlusIntMat I.weights exps = I.target} := by rfl
@[simp, grind =] lemma mem_kpMinPlusInt_iff {k : ℕ} {I : TropInst (MinPlusIntMat k)} :
    I ∈ kpMinPlusInt k ↔ ∃ exps : List ℕ, exps.length = I.weights.length ∧
      evalProdMinPlusIntMat I.weights exps = I.target := by rfl

/-- Subset-sum instances in $\mathbf{SSP}(\mathcal{Q}_{\max,+}^k)$ lie in
$\mathbf{KP}(\mathcal{Q}_{\max,+}^k)$. -/
theorem sspMinPlusInt_subset_kpMinPlusInt (k : ℕ) : sspMinPlusInt k ⊆ kpMinPlusInt k :=
  fun _ ⟨exps, hlen, _, hev⟩ ↦ ⟨exps, hlen, hev⟩

/-- Scalar tropical negation equivalence $\underline{\mathbb{Z}} \simeq \overline{\mathbb{Z}}$
sending `⊥ ↔ ⊤` and `(z : ℤ) ↔ (-z : ℤ)`. -/
def tropNegInt : WithBot ℤ ≃ WithTop ℤ where
  toFun | ⊥ => ⊤ | (z : ℤ) => ((-z : ℤ) : WithTop ℤ)
  invFun | ⊤ => ⊥ | (z : ℤ) => ((-z : ℤ) : WithBot ℤ)
  left_inv x := by cases x <;> simp
  right_inv y := by cases y <;> simp
@[simp, grind =] lemma tropNegInt_bot : tropNegInt ⊥ = ⊤ := by rfl
@[simp, grind =] lemma tropNegInt_coe (z : ℤ) :
    tropNegInt (z : WithBot ℤ) = ((-z : ℤ) : WithTop ℤ) := by rfl
@[simp, grind =] lemma tropNegInt_symm_top : tropNegInt.symm ⊤ = ⊥ := by rfl
@[simp, grind =] lemma tropNegInt_symm_coe (z : ℤ) :
    tropNegInt.symm (z : WithTop ℤ) = ((-z : ℤ) : WithBot ℤ) := by rfl

private lemma tropNegInt_le_iff {x y : WithBot ℤ} : tropNegInt x ≤ tropNegInt y ↔ y ≤ x := by
  cases x with
  | bot => cases y <;> simp
  | coe a =>
    cases y with
    | bot => simp
    | coe b => rw [tropNegInt_coe, tropNegInt_coe, WithTop.coe_le_coe, WithBot.coe_le_coe]; omega

private lemma tropNegInt_max (x y : WithBot ℤ) :
    tropNegInt (max x y) = min (tropNegInt x) (tropNegInt y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_right (tropNegInt_le_iff.mpr h)]
  · rw [max_eq_left h, min_eq_left (tropNegInt_le_iff.mpr h)]

private lemma tropNegInt_add (x y : WithBot ℤ) :
    tropNegInt (x + y) = tropNegInt x + tropNegInt y := by
  cases x with
  | bot => rfl
  | coe a =>
    cases y with
    | bot => rfl
    | coe b =>
      rw [← WithBot.coe_add, tropNegInt_coe, tropNegInt_coe, tropNegInt_coe, ← WithTop.coe_add]
      congr 1; omega

private lemma tropNegInt_sup {ι : Type*} (s : Finset ι) (f : ι → WithBot ℤ) :
    tropNegInt (s.sup f) = s.inf fun l ↦ tropNegInt (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s _ ih =>
    rw [Finset.sup_insert, Finset.inf_insert]
    exact (tropNegInt_max (f a) (s.sup f)).trans (congrArg _ ih)

/-- Entrywise tropical negation isomorphism $\mathcal{R}_{\max,+}^k \simeq \mathcal{Q}_{\max,+}^k$
sending `⊥ ↔ ⊤` and `(z : ℤ) ↔ (-z : ℤ)`. -/
def equivMaxPlusMinPlusIntMat (k : ℕ) : MaxPlusIntMat k ≃ MinPlusIntMat k where
  toFun A := Matrix.of fun i j ↦ tropNegInt (A i j)
  invFun B := Matrix.of fun i j ↦ tropNegInt.symm (B i j)
  left_inv A := by ext i j; simp
  right_inv B := by ext i j; simp
@[simp, grind =] lemma equivMaxPlusMinPlusIntMat_apply (k : ℕ) (A : MaxPlusIntMat k)
    (i j : Fin k) : equivMaxPlusMinPlusIntMat k A i j = tropNegInt (A i j) := by rfl
@[simp, grind =] lemma equivMaxPlusMinPlusIntMat_symm_apply (k : ℕ) (B : MinPlusIntMat k)
    (i j : Fin k) : (equivMaxPlusMinPlusIntMat k).symm B i j = tropNegInt.symm (B i j) := by rfl

/-- `equivMaxPlusMinPlusIntMat` intertwines `addMaxPlusIntMat` and `addMinPlusIntMat`. -/
theorem equivMaxPlusMinPlusIntMat_add {k : ℕ} (A B : MaxPlusIntMat k) :
    equivMaxPlusMinPlusIntMat k (addMaxPlusIntMat A B) =
      addMinPlusIntMat (equivMaxPlusMinPlusIntMat k A) (equivMaxPlusMinPlusIntMat k B) := by
  ext i j; simp [tropNegInt_max]

/-- `equivMaxPlusMinPlusIntMat` intertwines `mulMaxPlusIntMat` and `mulMinPlusIntMat`. -/
theorem equivMaxPlusMinPlusIntMat_mul {k : ℕ} (A B : MaxPlusIntMat k) :
    equivMaxPlusMinPlusIntMat k (mulMaxPlusIntMat A B) =
      mulMinPlusIntMat (equivMaxPlusMinPlusIntMat k A) (equivMaxPlusMinPlusIntMat k B) := by
  ext i j; simp [tropNegInt_sup, tropNegInt_add]

/-- `equivMaxPlusMinPlusIntMat` sends `idMaxPlusIntMat k` to `idMinPlusIntMat k`. -/
@[simp, grind =] theorem equivMaxPlusMinPlusIntMat_id (k : ℕ) :
    equivMaxPlusMinPlusIntMat k (idMaxPlusIntMat k) = idMinPlusIntMat k := by
  ext i j; by_cases h : i = j <;> simp [h, ← WithBot.coe_zero, ← WithTop.coe_zero]

/-- `equivMaxPlusMinPlusIntMat` intertwines tropical matrix powers. -/
theorem equivMaxPlusMinPlusIntMat_pow {k : ℕ} (W : MaxPlusIntMat k) (x : ℕ) :
    equivMaxPlusMinPlusIntMat k (powMaxPlusIntMat W x) =
      powMinPlusIntMat (equivMaxPlusMinPlusIntMat k W) x := by
  induction x with
  | zero => simp
  | succ x ih => simp [equivMaxPlusMinPlusIntMat_mul, ih]

/-- `equivMaxPlusMinPlusIntMat` intertwines monoid product evaluation across matrix lists. -/
theorem equivMaxPlusMinPlusIntMat_evalProd {k : ℕ}
    (ws : List (MaxPlusIntMat k)) (exps : List ℕ) :
    equivMaxPlusMinPlusIntMat k (evalProdMaxPlusIntMat ws exps) =
      evalProdMinPlusIntMat (ws.map (equivMaxPlusMinPlusIntMat k)) exps := by
  induction ws generalizing exps with
  | nil => simp
  | cons w ws ih =>
    cases exps with
    | nil => simp
    | cons x xs => simp [equivMaxPlusMinPlusIntMat_mul, equivMaxPlusMinPlusIntMat_pow, ih xs]

/-- Instance-level tropical negation equivalence `TropInst (MaxPlusIntMat k) ≃
TropInst (MinPlusIntMat k)`. -/
def equivTropInstMaxPlusMinPlusInt (k : ℕ) :
    TropInst (MaxPlusIntMat k) ≃ TropInst (MinPlusIntMat k) where
  toFun I := ⟨I.weights.map (equivMaxPlusMinPlusIntMat k), equivMaxPlusMinPlusIntMat k I.target⟩
  invFun J :=
    ⟨J.weights.map (equivMaxPlusMinPlusIntMat k).symm, (equivMaxPlusMinPlusIntMat k).symm J.target⟩
  left_inv I := by cases I; simp [Function.comp_def]
  right_inv J := by cases J; simp [Function.comp_def]
@[simp, grind =] lemma equivTropInstMaxPlusMinPlusInt_weights (k : ℕ)
    (I : TropInst (MaxPlusIntMat k)) :
    (equivTropInstMaxPlusMinPlusInt k I).weights = I.weights.map (equivMaxPlusMinPlusIntMat k) := by
  rfl
@[simp, grind =] lemma equivTropInstMaxPlusMinPlusInt_target (k : ℕ)
    (I : TropInst (MaxPlusIntMat k)) :
    (equivTropInstMaxPlusMinPlusInt k I).target = equivMaxPlusMinPlusIntMat k I.target := by rfl

/-- `equivTropInstMaxPlusMinPlusInt` identifies $\mathbf{SSP}(\mathcal{R}_{\max,+}^k)$ with
$\mathbf{SSP}(\mathcal{Q}_{\max,+}^k)$. -/
theorem mem_sspMinPlusInt_equiv_iff {k : ℕ} {I : TropInst (MaxPlusIntMat k)} :
    equivTropInstMaxPlusMinPlusInt k I ∈ sspMinPlusInt k ↔ I ∈ sspMaxPlusInt k := by
  simp [← equivMaxPlusMinPlusIntMat_evalProd, (equivMaxPlusMinPlusIntMat k).injective.eq_iff]

/-- `equivTropInstMaxPlusMinPlusInt` identifies $\mathbf{KP}(\mathcal{R}_{\max,+}^k)$ with
$\mathbf{KP}(\mathcal{Q}_{\max,+}^k)$. -/
theorem mem_kpMinPlusInt_equiv_iff {k : ℕ} {I : TropInst (MaxPlusIntMat k)} :
    equivTropInstMaxPlusMinPlusInt k I ∈ kpMinPlusInt k ↔ I ∈ kpMaxPlusInt k := by
  simp [← equivMaxPlusMinPlusIntMat_evalProd, (equivMaxPlusMinPlusIntMat k).injective.eq_iff]

/-- Commutativity of tropical matrix addition on `MinPlusIntMat k`. -/
theorem addMinPlusIntMat_comm {k : ℕ} (A B : MinPlusIntMat k) :
    addMinPlusIntMat A B = addMinPlusIntMat B A := by ext i j; simp [min_comm]

/-- Associativity of tropical matrix addition on `MinPlusIntMat k`. -/
theorem addMinPlusIntMat_assoc {k : ℕ} (A B C : MinPlusIntMat k) :
    addMinPlusIntMat (addMinPlusIntMat A B) C = addMinPlusIntMat A (addMinPlusIntMat B C) := by
  ext i j; simp [min_assoc]

/-- Idempotence of tropical matrix addition on `MinPlusIntMat k`. -/
@[simp, grind =] theorem addMinPlusIntMat_idem {k : ℕ} (A : MinPlusIntMat k) :
    addMinPlusIntMat A A = A := by ext i j; simp

/-- Associativity of tropical min-plus matrix multiplication on `MinPlusIntMat k`. -/
theorem mulMinPlusIntMat_assoc {k : ℕ} (A B C : MinPlusIntMat k) :
    mulMinPlusIntMat (mulMinPlusIntMat A B) C = mulMinPlusIntMat A (mulMinPlusIntMat B C) := by
  obtain ⟨A', rfl⟩ := (equivMaxPlusMinPlusIntMat k).surjective A
  obtain ⟨B', rfl⟩ := (equivMaxPlusMinPlusIntMat k).surjective B
  obtain ⟨C', rfl⟩ := (equivMaxPlusMinPlusIntMat k).surjective C
  simp only [← equivMaxPlusMinPlusIntMat_mul, mulMaxPlusIntMat_assoc]

/-- Left distributivity of `mulMinPlusIntMat` over `addMinPlusIntMat`. -/
theorem mulMinPlusIntMat_addMinPlusIntMat {k : ℕ} (A B C : MinPlusIntMat k) :
    mulMinPlusIntMat A (addMinPlusIntMat B C) =
      addMinPlusIntMat (mulMinPlusIntMat A B) (mulMinPlusIntMat A C) := by
  obtain ⟨A', rfl⟩ := (equivMaxPlusMinPlusIntMat k).surjective A
  obtain ⟨B', rfl⟩ := (equivMaxPlusMinPlusIntMat k).surjective B
  obtain ⟨C', rfl⟩ := (equivMaxPlusMinPlusIntMat k).surjective C
  simp only [← equivMaxPlusMinPlusIntMat_add, ← equivMaxPlusMinPlusIntMat_mul,
    mulMaxPlusIntMat_addMaxPlusIntMat]

/-- Right distributivity of `mulMinPlusIntMat` over `addMinPlusIntMat`. -/
theorem addMinPlusIntMat_mulMinPlusIntMat {k : ℕ} (A B C : MinPlusIntMat k) :
    mulMinPlusIntMat (addMinPlusIntMat A B) C =
      addMinPlusIntMat (mulMinPlusIntMat A C) (mulMinPlusIntMat B C) := by
  obtain ⟨A', rfl⟩ := (equivMaxPlusMinPlusIntMat k).surjective A
  obtain ⟨B', rfl⟩ := (equivMaxPlusMinPlusIntMat k).surjective B
  obtain ⟨C', rfl⟩ := (equivMaxPlusMinPlusIntMat k).surjective C
  simp only [← equivMaxPlusMinPlusIntMat_add, ← equivMaxPlusMinPlusIntMat_mul,
    addMaxPlusIntMat_mulMaxPlusIntMat]

/-- Left multiplicative identity law for `idMinPlusIntMat` on `MinPlusIntMat k`. -/
@[simp, grind =] theorem idMinPlusIntMat_mul {k : ℕ} (A : MinPlusIntMat k) :
    mulMinPlusIntMat (idMinPlusIntMat k) A = A := by
  obtain ⟨A', rfl⟩ := (equivMaxPlusMinPlusIntMat k).surjective A
  rw [← equivMaxPlusMinPlusIntMat_id, ← equivMaxPlusMinPlusIntMat_mul, idMaxPlusIntMat_mul]

/-- Right multiplicative identity law for `idMinPlusIntMat` on `MinPlusIntMat k`. -/
@[simp, grind =] theorem mul_idMinPlusIntMat {k : ℕ} (A : MinPlusIntMat k) :
    mulMinPlusIntMat A (idMinPlusIntMat k) = A := by
  obtain ⟨A', rfl⟩ := (equivMaxPlusMinPlusIntMat k).surjective A
  rw [← equivMaxPlusMinPlusIntMat_id, ← equivMaxPlusMinPlusIntMat_mul, mul_idMaxPlusIntMat]

/-- Exponent-addition law $W^{\otimes (x + y)} = W^{\otimes x} \otimes W^{\otimes y}$ on
`MinPlusIntMat k`. -/
theorem powMinPlusIntMat_add {k : ℕ} (W : MinPlusIntMat k) (x y : ℕ) :
    powMinPlusIntMat W (x + y) =
      mulMinPlusIntMat (powMinPlusIntMat W x) (powMinPlusIntMat W y) := by
  obtain ⟨W', rfl⟩ := (equivMaxPlusMinPlusIntMat k).surjective W
  simp only [← equivMaxPlusMinPlusIntMat_pow, ← equivMaxPlusMinPlusIntMat_mul,
    powMaxPlusIntMat_add]

/-- Whenever `exps.length = ws.length` and `1 ≤ exps.sum`, `evalSubprod` on `MinPlusIntMat k`
agrees with `evalProdMinPlusIntMat`. -/
theorem evalSubprod_minPlusIntMat_eq_some {k : ℕ}
    {ws : List (MinPlusIntMat k)} {exps : List ℕ}
    (hlen : exps.length = ws.length) (hpos : 1 ≤ exps.sum) :
    evalSubprod mulMinPlusIntMat powMinPlusIntMat ws exps =
      some (evalProdMinPlusIntMat ws exps) := by
  let ws' := ws.map (equivMaxPlusMinPlusIntMat k).symm
  have hws : ws'.map (equivMaxPlusMinPlusIntMat k) = ws := by simp [ws', Function.comp_def]
  have hlen' : exps.length = ws'.length := by simpa [ws'] using hlen
  have hmap := evalSubprod_map mulMaxPlusIntMat powMaxPlusIntMat mulMinPlusIntMat powMinPlusIntMat
    (equivMaxPlusMinPlusIntMat k) (fun a b ↦ equivMaxPlusMinPlusIntMat_mul a b)
    (fun a {_} _ ↦ equivMaxPlusMinPlusIntMat_pow a _) ws' exps
  rw [← hws, ← hmap, evalSubprod_maxPlusIntMat_eq_some hlen' hpos, Option.map_some,
    equivMaxPlusMinPlusIntMat_evalProd]

/-! ### Non-Commuting $2 \times 2$ Separation Witnesses for $\mathcal{R}_{\max,+}^2$ -/

private def w1Sep : MaxPlusIntMat 2 := Matrix.of fun i j ↦
  match i, j with
  | 0, 0 => ((-1 : ℤ) : WithBot ℤ) | 0, 1 => ((0 : ℤ) : WithBot ℤ)
  | 1, 0 => ⊥ | 1, 1 => ((-2 : ℤ) : WithBot ℤ)

private def w2Sep : MaxPlusIntMat 2 := Matrix.of fun i j ↦
  match i, j with
  | 0, 0 => ((-2 : ℤ) : WithBot ℤ) | 0, 1 => ⊥
  | 1, 0 => ((0 : ℤ) : WithBot ℤ) | 1, 1 => ((-1 : ℤ) : WithBot ℤ)

private lemma fin2_sup (f : Fin 2 → WithBot ℤ) : Finset.univ.sup f = max (f 0) (f 1) := by
  refine le_antisymm (Finset.sup_le fun l _ ↦ ?_)
    (max_le (Finset.le_sup (Finset.mem_univ 0)) (Finset.le_sup (Finset.mem_univ 1)))
  fin_cases l
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma powMaxPlusIntMat_w1Sep_succ (x : ℕ) :
    powMaxPlusIntMat w1Sep (x + 1) = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => ((-((x : ℤ) + 1) : ℤ) : WithBot ℤ)
      | 0, 1 => ((-(x : ℤ) : ℤ) : WithBot ℤ)
      | 1, 0 => ⊥
      | 1, 1 => ((-(2 * ((x : ℤ) + 1)) : ℤ) : WithBot ℤ) := by
  induction x with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> decide
  | succ x ih =>
    ext i j; rw [powMaxPlusIntMat_succ, mulMaxPlusIntMat_apply, fin2_sup, ih]
    fin_cases i <;> fin_cases j
    · simp only [w1Sep, Matrix.of_apply, WithBot.add_bot, max_bot_right, ← WithBot.coe_add,
        WithBot.coe_inj]; omega
    · simp only [w1Sep, Matrix.of_apply, ← WithBot.coe_add]
      rw [max_eq_left (WithBot.coe_le_coe.mpr (by omega)), WithBot.coe_inj]; omega
    · simp [w1Sep]
    · simp only [w1Sep, Matrix.of_apply, WithBot.bot_add, max_bot_left, ← WithBot.coe_add,
        WithBot.coe_inj]; omega

private lemma powMaxPlusIntMat_w2Sep_succ (y : ℕ) :
    powMaxPlusIntMat w2Sep (y + 1) = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => ((-(2 * ((y : ℤ) + 1)) : ℤ) : WithBot ℤ)
      | 0, 1 => ⊥
      | 1, 0 => ((-(y : ℤ) : ℤ) : WithBot ℤ)
      | 1, 1 => ((-((y : ℤ) + 1) : ℤ) : WithBot ℤ) := by
  induction y with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> decide
  | succ y ih =>
    ext i j; rw [powMaxPlusIntMat_succ, mulMaxPlusIntMat_apply, fin2_sup, ih]
    fin_cases i <;> fin_cases j
    · simp only [w2Sep, Matrix.of_apply, WithBot.bot_add, max_bot_right, ← WithBot.coe_add,
        WithBot.coe_inj]; omega
    · simp [w2Sep]
    · simp only [w2Sep, Matrix.of_apply, ← WithBot.coe_add]
      rw [max_eq_right (WithBot.coe_le_coe.mpr (by omega)), WithBot.coe_inj]; omega
    · simp only [w2Sep, Matrix.of_apply, WithBot.add_bot, max_bot_left, ← WithBot.coe_add,
        WithBot.coe_inj]; omega

private lemma mul_nonpos_maxPlusIntMat {k : ℕ} {A B : MaxPlusIntMat k}
    (hA : ∀ i j, A i j ≤ 0) (hB : ∀ i j, B i j ≤ 0) :
    ∀ i j, mulMaxPlusIntMat A B i j ≤ 0 := fun i j ↦ by
  rw [mulMaxPlusIntMat_apply]
  exact Finset.sup_le fun l _ ↦ by simpa using withBot_add_mono (hA i l) (hB l j)

private lemma pow_nonpos_maxPlusIntMat {k : ℕ} {W : MaxPlusIntMat k}
    (hW : ∀ i j, W i j ≤ 0) (x : ℕ) : ∀ i j, powMaxPlusIntMat W x i j ≤ 0 := by
  induction x with
  | zero => intro i j; by_cases h : i = j <;> simp [h]
  | succ x ih => exact mul_nonpos_maxPlusIntMat ih hW

/-- Concrete non-commuting $2 \times 2$ separation witnesses in $\mathcal{R}_{\max,+}^2$: there
exist non-commuting generators $W_1, W_2 \in \mathcal{R}_{\max,+}^2$ containing both negative
integer entries and `⊥` ($-\infty$) entries, together with targets
$C_{\mathrm{ssp}}, C_{\mathrm{kp}}, C_{\mathrm{skp}}, C_{\mathrm{no}} \in \mathcal{R}_{\max,+}^2$,
separating $\mathbf{SSP}(\mathcal{R}_{\max,+}^2) \subset \mathbf{KP}(\mathcal{R}_{\max,+}^2)
\subset \mathbf{SKP}(\mathcal{R}_{\max,+}^2) \subset \mathrm{univ}$. -/
theorem exists_skpMaxPlusInt_not_kpMaxPlusInt :
    ∃ W₁ W₂ C_ssp C_kp C_skp C_no : MaxPlusIntMat 2,
      mulMaxPlusIntMat W₁ W₂ ≠ mulMaxPlusIntMat W₂ W₁ ∧
      (∃ i j, ∃ z : ℤ, z < 0 ∧ W₁ i j = (z : WithBot ℤ)) ∧ (∃ i j, W₁ i j = ⊥) ∧
      (∃ i j, ∃ z : ℤ, z < 0 ∧ W₂ i j = (z : WithBot ℤ)) ∧ (∃ i j, W₂ i j = ⊥) ∧
      (⟨[W₁, W₂], C_ssp⟩ : TropInst (MaxPlusIntMat 2)) ∈ sspMaxPlusInt 2 ∧
      (⟨[W₁, W₂], C_kp⟩ : TropInst (MaxPlusIntMat 2)) ∈ kpMaxPlusInt 2 ∧
      (⟨[W₁, W₂], C_kp⟩ : TropInst (MaxPlusIntMat 2)) ∉ sspMaxPlusInt 2 ∧
      (⟨[W₁, W₂], C_skp⟩ : TropInst (MaxPlusIntMat 2)) ∈ skpMaxPlusInt 2 ∧
      (⟨[W₁, W₂], C_skp⟩ : TropInst (MaxPlusIntMat 2)) ∉ kpMaxPlusInt 2 ∧
      (⟨[W₁, W₂], C_no⟩ : TropInst (MaxPlusIntMat 2)) ∉ skpMaxPlusInt 2 := by
  let C_ssp : MaxPlusIntMat 2 := mulMaxPlusIntMat w1Sep w2Sep
  let C_kp : MaxPlusIntMat 2 := mulMaxPlusIntMat (powMaxPlusIntMat w1Sep 2) w2Sep
  let C_skp : MaxPlusIntMat 2 := shiftMaxPlusIntMat 5 C_ssp
  let C_no : MaxPlusIntMat 2 := Matrix.of fun _ _ ↦ ((0 : ℤ) : WithBot ℤ)
  refine ⟨w1Sep, w2Sep, C_ssp, C_kp, C_skp, C_no,
    by decide, ⟨0, 0, -1, by omega, rfl⟩, ⟨1, 0, rfl⟩, ⟨0, 0, -2, by omega, rfl⟩, ⟨0, 1, rfl⟩,
    ⟨[1, 1], rfl, by decide, by simp [C_ssp]⟩, ⟨[2, 1], rfl, by simp [C_kp]⟩, ?_,
    ⟨5, [1, 1], rfl, by simp [C_skp, C_ssp]⟩, ?_, ?_⟩
  · rw [mem_sspMaxPlusInt_iff]
    rintro ⟨exps, hlen, h01, hev⟩
    rcases exps with _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩ <;> cases hlen
    have hx₁ : x₁ = 0 ∨ x₁ = 1 := by have := h01 x₁ List.mem_cons_self; omega
    have hx₂ : x₂ = 0 ∨ x₂ = 1 := by
      have := h01 x₂ (List.mem_cons_of_mem _ List.mem_cons_self); omega
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;>
      exact absurd hev (by decide)
  · rw [mem_kpMaxPlusInt_iff]
    rintro ⟨exps, hlen, hev⟩
    rcases exps with _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩ <;> cases hlen
    have hw1 : ∀ i j, w1Sep i j ≤ 0 := fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
    have hw2 : ∀ i j, w2Sep i j ≤ 0 := fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
    have hle : evalProdMaxPlusIntMat [w1Sep, w2Sep] [x₁, x₂] 0 0 ≤ 0 := by
      simpa using mul_nonpos_maxPlusIntMat (pow_nonpos_maxPlusIntMat hw1 x₁)
        (pow_nonpos_maxPlusIntMat hw2 x₂) 0 0
    have hev00 : evalProdMaxPlusIntMat [w1Sep, w2Sep] [x₁, x₂] 0 0 = C_skp 0 0 :=
      congrFun (congrFun hev 0) 0
    have hcskp : C_skp 0 0 = ((5 : ℤ) : WithBot ℤ) := by decide
    rw [hev00, hcskp] at hle
    exact absurd (WithBot.coe_le_coe.mp hle) (by omega)
  · rw [mem_skpMaxPlusInt_iff]
    rintro ⟨s, exps, hlen, hev⟩
    rcases exps with _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩ <;> cases hlen
    dsimp only at hev
    rw [evalProdMaxPlusIntMat_cons_cons, evalProdMaxPlusIntMat_cons_cons,
      evalProdMaxPlusIntMat_nil_right, mul_idMaxPlusIntMat] at hev
    cases x₁ with
    | zero =>
      rw [powMaxPlusIntMat_zero, idMaxPlusIntMat_mul] at hev
      have h01 := congrFun (congrFun hev 0) 1
      cases x₂ with
      | zero => simp [C_no] at h01
      | succ y => rw [powMaxPlusIntMat_w2Sep_succ] at h01; simp [C_no] at h01
    | succ x =>
      cases x₂ with
      | zero =>
        rw [powMaxPlusIntMat_zero, mul_idMaxPlusIntMat, powMaxPlusIntMat_w1Sep_succ] at hev
        have h10 := congrFun (congrFun hev 1) 0
        simp [C_no] at h10
      | succ y =>
        rw [powMaxPlusIntMat_w1Sep_succ, powMaxPlusIntMat_w2Sep_succ] at hev
        have h00 := congrFun (congrFun hev 0) 0
        have h01 := congrFun (congrFun hev 0) 1
        simp only [shiftMaxPlusIntMat_apply, mulMaxPlusIntMat_apply, fin2_sup, Matrix.of_apply,
          C_no] at h00 h01
        have hmax :
            max (((-((x : ℤ) + 1) : ℤ) : WithBot ℤ) + ((-(2 * ((y : ℤ) + 1)) : ℤ) : WithBot ℤ))
              (((-(x : ℤ) : ℤ) : WithBot ℤ) + ((-(y : ℤ) : ℤ) : WithBot ℤ)) =
              ((-(x : ℤ) + -(y : ℤ) : ℤ) : WithBot ℤ) := by
          rw [← WithBot.coe_add, ← WithBot.coe_add,
            max_eq_right (WithBot.coe_le_coe.mpr (by omega))]
        rw [hmax, ← WithBot.coe_add, WithBot.coe_inj] at h00
        simp only [WithBot.add_bot, max_bot_left, ← WithBot.coe_add, WithBot.coe_inj] at h01
        omega

/-- Strict inclusion $\mathbf{SSP}(\mathcal{R}_{\max,+}^2) \subset
\mathbf{KP}(\mathcal{R}_{\max,+}^2)$. -/
theorem sspMaxPlusInt_ssubset_kpMaxPlusInt_two : sspMaxPlusInt 2 ⊂ kpMaxPlusInt 2 := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨sspMaxPlusInt_subset_kpMaxPlusInt 2, fun hEq ↦ ?_⟩
  obtain ⟨_, _, _, C_kp, _, _, _, _, _, _, _, _, hkp, hnssp, _, _, _⟩ :=
    exists_skpMaxPlusInt_not_kpMaxPlusInt
  exact hnssp (hEq ▸ hkp)

/-- Strict inclusion $\mathbf{KP}(\mathcal{R}_{\max,+}^2) \subset
\mathbf{SKP}(\mathcal{R}_{\max,+}^2)$. -/
theorem kpMaxPlusInt_ssubset_skpMaxPlusInt_two : kpMaxPlusInt 2 ⊂ skpMaxPlusInt 2 := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨kpMaxPlusInt_subset_skpMaxPlusInt 2, fun hEq ↦ ?_⟩
  obtain ⟨_, _, _, _, C_skp, _, _, _, _, _, _, _, _, _, hskp, hnkp, _⟩ :=
    exists_skpMaxPlusInt_not_kpMaxPlusInt
  exact hnkp (hEq ▸ hskp)

/-- Strict inclusion $\mathbf{SKP}(\mathcal{R}_{\max,+}^2) \subset \mathrm{univ}$. -/
theorem skpMaxPlusInt_ssubset_univ_two : skpMaxPlusInt 2 ⊂ Set.univ := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun hEq ↦ ?_⟩
  obtain ⟨_, _, _, _, _, C_no, _, _, _, _, _, _, _, _, _, _, hnno⟩ :=
    exists_skpMaxPlusInt_not_kpMaxPlusInt
  exact hnno (hEq ▸ Set.mem_univ _)

end Papers.arxiv_2503_09983
