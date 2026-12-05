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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2503_09983.Defs

import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith

/-!
# Tropical Knapsack Languages, Discrete Logarithm Specs, and Principal Solutions

This module formalizes the semigroup and tropical knapsack/subset-sum decision languages,
introductory optimization/group/tropical-discrete-logarithm specifications (Section 1), and
Lemma 1 characterizing one-sided tropical linear systems via principal solutions (Section 2)
from Buchinskiy, Kotov, and Treier, *On tropical knapsack-type problems* (`arXiv:2503.09983`),
under standard Lean axioms.

## Main declarations

- **Instances and semigroup subproducts**: `TropInst`, `evalSubprod`, `evalSubprod_append`,
  `evalSubprod_replicate_left`, `evalSubprod_map`, `powMaxPlus_le_of_evalSubprod_eq_some`,
  `powMaxTimes_le_of_evalSubprod_eq_some`.
- **Tropical and scalar knapsack/subset-sum languages**: `semigroupSSP`, `semigroupKP`,
  `sspMaxPlus`, `kpMaxPlus`, `sspMaxTimes`, `kpMaxTimes`, `natAddSSP`, `natAddSemigroupSSP`,
  `natAddKP`, `natAddSemigroupKP`, `pnatMulSSP`, `pnatMulSemigroupSSP`, `pnatMulKP`,
  `pnatMulSemigroupKP`, and target-threshold equivalence theorems.
- **Introductory optimization, group, and discrete logarithm specs**: `IsZeroOneKnapsackOpt`,
  `IsSubsetSumOpt`, `IsUnboundedKnapsackOpt`, `groupKP`, `groupSSP`, `mulMaxPlusRealMat`,
  `idMaxPlusRealMat`, `powMaxPlusRealMat`, `shiftMaxPlusRealMat`, `HasTropDiscreteLog`,
  `HasTwoSidedTropDiscreteLog`, `HasShiftedTropDiscreteLog`,
  `HasShiftedTwoSidedTropDiscreteLog`.
- **One-sided tropical linear systems (Lemma 1)**: `linSolMaxPlus`, `linSolMaxTimes`,
  `factorPairsMaxTimes`, `finite_linSolMaxPlus`, `finite_linSolMaxTimes`,
  `finite_factorPairsMaxTimes`, `principalSolMaxPlus`, `activeMaxPlus`,
  `mem_linSolMaxPlus_iff_principal`, `principalSolMaxTimes`, `activeMaxTimes`, and
  `mem_linSolMaxTimes_iff_principal`.

## Source correspondence

- Section 1 (`\label{P1}`–`\label{TropicalSubsetSum}`, lines 81–189).
- Section 2 (`\label{MatLinEq}`, lines 191–263).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_09983

/-! ### Section 2: Semigroup & Tropical Knapsack / Subset-Sum Decision Languages -/

/-- Instance $(w_1, \dots, w_n, c)$ of a knapsack or subset-sum problem over a carrier `M`. -/
@[ext]
structure TropInst (M : Type*) where
  /-- Ordered list $(w_1, \dots, w_n)$ of item weights/generators. -/
  weights : List M
  /-- Target element $c$. -/
  target : M
  deriving DecidableEq

/-- Formal nonempty semigroup subproduct $w_1^{x_1} \cdots w_n^{x_n}$: entries with `x_i = 0` are
omitted, returning `none` if all `x_i = 0` (or lengths mismatch) and `some P` multiplying the
`powPos w_i x_i` factors from left to right when at least one `x_i ≥ 1`. -/
def evalSubprod {S : Type*} (mul : S → S → S) (powPos : S → ℕ → S) :
    List S → List ℕ → Option S
  | [], [] => none
  | _ :: ws, 0 :: xs => evalSubprod mul powPos ws xs
  | w :: ws, (x + 1) :: xs =>
    match evalSubprod mul powPos ws xs with
    | none => some (powPos w (x + 1))
    | some p => some (mul (powPos w (x + 1)) p)
  | _, _ => none

lemma evalSubprod_def {S : Type*} (mul : S → S → S) (powPos : S → ℕ → S)
    (ws : List S) (xs : List ℕ) :
    evalSubprod mul powPos ws xs =
      match ws, xs with
      | [], [] => none
      | _ :: ws', 0 :: xs' => evalSubprod mul powPos ws' xs'
      | w :: ws', (x + 1) :: xs' =>
        match evalSubprod mul powPos ws' xs' with
        | none => some (powPos w (x + 1))
        | some p => some (mul (powPos w (x + 1)) p)
      | _, _ => none := by
  cases ws with
  | nil => cases xs <;> rfl
  | cons w ws' =>
    cases xs with
    | nil => rfl
    | cons x xs' => cases x <;> rfl

@[simp, grind =]
lemma evalSubprod_nil {S : Type*} (mul : S → S → S) (powPos : S → ℕ → S) :
    evalSubprod mul powPos [] [] = none := rfl

@[simp, grind =]
lemma evalSubprod_nil_left {S : Type*} (mul : S → S → S) (powPos : S → ℕ → S) (xs : List ℕ) :
    evalSubprod mul powPos [] xs = none := by
  cases xs <;> rfl

@[simp, grind =]
lemma evalSubprod_nil_right {S : Type*} (mul : S → S → S) (powPos : S → ℕ → S) (ws : List S) :
    evalSubprod mul powPos ws [] = none := by
  cases ws <;> rfl

@[simp, grind =]
lemma evalSubprod_cons_zero {S : Type*} (mul : S → S → S) (powPos : S → ℕ → S)
    (w : S) (ws : List S) (xs : List ℕ) :
    evalSubprod mul powPos (w :: ws) (0 :: xs) = evalSubprod mul powPos ws xs := rfl

@[simp, grind =]
lemma evalSubprod_cons_succ {S : Type*} (mul : S → S → S) (powPos : S → ℕ → S)
    (w : S) (ws : List S) (x : ℕ) (xs : List ℕ) :
    evalSubprod mul powPos (w :: ws) ((x + 1) :: xs) =
      match evalSubprod mul powPos ws xs with
      | none => some (powPos w (x + 1))
      | some p => some (mul (powPos w (x + 1)) p) := rfl

lemma evalSubprod_cons_pos {S : Type*} (mul : S → S → S) (powPos : S → ℕ → S)
    (w : S) (ws : List S) {x : ℕ} (hx : 1 ≤ x) (xs : List ℕ) :
    evalSubprod mul powPos (w :: ws) (x :: xs) =
      match evalSubprod mul powPos ws xs with
      | none => some (powPos w x)
      | some p => some (mul (powPos w x) p) := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
  rfl

@[simp, grind =]
lemma evalSubprod_singleton_pos {S : Type*} (mul : S → S → S) (powPos : S → ℕ → S)
    (w : S) {x : ℕ} (hx : 1 ≤ x) :
    evalSubprod mul powPos [w] [x] = some (powPos w x) := by
  rw [evalSubprod_cons_pos mul powPos w [] hx []]; rfl

@[simp, grind =]
lemma evalSubprod_replicate_zero {S : Type*} (mul : S → S → S) (powPos : S → ℕ → S)
    (ws : List S) :
    evalSubprod mul powPos ws (List.replicate ws.length 0) = none := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [List.replicate_succ, ih]

/-- Associative concatenation law for `evalSubprod` on aligned weight/exponent prefixes. -/
theorem evalSubprod_append {S : Type*} (mul : S → S → S) (powPos : S → ℕ → S)
    (hassoc : ∀ a b c : S, mul (mul a b) c = mul a (mul b c))
    {ws₁ ws₂ : List S} {xs₁ xs₂ : List ℕ} (hlen₁ : xs₁.length = ws₁.length) :
    evalSubprod mul powPos (ws₁ ++ ws₂) (xs₁ ++ xs₂) =
      match evalSubprod mul powPos ws₁ xs₁, evalSubprod mul powPos ws₂ xs₂ with
      | none, q => q
      | some p, none => some p
      | some p, some q => some (mul p q) := by
  induction ws₁ generalizing xs₁ with
  | nil =>
    cases xs₁ with
    | nil => simp
    | cons _ _ => simp at hlen₁
  | cons w ws₁ ih =>
    cases xs₁ with
    | nil => simp at hlen₁
    | cons x xs₁ =>
      have hlen' : xs₁.length = ws₁.length := by simpa using hlen₁
      cases x with
      | zero => simpa using ih hlen'
      | succ y =>
        simp only [List.cons_append, evalSubprod_cons_succ, ih hlen']
        cases evalSubprod mul powPos ws₁ xs₁ <;> cases evalSubprod mul powPos ws₂ xs₂ <;>
          simp [hassoc]

/-- Replicating a single element `w` with exponents `xs` evaluates to `powPos w xs.sum`
whenever `1 ≤ xs.sum`. -/
theorem evalSubprod_replicate_left {S : Type*} (mul : S → S → S) (powPos : S → ℕ → S)
    (hpow : ∀ (a : S) {x y : ℕ}, 1 ≤ x → 1 ≤ y → mul (powPos a x) (powPos a y) = powPos a (x + y))
    (w : S) (xs : List ℕ) :
    evalSubprod mul powPos (List.replicate xs.length w) xs =
      if xs.sum = 0 then none else some (powPos w xs.sum) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | zero => simpa [List.replicate_succ] using ih
    | succ y =>
      simp only [List.length_cons, List.replicate_succ, evalSubprod_cons_succ, ih,
        List.sum_cons, Nat.add_eq_zero_iff, Nat.succ_ne_zero, false_and, ↓reduceIte]
      by_cases hs : xs.sum = 0
      · simp [hs]
      · simp [hs, hpow w (Nat.succ_pos y) (Nat.pos_of_ne_zero hs)]

/-- Homomorphism compatibility of `evalSubprod` under a map `f : S → T`. -/
theorem evalSubprod_map {S T : Type*} (mulS : S → S → S) (powS : S → ℕ → S)
    (mulT : T → T → T) (powT : T → ℕ → T) (f : S → T)
    (hmul : ∀ a b, f (mulS a b) = mulT (f a) (f b))
    (hpow : ∀ a {x : ℕ}, 1 ≤ x → f (powS a x) = powT (f a) x)
    (ws : List S) (xs : List ℕ) :
    (evalSubprod mulS powS ws xs).map f = evalSubprod mulT powT (ws.map f) xs := by
  induction ws generalizing xs with
  | nil => cases xs <;> simp
  | cons w ws ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      cases x with
      | zero => simpa using ih xs
      | succ y =>
        simp only [List.map_cons, evalSubprod_cons_succ, ← ih xs]
        cases evalSubprod mulS powS ws xs with
        | none => simp [hpow w (Nat.succ_pos y)]
        | some p => simp [hmul, hpow w (Nat.succ_pos y)]

private lemma evalSubprod_ne_none_of_pos {S : Type*} (mul : S → S → S) (powPos : S → ℕ → S)
    {ws : List S} {xs : List ℕ} (hlen : xs.length = ws.length)
    {idx : ℕ} (hx : idx < xs.length) (hpos : 1 ≤ xs[idx]) :
    evalSubprod mul powPos ws xs ≠ none := by
  induction ws generalizing xs idx with
  | nil =>
    cases xs with
    | nil => simp at hx
    | cons _ _ => simp at hlen
  | cons w ws ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      have hlen' : xs.length = ws.length := by simpa using hlen
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero] at hpos
        rw [evalSubprod_cons_pos mul powPos w ws hpos xs]
        cases evalSubprod mul powPos ws xs <;> simp
      | succ idx' =>
        simp only [List.getElem_cons_succ] at hpos
        cases x with
        | zero =>
          rw [evalSubprod_cons_zero]
          exact ih hlen' (by simpa using hx) hpos
        | succ y =>
          rw [evalSubprod_cons_succ]
          cases evalSubprod mul powPos ws xs <;> simp

/-- Every positive-exponent factor `powMaxPlus W_r x_r` in a max-plus subproduct is entrywise at
most the resulting product `C`. -/
theorem powMaxPlus_le_of_evalSubprod_eq_some {k : ℕ} [NeZero k]
    {ws : List (MaxPlusMat k)} {xs : List ℕ} {C : MaxPlusMat k}
    (hlen : xs.length = ws.length)
    (heval : evalSubprod mulMaxPlus powMaxPlus ws xs = some C) :
    ∀ idx : ℕ, (hw : idx < ws.length) → (hx : idx < xs.length) → 1 ≤ xs[idx] →
      leMaxPlus (powMaxPlus ws[idx] xs[idx]) C := by
  induction ws generalizing xs C with
  | nil => intro idx hw; simp at hw
  | cons w ws ih =>
    cases xs with
    | nil => simp at heval
    | cons x xs =>
      have hlen' : xs.length = ws.length := by simpa using hlen
      intro idx hw hx hpos
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero] at hpos ⊢
        rw [evalSubprod_cons_pos mulMaxPlus powMaxPlus w ws hpos xs] at heval
        cases htail : evalSubprod mulMaxPlus powMaxPlus ws xs with
        | none =>
          rw [htail] at heval; injection heval with hEq; subst hEq; exact fun _ _ ↦ le_rfl
        | some P =>
          rw [htail] at heval; injection heval with hEq; subst hEq
          exact fun i j ↦ entry_le_mulMaxPlus_left _ P i j
      | succ idx' =>
        simp only [List.getElem_cons_succ] at hpos ⊢
        cases x with
        | zero =>
          rw [evalSubprod_cons_zero] at heval
          exact ih hlen' heval idx' (by simpa using hw) (by simpa using hx) hpos
        | succ y =>
          rw [evalSubprod_cons_succ] at heval
          cases htail : evalSubprod mulMaxPlus powMaxPlus ws xs with
          | none =>
            exact absurd htail
              (evalSubprod_ne_none_of_pos mulMaxPlus powMaxPlus hlen' (by simpa using hx) hpos)
          | some P =>
            rw [htail] at heval; injection heval with hEq; subst hEq
            have hleP := ih hlen' htail idx' (by simpa using hw) (by simpa using hx) hpos
            exact fun i j ↦ (hleP i j).trans (entry_le_mulMaxPlus_right _ P i j)

/-- Every positive-exponent factor `powMaxTimes W_r x_r` in a max-times subproduct is entrywise at
most the resulting product `C`. -/
theorem powMaxTimes_le_of_evalSubprod_eq_some {k : ℕ} [NeZero k]
    {ws : List (MaxTimesMat k)} {xs : List ℕ} {C : MaxTimesMat k}
    (hlen : xs.length = ws.length)
    (heval : evalSubprod mulMaxTimes powMaxTimes ws xs = some C) :
    ∀ idx : ℕ, (hw : idx < ws.length) → (hx : idx < xs.length) → 1 ≤ xs[idx] →
      leMaxTimes (powMaxTimes ws[idx] xs[idx]) C := by
  induction ws generalizing xs C with
  | nil => intro idx hw; simp at hw
  | cons w ws ih =>
    cases xs with
    | nil => simp at heval
    | cons x xs =>
      have hlen' : xs.length = ws.length := by simpa using hlen
      intro idx hw hx hpos
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero] at hpos ⊢
        rw [evalSubprod_cons_pos mulMaxTimes powMaxTimes w ws hpos xs] at heval
        cases htail : evalSubprod mulMaxTimes powMaxTimes ws xs with
        | none =>
          rw [htail] at heval; injection heval with hEq; subst hEq; exact fun _ _ ↦ le_rfl
        | some P =>
          rw [htail] at heval; injection heval with hEq; subst hEq
          exact fun i j ↦ entry_le_mulMaxTimes_left _ P i j
      | succ idx' =>
        simp only [List.getElem_cons_succ] at hpos ⊢
        cases x with
        | zero =>
          rw [evalSubprod_cons_zero] at heval
          exact ih hlen' heval idx' (by simpa using hw) (by simpa using hx) hpos
        | succ y =>
          rw [evalSubprod_cons_succ] at heval
          cases htail : evalSubprod mulMaxTimes powMaxTimes ws xs with
          | none =>
            exact absurd htail
              (evalSubprod_ne_none_of_pos mulMaxTimes powMaxTimes hlen' (by simpa using hx) hpos)
          | some P =>
            rw [htail] at heval; injection heval with hEq; subst hEq
            have hleP := ih hlen' htail idx' (by simpa using hw) (by simpa using hx) hpos
            exact fun i j ↦ (hleP i j).trans (entry_le_mulMaxTimes_right _ P i j)

/-- General subset-sum decision language $\mathbf{SSP}(\mathcal{S})$ over a semigroup without
identity, requiring a nonempty subproduct with binary exponents $x_i \in \{0, 1\}$. -/
def semigroupSSP {S : Type*} (mul : S → S → S) (powPos : S → ℕ → S) : Set (TropInst S) :=
  {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
    evalSubprod mul powPos I.weights exps = some I.target}

lemma semigroupSSP_def {S : Type*} (mul : S → S → S) (powPos : S → ℕ → S) :
    semigroupSSP mul powPos =
      {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
        evalSubprod mul powPos I.weights exps = some I.target} := rfl

@[simp, grind =]
lemma mem_semigroupSSP_iff {S : Type*} {mul : S → S → S} {powPos : S → ℕ → S} {I : TropInst S} :
    I ∈ semigroupSSP mul powPos ↔
      ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
        evalSubprod mul powPos I.weights exps = some I.target := Iff.rfl

/-- General knapsack decision language $\mathbf{KP}(\mathcal{S})$ over a semigroup without
identity, requiring a nonempty subproduct with exponents $x_i \in \mathbb{N}$. -/
def semigroupKP {S : Type*} (mul : S → S → S) (powPos : S → ℕ → S) : Set (TropInst S) :=
  {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧
    evalSubprod mul powPos I.weights exps = some I.target}

lemma semigroupKP_def {S : Type*} (mul : S → S → S) (powPos : S → ℕ → S) :
    semigroupKP mul powPos =
      {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧
        evalSubprod mul powPos I.weights exps = some I.target} := rfl

@[simp, grind =]
lemma mem_semigroupKP_iff {S : Type*} {mul : S → S → S} {powPos : S → ℕ → S} {I : TropInst S} :
    I ∈ semigroupKP mul powPos ↔
      ∃ exps : List ℕ, exps.length = I.weights.length ∧
        evalSubprod mul powPos I.weights exps = some I.target := Iff.rfl

/-- Subset-sum decision language $\mathbf{SSP}(\mathcal{M}_{\max,+}^k)$ on `MaxPlusMat k`. -/
def sspMaxPlus (k : ℕ) [NeZero k] : Set (TropInst (MaxPlusMat k)) :=
  semigroupSSP mulMaxPlus powMaxPlus

lemma sspMaxPlus_def (k : ℕ) [NeZero k] :
    sspMaxPlus k = semigroupSSP (S := MaxPlusMat k) mulMaxPlus powMaxPlus := rfl

@[simp, grind =]
lemma mem_sspMaxPlus_iff {k : ℕ} [NeZero k] {I : TropInst (MaxPlusMat k)} :
    I ∈ sspMaxPlus k ↔
      ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
        evalSubprod mulMaxPlus powMaxPlus I.weights exps = some I.target := Iff.rfl

/-- Knapsack decision language $\mathbf{KP}(\mathcal{M}_{\max,+}^k)$ on `MaxPlusMat k`. -/
def kpMaxPlus (k : ℕ) [NeZero k] : Set (TropInst (MaxPlusMat k)) :=
  semigroupKP mulMaxPlus powMaxPlus

lemma kpMaxPlus_def (k : ℕ) [NeZero k] :
    kpMaxPlus k = semigroupKP (S := MaxPlusMat k) mulMaxPlus powMaxPlus := rfl

@[simp, grind =]
lemma mem_kpMaxPlus_iff {k : ℕ} [NeZero k] {I : TropInst (MaxPlusMat k)} :
    I ∈ kpMaxPlus k ↔
      ∃ exps : List ℕ, exps.length = I.weights.length ∧
        evalSubprod mulMaxPlus powMaxPlus I.weights exps = some I.target := Iff.rfl

/-- Subset-sum decision language $\mathbf{SSP}(\mathcal{M}_{\max,\times}^k)$ on `MaxTimesMat k`. -/
def sspMaxTimes (k : ℕ) [NeZero k] : Set (TropInst (MaxTimesMat k)) :=
  semigroupSSP mulMaxTimes powMaxTimes

lemma sspMaxTimes_def (k : ℕ) [NeZero k] :
    sspMaxTimes k = semigroupSSP (S := MaxTimesMat k) mulMaxTimes powMaxTimes := rfl

@[simp, grind =]
lemma mem_sspMaxTimes_iff {k : ℕ} [NeZero k] {I : TropInst (MaxTimesMat k)} :
    I ∈ sspMaxTimes k ↔
      ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
        evalSubprod mulMaxTimes powMaxTimes I.weights exps = some I.target := Iff.rfl

/-- Knapsack decision language $\mathbf{KP}(\mathcal{M}_{\max,\times}^k)$ on `MaxTimesMat k`. -/
def kpMaxTimes (k : ℕ) [NeZero k] : Set (TropInst (MaxTimesMat k)) :=
  semigroupKP mulMaxTimes powMaxTimes

lemma kpMaxTimes_def (k : ℕ) [NeZero k] :
    kpMaxTimes k = semigroupKP (S := MaxTimesMat k) mulMaxTimes powMaxTimes := rfl

@[simp, grind =]
lemma mem_kpMaxTimes_iff {k : ℕ} [NeZero k] {I : TropInst (MaxTimesMat k)} :
    I ∈ kpMaxTimes k ↔
      ∃ exps : List ℕ, exps.length = I.weights.length ∧
        evalSubprod mulMaxTimes powMaxTimes I.weights exps = some I.target := Iff.rfl

/-- Classical subset-sum decision language $\mathbf{SSP}(\mathcal{N}_+)$ over $(\mathbb{N}, +)$,
allowing the empty sum $0$. -/
def natAddSSP : Set (TropInst ℕ) :=
  {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
    (List.zipWith (fun w x ↦ x * w) I.weights exps).sum = I.target}

lemma natAddSSP_def :
    natAddSSP =
      {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
        (List.zipWith (fun w x ↦ x * w) I.weights exps).sum = I.target} := rfl

@[simp, grind =]
lemma mem_natAddSSP_iff {I : TropInst ℕ} :
    I ∈ natAddSSP ↔
      ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
        (List.zipWith (fun w x ↦ x * w) I.weights exps).sum = I.target := Iff.rfl

/-- Nonempty-subproduct subset-sum language over $(\mathbb{N}, +)$. -/
def natAddSemigroupSSP : Set (TropInst ℕ) :=
  semigroupSSP (· + ·) (fun w x ↦ x * w)

lemma natAddSemigroupSSP_def :
    natAddSemigroupSSP = semigroupSSP (· + ·) (fun w x : ℕ ↦ x * w) := rfl

@[simp, grind =]
lemma mem_natAddSemigroupSSP_iff {I : TropInst ℕ} :
    I ∈ natAddSemigroupSSP ↔
      ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
        evalSubprod (· + ·) (fun w x ↦ x * w) I.weights exps = some I.target := Iff.rfl

/-- Classical knapsack decision language $\mathbf{KP}(\mathcal{N}_+)$ over $(\mathbb{N}, +)$,
allowing the empty sum $0$. -/
def natAddKP : Set (TropInst ℕ) :=
  {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧
    (List.zipWith (fun w x ↦ x * w) I.weights exps).sum = I.target}

lemma natAddKP_def :
    natAddKP =
      {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧
        (List.zipWith (fun w x ↦ x * w) I.weights exps).sum = I.target} := rfl

@[simp, grind =]
lemma mem_natAddKP_iff {I : TropInst ℕ} :
    I ∈ natAddKP ↔
      ∃ exps : List ℕ, exps.length = I.weights.length ∧
        (List.zipWith (fun w x ↦ x * w) I.weights exps).sum = I.target := Iff.rfl

/-- Nonempty-subproduct knapsack language over $(\mathbb{N}, +)$. -/
def natAddSemigroupKP : Set (TropInst ℕ) :=
  semigroupKP (· + ·) (fun w x ↦ x * w)

lemma natAddSemigroupKP_def :
    natAddSemigroupKP = semigroupKP (· + ·) (fun w x : ℕ ↦ x * w) := rfl

@[simp, grind =]
lemma mem_natAddSemigroupKP_iff {I : TropInst ℕ} :
    I ∈ natAddSemigroupKP ↔
      ∃ exps : List ℕ, exps.length = I.weights.length ∧
        evalSubprod (· + ·) (fun w x ↦ x * w) I.weights exps = some I.target := Iff.rfl

private lemma zipWith_mul_sum_eq_zero_of_sum_eq_zero (ws exps : List ℕ)
    (hsum : exps.sum = 0) :
    (List.zipWith (fun w x ↦ x * w) ws exps).sum = 0 := by
  induction ws generalizing exps with
  | nil => simp
  | cons w ws ih =>
    cases exps with
    | nil => simp
    | cons x xs =>
      simp only [List.sum_cons, Nat.add_eq_zero_iff] at hsum
      rcases hsum with ⟨rfl, hxs⟩
      simp [ih xs hxs]

private lemma evalSubprod_natAdd_eq (ws exps : List ℕ) (hlen : exps.length = ws.length) :
    evalSubprod (· + ·) (fun w x ↦ x * w) ws exps =
      if exps.sum = 0 then none
      else some (List.zipWith (fun w x ↦ x * w) ws exps).sum := by
  induction ws generalizing exps with
  | nil =>
    cases exps with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons w ws ih =>
    cases exps with
    | nil => simp at hlen
    | cons x xs =>
      have hlen' : xs.length = ws.length := by simpa using hlen
      cases x with
      | zero => simpa using ih xs hlen'
      | succ y =>
        simp only [evalSubprod_cons_succ, ih xs hlen', List.sum_cons, Nat.add_eq_zero_iff,
          Nat.succ_ne_zero, false_and, ↓reduceIte, List.zipWith_cons_cons]
        by_cases hxs : xs.sum = 0
        · simp [hxs, zipWith_mul_sum_eq_zero_of_sum_eq_zero ws xs hxs]
        · simp [hxs]

/-- For positive targets `1 ≤ I.target`, the nonempty-semigroup and classical monoid subset-sum
languages over `ℕ` coincide. -/
theorem mem_natAddSemigroupSSP_iff_natAddSSP_of_pos {I : TropInst ℕ} (ht : 1 ≤ I.target) :
    I ∈ natAddSemigroupSSP ↔ I ∈ natAddSSP := by
  simp only [mem_natAddSemigroupSSP_iff, mem_natAddSSP_iff]
  refine ⟨fun ⟨exps, hlen, h01, hev⟩ ↦ ⟨exps, hlen, h01, ?_⟩,
    fun ⟨exps, hlen, h01, hsum⟩ ↦ ⟨exps, hlen, h01, ?_⟩⟩
  · rw [evalSubprod_natAdd_eq I.weights exps hlen] at hev
    by_cases hz : exps.sum = 0
    · simp [hz] at hev
    · simp only [hz, ↓reduceIte, Option.some.injEq] at hev
      exact hev
  · rw [evalSubprod_natAdd_eq I.weights exps hlen]
    have hne : exps.sum ≠ 0 := by
      intro hz
      have h0 := zipWith_mul_sum_eq_zero_of_sum_eq_zero I.weights exps hz
      omega
    simp [hne, hsum]

/-- For positive targets `1 ≤ I.target`, the nonempty-semigroup and classical monoid knapsack
languages over `ℕ` coincide. -/
theorem mem_natAddSemigroupKP_iff_natAddKP_of_pos {I : TropInst ℕ} (ht : 1 ≤ I.target) :
    I ∈ natAddSemigroupKP ↔ I ∈ natAddKP := by
  simp only [mem_natAddSemigroupKP_iff, mem_natAddKP_iff]
  refine ⟨fun ⟨exps, hlen, hev⟩ ↦ ⟨exps, hlen, ?_⟩,
    fun ⟨exps, hlen, hsum⟩ ↦ ⟨exps, hlen, ?_⟩⟩
  · rw [evalSubprod_natAdd_eq I.weights exps hlen] at hev
    by_cases hz : exps.sum = 0
    · simp [hz] at hev
    · simp only [hz, ↓reduceIte, Option.some.injEq] at hev
      exact hev
  · rw [evalSubprod_natAdd_eq I.weights exps hlen]
    have hne : exps.sum ≠ 0 := by
      intro hz
      have h0 := zipWith_mul_sum_eq_zero_of_sum_eq_zero I.weights exps hz
      omega
    simp [hne, hsum]

/-- Classical subset-product decision language $\mathbf{SSP}(\mathcal{N}_\times)$ over
$(\mathbb{N}_+, \cdot)$, allowing the empty product $1$. -/
def pnatMulSSP : Set (TropInst ℕ+) :=
  {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
    (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) I.weights exps).prod = (I.target : ℕ)}

lemma pnatMulSSP_def :
    pnatMulSSP =
      {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
        (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) I.weights exps).prod = (I.target : ℕ)} := rfl

@[simp, grind =]
lemma mem_pnatMulSSP_iff {I : TropInst ℕ+} :
    I ∈ pnatMulSSP ↔
      ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
        (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) I.weights exps).prod = (I.target : ℕ) :=
  Iff.rfl

/-- Nonempty-subproduct subset-product language over $(\mathbb{N}_+, \cdot)$. -/
def pnatMulSemigroupSSP : Set (TropInst ℕ+) :=
  semigroupSSP (· * ·) (fun w x ↦ w ^ x)

lemma pnatMulSemigroupSSP_def :
    pnatMulSemigroupSSP = semigroupSSP (· * ·) (fun (w : ℕ+) (x : ℕ) ↦ w ^ x) := rfl

@[simp, grind =]
lemma mem_pnatMulSemigroupSSP_iff {I : TropInst ℕ+} :
    I ∈ pnatMulSemigroupSSP ↔
      ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
        evalSubprod (· * ·) (fun w x ↦ w ^ x) I.weights exps = some I.target := Iff.rfl

/-- Classical multiplicative knapsack language $\mathbf{KP}(\mathcal{N}_\times)$ over
$(\mathbb{N}_+, \cdot)$, allowing the empty product $1$. -/
def pnatMulKP : Set (TropInst ℕ+) :=
  {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧
    (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) I.weights exps).prod = (I.target : ℕ)}

lemma pnatMulKP_def :
    pnatMulKP =
      {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧
        (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) I.weights exps).prod = (I.target : ℕ)} := rfl

@[simp, grind =]
lemma mem_pnatMulKP_iff {I : TropInst ℕ+} :
    I ∈ pnatMulKP ↔
      ∃ exps : List ℕ, exps.length = I.weights.length ∧
        (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) I.weights exps).prod = (I.target : ℕ) :=
  Iff.rfl

/-- Nonempty-subproduct multiplicative knapsack language over $(\mathbb{N}_+, \cdot)$. -/
def pnatMulSemigroupKP : Set (TropInst ℕ+) :=
  semigroupKP (· * ·) (fun w x ↦ w ^ x)

lemma pnatMulSemigroupKP_def :
    pnatMulSemigroupKP = semigroupKP (· * ·) (fun (w : ℕ+) (x : ℕ) ↦ w ^ x) := rfl

@[simp, grind =]
lemma mem_pnatMulSemigroupKP_iff {I : TropInst ℕ+} :
    I ∈ pnatMulSemigroupKP ↔
      ∃ exps : List ℕ, exps.length = I.weights.length ∧
        evalSubprod (· * ·) (fun w x ↦ w ^ x) I.weights exps = some I.target := Iff.rfl

private lemma zipWith_pow_prod_eq_one_of_sum_eq_zero (ws : List ℕ+) (exps : List ℕ)
    (hsum : exps.sum = 0) :
    (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) ws exps).prod = 1 := by
  induction ws generalizing exps with
  | nil => simp
  | cons w ws ih =>
    cases exps with
    | nil => simp
    | cons x xs =>
      simp only [List.sum_cons, Nat.add_eq_zero_iff] at hsum
      rcases hsum with ⟨rfl, hxs⟩
      simp [ih xs hxs]

private lemma evalSubprod_pnatMul_coe (ws : List ℕ+) (exps : List ℕ)
    (hlen : exps.length = ws.length) :
    (evalSubprod (· * ·) (fun (w : ℕ+) x ↦ w ^ x) ws exps).map PNat.val =
      if exps.sum = 0 then none
      else some (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) ws exps).prod := by
  induction ws generalizing exps with
  | nil =>
    cases exps with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons w ws ih =>
    cases exps with
    | nil => simp at hlen
    | cons x xs =>
      have hlen' : xs.length = ws.length := by simpa using hlen
      cases x with
      | zero => simpa using ih xs hlen'
      | succ y =>
        simp only [evalSubprod_cons_succ, List.sum_cons, Nat.add_eq_zero_iff, Nat.succ_ne_zero,
          false_and, ↓reduceIte, List.zipWith_cons_cons, List.prod_cons]
        have hrec := ih xs hlen'
        by_cases hxs : xs.sum = 0
        · simp only [hxs, ↓reduceIte] at hrec
          cases hsub : evalSubprod (· * ·) (fun (w : ℕ+) x ↦ w ^ x) ws xs with
          | none =>
            simp [zipWith_pow_prod_eq_one_of_sum_eq_zero ws xs hxs, PNat.pow_coe]
          | some _ => rw [hsub] at hrec; simp at hrec
        · simp only [hxs, ↓reduceIte] at hrec
          cases hsub : evalSubprod (· * ·) (fun (w : ℕ+) x ↦ w ^ x) ws xs with
          | none => rw [hsub] at hrec; simp at hrec
          | some p =>
            rw [hsub, Option.map_some, Option.some.injEq] at hrec
            simp [PNat.mul_coe, PNat.pow_coe, hrec]

/-- For targets `(I.target : ℕ) ≥ 2`, the nonempty-semigroup and classical monoid subset-product
languages over `ℕ+` coincide. -/
theorem mem_pnatMulSemigroupSSP_iff_pnatMulSSP_of_two_le {I : TropInst ℕ+}
    (ht : 2 ≤ (I.target : ℕ)) :
    I ∈ pnatMulSemigroupSSP ↔ I ∈ pnatMulSSP := by
  simp only [mem_pnatMulSemigroupSSP_iff, mem_pnatMulSSP_iff]
  refine ⟨fun ⟨exps, hlen, h01, hev⟩ ↦ ⟨exps, hlen, h01, ?_⟩,
    fun ⟨exps, hlen, h01, hprod⟩ ↦ ⟨exps, hlen, h01, ?_⟩⟩
  · have hcoe := evalSubprod_pnatMul_coe I.weights exps hlen
    rw [hev, Option.map_some] at hcoe
    by_cases hz : exps.sum = 0
    · simp [hz] at hcoe
    · simp only [hz, ↓reduceIte, Option.some.injEq] at hcoe
      exact hcoe.symm
  · have hcoe := evalSubprod_pnatMul_coe I.weights exps hlen
    have hne : exps.sum ≠ 0 := by
      intro hz
      have h1 := zipWith_pow_prod_eq_one_of_sum_eq_zero I.weights exps hz
      omega
    simp only [hne, ↓reduceIte, hprod] at hcoe
    cases hsub : evalSubprod (· * ·) (fun (w : ℕ+) x ↦ w ^ x) I.weights exps with
    | none => rw [hsub] at hcoe; simp at hcoe
    | some p =>
      rw [hsub, Option.map_some, Option.some.injEq] at hcoe
      exact congrArg some (PNat.eq hcoe)

/-- For targets `(I.target : ℕ) ≥ 2`, the nonempty-semigroup and classical monoid multiplicative
knapsack languages over `ℕ+` coincide. -/
theorem mem_pnatMulSemigroupKP_iff_pnatMulKP_of_two_le {I : TropInst ℕ+}
    (ht : 2 ≤ (I.target : ℕ)) :
    I ∈ pnatMulSemigroupKP ↔ I ∈ pnatMulKP := by
  simp only [mem_pnatMulSemigroupKP_iff, mem_pnatMulKP_iff]
  refine ⟨fun ⟨exps, hlen, hev⟩ ↦ ⟨exps, hlen, ?_⟩,
    fun ⟨exps, hlen, hprod⟩ ↦ ⟨exps, hlen, ?_⟩⟩
  · have hcoe := evalSubprod_pnatMul_coe I.weights exps hlen
    rw [hev, Option.map_some] at hcoe
    by_cases hz : exps.sum = 0
    · simp [hz] at hcoe
    · simp only [hz, ↓reduceIte, Option.some.injEq] at hcoe
      exact hcoe.symm
  · have hcoe := evalSubprod_pnatMul_coe I.weights exps hlen
    have hne : exps.sum ≠ 0 := by
      intro hz
      have h1 := zipWith_pow_prod_eq_one_of_sum_eq_zero I.weights exps hz
      omega
    simp only [hne, ↓reduceIte, hprod] at hcoe
    cases hsub : evalSubprod (· * ·) (fun (w : ℕ+) x ↦ w ^ x) I.weights exps with
    | none => rw [hsub] at hcoe; simp at hcoe
    | some p =>
      rw [hsub, Option.map_some, Option.some.injEq] at hcoe
      exact congrArg some (PNat.eq hcoe)

/-! #### Introductory Optimization, Group, and Tropical Discrete Logarithm Specifications -/

/-- Optimality predicate for the 0--1 knapsack problem: maximizing $\sum_{i=1}^n p_i x_i$ subject
to $\sum_{i=1}^n w_i x_i \le c$ and $x_i \in \{0, 1\}$. -/
def IsZeroOneKnapsackOpt (profits weights : List ℕ) (c optVal : ℕ) : Prop :=
  (∃ exps : List ℕ, exps.length = weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
    (List.zipWith (· * ·) weights exps).sum ≤ c ∧
    (List.zipWith (· * ·) profits exps).sum = optVal) ∧
  ∀ exps : List ℕ, exps.length = weights.length → (∀ x ∈ exps, x ≤ 1) →
    (List.zipWith (· * ·) weights exps).sum ≤ c →
    (List.zipWith (· * ·) profits exps).sum ≤ optVal

lemma isZeroOneKnapsackOpt_def (profits weights : List ℕ) (c optVal : ℕ) :
    IsZeroOneKnapsackOpt profits weights c optVal =
      ((∃ exps : List ℕ, exps.length = weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
        (List.zipWith (· * ·) weights exps).sum ≤ c ∧
        (List.zipWith (· * ·) profits exps).sum = optVal) ∧
      ∀ exps : List ℕ, exps.length = weights.length → (∀ x ∈ exps, x ≤ 1) →
        (List.zipWith (· * ·) weights exps).sum ≤ c →
        (List.zipWith (· * ·) profits exps).sum ≤ optVal) := rfl

@[simp, grind =]
lemma isZeroOneKnapsackOpt_iff {profits weights : List ℕ} {c optVal : ℕ} :
    IsZeroOneKnapsackOpt profits weights c optVal ↔
      (∃ exps : List ℕ, exps.length = weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
        (List.zipWith (· * ·) weights exps).sum ≤ c ∧
        (List.zipWith (· * ·) profits exps).sum = optVal) ∧
      ∀ exps : List ℕ, exps.length = weights.length → (∀ x ∈ exps, x ≤ 1) →
        (List.zipWith (· * ·) weights exps).sum ≤ c →
        (List.zipWith (· * ·) profits exps).sum ≤ optVal := Iff.rfl

/-- Optimality predicate for the subset-sum optimization problem: 0--1 knapsack with identical
profits and weights. -/
def IsSubsetSumOpt (weights : List ℕ) (c optVal : ℕ) : Prop :=
  IsZeroOneKnapsackOpt weights weights c optVal

lemma isSubsetSumOpt_def (weights : List ℕ) (c optVal : ℕ) :
    IsSubsetSumOpt weights c optVal = IsZeroOneKnapsackOpt weights weights c optVal := rfl

@[simp, grind =]
lemma isSubsetSumOpt_iff {weights : List ℕ} {c optVal : ℕ} :
    IsSubsetSumOpt weights c optVal ↔ IsZeroOneKnapsackOpt weights weights c optVal := Iff.rfl

/-- Optimality predicate for the unbounded knapsack problem: maximizing $\sum_{i=1}^n p_i x_i$
subject to $\sum_{i=1}^n w_i x_i \le c$ and $x_i \in \mathbb{N}$. -/
def IsUnboundedKnapsackOpt (profits weights : List ℕ) (c optVal : ℕ) : Prop :=
  (∃ exps : List ℕ, exps.length = weights.length ∧
    (List.zipWith (· * ·) weights exps).sum ≤ c ∧
    (List.zipWith (· * ·) profits exps).sum = optVal) ∧
  ∀ exps : List ℕ, exps.length = weights.length →
    (List.zipWith (· * ·) weights exps).sum ≤ c →
    (List.zipWith (· * ·) profits exps).sum ≤ optVal

lemma isUnboundedKnapsackOpt_def (profits weights : List ℕ) (c optVal : ℕ) :
    IsUnboundedKnapsackOpt profits weights c optVal =
      ((∃ exps : List ℕ, exps.length = weights.length ∧
        (List.zipWith (· * ·) weights exps).sum ≤ c ∧
        (List.zipWith (· * ·) profits exps).sum = optVal) ∧
      ∀ exps : List ℕ, exps.length = weights.length →
        (List.zipWith (· * ·) weights exps).sum ≤ c →
        (List.zipWith (· * ·) profits exps).sum ≤ optVal) := rfl

@[simp, grind =]
lemma isUnboundedKnapsackOpt_iff {profits weights : List ℕ} {c optVal : ℕ} :
    IsUnboundedKnapsackOpt profits weights c optVal ↔
      (∃ exps : List ℕ, exps.length = weights.length ∧
        (List.zipWith (· * ·) weights exps).sum ≤ c ∧
        (List.zipWith (· * ·) profits exps).sum = optVal) ∧
      ∀ exps : List ℕ, exps.length = weights.length →
        (List.zipWith (· * ·) weights exps).sum ≤ c →
        (List.zipWith (· * ·) profits exps).sum ≤ optVal := Iff.rfl

/-- Group knapsack problem $w_1^{x_1} \cdots w_n^{x_n} = c$ with $x_i \in \mathbb{N}$
($\mathbf{KP}(\mathcal{G})$). -/
def groupKP (G : Type*) [Group G] : Set (TropInst G) :=
  {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧
    (List.zipWith (fun (w : G) (x : ℕ) ↦ w ^ x) I.weights exps).prod = I.target}

lemma groupKP_def (G : Type*) [Group G] :
    groupKP G =
      {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧
        (List.zipWith (fun (w : G) (x : ℕ) ↦ w ^ x) I.weights exps).prod = I.target} := rfl

@[simp, grind =]
lemma mem_groupKP_iff {G : Type*} [Group G] {I : TropInst G} :
    I ∈ groupKP G ↔
      ∃ exps : List ℕ, exps.length = I.weights.length ∧
        (List.zipWith (fun (w : G) (x : ℕ) ↦ w ^ x) I.weights exps).prod = I.target := Iff.rfl

/-- Group subset-sum problem $w_1^{x_1} \cdots w_n^{x_n} = c$ with $x_i \in \{0, 1\}$
($\mathbf{SSP}(\mathcal{G})$). -/
def groupSSP (G : Type*) [Group G] : Set (TropInst G) :=
  {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
    (List.zipWith (fun (w : G) (x : ℕ) ↦ w ^ x) I.weights exps).prod = I.target}

lemma groupSSP_def (G : Type*) [Group G] :
    groupSSP G =
      {I | ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
        (List.zipWith (fun (w : G) (x : ℕ) ↦ w ^ x) I.weights exps).prod = I.target} := rfl

@[simp, grind =]
lemma mem_groupSSP_iff {G : Type*} [Group G] {I : TropInst G} :
    I ∈ groupSSP G ↔
      ∃ exps : List ℕ, exps.length = I.weights.length ∧ (∀ x ∈ exps, x ≤ 1) ∧
        (List.zipWith (fun (w : G) (x : ℕ) ↦ w ^ x) I.weights exps).prod = I.target := Iff.rfl

/-- Rectangular matrix multiplication over the complete real max-plus semiring
$\underline{\mathbb{R}} = \mathbb{R} \cup \{-\infty\}$ (`WithBot ℝ`). -/
noncomputable def mulMaxPlusRealMat {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) (WithBot ℝ)) (B : Matrix (Fin n) (Fin p) (WithBot ℝ)) :
    Matrix (Fin m) (Fin p) (WithBot ℝ) :=
  fun i j ↦ Finset.univ.sup fun l ↦ A i l + B l j

lemma mulMaxPlusRealMat_def {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) (WithBot ℝ)) (B : Matrix (Fin n) (Fin p) (WithBot ℝ)) :
    mulMaxPlusRealMat A B = fun i j ↦ Finset.univ.sup fun l ↦ A i l + B l j := rfl

@[simp, grind =]
lemma mulMaxPlusRealMat_apply {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) (WithBot ℝ)) (B : Matrix (Fin n) (Fin p) (WithBot ℝ))
    (i : Fin m) (j : Fin p) :
    mulMaxPlusRealMat A B i j = Finset.univ.sup fun l ↦ A i l + B l j := rfl

/-- Tropical max-plus identity matrix over `WithBot ℝ`. -/
def idMaxPlusRealMat (k : ℕ) : Matrix (Fin k) (Fin k) (WithBot ℝ) :=
  fun i j ↦ if i = j then 0 else ⊥

lemma idMaxPlusRealMat_def (k : ℕ) :
    idMaxPlusRealMat k = fun i j ↦ if i = j then (0 : WithBot ℝ) else ⊥ := rfl

@[simp, grind =]
lemma idMaxPlusRealMat_apply (k : ℕ) (i j : Fin k) :
    idMaxPlusRealMat k i j = if i = j then (0 : WithBot ℝ) else ⊥ := rfl

/-- Non-negative integer tropical matrix powers $W^{\otimes x}$ over `WithBot ℝ`. -/
noncomputable def powMaxPlusRealMat {k : ℕ}
    (W : Matrix (Fin k) (Fin k) (WithBot ℝ)) : ℕ → Matrix (Fin k) (Fin k) (WithBot ℝ)
  | 0 => idMaxPlusRealMat k
  | x + 1 => mulMaxPlusRealMat (powMaxPlusRealMat W x) W

lemma powMaxPlusRealMat_def {k : ℕ} (W : Matrix (Fin k) (Fin k) (WithBot ℝ)) (x : ℕ) :
    powMaxPlusRealMat W x =
      match x with
      | 0 => idMaxPlusRealMat k
      | y + 1 => mulMaxPlusRealMat (powMaxPlusRealMat W y) W := by
  cases x <;> rfl

@[simp, grind =]
lemma powMaxPlusRealMat_zero {k : ℕ} (W : Matrix (Fin k) (Fin k) (WithBot ℝ)) :
    powMaxPlusRealMat W 0 = idMaxPlusRealMat k := rfl

@[simp, grind =]
lemma powMaxPlusRealMat_succ {k : ℕ} (W : Matrix (Fin k) (Fin k) (WithBot ℝ)) (x : ℕ) :
    powMaxPlusRealMat W (x + 1) = mulMaxPlusRealMat (powMaxPlusRealMat W x) W := rfl

/-- Tropical scalar shift $(s \otimes A)_{ij} = s + A_{ij}$ over `WithBot ℝ`. -/
noncomputable def shiftMaxPlusRealMat {m n : ℕ} (s : ℝ)
    (A : Matrix (Fin m) (Fin n) (WithBot ℝ)) : Matrix (Fin m) (Fin n) (WithBot ℝ) :=
  fun i j ↦ (s : WithBot ℝ) + A i j

lemma shiftMaxPlusRealMat_def {m n : ℕ} (s : ℝ) (A : Matrix (Fin m) (Fin n) (WithBot ℝ)) :
    shiftMaxPlusRealMat s A = fun i j ↦ (s : WithBot ℝ) + A i j := rfl

@[simp, grind =]
lemma shiftMaxPlusRealMat_apply {m n : ℕ} (s : ℝ) (A : Matrix (Fin m) (Fin n) (WithBot ℝ))
    (i : Fin m) (j : Fin n) :
    shiftMaxPlusRealMat s A i j = (s : WithBot ℝ) + A i j := rfl

/-- Solvability of the one-sided tropical discrete logarithm equation
$V \otimes W^{\otimes x} = C$ over `WithBot ℝ`. -/
def HasTropDiscreteLog {m k : ℕ} (V C : Matrix (Fin m) (Fin k) (WithBot ℝ))
    (W : Matrix (Fin k) (Fin k) (WithBot ℝ)) : Prop :=
  ∃ x : ℕ, mulMaxPlusRealMat V (powMaxPlusRealMat W x) = C

lemma hasTropDiscreteLog_def {m k : ℕ} (V C : Matrix (Fin m) (Fin k) (WithBot ℝ))
    (W : Matrix (Fin k) (Fin k) (WithBot ℝ)) :
    HasTropDiscreteLog V C W = ∃ x : ℕ, mulMaxPlusRealMat V (powMaxPlusRealMat W x) = C := rfl

@[simp, grind =]
lemma hasTropDiscreteLog_iff {m k : ℕ} {V C : Matrix (Fin m) (Fin k) (WithBot ℝ)}
    {W : Matrix (Fin k) (Fin k) (WithBot ℝ)} :
    HasTropDiscreteLog V C W ↔ ∃ x : ℕ, mulMaxPlusRealMat V (powMaxPlusRealMat W x) = C := Iff.rfl

/-- Solvability of the two-sided tropical discrete logarithm equation
$W_1^{\otimes x_1} \otimes V \otimes W_2^{\otimes x_2} = C$ over `WithBot ℝ`. -/
def HasTwoSidedTropDiscreteLog {m k : ℕ}
    (W₁ : Matrix (Fin m) (Fin m) (WithBot ℝ)) (W₂ : Matrix (Fin k) (Fin k) (WithBot ℝ))
    (V C : Matrix (Fin m) (Fin k) (WithBot ℝ)) : Prop :=
  ∃ x₁ x₂ : ℕ,
    mulMaxPlusRealMat (mulMaxPlusRealMat (powMaxPlusRealMat W₁ x₁) V)
      (powMaxPlusRealMat W₂ x₂) = C

lemma hasTwoSidedTropDiscreteLog_def {m k : ℕ}
    (W₁ : Matrix (Fin m) (Fin m) (WithBot ℝ)) (W₂ : Matrix (Fin k) (Fin k) (WithBot ℝ))
    (V C : Matrix (Fin m) (Fin k) (WithBot ℝ)) :
    HasTwoSidedTropDiscreteLog W₁ W₂ V C =
      ∃ x₁ x₂ : ℕ,
        mulMaxPlusRealMat (mulMaxPlusRealMat (powMaxPlusRealMat W₁ x₁) V)
          (powMaxPlusRealMat W₂ x₂) = C := rfl

@[simp, grind =]
lemma hasTwoSidedTropDiscreteLog_iff {m k : ℕ}
    {W₁ : Matrix (Fin m) (Fin m) (WithBot ℝ)} {W₂ : Matrix (Fin k) (Fin k) (WithBot ℝ)}
    {V C : Matrix (Fin m) (Fin k) (WithBot ℝ)} :
    HasTwoSidedTropDiscreteLog W₁ W₂ V C ↔
      ∃ x₁ x₂ : ℕ,
        mulMaxPlusRealMat (mulMaxPlusRealMat (powMaxPlusRealMat W₁ x₁) V)
          (powMaxPlusRealMat W₂ x₂) = C := Iff.rfl

/-- Solvability of the shifted tropical discrete logarithm equation
$s \otimes V \otimes W^{\otimes x} = C$ with $s \in \mathbb{R}$ and $x \in \mathbb{N}$. -/
def HasShiftedTropDiscreteLog {m k : ℕ} (V C : Matrix (Fin m) (Fin k) (WithBot ℝ))
    (W : Matrix (Fin k) (Fin k) (WithBot ℝ)) : Prop :=
  ∃ (s : ℝ) (x : ℕ), shiftMaxPlusRealMat s (mulMaxPlusRealMat V (powMaxPlusRealMat W x)) = C

lemma hasShiftedTropDiscreteLog_def {m k : ℕ} (V C : Matrix (Fin m) (Fin k) (WithBot ℝ))
    (W : Matrix (Fin k) (Fin k) (WithBot ℝ)) :
    HasShiftedTropDiscreteLog V C W =
      ∃ (s : ℝ) (x : ℕ), shiftMaxPlusRealMat s (mulMaxPlusRealMat V (powMaxPlusRealMat W x)) = C :=
  rfl

@[simp, grind =]
lemma hasShiftedTropDiscreteLog_iff {m k : ℕ} {V C : Matrix (Fin m) (Fin k) (WithBot ℝ)}
    {W : Matrix (Fin k) (Fin k) (WithBot ℝ)} :
    HasShiftedTropDiscreteLog V C W ↔
      ∃ (s : ℝ) (x : ℕ), shiftMaxPlusRealMat s (mulMaxPlusRealMat V (powMaxPlusRealMat W x)) = C :=
  Iff.rfl

/-- Solvability of the shifted two-sided tropical discrete logarithm equation
$s \otimes W_1^{\otimes x_1} \otimes V \otimes W_2^{\otimes x_2} = C$ over `WithBot ℝ`. -/
def HasShiftedTwoSidedTropDiscreteLog {m k : ℕ}
    (W₁ : Matrix (Fin m) (Fin m) (WithBot ℝ)) (W₂ : Matrix (Fin k) (Fin k) (WithBot ℝ))
    (V C : Matrix (Fin m) (Fin k) (WithBot ℝ)) : Prop :=
  ∃ (x₁ x₂ : ℕ) (s : ℝ),
    shiftMaxPlusRealMat s
      (mulMaxPlusRealMat (mulMaxPlusRealMat (powMaxPlusRealMat W₁ x₁) V)
        (powMaxPlusRealMat W₂ x₂)) = C

lemma hasShiftedTwoSidedTropDiscreteLog_def {m k : ℕ}
    (W₁ : Matrix (Fin m) (Fin m) (WithBot ℝ)) (W₂ : Matrix (Fin k) (Fin k) (WithBot ℝ))
    (V C : Matrix (Fin m) (Fin k) (WithBot ℝ)) :
    HasShiftedTwoSidedTropDiscreteLog W₁ W₂ V C =
      ∃ (x₁ x₂ : ℕ) (s : ℝ),
        shiftMaxPlusRealMat s
          (mulMaxPlusRealMat (mulMaxPlusRealMat (powMaxPlusRealMat W₁ x₁) V)
            (powMaxPlusRealMat W₂ x₂)) = C := rfl

@[simp, grind =]
lemma hasShiftedTwoSidedTropDiscreteLog_iff {m k : ℕ}
    {W₁ : Matrix (Fin m) (Fin m) (WithBot ℝ)} {W₂ : Matrix (Fin k) (Fin k) (WithBot ℝ)}
    {V C : Matrix (Fin m) (Fin k) (WithBot ℝ)} :
    HasShiftedTwoSidedTropDiscreteLog W₁ W₂ V C ↔
      ∃ (x₁ x₂ : ℕ) (s : ℝ),
        shiftMaxPlusRealMat s
          (mulMaxPlusRealMat (mulMaxPlusRealMat (powMaxPlusRealMat W₁ x₁) V)
            (powMaxPlusRealMat W₂ x₂)) = C := Iff.rfl

/-! ### Section 3: One-Sided Tropical Linear Systems & Principal Solution — Lemma 1 -/

/-- Solution set $\mathrm{V}_{\mathcal{M}_{\max,+}^k}(A \otimes X = B)$ of a one-sided linear
equation over `MaxPlusMat k`. -/
def linSolMaxPlus {k : ℕ} [NeZero k] (A B : MaxPlusMat k) : Set (MaxPlusMat k) :=
  {X | mulMaxPlus A X = B}

lemma linSolMaxPlus_def {k : ℕ} [NeZero k] (A B : MaxPlusMat k) :
    linSolMaxPlus A B = {X | mulMaxPlus A X = B} := rfl

@[simp, grind =]
lemma mem_linSolMaxPlus_iff {k : ℕ} [NeZero k] {A B X : MaxPlusMat k} :
    X ∈ linSolMaxPlus A B ↔ mulMaxPlus A X = B := Iff.rfl

/-- Solution set $\mathrm{V}_{\mathcal{M}_{\max,\times}^k}(A \otimes X = B)$ of a one-sided linear
equation over `MaxTimesMat k`. -/
def linSolMaxTimes {k : ℕ} [NeZero k] (A B : MaxTimesMat k) : Set (MaxTimesMat k) :=
  {X | mulMaxTimes A X = B}

lemma linSolMaxTimes_def {k : ℕ} [NeZero k] (A B : MaxTimesMat k) :
    linSolMaxTimes A B = {X | mulMaxTimes A X = B} := rfl

@[simp, grind =]
lemma mem_linSolMaxTimes_iff {k : ℕ} [NeZero k] {A B X : MaxTimesMat k} :
    X ∈ linSolMaxTimes A B ↔ mulMaxTimes A X = B := Iff.rfl

/-- Two-sided factor pair set $\mathrm{V}_{\mathcal{M}_{\max,\times}^k}(X \otimes Y = C)$. -/
def factorPairsMaxTimes {k : ℕ} [NeZero k] (C : MaxTimesMat k) :
    Set (MaxTimesMat k × MaxTimesMat k) :=
  {p | mulMaxTimes p.1 p.2 = C}

lemma factorPairsMaxTimes_def {k : ℕ} [NeZero k] (C : MaxTimesMat k) :
    factorPairsMaxTimes C = {p | mulMaxTimes p.1 p.2 = C} := rfl

@[simp, grind =]
lemma mem_factorPairsMaxTimes_iff {k : ℕ} [NeZero k] {C : MaxTimesMat k}
    {p : MaxTimesMat k × MaxTimesMat k} :
    p ∈ factorPairsMaxTimes C ↔ mulMaxTimes p.1 p.2 = C := Iff.rfl

private lemma finite_maxPlusMat_le {k : ℕ} (m : ℕ) :
    {X : MaxPlusMat k | ∀ i j : Fin k, X i j ≤ m}.Finite := by
  let f : MaxPlusMat k → Fin k → Fin k → Fin (m + 1) :=
    fun X i j ↦ ⟨min (X i j) m, by omega⟩
  refine Set.Finite.of_finite_image (f := f) (Set.toFinite _) ?_
  intro X hX Y hY hEq
  ext i j
  have hij := congrArg Fin.val (congrFun (congrFun hEq i) j)
  dsimp only [f] at hij
  rw [min_eq_left (hX i j), min_eq_left (hY i j)] at hij
  exact hij

private lemma finite_maxTimesMat_le {k : ℕ} (m : ℕ) :
    {X : MaxTimesMat k | ∀ i j : Fin k, (X i j : ℕ) ≤ m}.Finite := by
  let f : MaxTimesMat k → MaxPlusMat k := fun X i j ↦ (X i j : ℕ)
  have hinj : Function.Injective f := fun X Y h ↦ by
    ext i j; exact PNat.eq (congrFun (congrFun h i) j)
  refine (finite_maxPlusMat_le (k := k) m).preimage hinj.injOn |>.subset ?_
  intro X hX
  exact hX

/-- Every one-sided linear solution set `linSolMaxPlus A B` is finite. -/
theorem finite_linSolMaxPlus {k : ℕ} [NeZero k] (A B : MaxPlusMat k) :
    (linSolMaxPlus A B).Finite := by
  refine (finite_maxPlusMat_le (maxEntryMaxPlus B)).subset fun X hX i j ↦ ?_
  rw [mem_linSolMaxPlus_iff] at hX
  rw [← hX]
  exact (entry_le_mulMaxPlus_right A X i j).trans (entry_le_maxEntryMaxPlus _ i j)

/-- Every one-sided linear solution set `linSolMaxTimes A B` is finite. -/
theorem finite_linSolMaxTimes {k : ℕ} [NeZero k] (A B : MaxTimesMat k) :
    (linSolMaxTimes A B).Finite := by
  refine (finite_maxTimesMat_le (maxEntryMaxTimes B)).subset fun X hX i j ↦ ?_
  rw [mem_linSolMaxTimes_iff] at hX
  rw [← hX]
  exact ((PNat.coe_le_coe _ _).mpr (entry_le_mulMaxTimes_right A X i j)).trans
    (entry_le_maxEntryMaxTimes _ i j)

/-- The two-sided factor pair set `factorPairsMaxTimes C` is finite for `C : MaxTimesMat k`. -/
theorem finite_factorPairsMaxTimes {k : ℕ} [NeZero k] (C : MaxTimesMat k) :
    (factorPairsMaxTimes C).Finite := by
  have hB := finite_maxTimesMat_le (k := k) (maxEntryMaxTimes C)
  refine (hB.prod hB).subset fun ⟨X, Y⟩ hp ↦ ?_
  rw [mem_factorPairsMaxTimes_iff] at hp
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [← hp]
    exact ((PNat.coe_le_coe _ _).mpr (entry_le_mulMaxTimes_left X Y i j)).trans
      (entry_le_maxEntryMaxTimes _ i j)
  · rw [← hp]
    exact ((PNat.coe_le_coe _ _).mpr (entry_le_mulMaxTimes_right X Y i j)).trans
      (entry_le_maxEntryMaxTimes _ i j)

/-- Principal solution matrix $X^*(A, B)_{ij} = \min_l (b_{lj} - a_{li}) \in \mathbb{Z}$ for the
max-plus linear system $A \otimes X = B$. -/
def principalSolMaxPlus {k : ℕ} [NeZero k] (A B : MaxPlusMat k) : Matrix (Fin k) (Fin k) ℤ :=
  fun i j ↦ Finset.univ.inf' Finset.univ_nonempty fun l ↦ (B l j : ℤ) - (A l i : ℤ)

lemma principalSolMaxPlus_def {k : ℕ} [NeZero k] (A B : MaxPlusMat k) :
    principalSolMaxPlus A B =
      fun i j ↦ Finset.univ.inf' Finset.univ_nonempty fun l ↦ (B l j : ℤ) - (A l i : ℤ) := rfl

@[simp, grind =]
lemma principalSolMaxPlus_apply {k : ℕ} [NeZero k] (A B : MaxPlusMat k) (i j : Fin k) :
    principalSolMaxPlus A B i j =
      Finset.univ.inf' Finset.univ_nonempty fun l ↦ (B l j : ℤ) - (A l i : ℤ) := rfl

/-- Active index set $M_{ij}(A, B) = \{(l, j) : x^*_{ij} = b_{lj} - a_{li}\}$ in `MaxPlusMat k`. -/
def activeMaxPlus {k : ℕ} [NeZero k] (A B : MaxPlusMat k) (i j : Fin k) :
    Set (Fin k × Fin k) :=
  {p | p.2 = j ∧ principalSolMaxPlus A B i j = (B p.1 j : ℤ) - (A p.1 i : ℤ)}

lemma activeMaxPlus_def {k : ℕ} [NeZero k] (A B : MaxPlusMat k) (i j : Fin k) :
    activeMaxPlus A B i j =
      {p | p.2 = j ∧ principalSolMaxPlus A B i j = (B p.1 j : ℤ) - (A p.1 i : ℤ)} := rfl

@[simp, grind =]
lemma mem_activeMaxPlus_iff {k : ℕ} [NeZero k] {A B : MaxPlusMat k} {i j : Fin k}
    {p : Fin k × Fin k} :
    p ∈ activeMaxPlus A B i j ↔
      p.2 = j ∧ principalSolMaxPlus A B i j = (B p.1 j : ℤ) - (A p.1 i : ℤ) := Iff.rfl

/-- Principal-solution characterization of solutions to $A \otimes X = B$ over
$\mathcal{M}_{\max,+}^k$: $X$ solves $A \otimes X = B$ if and only if $X \le X^*(A, B)$ entrywise
and the active sets $M_{ij}(A, B)$ over tight entries $x_{ij} = x^*_{ij}$ cover
$\{1, \dots, k\}^2$. -/
theorem mem_linSolMaxPlus_iff_principal {k : ℕ} [NeZero k] (A B X : MaxPlusMat k) :
    X ∈ linSolMaxPlus A B ↔
      (∀ i j : Fin k, (X i j : ℤ) ≤ principalSolMaxPlus A B i j) ∧
        (⋃ p ∈ {q : Fin k × Fin k | (X q.1 q.2 : ℤ) = principalSolMaxPlus A B q.1 q.2},
          activeMaxPlus A B p.1 p.2) = Set.univ := by
  rw [mem_linSolMaxPlus_iff]
  constructor
  · intro hAX
    have hle : ∀ i j : Fin k, (X i j : ℤ) ≤ principalSolMaxPlus A B i j := by
      intro i j
      rw [principalSolMaxPlus_apply]
      refine Finset.le_inf' Finset.univ_nonempty _ fun l _ ↦ ?_
      have hB : A l i + X i j ≤ B l j := by
        rw [← hAX, mulMaxPlus_apply]
        exact Finset.le_sup' (fun i' : Fin k ↦ A l i' + X i' j) (Finset.mem_univ i)
      omega
    refine ⟨hle, Set.eq_univ_of_forall fun ⟨l, j⟩ ↦ ?_⟩
    have hEq : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin k ↦ A l i + X i j) = B l j := by
      simpa [mulMaxPlus_apply] using congrFun (congrFun hAX l) j
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin k ↦ A l i + X i j)
    have hsum : A l i + X i j = B l j := hi.symm.trans hEq
    have htight_le : principalSolMaxPlus A B i j ≤ (B l j : ℤ) - (A l i : ℤ) :=
      Finset.inf'_le (fun l' : Fin k ↦ (B l' j : ℤ) - (A l' i : ℤ)) (Finset.mem_univ l)
    have hX_le : (X i j : ℤ) ≤ principalSolMaxPlus A B i j := hle i j
    have htight : (X i j : ℤ) = principalSolMaxPlus A B i j := by omega
    have hp : principalSolMaxPlus A B i j = (B l j : ℤ) - (A l i : ℤ) := by omega
    exact Set.mem_biUnion (show (i, j) ∈
      {q : Fin k × Fin k | (X q.1 q.2 : ℤ) = principalSolMaxPlus A B q.1 q.2} from htight)
      ⟨rfl, hp⟩
  · rintro ⟨hle, hcov⟩
    ext l j
    rw [mulMaxPlus_apply]
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      have h1 : (X i j : ℤ) ≤ principalSolMaxPlus A B i j := hle i j
      have h2 : principalSolMaxPlus A B i j ≤ (B l j : ℤ) - (A l i : ℤ) :=
        Finset.inf'_le (fun l' : Fin k ↦ (B l' j : ℤ) - (A l' i : ℤ)) (Finset.mem_univ l)
      omega
    · have hmem : (l, j) ∈
          ⋃ p ∈ {q : Fin k × Fin k | (X q.1 q.2 : ℤ) = principalSolMaxPlus A B q.1 q.2},
            activeMaxPlus A B p.1 p.2 := by
        rw [hcov]; trivial
      rcases Set.mem_iUnion₂.mp hmem with ⟨⟨i, j'⟩, htight, hact⟩
      simp only [Set.mem_ofPred_eq] at htight
      rw [mem_activeMaxPlus_iff] at hact
      rcases hact with ⟨rfl, hp⟩
      have hsum : A l i + X i j = B l j := by
        change (X i j : ℤ) = principalSolMaxPlus A B i j at htight
        change principalSolMaxPlus A B i j = (B l j : ℤ) - (A l i : ℤ) at hp
        omega
      rw [← hsum]
      exact Finset.le_sup' (fun i' : Fin k ↦ A l i' + X i' j) (Finset.mem_univ i)

/-- Principal solution matrix $X^*(A, B)_{ij} = \min_l (b_{lj} / a_{li}) \in \mathbb{Q}$ for the
max-times linear system $A \otimes X = B$. -/
def principalSolMaxTimes {k : ℕ} [NeZero k] (A B : MaxTimesMat k) : Matrix (Fin k) (Fin k) ℚ :=
  fun i j ↦ Finset.univ.inf' Finset.univ_nonempty fun l ↦ ((B l j : ℕ) : ℚ) / ((A l i : ℕ) : ℚ)

lemma principalSolMaxTimes_def {k : ℕ} [NeZero k] (A B : MaxTimesMat k) :
    principalSolMaxTimes A B =
      fun i j ↦
        Finset.univ.inf' Finset.univ_nonempty fun l ↦ ((B l j : ℕ) : ℚ) / ((A l i : ℕ) : ℚ) := rfl

@[simp, grind =]
lemma principalSolMaxTimes_apply {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (i j : Fin k) :
    principalSolMaxTimes A B i j =
      Finset.univ.inf' Finset.univ_nonempty fun l ↦ ((B l j : ℕ) : ℚ) / ((A l i : ℕ) : ℚ) := rfl

/-- Active index set $M_{ij}(A, B) = \{(l, j) : x^*_{ij} = b_{lj} / a_{li}\}$ in
`MaxTimesMat k`. -/
def activeMaxTimes {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (i j : Fin k) :
    Set (Fin k × Fin k) :=
  {p | p.2 = j ∧ principalSolMaxTimes A B i j = ((B p.1 j : ℕ) : ℚ) / ((A p.1 i : ℕ) : ℚ)}

lemma activeMaxTimes_def {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (i j : Fin k) :
    activeMaxTimes A B i j =
      {p | p.2 = j ∧ principalSolMaxTimes A B i j = ((B p.1 j : ℕ) : ℚ) / ((A p.1 i : ℕ) : ℚ)} :=
  rfl

@[simp, grind =]
lemma mem_activeMaxTimes_iff {k : ℕ} [NeZero k] {A B : MaxTimesMat k} {i j : Fin k}
    {p : Fin k × Fin k} :
    p ∈ activeMaxTimes A B i j ↔
      p.2 = j ∧ principalSolMaxTimes A B i j = ((B p.1 j : ℕ) : ℚ) / ((A p.1 i : ℕ) : ℚ) :=
  Iff.rfl

/-- Principal-solution characterization of solutions to $A \otimes X = B$ over
$\mathcal{M}_{\max,\times}^k$: $X$ solves $A \otimes X = B$ if and only if $X \le X^*(A, B)$
entrywise and the active sets $M_{ij}(A, B)$ over tight entries $x_{ij} = x^*_{ij}$ cover
$\{1, \dots, k\}^2$. -/
theorem mem_linSolMaxTimes_iff_principal {k : ℕ} [NeZero k] (A B X : MaxTimesMat k) :
    X ∈ linSolMaxTimes A B ↔
      (∀ i j : Fin k, ((X i j : ℕ) : ℚ) ≤ principalSolMaxTimes A B i j) ∧
        (⋃ p ∈ {q : Fin k × Fin k | ((X q.1 q.2 : ℕ) : ℚ) = principalSolMaxTimes A B q.1 q.2},
          activeMaxTimes A B p.1 p.2) = Set.univ := by
  rw [mem_linSolMaxTimes_iff]
  constructor
  · intro hAX
    have hle : ∀ i j : Fin k, ((X i j : ℕ) : ℚ) ≤ principalSolMaxTimes A B i j := by
      intro i j
      rw [principalSolMaxTimes_apply]
      refine Finset.le_inf' Finset.univ_nonempty _ fun l _ ↦ ?_
      have hApos : (0 : ℚ) < ((A l i : ℕ) : ℚ) := Nat.cast_pos.mpr (A l i).2
      rw [le_div_iff₀ hApos]
      have hB : (A l i : ℕ) * (X i j : ℕ) ≤ (B l j : ℕ) := by
        rw [← hAX, coe_mulMaxTimes_apply]
        exact Finset.le_sup' (fun i' : Fin k ↦ (A l i' : ℕ) * (X i' j : ℕ)) (Finset.mem_univ i)
      exact_mod_cast (mul_comm (X i j : ℕ) (A l i : ℕ)).le.trans hB
    refine ⟨hle, Set.eq_univ_of_forall fun ⟨l, j⟩ ↦ ?_⟩
    have hEq : Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin k ↦ (A l i : ℕ) * (X i j : ℕ)) = (B l j : ℕ) := by
      rw [← coe_mulMaxTimes_apply A X l j, hAX]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin k ↦ (A l i : ℕ) * (X i j : ℕ))
    have hprod : (A l i : ℕ) * (X i j : ℕ) = (B l j : ℕ) := hi.symm.trans hEq
    have hAne : ((A l i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (A l i).ne_zero
    have hquot : ((X i j : ℕ) : ℚ) = ((B l j : ℕ) : ℚ) / ((A l i : ℕ) : ℚ) := by
      rw [eq_div_iff hAne]
      exact_mod_cast (mul_comm (X i j : ℕ) (A l i : ℕ)).trans hprod
    have htight_le : principalSolMaxTimes A B i j ≤ ((B l j : ℕ) : ℚ) / ((A l i : ℕ) : ℚ) :=
      Finset.inf'_le (fun l' : Fin k ↦ ((B l' j : ℕ) : ℚ) / ((A l' i : ℕ) : ℚ))
        (Finset.mem_univ l)
    have hX_le : ((X i j : ℕ) : ℚ) ≤ principalSolMaxTimes A B i j := hle i j
    have htight : ((X i j : ℕ) : ℚ) = principalSolMaxTimes A B i j := by linarith
    have hp : principalSolMaxTimes A B i j = ((B l j : ℕ) : ℚ) / ((A l i : ℕ) : ℚ) := by linarith
    exact Set.mem_biUnion (show (i, j) ∈
      {q : Fin k × Fin k | ((X q.1 q.2 : ℕ) : ℚ) = principalSolMaxTimes A B q.1 q.2} from htight)
      ⟨rfl, hp⟩
  · rintro ⟨hle, hcov⟩
    ext l j
    apply PNat.eq
    rw [coe_mulMaxTimes_apply]
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      have hApos : (0 : ℚ) < ((A l i : ℕ) : ℚ) := Nat.cast_pos.mpr (A l i).2
      have h1 : ((X i j : ℕ) : ℚ) ≤ principalSolMaxTimes A B i j := hle i j
      have h2 : principalSolMaxTimes A B i j ≤ ((B l j : ℕ) : ℚ) / ((A l i : ℕ) : ℚ) :=
        Finset.inf'_le (fun l' : Fin k ↦ ((B l' j : ℕ) : ℚ) / ((A l' i : ℕ) : ℚ))
          (Finset.mem_univ l)
      have hq : ((X i j : ℕ) : ℚ) * ((A l i : ℕ) : ℚ) ≤ ((B l j : ℕ) : ℚ) :=
        (le_div_iff₀ hApos).mp (h1.trans h2)
      have hnat : (X i j : ℕ) * (A l i : ℕ) ≤ (B l j : ℕ) := by exact_mod_cast hq
      rwa [mul_comm] at hnat
    · have hmem : (l, j) ∈
          ⋃ p ∈ {q : Fin k × Fin k | ((X q.1 q.2 : ℕ) : ℚ) = principalSolMaxTimes A B q.1 q.2},
            activeMaxTimes A B p.1 p.2 := by
        rw [hcov]; trivial
      rcases Set.mem_iUnion₂.mp hmem with ⟨⟨i, j'⟩, htight, hact⟩
      simp only [Set.mem_ofPred_eq] at htight
      rw [mem_activeMaxTimes_iff] at hact
      rcases hact with ⟨rfl, hp⟩
      have hAne : ((A l i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (A l i).ne_zero
      have hq : ((X i j : ℕ) : ℚ) * ((A l i : ℕ) : ℚ) = ((B l j : ℕ) : ℚ) :=
        (eq_div_iff hAne).mp (htight.trans hp)
      have hnat : (A l i : ℕ) * (X i j : ℕ) = (B l j : ℕ) := by
        rw [mul_comm]; exact_mod_cast hq
      rw [← hnat]
      exact Finset.le_sup' (fun i' : Fin k ↦ (A l i' : ℕ) * (X i' j : ℕ)) (Finset.mem_univ i)

end Papers.arxiv_2503_09983
