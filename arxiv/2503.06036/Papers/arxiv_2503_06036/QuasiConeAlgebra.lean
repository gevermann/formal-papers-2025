module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyu Zhou, Qingguo Li, "Some Consistent
   Power Constructions", arXiv:2503.06036, https://arxiv.org/abs/2503.06036. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06036.PlotkinIndex

import Mathlib.Tactic.FinCases

/-!
# Algebraic API for Consistent Dcpo Quasi-Cones (`arXiv:2503.06036`)

This module develops the equational and order-theoretic API for consistent dcpo quasi-cones
(`ConsistentQuasiCone Q`, i.e., objects of `DCPO(ℚℂ, {Ω⁺₁})`), including bounded finite sums
`qListSum` and `qMultisetSum` constructed without law (8) and joint Scott continuity of bounded
addition (`main.tex:599-622`).

## Main definitions
- `Papers.arxiv_2503_06036.qZero`, `Papers.arxiv_2503_06036.qAdd`,
  `Papers.arxiv_2503_06036.qSMul`: zero, bounded addition, and scalar multiplication in a
  consistent dcpo quasi-cone.
- `Papers.arxiv_2503_06036.qListSum`, `Papers.arxiv_2503_06036.qMultisetSum`: bounded finite
  list and multiset sums in any consistent dcpo quasi-cone.

## Main results
- `Papers.arxiv_2503_06036.qSMul_add`, `Papers.arxiv_2503_06036.qAdd_assoc`,
  `Papers.arxiv_2503_06036.qAdd_comm`, `Papers.arxiv_2503_06036.qZero_le`: algebraic laws
  extracted from `Obda.skipped_laws`.
- `Papers.arxiv_2503_06036.qMultisetSum_add`,
  `Papers.arxiv_2503_06036.qSMul_qMultisetSum`,
  `Papers.arxiv_2503_06036.qMultisetSum_mono_of_rel_le`,
  `Papers.arxiv_2503_06036.qAdd_dSup_pair`: finite-sum laws and bounded joint Scott continuity.
-/

public section

namespace Papers.arxiv_2503_06036

open Set

universe u

section ConsistentQuasiConeAlgebra

variable {Q : Type u} [PartialOrder Q] [IsDcpo Q]

/-- Zero element `0` of a consistent dcpo quasi-cone. -/
@[expose] def qZero (A : ConsistentQuasiCone Q) : Q :=
  A.op0 ConeOp0.zero Fin.elim0 trivial

/-- Binary addition `x + y` of upper-bounded elements in a consistent dcpo quasi-cone. -/
@[expose] def qAdd (A : ConsistentQuasiCone Q) (x y : Q) (h : ∃ u : Q, x ≤ u ∧ y ≤ u) : Q :=
  A.op0 ConeOp0.add (fun k : Fin 2 ↦ if k.1 = 0 then x else y)
    (by rcases h with ⟨u, hx, hy⟩; exact ⟨u, hx, hy⟩)

/-- Scalar multiplication `r ⋆ x` in a consistent dcpo quasi-cone. -/
@[expose] def qSMul (A : ConsistentQuasiCone Q) (r : ENNReal) (x : Q) : Q :=
  A.op1 ConeOp1.smul (coneSmulInput r x)

/-- `qAdd` depends only on the values of its operands, not on the upper-bound proof. -/
theorem qAdd_congr (A : ConsistentQuasiCone Q) {x₁ x₂ y₁ y₂ : Q}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (h₁ : ∃ u, x₁ ≤ u ∧ y₁ ≤ u) (h₂ : ∃ u, x₂ ≤ u ∧ y₂ ≤ u) :
    qAdd A x₁ y₁ h₁ = qAdd A x₂ y₂ h₂ := by
  subst hx; subst hy; rfl

private theorem qEval_zero (A : ConsistentQuasiCone Q) (ρ : ℕ → Q) :
    EvalRel (coneOrderBoundSystem upperConsistentBound) A.op0 A.op1 ρ coneZeroTerm (qZero A) :=
  EvalRel.op0 (Ω := coneOrderBoundSystem upperConsistentBound) ConeOp0.zero
    Fin.elim0 Fin.elim0 (fun k ↦ Fin.elim0 k) trivial

private theorem qEval_add (A : ConsistentQuasiCone Q) (ρ : ℕ → Q) {t₁ t₂ v₁ v₂}
    (h₁ : EvalRel (coneOrderBoundSystem upperConsistentBound) A.op0 A.op1 ρ t₁ v₁)
    (h₂ : EvalRel (coneOrderBoundSystem upperConsistentBound) A.op0 A.op1 ρ t₂ v₂)
    (hb : ∃ u : Q, v₁ ≤ u ∧ v₂ ≤ u) :
    EvalRel (coneOrderBoundSystem upperConsistentBound) A.op0 A.op1 ρ
      (coneAddTerm t₁ t₂) (qAdd A v₁ v₂ hb) :=
  EvalRel.op0 (Ω := coneOrderBoundSystem upperConsistentBound) ConeOp0.add
    (fun k : Fin 2 ↦ if k.1 = 0 then t₁ else t₂)
    (fun k : Fin 2 ↦ if k.1 = 0 then v₁ else v₂)
    (fun k ↦ by fin_cases k <;> assumption)
    (by rcases hb with ⟨u, hx, hy⟩; exact ⟨u, hx, hy⟩)

private theorem qEval_smul (A : ConsistentQuasiCone Q) (ρ : ℕ → Q) {r t v}
    (hv : EvalRel (coneOrderBoundSystem upperConsistentBound) A.op0 A.op1 ρ t v) :
    EvalRel (coneOrderBoundSystem upperConsistentBound) A.op0 A.op1 ρ
      (coneSmulTerm r t) (qSMul A r v) := by
  change EvalRel (coneOrderBoundSystem upperConsistentBound) A.op0 A.op1 ρ
    (DTerm.op1 ConeOp1.smul (fun _ _ _ ↦ r) (fun _ _ ↦ t))
    (A.op1 ConeOp1.smul ⟨fun _ _ _ ↦ r, fun _ _ ↦ v⟩)
  exact EvalRel.op1 ConeOp1.smul (fun _ _ _ ↦ r) (fun _ _ ↦ t) (fun _ _ ↦ v) (fun _ _ ↦ hv)

private theorem qLaw_eq (A : ConsistentQuasiCone Q) {e₁ e₂ : DTerm coneSignature}
    (hl : DLaw.eq e₁ e₂ ∈ quasiConeTheory.laws) (ρ : ℕ → Q) {v₁ v₂ : Q}
    (h₁ : EvalRel (coneOrderBoundSystem upperConsistentBound) A.op0 A.op1 ρ e₁ v₁)
    (h₂ : EvalRel (coneOrderBoundSystem upperConsistentBound) A.op0 A.op1 ρ e₂ v₂) :
    v₁ = v₂ := by
  have hL : DerivesLe quasiConeTheory e₁ e₂ := by
    have h := DerivesLe.law_eq_left hl DTerm.var
    rwa [DTerm.subst_var, DTerm.subst_var] at h
  have hR : DerivesLe quasiConeTheory e₂ e₁ := by
    have h := DerivesLe.law_eq_right hl DTerm.var
    rwa [DTerm.subst_var, DTerm.subst_var] at h
  exact le_antisymm (A.skipped_laws hL ρ h₁ h₂) (A.skipped_laws hR ρ h₂ h₁)

/-- `0 ⋆ x = 0` in any consistent dcpo quasi-cone. -/
theorem qSMul_zero (A : ConsistentQuasiCone Q) (x : Q) : qSMul A 0 x = qZero A :=
  qLaw_eq A (Or.inl (Or.inl (by simp))) (fun _ ↦ x) (qEval_smul A _ (.var 0)) (qEval_zero A _)

/-- `1 ⋆ x = x` in any consistent dcpo quasi-cone. -/
theorem qSMul_one (A : ConsistentQuasiCone Q) (x : Q) : qSMul A 1 x = x :=
  qLaw_eq A (Or.inl (Or.inl (by simp))) (fun _ ↦ x) (qEval_smul A _ (.var 0)) (.var 0)

/-- `(r * s) ⋆ x = r ⋆ (s ⋆ x)` in any consistent dcpo quasi-cone. -/
theorem qSMul_mul (A : ConsistentQuasiCone Q) (r s : ENNReal) (x : Q) :
    qSMul A (r * s) x = qSMul A r (qSMul A s x) :=
  qLaw_eq A (Or.inl (Or.inr ⟨r, s, rfl⟩)) (fun _ ↦ x)
    (qEval_smul A _ (.var 0)) (qEval_smul A _ (qEval_smul A _ (.var 0)))

/-- `qSMul` is jointly Scott continuous. -/
theorem qSMul_scottContinuous (A : ConsistentQuasiCone Q) :
    ScottContinuous (fun p : ENNReal × Q ↦ qSMul A p.1 p.2) :=
  coneSmulInput_scottContinuous.comp (A.op1_scott ConeOp1.smul)

/-- `qSMul` is monotone in both arguments. -/
theorem qSMul_mono (A : ConsistentQuasiCone Q) {r₁ r₂ : ENNReal} {x₁ x₂ : Q}
    (hr : r₁ ≤ r₂) (hx : x₁ ≤ x₂) : qSMul A r₁ x₁ ≤ qSMul A r₂ x₂ :=
  (qSMul_scottContinuous A).monotone (show (r₁, x₁) ≤ (r₂, x₂) from ⟨hr, hx⟩)

/-- `0 ≤ x` in any consistent dcpo quasi-cone. -/
theorem qZero_le (A : ConsistentQuasiCone Q) (x : Q) : qZero A ≤ x := by
  calc qZero A = qSMul A 0 x := (qSMul_zero A x).symm
    _ ≤ qSMul A 1 x := qSMul_mono A (OrderBot.bot_le (1 : ENNReal)) le_rfl
    _ = x := qSMul_one A x

/-- `r ⋆ 0 = 0` in any consistent dcpo quasi-cone. -/
theorem qSMul_zero_right (A : ConsistentQuasiCone Q) (r : ENNReal) :
    qSMul A r (qZero A) = qZero A := by
  rw [← qSMul_zero A (qZero A), ← qSMul_mul, mul_zero]

/-- `qAdd` is monotone in both arguments. -/
theorem qAdd_mono (A : ConsistentQuasiCone Q) {x₁ x₂ y₁ y₂ : Q}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (h₁ : ∃ u, x₁ ≤ u ∧ y₁ ≤ u) (h₂ : ∃ u, x₂ ≤ u ∧ y₂ ≤ u) :
    qAdd A x₁ y₁ h₁ ≤ qAdd A x₂ y₂ h₂ := by
  let p₁ : Fin 2 → Q := fun k ↦ if k.1 = 0 then x₁ else y₁
  let p₂ : Fin 2 → Q := fun k ↦ if k.1 = 0 then x₂ else y₂
  have hle : p₁ ≤ p₂ := fun k ↦ by fin_cases k <;> assumption
  have hdir : DirectedOn (· ≤ ·) ({p₁, p₂} : Set (Fin 2 → Q)) := by
    intro a ha b hb
    refine ⟨p₂, Or.inr rfl, ?_, ?_⟩
    · rcases ha with rfl | rfl
      · exact hle
      · exact le_rfl
    · rcases hb with rfl | rfl
      · exact hle
      · exact le_rfl
  have hlub : IsLUB ({p₁, p₂} : Set (Fin 2 → Q)) p₂ :=
    ⟨fun a ha ↦ by
      rcases ha with rfl | rfl
      · exact hle
      · exact le_rfl,
     fun u hu ↦ hu (Or.inr rfl)⟩
  have hsub : ({p₁, p₂} : Set (Fin 2 → Q)) ⊆ upperConsistentBound.pred Q := by
    rintro a (rfl | rfl)
    · rcases h₁ with ⟨u, h1, h2⟩; exact ⟨u, h1, h2⟩
    · rcases h₂ with ⟨u, h1, h2⟩; exact ⟨u, h1, h2⟩
  exact (A.op0_scott ConeOp0.add hsub ⟨p₁, Or.inl rfl⟩ hdir
    (by rcases h₂ with ⟨u, h1, h2⟩; exact ⟨u, h1, h2⟩) hlub).1 ⟨p₁, Or.inl rfl, rfl⟩

/-- `qAdd` is commutative. -/
theorem qAdd_comm (A : ConsistentQuasiCone Q) (x y : Q) (h : ∃ u, x ≤ u ∧ y ≤ u) :
    qAdd A x y h = qAdd A y x (by rcases h with ⟨u, hx, hy⟩; exact ⟨u, hy, hx⟩) := by
  let ρ : ℕ → Q := fun n ↦ if n = 0 then x else y
  have h' : ∃ u, y ≤ u ∧ x ≤ u := by rcases h with ⟨u, hx, hy⟩; exact ⟨u, hy, hx⟩
  exact qLaw_eq A (Or.inl (Or.inl (by simp))) ρ
    (qEval_add A ρ (.var 0) (.var 1) h) (qEval_add A ρ (.var 1) (.var 0) h')

/-- `0 + x = x`. -/
theorem qAdd_zero_left (A : ConsistentQuasiCone Q) (x : Q)
    (h : ∃ u, qZero A ≤ u ∧ x ≤ u) : qAdd A (qZero A) x h = x :=
  qLaw_eq A (Or.inl (Or.inl (by simp))) (fun _ ↦ x)
    (qEval_add A _ (qEval_zero A _) (.var 0) h) (.var 0)

/-- `x + 0 = x`. -/
theorem qAdd_zero_right (A : ConsistentQuasiCone Q) (x : Q)
    (h : ∃ u, x ≤ u ∧ qZero A ≤ u) : qAdd A x (qZero A) h = x := by
  rw [qAdd_comm, qAdd_zero_left]

/-- `x ≤ x + y`. -/
theorem le_qAdd_left (A : ConsistentQuasiCone Q) (x y : Q) (h : ∃ u, x ≤ u ∧ y ≤ u) :
    x ≤ qAdd A x y h := by
  calc x = qAdd A x (qZero A) ⟨x, le_rfl, qZero_le A x⟩ := (qAdd_zero_right A x _).symm
    _ ≤ qAdd A x y h := qAdd_mono A le_rfl (qZero_le A y) _ h

/-- `y ≤ x + y`. -/
theorem le_qAdd_right (A : ConsistentQuasiCone Q) (x y : Q) (h : ∃ u, x ≤ u ∧ y ≤ u) :
    y ≤ qAdd A x y h := by
  rw [qAdd_comm]
  exact le_qAdd_left A y x _

/-- Associativity `(x + y) + z = x + (y + z)` when all four pairs are upper-bounded. -/
theorem qAdd_assoc (A : ConsistentQuasiCone Q) (x y z : Q)
    (hxy : ∃ u, x ≤ u ∧ y ≤ u) (hxyz : ∃ u, qAdd A x y hxy ≤ u ∧ z ≤ u)
    (hyz : ∃ u, y ≤ u ∧ z ≤ u) (hx_yz : ∃ u, x ≤ u ∧ qAdd A y z hyz ≤ u) :
    qAdd A (qAdd A x y hxy) z hxyz = qAdd A x (qAdd A y z hyz) hx_yz := by
  let ρ : ℕ → Q := fun n ↦ if n = 0 then x else if n = 1 then y else z
  exact qLaw_eq A (Or.inl (Or.inl (by simp))) ρ
    (qEval_add A ρ (qEval_add A ρ (.var 0) (.var 1) hxy) (.var 2) hxyz)
    (qEval_add A ρ (.var 0) (qEval_add A ρ (.var 1) (.var 2) hyz) hx_yz)

/-- Law (7): `r ⋆ (x + y) = r ⋆ x + r ⋆ y`. -/
theorem qSMul_add (A : ConsistentQuasiCone Q) (r : ENNReal) (x y : Q)
    (h : ∃ u, x ≤ u ∧ y ≤ u) :
    qSMul A r (qAdd A x y h) =
      qAdd A (qSMul A r x) (qSMul A r y)
        (by rcases h with ⟨u, hx, hy⟩; exact ⟨qSMul A r u, qSMul_mono A le_rfl hx,
          qSMul_mono A le_rfl hy⟩) := by
  let ρ : ℕ → Q := fun n ↦ if n = 0 then x else y
  have h' : ∃ u, qSMul A r x ≤ u ∧ qSMul A r y ≤ u := by
    rcases h with ⟨u, hx, hy⟩
    exact ⟨qSMul A r u, qSMul_mono A le_rfl hx, qSMul_mono A le_rfl hy⟩
  exact qLaw_eq A (Or.inr ⟨r, rfl⟩) ρ
    (qEval_smul A ρ (qEval_add A ρ (.var 0) (.var 1) h))
    (qEval_add A ρ (qEval_smul A ρ (.var 0)) (qEval_smul A ρ (.var 1)) h')

private def qIter (A : ConsistentQuasiCone Q) (a : Q) :
    (k : ℕ) → { q : Q // (k = 0 ∧ q = qZero A) ∨ a ≤ q }
  | 0 => ⟨qZero A, Or.inl ⟨rfl, rfl⟩⟩
  | k + 1 =>
    let prev := qIter A a k
    have hbound : ∃ u, prev.1 ≤ u ∧ a ≤ u := by
      rcases prev.2 with ⟨_, hq⟩ | hle
      · exact ⟨a, by rw [hq]; exact qZero_le A a, le_rfl⟩
      · exact ⟨prev.1, le_rfl, hle⟩
    ⟨qAdd A prev.1 a hbound, Or.inr (le_qAdd_right A prev.1 a hbound)⟩

private theorem qIter_bound (A : ConsistentQuasiCone Q) (a : Q) (k : ℕ) :
    ∃ u, (qIter A a k).1 ≤ u ∧ a ≤ u := by
  rcases (qIter A a k).2 with ⟨_, hq⟩ | hle
  · exact ⟨a, by rw [hq]; exact qZero_le A a, le_rfl⟩
  · exact ⟨(qIter A a k).1, le_rfl, hle⟩

private theorem qIter_mono (A : ConsistentQuasiCone Q) (a : Q) {m n : ℕ} (h : m ≤ n) :
    (qIter A a m).1 ≤ (qIter A a n).1 := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    exact ih.trans (le_qAdd_left A (qIter A a k).1 a (qIter_bound A a k))

private def qListSumAux (A : ConsistentQuasiCone Q) (b : Q) :
    (l : List Q) → (∀ x ∈ l, x ≤ b) → { s : Q // s ≤ (qIter A b l.length).1 }
  | [], _ => ⟨qZero A, le_rfl⟩
  | x :: xs, hl =>
    let tail := qListSumAux A b xs fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
    have hxb : x ≤ b := hl x List.mem_cons_self
    have hbound : ∃ u, x ≤ u ∧ tail.1 ≤ u := by
      rcases qIter_bound A b xs.length with ⟨u, hu1, hu2⟩
      exact ⟨u, hxb.trans hu2, tail.2.trans hu1⟩
    ⟨qAdd A x tail.1 hbound, by
      rw [qAdd_comm]
      exact qAdd_mono A tail.2 hxb _ (qIter_bound A b xs.length)⟩

/-- Consistent list sum `∑_{x ∈ l} x` in `A`, independent of the choice of upper bound `b`. -/
noncomputable def qListSum (A : ConsistentQuasiCone Q) (l : List Q)
    (hl : ∃ b : Q, ∀ x ∈ l, x ≤ b) : Q :=
  (qListSumAux A hl.choose l hl.choose_spec).1

private theorem qListSum_congr (A : ConsistentQuasiCone Q) {l₁ l₂ : List Q} (hl : l₁ = l₂)
    (h₁ : ∃ b, ∀ x ∈ l₁, x ≤ b) (h₂ : ∃ b, ∀ x ∈ l₂, x ≤ b) :
    qListSum A l₁ h₁ = qListSum A l₂ h₂ := by
  subst hl; rfl

private theorem qListSumAux_eq_of_bounds (A : ConsistentQuasiCone Q) (b₁ b₂ : Q) (l : List Q)
    (h₁ : ∀ x ∈ l, x ≤ b₁) (h₂ : ∀ x ∈ l, x ≤ b₂) :
    (qListSumAux A b₁ l h₁).1 = (qListSumAux A b₂ l h₂).1 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hb₁ : ∃ u, x ≤ u ∧
        (qListSumAux A b₁ xs fun y hy ↦ h₁ y (List.mem_cons_of_mem x hy)).1 ≤ u := by
      rcases qIter_bound A b₁ xs.length with ⟨u, hu1, hu2⟩
      exact ⟨u, (h₁ x List.mem_cons_self).trans hu2, (qListSumAux A b₁ xs _).2.trans hu1⟩
    have hb₂ : ∃ u, x ≤ u ∧
        (qListSumAux A b₂ xs fun y hy ↦ h₂ y (List.mem_cons_of_mem x hy)).1 ≤ u := by
      rcases qIter_bound A b₂ xs.length with ⟨u, hu1, hu2⟩
      exact ⟨u, (h₂ x List.mem_cons_self).trans hu2, (qListSumAux A b₂ xs _).2.trans hu1⟩
    exact qAdd_congr A rfl
      (ih (fun y hy ↦ h₁ y (List.mem_cons_of_mem x hy))
        (fun y hy ↦ h₂ y (List.mem_cons_of_mem x hy))) hb₁ hb₂

private theorem qListSum_eq_aux (A : ConsistentQuasiCone Q) (b : Q) (l : List Q)
    (hb : ∀ x ∈ l, x ≤ b) (hl : ∃ c : Q, ∀ x ∈ l, x ≤ c) :
    qListSum A l hl = (qListSumAux A b l hb).1 :=
  qListSumAux_eq_of_bounds A hl.choose b l hl.choose_spec hb

private theorem qListSum_nil (A : ConsistentQuasiCone Q)
    (h : ∃ b : Q, ∀ x ∈ ([] : List Q), x ≤ b) : qListSum A [] h = qZero A := by
  rw [qListSum_eq_aux A (qZero A) [] (by simp) h]; rfl

private theorem qListSum_cons (A : ConsistentQuasiCone Q) (x : Q) (xs : List Q)
    (h : ∃ b : Q, ∀ y ∈ x :: xs, y ≤ b) :
    ∃ hxs : ∃ b : Q, ∀ y ∈ xs, y ≤ b,
    ∃ hb : ∃ u : Q, x ≤ u ∧ qListSum A xs hxs ≤ u,
      qListSum A (x :: xs) h = qAdd A x (qListSum A xs hxs) hb := by
  obtain ⟨b, hb⟩ := h
  have hxs : ∃ c : Q, ∀ y ∈ xs, y ≤ c := ⟨b, fun y hy ↦ hb y (List.mem_cons_of_mem x hy)⟩
  have h1 := qListSum_eq_aux A b (x :: xs) hb ⟨b, hb⟩
  have h2 := qListSum_eq_aux A b xs (fun y hy ↦ hb y (List.mem_cons_of_mem x hy)) hxs
  have hbd : ∃ u, x ≤ u ∧
      (qListSumAux A b xs fun y hy ↦ hb y (List.mem_cons_of_mem x hy)).1 ≤ u := by
    rcases qIter_bound A b xs.length with ⟨u, hu1, hu2⟩
    exact ⟨u, (hb x List.mem_cons_self).trans hu2, (qListSumAux A b xs _).2.trans hu1⟩
  refine ⟨hxs, h2 ▸ hbd, ?_⟩
  rw [h1]
  exact qAdd_congr A rfl h2.symm hbd (h2 ▸ hbd)

private theorem qListSum_le_qIter (A : ConsistentQuasiCone Q) (b : Q) (l : List Q)
    (hb : ∀ x ∈ l, x ≤ b) (hl : ∃ c : Q, ∀ x ∈ l, x ≤ c) :
    qListSum A l hl ≤ (qIter A b l.length).1 := by
  rw [qListSum_eq_aux A b l hb hl]
  exact (qListSumAux A b l hb).2

private theorem qListSum_append (A : ConsistentQuasiCone Q) (l₁ l₂ : List Q)
    (h : ∃ b : Q, ∀ x ∈ l₁ ++ l₂, x ≤ b) :
    let h₁ : ∃ b, ∀ x ∈ l₁, x ≤ b := by
      rcases h with ⟨b, hb⟩; exact ⟨b, fun x hx ↦ hb x (List.mem_append_left l₂ hx)⟩
    let h₂ : ∃ b, ∀ x ∈ l₂, x ≤ b := by
      rcases h with ⟨b, hb⟩; exact ⟨b, fun x hx ↦ hb x (List.mem_append_right l₁ hx)⟩
    ∃ hadd : ∃ u, qListSum A l₁ h₁ ≤ u ∧ qListSum A l₂ h₂ ≤ u,
      qListSum A (l₁ ++ l₂) h = qAdd A (qListSum A l₁ h₁) (qListSum A l₂ h₂) hadd := by
  obtain ⟨b, hb⟩ := h
  have h₁ : ∃ c, ∀ x ∈ l₁, x ≤ c := ⟨b, fun x hx ↦ hb x (List.mem_append_left l₂ hx)⟩
  have h₂ : ∃ c, ∀ x ∈ l₂, x ≤ c := ⟨b, fun x hx ↦ hb x (List.mem_append_right l₁ hx)⟩
  have hadd : ∃ u, qListSum A l₁ h₁ ≤ u ∧ qListSum A l₂ h₂ ≤ u :=
    ⟨(qIter A b (max l₁.length l₂.length)).1,
      (qListSum_le_qIter A b l₁ (fun x hx ↦ hb x (List.mem_append_left l₂ hx)) h₁).trans
        (qIter_mono A b (le_max_left _ _)),
      (qListSum_le_qIter A b l₂ (fun x hx ↦ hb x (List.mem_append_right l₁ hx)) h₂).trans
        (qIter_mono A b (le_max_right _ _))⟩
  refine ⟨hadd, ?_⟩
  induction l₁ with
  | nil =>
    have hz : ∃ u, qZero A ≤ u ∧ qListSum A l₂ h₂ ≤ u :=
      ⟨qListSum A l₂ h₂, qZero_le A _, le_rfl⟩
    calc qListSum A ([] ++ l₂) ⟨b, hb⟩
        = qListSum A l₂ h₂ := qListSum_congr A (List.nil_append l₂) _ h₂
      _ = qAdd A (qZero A) (qListSum A l₂ h₂) hz := (qAdd_zero_left A _ hz).symm
      _ = qAdd A (qListSum A [] h₁) (qListSum A l₂ h₂) hadd :=
          qAdd_congr A (qListSum_nil A h₁).symm rfl hz hadd
  | cons x xs ih =>
    have hb_xs : ∀ y ∈ xs ++ l₂, y ≤ b := fun y hy ↦ hb y (List.mem_cons_of_mem x hy)
    obtain ⟨hxs2, hbx2, hcons1⟩ := qListSum_cons A x (xs ++ l₂) ⟨b, hb⟩
    obtain ⟨hxs, hbx, hcons2⟩ := qListSum_cons A x xs h₁
    have hadd_xs : ∃ u, qListSum A xs hxs ≤ u ∧ qListSum A l₂ h₂ ≤ u :=
      ⟨(qIter A b (max xs.length l₂.length)).1,
        (qListSum_le_qIter A b xs (fun y hy ↦ hb_xs y (List.mem_append_left l₂ hy)) hxs).trans
          (qIter_mono A b (le_max_left _ _)),
        (qListSum_le_qIter A b l₂ (fun y hy ↦ hb_xs y (List.mem_append_right xs hy)) h₂).trans
          (qIter_mono A b (le_max_right _ _))⟩
    have hih := ih hb_xs hxs hadd_xs
    let N := (xs.length + 1) + l₂.length
    have hbound1 : ∃ u, qAdd A x (qListSum A xs hxs) hbx ≤ u ∧ qListSum A l₂ h₂ ≤ u := by
      rw [← hcons2]
      exact ⟨(qIter A b N).1,
        (qListSum_le_qIter A b (x :: xs) (fun y hy ↦ hb y (List.mem_append_left l₂ hy)) h₁).trans
          (qIter_mono A b (by simp [N])),
        (qListSum_le_qIter A b l₂ (fun y hy ↦ hb y (List.mem_append_right (x :: xs) hy)) h₂).trans
          (qIter_mono A b (by simp [N]))⟩
    have hbx2' : ∃ u, x ≤ u ∧ qAdd A (qListSum A xs hxs) (qListSum A l₂ h₂) hadd_xs ≤ u :=
      hih ▸ hbx2
    calc qListSum A ((x :: xs) ++ l₂) ⟨b, hb⟩
        = qListSum A (x :: (xs ++ l₂)) ⟨b, hb⟩ := qListSum_congr A List.cons_append _ _
      _ = qAdd A x (qListSum A (xs ++ l₂) hxs2) hbx2 := hcons1
      _ = qAdd A x (qAdd A (qListSum A xs hxs) (qListSum A l₂ h₂) hadd_xs) hbx2' :=
          qAdd_congr A rfl hih hbx2 hbx2'
      _ = qAdd A (qAdd A x (qListSum A xs hxs) hbx) (qListSum A l₂ h₂) hbound1 :=
          (qAdd_assoc A x (qListSum A xs hxs) (qListSum A l₂ h₂) hbx hbound1 hadd_xs hbx2').symm
      _ = qAdd A (qListSum A (x :: xs) h₁) (qListSum A l₂ h₂) hadd :=
          qAdd_congr A hcons2.symm rfl hbound1 hadd

private theorem qListSum_perm (A : ConsistentQuasiCone Q) {l₁ l₂ : List Q} (hp : l₁.Perm l₂)
    (h₁ : ∃ b, ∀ x ∈ l₁, x ≤ b) (h₂ : ∃ b, ∀ x ∈ l₂, x ≤ b) :
    qListSum A l₁ h₁ = qListSum A l₂ h₂ := by
  induction hp with
  | nil => exact (qListSum_nil A h₁).trans (qListSum_nil A h₂).symm
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨h₁', hb₁, hc₁⟩ := qListSum_cons A x l₁ h₁
    obtain ⟨h₂', hb₂, hc₂⟩ := qListSum_cons A x l₂ h₂
    exact hc₁.trans ((qAdd_congr A rfl (ih h₁' h₂') hb₁ hb₂).trans hc₂.symm)
  | @swap x y l =>
    obtain ⟨b, hb⟩ := h₁
    have hbl : ∀ z ∈ l, z ≤ b :=
      fun z hz ↦ hb z (List.mem_cons_of_mem y (List.mem_cons_of_mem x hz))
    have hxb : x ≤ b := hb x (List.mem_cons_of_mem y List.mem_cons_self)
    have hyb : y ≤ b := hb y List.mem_cons_self
    obtain ⟨hxl, hb_y_xl, hc1⟩ := qListSum_cons A y (x :: l) ⟨b, hb⟩
    obtain ⟨hl, hb_x_l, hc2⟩ := qListSum_cons A x l hxl
    obtain ⟨hyl, hb_x_yl, hc3⟩ := qListSum_cons A x (y :: l) h₂
    obtain ⟨hl', hb_y_l, hc4⟩ := qListSum_cons A y l hyl
    have hxy : ∃ u, y ≤ u ∧ x ≤ u := ⟨b, hyb, hxb⟩
    have hyx : ∃ u, x ≤ u ∧ y ≤ u := ⟨b, hxb, hyb⟩
    have hsum_le : qAdd A y x hxy ≤ (qIter A b 2).1 := by
      have h1 : qAdd A y x hxy ≤ qAdd A b b ⟨b, le_rfl, le_rfl⟩ :=
        qAdd_mono A hyb hxb hxy ⟨b, le_rfl, le_rfl⟩
      have h2 : qAdd A b b ⟨b, le_rfl, le_rfl⟩ = (qIter A b 2).1 :=
        qAdd_congr A (qAdd_zero_left A b (qIter_bound A b 0)).symm rfl
          ⟨b, le_rfl, le_rfl⟩ (qIter_bound A b 1)
      exact h1.trans (le_of_eq h2)
    have hN : ∃ u, qAdd A y x hxy ≤ u ∧ qListSum A l hl ≤ u :=
      ⟨(qIter A b (max 2 l.length)).1,
        hsum_le.trans (qIter_mono A b (le_max_left _ _)),
        (qListSum_le_qIter A b l hbl hl).trans (qIter_mono A b (le_max_right _ _))⟩
    have hN' : ∃ u, qAdd A x y hyx ≤ u ∧ qListSum A l hl ≤ u := by
      rw [qAdd_comm A x y hyx]; exact hN
    have hb_y_xl' : ∃ u, y ≤ u ∧ qAdd A x (qListSum A l hl) hb_x_l ≤ u := hc2 ▸ hb_y_xl
    have hb_x_yl' : ∃ u, x ≤ u ∧ qAdd A y (qListSum A l hl) hb_y_l ≤ u := hc4 ▸ hb_x_yl
    calc qListSum A (y :: x :: l) ⟨b, hb⟩
        = qAdd A y (qListSum A (x :: l) hxl) hb_y_xl := hc1
      _ = qAdd A y (qAdd A x (qListSum A l hl) hb_x_l) hb_y_xl' :=
          qAdd_congr A rfl hc2 hb_y_xl hb_y_xl'
      _ = qAdd A (qAdd A y x hxy) (qListSum A l hl) hN :=
          (qAdd_assoc A y x (qListSum A l hl) hxy hN hb_x_l hb_y_xl').symm
      _ = qAdd A (qAdd A x y hyx) (qListSum A l hl) hN' :=
          qAdd_congr A (qAdd_comm A y x hxy) rfl hN hN'
      _ = qAdd A x (qAdd A y (qListSum A l hl) hb_y_l) hb_x_yl' :=
          qAdd_assoc A x y (qListSum A l hl) hyx hN' hb_y_l hb_x_yl'
      _ = qAdd A x (qListSum A (y :: l) hyl) hb_x_yl :=
          qAdd_congr A rfl hc4.symm hb_x_yl' hb_x_yl
      _ = qListSum A (x :: y :: l) h₂ := hc3.symm
  | @trans l₁ l₂ l₃ p₁ p₂ ih₁ ih₂ =>
    have hm : ∃ b, ∀ x ∈ l₂, x ≤ b := by
      rcases h₁ with ⟨b, hb⟩; exact ⟨b, fun x hx ↦ hb x (p₁.symm.subset hx)⟩
    exact (ih₁ h₁ hm).trans (ih₂ hm h₂)

/-- Consistent multiset sum `∑_{x ∈ m} x` in a consistent dcpo quasi-cone `A`. -/
noncomputable def qMultisetSum (A : ConsistentQuasiCone Q) (m : Multiset Q)
    (hm : ∃ b : Q, ∀ x ∈ m, x ≤ b) : Q :=
  Quot.hrecOn (motive := fun m : Multiset Q ↦ (∃ b : Q, ∀ x ∈ m, x ≤ b) → Q) m
    (fun l hl ↦ qListSum A l (by simpa using hl))
    (fun l₁ l₂ hp ↦
      Function.hfunext
        (congrArg (fun m : Multiset Q ↦ ∃ b : Q, ∀ x ∈ m, x ≤ b) (Quot.sound hp))
        fun h₁ h₂ _ ↦ heq_of_eq (qListSum_perm A hp (by simpa using h₁) (by simpa using h₂)))
    hm

/-- `qMultisetSum` depends only on the multiset value, not on the upper-bound proof. -/
theorem qMultisetSum_congr (A : ConsistentQuasiCone Q) {m₁ m₂ : Multiset Q} (hm : m₁ = m₂)
    (h₁ : ∃ b, ∀ x ∈ m₁, x ≤ b) (h₂ : ∃ b, ∀ x ∈ m₂, x ≤ b) :
    qMultisetSum A m₁ h₁ = qMultisetSum A m₂ h₂ := by
  subst hm; rfl

private theorem qMultisetSum_coe (A : ConsistentQuasiCone Q) (l : List Q)
    (hl : ∃ b, ∀ x ∈ (l : Multiset Q), x ≤ b) :
    qMultisetSum A (l : Multiset Q) hl = qListSum A l (by simpa using hl) :=
  rfl

/-- Empty multiset sum is `0`. -/
theorem qMultisetSum_zero (A : ConsistentQuasiCone Q)
    (h : ∃ b, ∀ x ∈ (0 : Multiset Q), x ≤ b) : qMultisetSum A 0 h = qZero A :=
  (qMultisetSum_coe A [] h).trans (qListSum_nil A _)

/-- Singleton multiset sum is the element itself. -/
theorem qMultisetSum_singleton (A : ConsistentQuasiCone Q) (x : Q)
    (h : ∃ b, ∀ y ∈ ({x} : Multiset Q), y ≤ b) : qMultisetSum A {x} h = x := by
  refine (qMultisetSum_coe A [x] h).trans ?_
  obtain ⟨_, hb, hc⟩ := qListSum_cons A x [] (by simpa using h)
  have hz : ∃ u, x ≤ u ∧ qZero A ≤ u := ⟨x, le_rfl, qZero_le A x⟩
  exact hc.trans ((qAdd_congr A rfl (qListSum_nil A _) hb hz).trans (qAdd_zero_right A x hz))

/-- Additivity of `qMultisetSum` on bounded sums `m₁ + m₂`. -/
theorem qMultisetSum_add (A : ConsistentQuasiCone Q) (m₁ m₂ : Multiset Q)
    (h : ∃ b, ∀ x ∈ m₁ + m₂, x ≤ b) :
    let h₁ : ∃ b, ∀ x ∈ m₁, x ≤ b := by
      rcases h with ⟨b, hb⟩; exact ⟨b, fun x hx ↦ hb x (Multiset.mem_add.mpr (Or.inl hx))⟩
    let h₂ : ∃ b, ∀ x ∈ m₂, x ≤ b := by
      rcases h with ⟨b, hb⟩; exact ⟨b, fun x hx ↦ hb x (Multiset.mem_add.mpr (Or.inr hx))⟩
    ∃ hadd : ∃ u, qMultisetSum A m₁ h₁ ≤ u ∧ qMultisetSum A m₂ h₂ ≤ u,
      qMultisetSum A (m₁ + m₂) h = qAdd A (qMultisetSum A m₁ h₁) (qMultisetSum A m₂ h₂) hadd := by
  induction m₁ using Quotient.inductionOn with
  | h l₁ =>
    induction m₂ using Quotient.inductionOn with
    | h l₂ =>
      have h₁ : ∃ b, ∀ x ∈ (l₁ : Multiset Q), x ≤ b := by
        rcases h with ⟨b, hb⟩; exact ⟨b, fun x hx ↦ hb x (Multiset.mem_add.mpr (Or.inl hx))⟩
      have h₂ : ∃ b, ∀ x ∈ (l₂ : Multiset Q), x ≤ b := by
        rcases h with ⟨b, hb⟩; exact ⟨b, fun x hx ↦ hb x (Multiset.mem_add.mpr (Or.inr hx))⟩
      obtain ⟨hadd, heq⟩ := qListSum_append A l₁ l₂ (by simpa using h)
      have hc1 := qMultisetSum_coe A l₁ h₁
      have hc2 := qMultisetSum_coe A l₂ h₂
      have hadd' : ∃ u, qMultisetSum A (l₁ : Multiset Q) h₁ ≤ u ∧
          qMultisetSum A (l₂ : Multiset Q) h₂ ≤ u := by
        rw [hc1, hc2]; exact hadd
      refine ⟨hadd', ?_⟩
      calc qMultisetSum A ((l₁ : Multiset Q) + (l₂ : Multiset Q)) h
          = qMultisetSum A ((l₁ ++ l₂ : List Q) : Multiset Q) (by simpa using h) :=
            qMultisetSum_congr A (Multiset.coe_add l₁ l₂).symm _ _
        _ = qListSum A (l₁ ++ l₂) (by simpa using h) := qMultisetSum_coe A (l₁ ++ l₂) _
        _ = qAdd A (qListSum A l₁ _) (qListSum A l₂ _) hadd := heq
        _ = qAdd A (qMultisetSum A (l₁ : Multiset Q) h₁)
              (qMultisetSum A (l₂ : Multiset Q) h₂) hadd' :=
            qAdd_congr A hc1.symm hc2.symm hadd hadd'

/-- Scalar multiplication distributes over `qMultisetSum` (via law (7)). -/
theorem qSMul_qMultisetSum (A : ConsistentQuasiCone Q) (r : ENNReal) (m : Multiset Q)
    (hm : ∃ b, ∀ x ∈ m, x ≤ b)
    (hm' : ∃ b, ∀ x ∈ m.map (qSMul A r), x ≤ b) :
    qSMul A r (qMultisetSum A m hm) = qMultisetSum A (m.map (qSMul A r)) hm' := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [qMultisetSum_zero, qSMul_zero_right]
    exact ((qMultisetSum_congr A (Multiset.map_zero _) hm' ⟨qZero A, by simp⟩).trans
      (qMultisetSum_zero A _)).symm
  | @cons x xs ih =>
    have hxs : ∃ b, ∀ y ∈ xs, y ≤ b := by
      rcases hm with ⟨b, hb⟩; exact ⟨b, fun y hy ↦ hb y (Multiset.mem_cons_of_mem hy)⟩
    have hxs' : ∃ b, ∀ y ∈ xs.map (qSMul A r), y ≤ b := by
      rcases hm' with ⟨b, hb⟩
      exact ⟨b, fun y hy ↦ hb y (by rw [Multiset.map_cons]; exact Multiset.mem_cons_of_mem hy)⟩
    have hsum1 : ∃ b, ∀ y ∈ ({x} + xs : Multiset Q), y ≤ b := by simpa using hm
    obtain ⟨hadd1, heq1⟩ := qMultisetSum_add A {x} xs hsum1
    have hsum2 : ∃ b, ∀ y ∈ ({qSMul A r x} + xs.map (qSMul A r) : Multiset Q), y ≤ b := by
      simpa [Multiset.map_cons, Multiset.singleton_add] using hm'
    obtain ⟨hadd2, heq2⟩ := qMultisetSum_add A {qSMul A r x} (xs.map (qSMul A r)) hsum2
    calc qSMul A r (qMultisetSum A (x ::ₘ xs) hm)
        = qSMul A r (qMultisetSum A ({x} + xs) hsum1) :=
          congrArg (qSMul A r) (qMultisetSum_congr A (Multiset.singleton_add x xs).symm hm hsum1)
      _ = qSMul A r (qAdd A (qMultisetSum A {x} _) (qMultisetSum A xs hxs) hadd1) :=
          congrArg (qSMul A r) heq1
      _ = qAdd A (qSMul A r (qMultisetSum A {x} _)) (qSMul A r (qMultisetSum A xs hxs)) _ :=
          qSMul_add A r _ _ hadd1
      _ = qAdd A (qMultisetSum A {qSMul A r x} _)
            (qMultisetSum A (xs.map (qSMul A r)) hxs') hadd2 :=
          qAdd_congr A (by rw [qMultisetSum_singleton, qMultisetSum_singleton])
            (ih hxs hxs') _ hadd2
      _ = qMultisetSum A ({qSMul A r x} + xs.map (qSMul A r)) hsum2 := heq2.symm
      _ = qMultisetSum A ((x ::ₘ xs).map (qSMul A r)) hm' :=
          qMultisetSum_congr A (by simp [Multiset.map_cons, Multiset.singleton_add]) hsum2 hm'

/-- Monotonicity of `qMultisetSum` under submultiset elementwise `≤` matching. -/
theorem qMultisetSum_mono_of_rel_le (A : ConsistentQuasiCone Q) {m₁ m₂ : Multiset Q}
    (h₁ : ∃ b, ∀ x ∈ m₁, x ≤ b) (h₂ : ∃ b, ∀ x ∈ m₂, x ≤ b)
    (hrel : ∃ s ≤ m₂, Multiset.Rel (· ≤ ·) m₁ s) :
    qMultisetSum A m₁ h₁ ≤ qMultisetSum A m₂ h₂ := by
  obtain ⟨s, hs, hr⟩ := hrel
  have hs_b : ∃ b, ∀ x ∈ s, x ≤ b := by
    rcases h₂ with ⟨b, hb⟩; exact ⟨b, fun x hx ↦ hb x (Multiset.mem_of_le hs hx)⟩
  have h1s : qMultisetSum A m₁ h₁ ≤ qMultisetSum A s hs_b := by
    clear hs h₂
    induction hr with
    | zero => exact (qMultisetSum_zero A h₁).trans_le (qMultisetSum_zero A hs_b).symm.le
    | @cons a b as bs hab _ ih =>
      have has : ∃ c, ∀ x ∈ as, x ≤ c := by
        rcases h₁ with ⟨c, hc⟩; exact ⟨c, fun x hx ↦ hc x (Multiset.mem_cons_of_mem hx)⟩
      have hbs : ∃ c, ∀ x ∈ bs, x ≤ c := by
        rcases hs_b with ⟨c, hc⟩; exact ⟨c, fun x hx ↦ hc x (Multiset.mem_cons_of_mem hx)⟩
      obtain ⟨hadd₁, heq₁⟩ := qMultisetSum_add A {a} as (by simpa using h₁)
      obtain ⟨hadd₂, heq₂⟩ := qMultisetSum_add A {b} bs (by simpa using hs_b)
      calc qMultisetSum A (a ::ₘ as) h₁
          = qMultisetSum A ({a} + as) (by simpa using h₁) :=
            qMultisetSum_congr A (Multiset.singleton_add a as).symm _ _
        _ = qAdd A (qMultisetSum A {a} _) (qMultisetSum A as has) hadd₁ := heq₁
        _ ≤ qAdd A (qMultisetSum A {b} _) (qMultisetSum A bs hbs) hadd₂ := by
            refine qAdd_mono A ?_ (ih has hbs) hadd₁ hadd₂
            rw [qMultisetSum_singleton, qMultisetSum_singleton]; exact hab
        _ = qMultisetSum A ({b} + bs) (by simpa using hs_b) := heq₂.symm
        _ = qMultisetSum A (b ::ₘ bs) hs_b :=
            qMultisetSum_congr A (Multiset.singleton_add b bs) _ _
  have hs2 : qMultisetSum A s hs_b ≤ qMultisetSum A m₂ h₂ := by
    obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.mp hs
    obtain ⟨hadd, heq⟩ := qMultisetSum_add A s t h₂
    rw [heq]
    exact le_qAdd_left A _ _ hadd
  exact h1s.trans hs2

/-- Joint Scott continuity of `qAdd` on bounded pairs `(D₁, D₂)` (`main.tex:620`). -/
theorem qAdd_dSup_pair (A : ConsistentQuasiCone Q) {D₁ D₂ : Set Q}
    (h₁ne : D₁.Nonempty) (h₁dir : DirectedOn (· ≤ ·) D₁)
    (h₂ne : D₂.Nonempty) (h₂dir : DirectedOn (· ≤ ·) D₂)
    {s₁ s₂ u : Q} (hs₁ : IsLUB D₁ s₁) (hs₂ : IsLUB D₂ s₂)
    (h₁u : s₁ ≤ u) (h₂u : s₂ ≤ u) :
    IsLUB { q : Q | ∃ (a : Q) (ha : a ∈ D₁) (b : Q) (hb : b ∈ D₂),
        q = qAdd A a b ⟨u, (hs₁.1 ha).trans h₁u, (hs₂.1 hb).trans h₂u⟩ }
      (qAdd A s₁ s₂ ⟨u, h₁u, h₂u⟩) := by
  let P : Set (Fin 2 → Q) := { p | p 0 ∈ D₁ ∧ p 1 ∈ D₂ }
  let s : Fin 2 → Q := fun k ↦ if k.1 = 0 then s₁ else s₂
  have hPsub : P ⊆ upperConsistentBound.pred Q := fun p hp ↦
    ⟨u, (hs₁.1 hp.1).trans h₁u, (hs₂.1 hp.2).trans h₂u⟩
  have hPne : P.Nonempty := by
    obtain ⟨a, ha⟩ := h₁ne; obtain ⟨b, hb⟩ := h₂ne
    exact ⟨fun k ↦ if k.1 = 0 then a else b, ha, hb⟩
  have hPdir : DirectedOn (· ≤ ·) P := by
    intro p hp q hq
    obtain ⟨a, ha, ha₁, ha₂⟩ := h₁dir (p 0) hp.1 (q 0) hq.1
    obtain ⟨b, hb, hb₁, hb₂⟩ := h₂dir (p 1) hp.2 (q 1) hq.2
    refine ⟨fun k ↦ if k.1 = 0 then a else b, ⟨ha, hb⟩, ?_, ?_⟩
    · intro k; fin_cases k <;> assumption
    · intro k; fin_cases k <;> assumption
  have hPlub : IsLUB P s := isLUB_pi.mpr fun k ↦ by
    fin_cases k
    · change IsLUB ((fun f : Fin 2 → Q ↦ f 0) '' P) s₁
      have heq : (fun f : Fin 2 → Q ↦ f 0) '' P = D₁ := by
        ext a; constructor
        · rintro ⟨p, hp, rfl⟩; exact hp.1
        · intro ha; obtain ⟨b, hb⟩ := h₂ne
          exact ⟨fun k ↦ if k.1 = 0 then a else b, ⟨ha, hb⟩, rfl⟩
      rwa [heq]
    · change IsLUB ((fun f : Fin 2 → Q ↦ f 1) '' P) s₂
      have heq : (fun f : Fin 2 → Q ↦ f 1) '' P = D₂ := by
        ext b; constructor
        · rintro ⟨p, hp, rfl⟩; exact hp.2
        · intro hb; obtain ⟨a, ha⟩ := h₁ne
          exact ⟨fun k ↦ if k.1 = 0 then a else b, ⟨ha, hb⟩, rfl⟩
      rwa [heq]
  have hsc := A.op0_scott ConeOp0.add hPsub hPne hPdir ⟨u, h₁u, h₂u⟩ hPlub
  have hset : { q : Q | ∃ (a : Q) (ha : a ∈ D₁) (b : Q) (hb : b ∈ D₂),
      q = qAdd A a b ⟨u, (hs₁.1 ha).trans h₁u, (hs₂.1 hb).trans h₂u⟩ } =
      { q : Q | ∃ (x : Fin 2 → Q) (hx : x ∈ P), A.op0 ConeOp0.add x (hPsub hx) = q } := by
    ext q
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨fun k ↦ if k.1 = 0 then a else b, ⟨ha, hb⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p 0, hp.1, p 1, hp.2, ?_⟩
      have hpeq : p = (fun k : Fin 2 ↦ if k.1 = 0 then p 0 else p 1) := by
        ext k; fin_cases k <;> rfl
      unfold qAdd
      congr 1
  rw [hset]
  exact hsc

end ConsistentQuasiConeAlgebra

end Papers.arxiv_2503_06036
