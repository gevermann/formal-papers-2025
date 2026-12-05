module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Palazzo, Luca Roversi, "Towards a
   Characterization of Two-way Bijections in a Reversible Computational Model",
   arXiv:2506.03382, https://arxiv.org/abs/2506.03382. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03382.CompilerDefs

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Data.Fintype.Card

/-!
# `ForNo` is `FPTIME`-Complete

This module formalizes Section 3 (`Riscrittura_completezza_PTIME.tex`) of Matteo Palazzo and Luca
Roversi, *"Towards a Characterization of Two-way Bijections in a Reversible Computational Model"*
(`arXiv:2506.03382`), constructing the compiler $\llbracket M_p \rrbracket$ from polynomial-time
single-tape semi-infinite Turing machines into `ForNo` and proving its single-step and multi-step
simulation invariants, soundness, and `FPTIME`-completeness.

## Main definitions

- `Papers.arxiv_2506_03382.powTerm`, `polynomialTerm`, `emptyTerm`, `toTerm`,
  `transitionLeftTerm`, `transitionRightTerm`, `simulateTerm`, `removeTrailingBlanksTerm`,
  `compileTM`: the macros `POW^n`, `POLYNOMIAL_p`, `EMPTY`, `TO`, `TRANSITION_L`, `TRANSITION_R`,
  `SIMULATE`, `REMOVE-BLANKS`, and the full compiler $\llbracket M_p \rrbracket$.

## Main results

- `Papers.arxiv_2506_03382.compileTM_isForNo`: $\llbracket M_p \rrbracket \in \mathsf{ForNo}$.
- `Papers.arxiv_2506_03382.theorem_1_simulate_step`,
  `Papers.arxiv_2506_03382.theorem_1_simulate_iter`: Theorem 1 (`theorem:simulate-base`, parts 1
  and 2, `Riscrittura_completezza_PTIME.tex:96-102`).
- `Papers.arxiv_2506_03382.theorem_2_soundness_simulation`: Theorem 2
  (`theorem:soundness-simulation`, `Riscrittura_completezza_PTIME.tex:117-121`).
- `Papers.arxiv_2506_03382.corollary_1_fptime_completeness`: Corollary 1
  (`theorem:completenessPTM short`, `Riscrittura_completezza_PTIME.tex:125-127`).
-/

public section

open Function Polynomial

namespace Papers.arxiv_2506_03382

attribute [local instance] TuringMachine.qFintype TuringMachine.qDecEq
attribute [local instance] TuringMachine.gFintype TuringMachine.gDecEq

private theorem eval_push_sound (n x : ℕ) (φ : Store ℕ) :
    eval (.push n x) (φ, 0) = (Function.update φ x (n :: φ x), 0) := by
  simp

/-! ## 1. Compiler Macros `POW^k`, `POLYNOMIAL_p`, `EMPTY`, `TO`, `TRANSITION_d`, `SIMULATE`
  (`Riscrittura_completezza_PTIME.tex:34-95`) -/

/-- Nested loop `FOR rgt { ... FOR rgt { PUSH[1] p } ... }` of depth `k`. -/
@[expose]
def nestedForRgt : ℕ → RawTerm ℕ
  | 0 => .push 1 regP
  | k + 1 => .forLoop regRgt (.single (nestedForRgt k))

/-- Macro `POW^k` (`Riscrittura_completezza_PTIME.tex:55-56`), incrementing `|p|` by `|rgt|^k`. -/
@[expose]
def powTerm : ℕ → RawTerm ℕ
  | 0 => .push 1 regP
  | k + 1 => .normal [regRgt] (nestedForRgt (k + 1))

private theorem nestedForRgt_isSafe : (k : ℕ) → (nestedForRgt k).IsSafe
  | 0 => trivial
  | k + 1 => nestedForRgt_isSafe k

private theorem nestedForRgt_not_writes {y : ℕ} (hy : y ≠ regP) :
    (k : ℕ) → ¬ (nestedForRgt k).writes y
  | 0 => Ne.symm hy
  | k + 1 => nestedForRgt_not_writes hy k

private theorem nestedForRgt_provisoReadOnlyLead : (k : ℕ) → (nestedForRgt k).ProvisoReadOnlyLead
  | 0 => trivial
  | k + 1 => ⟨nestedForRgt_not_writes (by decide) k, nestedForRgt_provisoReadOnlyLead k⟩

private theorem nestedForRgt_leadsOnlyIn : (k : ℕ) → (nestedForRgt k).LeadsOnlyIn [regRgt]
  | 0 => trivial
  | k + 1 => ⟨by simp, nestedForRgt_leadsOnlyIn k⟩

theorem powTerm_isForNo (k : ℕ) : (powTerm k).IsForNo := by
  cases k with
  | zero => exact .push 1 regP
  | succ k =>
    refine RawTerm.IsForNo.normal (by simp) (nestedForRgt_isSafe (k + 1))
      (nestedForRgt_provisoReadOnlyLead (k + 1)) ⟨?_, nestedForRgt_leadsOnlyIn (k + 1)⟩
    intro y hy
    simp only [List.mem_singleton] at hy
    subst hy
    exact nestedForRgt_not_writes (by decide) (k + 1)

theorem powTerm_not_writes {y : ℕ} (hy : y ≠ regP) (k : ℕ) : ¬ (powTerm k).writes y := by
  cases k with
  | zero => exact Ne.symm hy
  | succ k => exact nestedForRgt_not_writes hy (k + 1)

private theorem eval_nestedForRgt (k : ℕ) (φ : Store ℕ) :
    eval (nestedForRgt k) (φ, 0) =
      (Function.update φ regP
        (List.replicate ((φ regRgt).length ^ k) 1 ++ φ regP), 0) := by
  induction k generalizing φ with
  | zero => simp [nestedForRgt]
  | succ k ih =>
    rw [nestedForRgt, eval_forLoop]
    have hloop : ∀ (s : Stack) (ψ : Store ℕ), ψ regRgt = φ regRgt →
        evalLoop (.single (nestedForRgt k)) s (ψ, 0) =
          (Function.update ψ regP
            (List.replicate (s.length * (φ regRgt).length ^ k) 1 ++ ψ regP), 0) := by
      intro s
      induction s with
      | nil =>
        intro ψ _
        simp only [evalLoop_nil, List.length_nil, zero_mul, List.replicate_zero, List.nil_append]
        congr 1
        funext z
        by_cases hz : z = regP
        · subst hz; simp
        · simp [Function.update_of_ne hz]
      | cons i tl ihs =>
        intro ψ hψ
        rw [evalLoop_cons, BodyList.select_single, ih ψ, hψ]
        have hψ' : (Function.update ψ regP
            (List.replicate ((φ regRgt).length ^ k) 1 ++ ψ regP)) regRgt = φ regRgt := by
          rw [Function.update_of_ne (by decide : regRgt ≠ regP), hψ]
        rw [ihs _ hψ']
        congr 1
        funext z
        by_cases hz : z = regP
        · subst hz
          simp only [Function.update_self, List.length_cons, Nat.succ_mul]
          rw [← List.append_assoc, List.replicate_append_replicate, add_comm]
        · simp [Function.update_of_ne hz]
    simpa [pow_succ'] using hloop (φ regRgt) φ rfl

private theorem eval_powTerm (k : ℕ) (φ : Store ℕ) :
    eval (powTerm k) (φ, 0) =
      (Function.update φ regP
        (List.replicate ((φ regRgt).length ^ k) 1 ++ φ regP), 0) := by
  cases k with
  | zero => simp [powTerm]
  | succ k =>
    rw [powTerm, eval_normal]
    exact eval_nestedForRgt (k + 1) φ

private def repPowTerm : ℕ → ℕ → RawTerm ℕ
  | 0, _ => .skip
  | c + 1, k => .seq (repPowTerm c k) (powTerm k)

private theorem repPowTerm_isForNo (c k : ℕ) : (repPowTerm c k).IsForNo := by
  induction c with
  | zero => exact .skip
  | succ c ih => exact ih.seq (powTerm_isForNo k)

private theorem repPowTerm_not_writes {y : ℕ} (hy : y ≠ regP) (c k : ℕ) :
    ¬ (repPowTerm c k).writes y := by
  induction c with
  | zero => exact id
  | succ c ih => exact not_or.mpr ⟨ih, powTerm_not_writes hy k⟩

private theorem eval_repPowTerm (c k : ℕ) (φ : Store ℕ) :
    eval (repPowTerm c k) (φ, 0) =
      (Function.update φ regP
        (List.replicate (c * (φ regRgt).length ^ k) 1 ++ φ regP), 0) := by
  induction c with
  | zero =>
    simp only [repPowTerm, eval_skip, zero_mul, List.replicate_zero, List.nil_append]
    congr 1
    funext z
    by_cases hz : z = regP
    · subst hz; simp
    · simp [Function.update_of_ne hz]
  | succ c ih =>
    rw [repPowTerm, eval_seq, ih, eval_powTerm]
    have hrgt : (Function.update φ regP
        (List.replicate (c * (φ regRgt).length ^ k) 1 ++ φ regP)) regRgt = φ regRgt := by
      simp
    rw [hrgt]
    congr 1
    funext z
    by_cases hz : z = regP
    · subst hz
      simp only [Function.update_self, Nat.succ_mul]
      rw [← List.append_assoc, List.replicate_append_replicate, add_comm]
    · simp [Function.update_of_ne hz]

private def polyPrefixTerm (p : Polynomial ℕ) : ℕ → RawTerm ℕ
  | 0 => .skip
  | m + 1 => .seq (polyPrefixTerm p m) (repPowTerm (p.coeff m) m)

/-- Macro `POLYNOMIAL_p` (`Riscrittura_completezza_PTIME.tex:53-58`), pushing `p.eval |rgt|` copies
of `1` onto `regP`. -/
def polynomialTerm (p : Polynomial ℕ) : RawTerm ℕ :=
  polyPrefixTerm p (p.natDegree + 1)

theorem polynomialTerm_isForNo (p : Polynomial ℕ) : (polynomialTerm p).IsForNo := by
  unfold polynomialTerm
  generalize p.natDegree + 1 = m
  induction m with
  | zero => exact .skip
  | succ m ih => exact ih.seq (repPowTerm_isForNo (p.coeff m) m)

theorem polynomialTerm_not_writes {y : ℕ} (hy : y ≠ regP) (p : Polynomial ℕ) :
    ¬ (polynomialTerm p).writes y := by
  unfold polynomialTerm
  generalize p.natDegree + 1 = m
  induction m with
  | zero => exact id
  | succ m ih => exact not_or.mpr ⟨ih, repPowTerm_not_writes hy (p.coeff m) m⟩

theorem eval_polynomialTerm (p : Polynomial ℕ) (φ : Store ℕ) :
    eval (polynomialTerm p) (φ, 0) =
      (Function.update φ regP
        (List.replicate (p.eval (φ regRgt).length) 1 ++ φ regP), 0) := by
  suffices ∀ m : ℕ, eval (polyPrefixTerm p m) (φ, 0) =
      (Function.update φ regP
        (List.replicate (∑ i ∈ Finset.range m, p.coeff i * (φ regRgt).length ^ i) 1 ++
          φ regP), 0) by
    simpa [polynomialTerm, eval_eq_sum_range] using this (p.natDegree + 1)
  intro m
  induction m with
  | zero =>
    simp only [polyPrefixTerm, eval_skip, Finset.range_zero, Finset.sum_empty, List.replicate_zero,
      List.nil_append]
    congr 1
    funext z
    by_cases hz : z = regP
    · subst hz; simp
    · simp [Function.update_of_ne hz]
  | succ m ih =>
    rw [polyPrefixTerm, eval_seq, ih, eval_repPowTerm]
    have hrgt : (Function.update φ regP
        (List.replicate (∑ i ∈ Finset.range m, p.coeff i * (φ regRgt).length ^ i) 1 ++
          φ regP)) regRgt = φ regRgt := by
      simp
    rw [hrgt]
    congr 1
    funext z
    by_cases hz : z = regP
    · subst hz
      simp only [Function.update_self, Finset.sum_range_succ]
      rw [← List.append_assoc, List.replicate_append_replicate, add_comm]
    · simp [Function.update_of_ne hz]

/-- Macro `EMPTY(x)` over alphabet bound `N` (`Riscrittura_completezza_PTIME.tex:94`): pushes `0`
onto `empty`, then pushes `1` onto `empty` if `x` has top `< N`. -/
@[expose]
def emptyTerm (x N : ℕ) : RawTerm ℕ :=
  .seq (.push 0 regEmpty) (ifDispatch x N (fun _ ↦ .push 1 regEmpty))

theorem emptyTerm_isSafe (x N : ℕ) : (emptyTerm x N).IsSafe :=
  ⟨trivial, ifDispatch_isSafe x N _ (fun _ _ ↦ trivial)⟩

theorem emptyTerm_not_writes {x N y : ℕ} (hy : y ≠ regEmpty) :
    ¬ (emptyTerm x N).writes y :=
  not_or.mpr ⟨Ne.symm hy, ifDispatch_not_writes x N y _ (fun _ _ ↦ Ne.symm hy)⟩

theorem emptyTerm_provisoReadOnlyLead {x : ℕ} (hx : x ≠ regEmpty) (N : ℕ) :
    (emptyTerm x N).ProvisoReadOnlyLead :=
  ⟨trivial, ifDispatch_provisoReadOnlyLead x N _ (fun _ _ ↦ hx.symm) (fun _ _ ↦ trivial)⟩

theorem emptyTerm_leadsOnlyIn (x N : ℕ) (vars : List ℕ) :
    (emptyTerm x N).LeadsOnlyIn vars :=
  ⟨trivial, ifDispatch_leadsOnlyIn x N vars _ (fun _ _ ↦ trivial)⟩

theorem eval_emptyTerm_nil {x : ℕ} (hx : x ≠ regEmpty) (N : ℕ) (φ : Store ℕ)
    (hnil : φ x = []) :
    eval (emptyTerm x N) (φ, 0) = (Function.update φ regEmpty (0 :: φ regEmpty), 0) := by
  rw [emptyTerm, eval_seq, eval_push_sound]
  refine eval_ifDispatch_of_ne x N _ _ 0 ?_
  intro i _
  simp [Function.update_of_ne hx, hnil]

theorem eval_emptyTerm_cons {x : ℕ} (hx : x ≠ regEmpty) (N : ℕ) (φ : Store ℕ)
    {a : ℕ} {tl : Stack} (ha : a < N) (hcons : φ x = a :: tl) :
    eval (emptyTerm x N) (φ, 0) = (Function.update φ regEmpty (1 :: 0 :: φ regEmpty), 0) := by
  rw [emptyTerm, eval_seq, eval_push_sound]
  rw [eval_ifDispatch_of_lt x N (fun _ ↦ .push 1 regEmpty) _ 0 ha
    (by simp [Function.update_of_ne hx, hcons]) hx.symm]
  simp

/-- Macro `TO(x, y)` over alphabet bound `N` (`Riscrittura_completezza_PTIME.tex:94`): moves the
top element `< N` of stack `x` onto stack `y` via scratch register `regTmp`. -/
@[expose]
def toTerm (x y N : ℕ) : RawTerm ℕ :=
  .seq
    (ifDispatch x N (fun i ↦ .push i regTmp))
    (ifDispatch regTmp N (fun i ↦ .seq (.pop i x) (.push i y)))

theorem toTerm_isSafe (x y N : ℕ) : (toTerm x y N).IsSafe :=
  ⟨ifDispatch_isSafe x N _ (fun _ _ ↦ trivial),
   ifDispatch_isSafe regTmp N _ (fun _ _ ↦ ⟨trivial, trivial⟩)⟩

theorem toTerm_not_writes {x y N z : ℕ} (hz1 : z ≠ regTmp) (hz2 : z ≠ x) (hz3 : z ≠ y) :
    ¬ (toTerm x y N).writes z :=
  not_or.mpr
    ⟨ifDispatch_not_writes x N z _ (fun _ _ ↦ Ne.symm hz1),
     ifDispatch_not_writes regTmp N z _ (fun _ _ ↦ not_or.mpr ⟨Ne.symm hz2, Ne.symm hz3⟩)⟩

theorem toTerm_provisoReadOnlyLead {x y : ℕ} (hx : x ≠ regTmp) (hy : y ≠ regTmp) (N : ℕ) :
    (toTerm x y N).ProvisoReadOnlyLead :=
  ⟨ifDispatch_provisoReadOnlyLead x N _ (fun _ _ ↦ hx.symm) (fun _ _ ↦ trivial),
   ifDispatch_provisoReadOnlyLead regTmp N _
     (fun _ _ ↦ not_or.mpr ⟨hx, hy⟩) (fun _ _ ↦ ⟨trivial, trivial⟩)⟩

theorem toTerm_leadsOnlyIn (x y N : ℕ) (vars : List ℕ) :
    (toTerm x y N).LeadsOnlyIn vars :=
  ⟨ifDispatch_leadsOnlyIn x N vars _ (fun _ _ ↦ trivial),
   ifDispatch_leadsOnlyIn regTmp N vars _ (fun _ _ ↦ ⟨trivial, trivial⟩)⟩

theorem eval_toTerm {x y : ℕ} (hxy : x ≠ y) (hx : x ≠ regTmp) (hy : y ≠ regTmp)
    (N : ℕ) (φ : Store ℕ) {a : ℕ} {tl : Stack} (ha : a < N) (hcons : φ x = a :: tl) :
    eval (toTerm x y N) (φ, 0) =
      (Function.update (Function.update (Function.update φ regTmp (a :: φ regTmp)) x tl)
        y (a :: φ y), 0) := by
  rw [toTerm, eval_seq]
  rw [eval_ifDispatch_of_lt x N (fun i ↦ .push i regTmp) φ 0 ha (by simp [hcons]) hx.symm]
  rw [eval_push_sound]
  set φ₁ := Function.update φ regTmp (a :: φ regTmp)
  rw [eval_ifDispatch_of_lt regTmp N (fun i ↦ .seq (.pop i x) (.push i y)) φ₁ 0 ha
    (by simp [φ₁]) (not_or.mpr ⟨hx, hy⟩)]
  have hφ₁x : φ₁ x = a :: tl := by simp [φ₁, Function.update_of_ne hx, hcons]
  have hφ₁y : φ₁ y = φ y := by simp [φ₁, Function.update_of_ne hy]
  rw [eval_seq, eval_pop, hφ₁x, popOp_cons_self_zero, eval_push_sound]
  simp [Function.update_of_ne hxy.symm, hφ₁y]

/-- Macro `TRANSITION_L(q', a')` (`Listing 2`, `Riscrittura_completezza_PTIME.tex:62-69`). -/
@[expose]
def transitionLeftTerm (Ng q' a' : ℕ) : RawTerm ℕ :=
  seqList
    [ .push q' regQ,
      toTerm regRgt regG Ng,
      .push a' regRgt,
      emptyTerm regLft Ng,
      .ifEq regEmpty 1 (toTerm regLft regRgt Ng) ]

/-- Macro `TRANSITION_R(q', a')` (`Listing 3`, `Riscrittura_completezza_PTIME.tex:72-79`). -/
@[expose]
def transitionRightTerm (Ng blankCode q' a' : ℕ) : RawTerm ℕ :=
  seqList
    [ .push q' regQ,
      toTerm regRgt regG Ng,
      .push a' regRgt,
      toTerm regRgt regLft Ng,
      emptyTerm regRgt Ng,
      .ifEq regEmpty 0 (.push blankCode regRgt) ]

/-- Unified `TRANSITION_d(q', a')` parameterized by direction `d : Turing.Dir`. -/
@[expose]
def transitionDirTerm (Ng blankCode : ℕ) (d : Turing.Dir) (q' a' : ℕ) : RawTerm ℕ :=
  match d with
  | .left => transitionLeftTerm Ng q' a'
  | .right => transitionRightTerm Ng blankCode q' a'

@[simp]
theorem transitionDirTerm_left (Ng blankCode q' a' : ℕ) :
    transitionDirTerm Ng blankCode .left q' a' = transitionLeftTerm Ng q' a' :=
  rfl

@[simp]
theorem transitionDirTerm_right (Ng blankCode q' a' : ℕ) :
    transitionDirTerm Ng blankCode .right q' a' = transitionRightTerm Ng blankCode q' a' :=
  rfl

/-- Evaluation of `transitionRightTerm Ng blankCode q' a'` on a sound store whose `regRgt` starts
with `a₀ :: tl` (`a₀ < Ng`, `a' < Ng`, and all elements of `tl` are `< Ng`). -/
theorem eval_transitionRightTerm (Ng blankCode q' a' : ℕ) (φ : Store ℕ) {a₀ : ℕ} {tl : Stack}
    (ha₀ : a₀ < Ng) (ha' : a' < Ng) (htl : ∀ i ∈ tl, i < Ng) (hrgt : φ regRgt = a₀ :: tl) :
    ∃ ψ : Store ℕ,
      eval (transitionRightTerm Ng blankCode q' a') (φ, 0) = (ψ, 0) ∧
      ψ regQ = q' :: φ regQ ∧
      ψ regLft = a' :: φ regLft ∧
      ψ regQStart = φ regQStart ∧
      ψ regAStart = φ regAStart ∧
      ψ regRgt = (if tl = [] then [blankCode] else tl) := by
  simp only [transitionRightTerm, seqList, eval_seq, eval_push_sound]
  set ψ₁ := Function.update φ regQ (q' :: φ regQ)
  have hψ₁rgt : ψ₁ regRgt = a₀ :: tl := by simp [ψ₁, hrgt]
  rw [eval_toTerm (by decide) (by decide) (by decide) Ng ψ₁ ha₀ hψ₁rgt, eval_push_sound]
  set ψ₁' := Function.update (Function.update (Function.update ψ₁ regTmp (a₀ :: ψ₁ regTmp))
    regRgt tl) regG (a₀ :: ψ₁ regG)
  set ψ₂ := Function.update ψ₁' regRgt (a' :: ψ₁' regRgt)
  have hψ₂rgt : ψ₂ regRgt = a' :: tl := by simp [ψ₂, ψ₁']
  rw [eval_toTerm (by decide) (by decide) (by decide) Ng ψ₂ ha' hψ₂rgt]
  set ψ₃ := Function.update (Function.update (Function.update ψ₂ regTmp (a' :: ψ₂ regTmp))
    regRgt tl) regLft (a' :: ψ₂ regLft)
  rcases tl with _ | ⟨b₀, btl⟩
  · rw [eval_emptyTerm_nil (by decide) Ng ψ₃ (by simp [ψ₃]), eval_ifEq]
    simp only [Function.update_self, List.head?_cons, ↓reduceIte, eval_push_sound]
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [ψ₃, ψ₂, ψ₁', ψ₁]
    · simp [ψ₃, ψ₂, ψ₁', ψ₁]
    · simp [ψ₃, ψ₂, ψ₁', ψ₁]
    · simp [ψ₃, ψ₂, ψ₁', ψ₁]
    · simp [ψ₃]
  · have hb₀ : b₀ < Ng := htl b₀ (.head _)
    rw [eval_emptyTerm_cons (a := b₀) (tl := btl) (by decide) Ng ψ₃ hb₀ (by simp [ψ₃]),
      eval_ifEq]
    simp only [Function.update_self, List.head?_cons, Option.some.injEq, one_ne_zero,
      ↓reduceIte]
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [ψ₃, ψ₂, ψ₁', ψ₁]
    · simp [ψ₃, ψ₂, ψ₁', ψ₁]
    · simp [ψ₃, ψ₂, ψ₁', ψ₁]
    · simp [ψ₃, ψ₂, ψ₁', ψ₁]
    · simp [ψ₃]

theorem transitionDirTerm_isSafe (Ng blankCode : ℕ) (d : Turing.Dir) (q' a' : ℕ) :
    (transitionDirTerm Ng blankCode d q' a').IsSafe := by
  cases d <;>
    simp [transitionDirTerm, transitionLeftTerm, transitionRightTerm, seqList, RawTerm.IsSafe,
      toTerm_isSafe, emptyTerm_isSafe]

theorem transitionDirTerm_not_writes {z : ℕ}
    (hz : z ≠ regQ ∧ z ≠ regRgt ∧ z ≠ regLft ∧ z ≠ regG ∧ z ≠ regEmpty ∧ z ≠ regTmp)
    (Ng blankCode : ℕ) (d : Turing.Dir) (q' a' : ℕ) :
    ¬ (transitionDirTerm Ng blankCode d q' a').writes z := by
  rcases hz with ⟨hq, hrgt, hlft, hg, hemp, htmp⟩
  cases d <;>
    simp [transitionDirTerm, transitionLeftTerm, transitionRightTerm, seqList, RawTerm.writes,
      hq.symm, hrgt.symm, toTerm_not_writes htmp hrgt hg, toTerm_not_writes htmp hlft hrgt,
      toTerm_not_writes htmp hrgt hlft, emptyTerm_not_writes hemp]

theorem transitionDirTerm_provisoReadOnlyLead (Ng blankCode : ℕ) (d : Turing.Dir)
    (q' a' : ℕ) :
    (transitionDirTerm Ng blankCode d q' a').ProvisoReadOnlyLead := by
  cases d
  · refine ⟨trivial, toTerm_provisoReadOnlyLead (by decide) (by decide) Ng,
      trivial, emptyTerm_provisoReadOnlyLead (by decide) Ng,
      toTerm_not_writes (by decide) (by decide) (by decide),
      toTerm_provisoReadOnlyLead (by decide) (by decide) Ng⟩
  · refine ⟨trivial, toTerm_provisoReadOnlyLead (by decide) (by decide) Ng,
      trivial, toTerm_provisoReadOnlyLead (by decide) (by decide) Ng,
      emptyTerm_provisoReadOnlyLead (by decide) Ng,
      by simp [RawTerm.writes], trivial⟩

theorem transitionDirTerm_leadsOnlyIn (Ng blankCode : ℕ) (d : Turing.Dir) (q' a' : ℕ)
    (vars : List ℕ) :
    (transitionDirTerm Ng blankCode d q' a').LeadsOnlyIn vars := by
  cases d <;>
    simp [transitionDirTerm, transitionLeftTerm, transitionRightTerm, seqList,
      RawTerm.LeadsOnlyIn, toTerm_leadsOnlyIn, emptyTerm_leadsOnlyIn]

/-- Inner state-branch of `SIMULATE` (`Listing 4`, lines 86–90,
`Riscrittura_completezza_PTIME.tex:86-90`). -/
@[expose]
noncomputable def simulateQBranch {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) (qi : ℕ) : RawTerm ℕ :=
  if hqi : qi < Fintype.card M.Q then
    if hq : (stateEnc M).symm ⟨qi, hqi⟩ = M.qHalt then
      .skip
    else
      ifDispatch regAStart (Fintype.card M.Γ) fun ai ↦
        if hai : ai < Fintype.card M.Γ then
          let res := M.δ ⟨(stateEnc M).symm ⟨qi, hqi⟩, hq⟩ ((gammaEnc M enc).symm ⟨ai, hai⟩)
          transitionDirTerm (Fintype.card M.Γ) (gammaEnc M enc M.blank).val
            res.2.2 (stateEnc M res.1).val (gammaEnc M enc res.2.1).val
        else
          .skip
  else
    .skip

theorem simulateQBranch_isSafe {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) (qi : ℕ) :
    (simulateQBranch M enc qi).IsSafe := by
  unfold simulateQBranch
  by_cases hqi : qi < Fintype.card M.Q
  · simp only [hqi, ↓reduceDIte]
    by_cases hq : (stateEnc M).symm ⟨qi, hqi⟩ = M.qHalt
    · simp [hq, RawTerm.IsSafe]
    · simp only [hq, ↓reduceDIte]
      refine ifDispatch_isSafe _ _ _ fun ai _ ↦ ?_
      by_cases hai : ai < Fintype.card M.Γ
      · simp only [hai, ↓reduceDIte]
        exact transitionDirTerm_isSafe _ _ _ _ _
      · simp [hai, RawTerm.IsSafe]
  · simp [hqi, RawTerm.IsSafe]

theorem simulateQBranch_not_writes {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) {z : ℕ}
    (hz : z ≠ regQ ∧ z ≠ regRgt ∧ z ≠ regLft ∧ z ≠ regG ∧ z ≠ regEmpty ∧ z ≠ regTmp)
    (qi : ℕ) :
    ¬ (simulateQBranch M enc qi).writes z := by
  unfold simulateQBranch
  by_cases hqi : qi < Fintype.card M.Q
  · simp only [hqi, ↓reduceDIte]
    by_cases hq : (stateEnc M).symm ⟨qi, hqi⟩ = M.qHalt
    · simp [hq, RawTerm.writes]
    · simp only [hq, ↓reduceDIte]
      refine ifDispatch_not_writes _ _ _ _ fun ai _ ↦ ?_
      by_cases hai : ai < Fintype.card M.Γ
      · simp only [hai, ↓reduceDIte]
        exact transitionDirTerm_not_writes hz _ _ _ _ _
      · simp [hai, RawTerm.writes]
  · simp [hqi, RawTerm.writes]

theorem simulateQBranch_provisoReadOnlyLead {Sym : Type*} [Fintype Sym]
    (M : TuringMachine Sym) (enc : Encoding Sym) (qi : ℕ) :
    (simulateQBranch M enc qi).ProvisoReadOnlyLead := by
  unfold simulateQBranch
  by_cases hqi : qi < Fintype.card M.Q
  · simp only [hqi, ↓reduceDIte]
    by_cases hq : (stateEnc M).symm ⟨qi, hqi⟩ = M.qHalt
    · simp [hq, RawTerm.ProvisoReadOnlyLead]
    · simp only [hq, ↓reduceDIte]
      refine ifDispatch_provisoReadOnlyLead _ _ _ (fun ai _ ↦ ?_) (fun ai _ ↦ ?_)
      · by_cases hai : ai < Fintype.card M.Γ
        · simp only [hai, ↓reduceDIte]
          exact transitionDirTerm_not_writes (by decide) _ _ _ _ _
        · simp [hai, RawTerm.writes]
      · by_cases hai : ai < Fintype.card M.Γ
        · simp only [hai, ↓reduceDIte]
          exact transitionDirTerm_provisoReadOnlyLead _ _ _ _ _
        · simp [hai, RawTerm.ProvisoReadOnlyLead]
  · simp [hqi, RawTerm.ProvisoReadOnlyLead]

theorem simulateQBranch_leadsOnlyIn {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) (vars : List ℕ) (qi : ℕ) :
    (simulateQBranch M enc qi).LeadsOnlyIn vars := by
  unfold simulateQBranch
  by_cases hqi : qi < Fintype.card M.Q
  · simp only [hqi, ↓reduceDIte]
    by_cases hq : (stateEnc M).symm ⟨qi, hqi⟩ = M.qHalt
    · simp [hq, RawTerm.LeadsOnlyIn]
    · simp only [hq, ↓reduceDIte]
      refine ifDispatch_leadsOnlyIn _ _ _ _ fun ai _ ↦ ?_
      by_cases hai : ai < Fintype.card M.Γ
      · simp only [hai, ↓reduceDIte]
        exact transitionDirTerm_leadsOnlyIn _ _ _ _ _ vars
      · simp [hai, RawTerm.LeadsOnlyIn]
  · simp [hqi, RawTerm.LeadsOnlyIn]

/-- Evaluation of `simulateQBranch M enc qi` when `qi` encodes a non-halting state and `regAStart`
has top symbol `ai < |Γ|`. -/
theorem eval_simulateQBranch_of_ne {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) {qi ai : ℕ} (hqi : qi < Fintype.card M.Q)
    (hq : (stateEnc M).symm ⟨qi, hqi⟩ ≠ M.qHalt) (hai : ai < Fintype.card M.Γ)
    (φ : Store ℕ) (c : ℕ) (has : (φ regAStart).head? = some ai) :
    let res := M.δ ⟨(stateEnc M).symm ⟨qi, hqi⟩, hq⟩ ((gammaEnc M enc).symm ⟨ai, hai⟩)
    eval (simulateQBranch M enc qi) (φ, c) =
      eval (transitionDirTerm (Fintype.card M.Γ) (gammaEnc M enc M.blank).val
        res.2.2 (stateEnc M res.1).val (gammaEnc M enc res.2.1).val) (φ, c) := by
  intro res
  unfold simulateQBranch
  simp only [hqi, ↓reduceDIte, hq]
  rw [eval_ifDispatch_of_lt regAStart (Fintype.card M.Γ) _ φ c hai has (by
    simp only [hai, ↓reduceDIte]
    exact transitionDirTerm_not_writes (by decide) _ _ _ _ _)]
  simp only [hai, ↓reduceDIte]
  rfl

/-- Macro `SIMULATE` (`Listing 4`, `Riscrittura_completezza_PTIME.tex:84-90`), materializing the
scanned blank on an empty `rgt` stack and latching `qStart` across all $q \in Q$ so halted
configurations remain invariant across subsequent loop iterations. -/
@[expose]
noncomputable def simulateTerm {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) : RawTerm ℕ :=
  let Nq := Fintype.card M.Q
  let Ng := Fintype.card M.Γ
  let bl := (gammaEnc M enc M.blank).val
  seqList
    [ emptyTerm regRgt Ng,
      .ifEq regEmpty 0 (.push bl regRgt),
      ifDispatch regQ Nq (fun qi ↦ .push qi regQStart),
      ifDispatch regRgt Ng (fun ai ↦ .push ai regAStart),
      ifDispatch regQStart Nq (simulateQBranch M enc) ]

theorem simulateTerm_isSafe {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) :
    (simulateTerm M enc).IsSafe := by
  simp only [simulateTerm, seqList, RawTerm.IsSafe]
  exact ⟨emptyTerm_isSafe _ _, trivial,
    ifDispatch_isSafe _ _ _ (fun _ _ ↦ trivial),
    ifDispatch_isSafe _ _ _ (fun _ _ ↦ trivial),
    ifDispatch_isSafe _ _ _ (fun qi _ ↦ simulateQBranch_isSafe M enc qi)⟩

theorem simulateTerm_provisoReadOnlyLead {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) :
    (simulateTerm M enc).ProvisoReadOnlyLead := by
  simp only [simulateTerm, seqList, RawTerm.ProvisoReadOnlyLead]
  exact ⟨emptyTerm_provisoReadOnlyLead (by decide) _,
    ⟨by simp [RawTerm.writes], trivial⟩,
    ifDispatch_provisoReadOnlyLead _ _ _ (fun _ _ ↦ by simp [RawTerm.writes]) (fun _ _ ↦ trivial),
    ifDispatch_provisoReadOnlyLead _ _ _ (fun _ _ ↦ by simp [RawTerm.writes]) (fun _ _ ↦ trivial),
    ifDispatch_provisoReadOnlyLead _ _ _
      (fun qi _ ↦ simulateQBranch_not_writes M enc (by decide) qi)
      (fun qi _ ↦ simulateQBranch_provisoReadOnlyLead M enc qi)⟩

theorem simulateTerm_leadsOnlyIn {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) (vars : List ℕ) :
    (simulateTerm M enc).LeadsOnlyIn vars := by
  simp only [simulateTerm, seqList, RawTerm.LeadsOnlyIn]
  exact ⟨emptyTerm_leadsOnlyIn _ _ vars, trivial,
    ifDispatch_leadsOnlyIn _ _ vars _ (fun _ _ ↦ trivial),
    ifDispatch_leadsOnlyIn _ _ vars _ (fun _ _ ↦ trivial),
    ifDispatch_leadsOnlyIn _ _ vars _ (fun qi _ ↦ simulateQBranch_leadsOnlyIn M enc vars qi)⟩

theorem simulateTerm_not_writes_aux {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) {z : ℕ} (hzRest : z = regP ∨ z = regG1 ∨ z = regSeen) :
    ¬ (simulateTerm M enc).writes z := by
  have hz : z ≠ regQ ∧ z ≠ regRgt ∧ z ≠ regLft ∧ z ≠ regG ∧ z ≠ regEmpty ∧ z ≠ regTmp ∧
      z ≠ regQStart ∧ z ≠ regAStart := by
    rcases hzRest with rfl | rfl | rfl <;> decide
  rcases hz with ⟨hq, hrgt, hlft, hg, hemp, htmp, hqs, has⟩
  simp only [simulateTerm, seqList, RawTerm.writes, not_or]
  exact ⟨emptyTerm_not_writes hemp, hrgt.symm,
    ifDispatch_not_writes _ _ z _ (fun _ _ ↦ hqs.symm),
    ifDispatch_not_writes _ _ z _ (fun _ _ ↦ has.symm),
    ifDispatch_not_writes _ _ z _
      (fun qi _ ↦ simulateQBranch_not_writes M enc ⟨hq, hrgt, hlft, hg, hemp, htmp⟩ qi)⟩

/-! ## 2. Proof of Theorem 1 (`theorem:simulate-base`, `Riscrittura_completezza_PTIME.tex:96-102`)
-/

private theorem ensure_rgt_nonempty {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) (φ : Store ℕ) (c : TMCfg M) (k : ℕ)
    (hrgt : φ regRgt = encodeTape M enc c.v ++ List.replicate k (gammaEnc M enc M.blank).val) :
    ∃ (φ₁ : Store ℕ) (k₁ : ℕ),
      eval (.seq (emptyTerm regRgt (Fintype.card M.Γ))
        (.ifEq regEmpty 0 (.push (gammaEnc M enc M.blank).val regRgt))) (φ, 0) = (φ₁, 0) ∧
      φ₁ regLft = φ regLft ∧
      φ₁ regQ = φ regQ ∧
      φ₁ regRgt = (gammaEnc M enc c.scanned).val ::
        (encodeTape M enc c.v.tail ++ List.replicate k₁ (gammaEnc M enc M.blank).val) := by
  let Ng := Fintype.card M.Γ
  let bl := (gammaEnc M enc M.blank).val
  rcases hv : c.v with _ | ⟨a, vtl⟩
  · rcases k with _ | k'
    · have hnil : φ regRgt = [] := by simp [hrgt, hv]
      refine ⟨Function.update (Function.update φ regEmpty (0 :: φ regEmpty)) regRgt [bl], 0,
        ?_, by simp, by simp, ?_⟩
      · rw [eval_seq, eval_emptyTerm_nil (by decide) Ng φ hnil, eval_ifEq]
        simp [hnil, bl]
      · rw [TMCfg.scanned_of_v_nil hv]
        simp [bl]
    · have hcons : φ regRgt = bl :: List.replicate k' bl := by
        simp [hrgt, hv, bl, List.replicate_succ]
      have hbl : bl < Ng := (gammaEnc M enc M.blank).isLt
      refine ⟨Function.update φ regEmpty (1 :: 0 :: φ regEmpty), k', ?_,
        by simp, by simp, ?_⟩
      · rw [eval_seq, eval_emptyTerm_cons (by decide) Ng φ hbl hcons, eval_ifEq]
        simp
      · rw [TMCfg.scanned_of_v_nil hv]
        simp [hcons, bl]
  · have hcons : φ regRgt =
        (gammaEnc M enc a).val :: (encodeTape M enc vtl ++ List.replicate k bl) := by
      simp [hrgt, hv, bl]
    have ha : (gammaEnc M enc a).val < Ng := (gammaEnc M enc a).isLt
    refine ⟨Function.update φ regEmpty (1 :: 0 :: φ regEmpty), k, ?_,
      by simp, by simp, ?_⟩
    · rw [eval_seq, eval_emptyTerm_cons (by decide) Ng φ ha hcons, eval_ifEq]
      simp
    · rw [TMCfg.scanned_of_v_cons hv]
      simp [hcons, bl]

private theorem encodeTape_eq_trimBlank_append {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) (w : List M.Γ) (k : ℕ) :
    ∃ k' : ℕ,
      encodeTape M enc w ++ List.replicate k (gammaEnc M enc M.blank).val =
        encodeTape M enc (trimBlank M.blank w) ++
          List.replicate k' (gammaEnc M enc M.blank).val := by
  rcases exists_append_replicate_trimBlank M.blank w with ⟨k₀, hk₀⟩
  refine ⟨k₀ + k, ?_⟩
  conv_lhs => rw [hk₀]
  rw [encodeTape_append, encodeTape_replicate, List.append_assoc, List.replicate_append_replicate]

/-- **Theorem 1, part 1 (`theorem:simulate-base`, `Riscrittura_completezza_PTIME.tex:96-99`)**:
for every state `σ` and configuration `c` with `σ ≈ c`, if `c` is halting then
`⟨SIMULATE, σ⟩ ⇓ τ` for some `τ ≈ c`; otherwise, if `c ⇝ c'`, then `⟨SIMULATE, σ⟩ ⇓ τ` for some
`τ ≈ c'`. -/
theorem theorem_1_simulate_step {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) {σ : State ℕ} {c : TMCfg M} (hsim : Simulates M enc σ c) :
    (c.IsHalting → ∃ τ : State ℕ, Eval (simulateTerm M enc) σ τ ∧ Simulates M enc τ c) ∧
      (∀ c' : TMCfg M, M.Step c c' →
        ∃ τ : State ℕ, Eval (simulateTerm M enc) σ τ ∧ Simulates M enc τ c') := by
  rcases σ with ⟨φ, err⟩
  rcases hsim with ⟨herr, hlft, hq, k, hrgt⟩
  rw [State.isSound_iff] at herr
  dsimp only at herr hlft hq hrgt
  subst herr
  rcases ensure_rgt_nonempty M enc φ c k hrgt with ⟨φ₁, k₁, he1, hlft1, hq1, hrgt1⟩
  let bl := (gammaEnc M enc M.blank).val
  let qCode := (stateEnc M c.q).val
  let aCode := (gammaEnc M enc c.scanned).val
  have hqLt : qCode < Fintype.card M.Q := (stateEnc M c.q).isLt
  have haLt : aCode < Fintype.card M.Γ := (gammaEnc M enc c.scanned).isLt
  let φ₂ := Function.update φ₁ regQStart (qCode :: φ₁ regQStart)
  have he2 : eval (ifDispatch regQ (Fintype.card M.Q) (fun qi ↦ .push qi regQStart)) (φ₁, 0) =
      (φ₂, 0) := by
    rw [eval_ifDispatch_of_lt regQ (Fintype.card M.Q) _ φ₁ 0 hqLt (by simp [hq1, hq, qCode])
      (by simp [RawTerm.writes])]
    simp [φ₂]
  let φ₃ := Function.update φ₂ regAStart (aCode :: φ₂ regAStart)
  have hφ₂rgt : φ₂ regRgt =
      aCode :: (encodeTape M enc c.v.tail ++ List.replicate k₁ bl) := by
    simp [φ₂, hrgt1, aCode, bl]
  have he3 : eval (ifDispatch regRgt (Fintype.card M.Γ) (fun ai ↦ .push ai regAStart)) (φ₂, 0) =
      (φ₃, 0) := by
    rw [eval_ifDispatch_of_lt regRgt (Fintype.card M.Γ) _ φ₂ 0 haLt (by simp [hφ₂rgt])
      (by simp [RawTerm.writes])]
    simp [φ₃]
  have hφ₃qs : (φ₃ regQStart).head? = some qCode := by simp [φ₃, φ₂]
  have hφ₃as : (φ₃ regAStart).head? = some aCode := by simp [φ₃]
  have hφ₃lft : φ₃ regLft = encodeTape M enc c.u := by simp [φ₃, φ₂, hlft1, hlft]
  have hφ₃q : (φ₃ regQ).head? = some qCode := by simp [φ₃, φ₂, hq1, hq, qCode]
  have hφ₃rgt : φ₃ regRgt =
      aCode :: (encodeTape M enc c.v.tail ++ List.replicate k₁ bl) := by
    simp [φ₃, hφ₂rgt]
  have heSim : eval (simulateTerm M enc) (φ, 0) = eval (simulateQBranch M enc qCode) (φ₃, 0) := by
    simp only [simulateTerm, seqList]
    have h12 : eval (.seq (emptyTerm regRgt (Fintype.card M.Γ))
        (.seq (.ifEq regEmpty 0 (.push bl regRgt))
          (.seq (ifDispatch regQ (Fintype.card M.Q) (fun qi ↦ .push qi regQStart))
            (.seq (ifDispatch regRgt (Fintype.card M.Γ) (fun ai ↦ .push ai regAStart))
              (ifDispatch regQStart (Fintype.card M.Q) (simulateQBranch M enc)))))) (φ, 0) =
        eval (ifDispatch regQStart (Fintype.card M.Q) (simulateQBranch M enc)) (φ₃, 0) := by
      rw [eval_seq, eval_seq, ← eval_seq (emptyTerm regRgt (Fintype.card M.Γ)), he1,
        eval_seq, he2, eval_seq, he3]
    rw [h12]
    exact eval_ifDispatch_of_lt regQStart (Fintype.card M.Q) (simulateQBranch M enc) φ₃ 0 hqLt
      hφ₃qs (simulateQBranch_not_writes M enc (by decide) qCode)
  have hqSymm : (stateEnc M).symm ⟨qCode, hqLt⟩ = c.q :=
    (stateEnc M).symm_apply_apply c.q
  have haSymm : (gammaEnc M enc).symm ⟨aCode, haLt⟩ = c.scanned :=
    (gammaEnc M enc).symm_apply_apply c.scanned
  constructor
  · intro hhalt
    rw [TMCfg.isHalting_iff] at hhalt
    have hhalt' : (stateEnc M).symm ⟨qCode, hqLt⟩ = M.qHalt := hqSymm.trans hhalt
    refine ⟨(φ₃, 0), ?_, State.isSound_mk_zero φ₃, hφ₃lft, hφ₃q, ?_⟩
    · rw [eval_iff, heSim]
      unfold simulateQBranch
      simp [hqLt, hhalt']
    · dsimp only
      rcases hv : c.v with _ | ⟨a, vtl⟩
      · refine ⟨k₁ + 1, ?_⟩
        have hsc : aCode = bl := by
          dsimp only [aCode, bl]
          rw [TMCfg.scanned_of_v_nil hv]
        simp [hφ₃rgt, hsc, hv, bl, List.replicate_succ]
      · refine ⟨k₁, ?_⟩
        have hsc : aCode = (gammaEnc M enc a).val := by
          dsimp only [aCode]
          rw [TMCfg.scanned_of_v_cons hv]
        rw [hφ₃rgt]
        simp [hsc, hv, bl]
  · intro c' hstep
    have hqne : c.q ≠ M.qHalt := hstep.not_isHalting
    have hqne' : (stateEnc M).symm ⟨qCode, hqLt⟩ ≠ M.qHalt := by rw [hqSymm]; exact hqne
    have hcases := TuringMachine.Step.cases_dir M hstep hqne
    let res := M.δ ⟨c.q, hqne⟩ c.scanned
    let q' := res.1
    let a' := res.2.1
    let d := res.2.2
    let Ng := Fintype.card M.Γ
    have hbranch : eval (simulateQBranch M enc qCode) (φ₃, 0) =
        eval (transitionDirTerm Ng bl d (stateEnc M q').val (gammaEnc M enc a').val) (φ₃, 0) := by
      rw [eval_simulateQBranch_of_ne M enc hqLt hqne' haLt φ₃ 0 hφ₃as]
      have hδ : M.δ ⟨(stateEnc M).symm ⟨qCode, hqLt⟩, hqne'⟩
          ((gammaEnc M enc).symm ⟨aCode, haLt⟩) = res := by
        have hqSub : (⟨(stateEnc M).symm ⟨qCode, hqLt⟩, hqne'⟩ : { q : M.Q // q ≠ M.qHalt }) =
            ⟨c.q, hqne⟩ := Subtype.ext hqSymm
        rw [hqSub, haSymm]
      rw [hδ]
    rcases hcases with ⟨hd, hc'⟩ | ⟨hd, hu, hc'⟩ | ⟨b, u', hd, hu, hc'⟩
    · subst hc'
      let τ := eval (transitionRightTerm Ng bl (stateEnc M q').val (gammaEnc M enc a').val) (φ₃, 0)
      refine ⟨τ, ?_, ?_⟩
      · rw [eval_iff, heSim, hbranch]
        dsimp only [d]
        rw [hd, transitionDirTerm_right]
      · have htlLt : ∀ i ∈ encodeTape M enc c.v.tail ++ List.replicate k₁ bl, i < Ng := by
          intro i hi
          rcases List.mem_append.mp hi with hm | hm
          · exact mem_encodeTape_lt M enc hm
          · rw [(List.mem_replicate.mp hm).2]; exact (gammaEnc M enc M.blank).isLt
        rcases eval_transitionRightTerm Ng bl (stateEnc M q').val (gammaEnc M enc a').val φ₃ haLt
          (gammaEnc M enc a').isLt htlLt hφ₃rgt with ⟨ψ, hψeq, hψq, hψlft, -, -, hψrgt⟩
        dsimp only [τ]
        rw [hψeq]
        by_cases hnil : encodeTape M enc c.v.tail ++ List.replicate k₁ bl = []
        · rcases List.append_eq_nil_iff.mp hnil with ⟨hvtl, hk₁⟩
          refine ⟨State.isSound_mk_zero ψ, ?_, ?_, 1, ?_⟩
          · simp [hψlft, hφ₃lft, a', res]
          · simp [hψq, q', res]
          · dsimp only
            rw [hψrgt]
            simp only [hvtl, hk₁, List.nil_append, ↓reduceIte, List.replicate_one]
            rfl
        · refine ⟨State.isSound_mk_zero ψ, ?_, ?_, k₁, ?_⟩
          · simp [hψlft, hφ₃lft, a', res]
          · simp [hψq, q', res]
          · dsimp only
            rw [hψrgt]
            simp only [hnil, ↓reduceIte]
            rfl
    · subst hc'
      let τ := eval (transitionLeftTerm Ng (stateEnc M q').val (gammaEnc M enc a').val) (φ₃, 0)
      have heval : Eval (simulateTerm M enc) (φ, 0) τ := by
        rw [eval_iff, heSim, hbranch]
        dsimp only [d]
        rw [hd, transitionDirTerm_left]
      refine ⟨τ, heval, ?_⟩
      simp only [τ, transitionLeftTerm, seqList, eval_seq, eval_push_sound]
      set ψ₁ := Function.update φ₃ regQ ((stateEnc M q').val :: φ₃ regQ)
      have hψ₁rgt : ψ₁ regRgt = aCode :: (encodeTape M enc c.v.tail ++ List.replicate k₁ bl) := by
        simp [ψ₁, hφ₃rgt]
      rw [eval_toTerm (by decide) (by decide) (by decide) Ng ψ₁ haLt hψ₁rgt]
      rw [eval_push_sound]
      set ψ₁' := Function.update (Function.update (Function.update ψ₁ regTmp (aCode :: ψ₁ regTmp))
        regRgt (encodeTape M enc c.v.tail ++ List.replicate k₁ bl)) regG (aCode :: ψ₁ regG)
      set ψ₂ := Function.update ψ₁' regRgt ((gammaEnc M enc a').val :: ψ₁' regRgt)
      have hψ₁'rgt : ψ₁' regRgt = encodeTape M enc c.v.tail ++ List.replicate k₁ bl := by
        simp [ψ₁']
      have hψ₂rgt : ψ₂ regRgt = encodeTape M enc (a' :: c.v.tail) ++ List.replicate k₁ bl := by
        simp [ψ₂, hψ₁'rgt]
      have hψ₂lft : ψ₂ regLft = encodeTape M enc c.u := by
        simp [ψ₂, ψ₁', ψ₁, hφ₃lft]
      have hψ₂q : (ψ₂ regQ).head? = some (stateEnc M q').val := by
        simp [ψ₂, ψ₁', ψ₁]
      rw [eval_emptyTerm_nil (by decide) Ng ψ₂ (by simp [hψ₂lft, hu]), eval_ifEq]
      simp only [Function.update_self, List.head?_cons, Option.some.injEq, zero_ne_one,
        ↓reduceIte]
      rcases encodeTape_eq_trimBlank_append M enc (a' :: c.v.tail) k₁ with ⟨k₂, hk₂⟩
      refine ⟨State.isSound_mk_zero _, ?_, ?_, k₂, ?_⟩
      · simp [hψ₂lft, hu]
      · dsimp only [q', res] at hψ₂q ⊢
        simp [hψ₂q]
      · dsimp only
        rw [Function.update_of_ne (by decide : regRgt ≠ regEmpty), hψ₂rgt]
        simpa [bl, a', res] using hk₂
    · subst hc'
      let τ := eval (transitionLeftTerm Ng (stateEnc M q').val (gammaEnc M enc a').val) (φ₃, 0)
      have heval : Eval (simulateTerm M enc) (φ, 0) τ := by
        rw [eval_iff, heSim, hbranch]
        dsimp only [d]
        rw [hd, transitionDirTerm_left]
      refine ⟨τ, heval, ?_⟩
      simp only [τ, transitionLeftTerm, seqList, eval_seq, eval_push_sound]
      set ψ₁ := Function.update φ₃ regQ ((stateEnc M q').val :: φ₃ regQ)
      have hψ₁rgt : ψ₁ regRgt = aCode :: (encodeTape M enc c.v.tail ++ List.replicate k₁ bl) := by
        simp [ψ₁, hφ₃rgt]
      rw [eval_toTerm (by decide) (by decide) (by decide) Ng ψ₁ haLt hψ₁rgt]
      rw [eval_push_sound]
      set ψ₁' := Function.update (Function.update (Function.update ψ₁ regTmp (aCode :: ψ₁ regTmp))
        regRgt (encodeTape M enc c.v.tail ++ List.replicate k₁ bl)) regG (aCode :: ψ₁ regG)
      set ψ₂ := Function.update ψ₁' regRgt ((gammaEnc M enc a').val :: ψ₁' regRgt)
      have hψ₁'rgt : ψ₁' regRgt = encodeTape M enc c.v.tail ++ List.replicate k₁ bl := by
        simp [ψ₁']
      have hψ₂rgt : ψ₂ regRgt = encodeTape M enc (a' :: c.v.tail) ++ List.replicate k₁ bl := by
        simp [ψ₂, hψ₁'rgt]
      have hψ₂lft : ψ₂ regLft = encodeTape M enc c.u := by
        simp [ψ₂, ψ₁', ψ₁, hφ₃lft]
      have hψ₂q : (ψ₂ regQ).head? = some (stateEnc M q').val := by
        simp [ψ₂, ψ₁', ψ₁]
      have hbLt : (gammaEnc M enc b).val < Ng := (gammaEnc M enc b).isLt
      have hψ₂lft' : ψ₂ regLft = (gammaEnc M enc b).val :: encodeTape M enc u' := by
        simp [hψ₂lft, hu]
      rw [eval_emptyTerm_cons (by decide) Ng ψ₂ hbLt hψ₂lft', eval_ifEq]
      simp only [Function.update_self, List.head?_cons, ↓reduceIte]
      set ψ₃ := Function.update ψ₂ regEmpty (1 :: 0 :: ψ₂ regEmpty)
      have hψ₃lft : ψ₃ regLft = (gammaEnc M enc b).val :: encodeTape M enc u' := by
        simp [ψ₃, hψ₂lft']
      rw [eval_toTerm (by decide) (by decide) (by decide) Ng ψ₃ hbLt hψ₃lft]
      rcases encodeTape_eq_trimBlank_append M enc (b :: a' :: c.v.tail) k₁ with ⟨k₂, hk₂⟩
      refine ⟨State.isSound_mk_zero _, ?_, ?_, k₂, ?_⟩
      · simp [ψ₃]
      · dsimp only [q', res] at hψ₂q ⊢
        simp [ψ₃, hψ₂q]
      · have hr : ψ₃ regRgt = encodeTape M enc (a' :: c.v.tail) ++ List.replicate k₁ bl := by
          simp [ψ₃, hψ₂rgt]
        dsimp only
        rw [Function.update_self, hr]
        simpa [bl, a', res] using hk₂

/-- **Theorem 1, part 2 (`theorem:simulate-base`, `Riscrittura_completezza_PTIME.tex:100-101`)**:
if `c` yields a halting configuration `cHalt` in `t` steps, then for every stack `b ∈ S` with
`|b| ≥ t` and every `σ ≈ c`, `⦇ b, [SIMULATE], σ ⦈ ⇓ τ` for some `τ ≈ cHalt`. -/
theorem theorem_1_simulate_iter {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) {t : ℕ} {c cHalt : TMCfg M}
    (hy : M.YieldsIn t c cHalt) (hhalt : cHalt.IsHalting) :
    ∀ {b : Stack}, t ≤ b.length → ∀ {σ : State ℕ}, Simulates M enc σ c →
      ∃ τ : State ℕ, EvalLoop b (.single (simulateTerm M enc)) σ τ ∧ Simulates M enc τ cHalt := by
  induction hy using Relation.RelatesInSteps.head_induction_on with
  | hrefl =>
    intro b hlen σ hsim
    clear hlen
    induction b generalizing σ with
    | nil => exact ⟨σ, .base _ σ, hsim⟩
    | cons i tl ihb =>
      rcases (theorem_1_simulate_step M enc hsim).1 hhalt with ⟨σ₁, he₁, hsim₁⟩
      rcases ihb hsim₁ with ⟨τ, htl, hsimτ⟩
      exact ⟨τ, .step (by simpa using he₁) htl, hsimτ⟩
  | @hhead c c₁ t hstep _ ih =>
    intro b hlen σ hsim
    cases b with
    | nil => simp at hlen
    | cons i tl =>
      rcases (theorem_1_simulate_step M enc hsim).2 c₁ hstep with ⟨σ₁, he₁, hsim₁⟩
      have hlen' : t ≤ tl.length := by simp at hlen; omega
      rcases ih (b := tl) hlen' hsim₁ with ⟨τ, htl, hsimτ⟩
      exact ⟨τ, .step (by simpa using he₁) htl, hsimτ⟩

/-! ## 3. `REMOVE-BLANKS`, the Compiler $\llbracket M_p \rrbracket$, Theorem 2, and Corollary 1 -/

/-- Trailing-blank stripping macro `REMOVE-BLANKS` (`Listing 5`,
`Riscrittura_completezza_PTIME.tex:104-109`), copying `rgt` into `g1`, popping `rgt`, and
re-pushing from bottom to top while dropping strictly trailing `⟪blank⟫` entries via `regSeen`. -/
@[expose]
noncomputable def removeTrailingBlanksTerm {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) : RawTerm ℕ :=
  let Ng := Fintype.card M.Γ
  let bl := (gammaEnc M enc M.blank).val
  .seq
    (.normal [regRgt]
      (.rofLoop regRgt (bodyListRange Ng (fun i ↦ .push i regG1) .skip)))
    (.normal [regG1]
      (.seq
        (.forLoop regG1 (bodyListRange Ng (fun i ↦ .pop i regRgt) .skip))
        (.rofLoop regG1
          (bodyListRange Ng
            (fun i ↦
              if i = bl then
                .ifEq regSeen 1 (.push bl regRgt)
              else
                .seq (.push 1 regSeen) (.push i regRgt))
            .skip))))

theorem removeTrailingBlanksTerm_isForNo {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) :
    (removeTrailingBlanksTerm M enc).IsForNo := by
  let Ng := Fintype.card M.Γ
  let bl := (gammaEnc M enc M.blank).val
  refine RawTerm.IsForNo.seq ?_ ?_
  · refine RawTerm.IsForNo.normal (by simp)
      (bodyListRange_isSafe Ng _ .skip (fun _ _ ↦ trivial) trivial)
      ⟨bodyListRange_not_writes Ng regRgt _ .skip (fun _ _ ↦ by simp [RawTerm.writes]) id,
       bodyListRange_provisoReadOnlyLead Ng _ .skip (fun _ _ ↦ trivial) trivial⟩
      ⟨?_, by simp, bodyListRange_leadsOnlyIn Ng [regRgt] _ .skip (fun _ _ ↦ trivial) trivial⟩
    intro y hy
    simp only [List.mem_singleton] at hy
    subst hy
    exact bodyListRange_not_writes Ng regRgt _ .skip (fun _ _ ↦ by simp [RawTerm.writes]) id
  · refine RawTerm.IsForNo.normal (by simp)
      ⟨bodyListRange_isSafe Ng _ .skip (fun _ _ ↦ trivial) trivial,
       bodyListRange_isSafe Ng _ .skip
         (fun i _ ↦ by split_ifs <;> simp [RawTerm.IsSafe]) trivial⟩
      ⟨⟨bodyListRange_not_writes Ng regG1 _ .skip (fun _ _ ↦ by simp [RawTerm.writes]) id,
        bodyListRange_provisoReadOnlyLead Ng _ .skip (fun _ _ ↦ trivial) trivial⟩,
       ⟨bodyListRange_not_writes Ng regG1 _ .skip
          (fun i _ ↦ by split_ifs <;> simp [RawTerm.writes]) id,
        bodyListRange_provisoReadOnlyLead Ng _ .skip
          (fun i _ ↦ by
            split_ifs
            · exact ⟨by simp [RawTerm.writes], trivial⟩
            · exact ⟨trivial, trivial⟩) trivial⟩⟩
      ⟨?_, ⟨by simp, bodyListRange_leadsOnlyIn Ng [regG1] _ .skip (fun _ _ ↦ trivial) trivial⟩,
       ⟨by simp, bodyListRange_leadsOnlyIn Ng [regG1] _ .skip
         (fun i _ ↦ by split_ifs <;> simp [RawTerm.LeadsOnlyIn]) trivial⟩⟩
    intro y hy
    simp only [List.mem_singleton] at hy
    subst hy
    exact not_or.mpr
      ⟨bodyListRange_not_writes Ng regG1 _ .skip (fun _ _ ↦ by simp [RawTerm.writes]) id,
       bodyListRange_not_writes Ng regG1 _ .skip
         (fun i _ ↦ by split_ifs <;> simp [RawTerm.writes]) id⟩

theorem evalLoop_copy_push (Ng dst : ℕ) (l : Stack) (hl : ∀ i ∈ l, i < Ng) (φ : Store ℕ) :
    evalLoop (bodyListRange Ng (fun i ↦ .push i dst) .skip) l (φ, 0) =
      (Function.update φ dst (l.reverse ++ φ dst), 0) := by
  induction l generalizing φ with
  | nil =>
    simp only [evalLoop_nil, List.reverse_nil, List.nil_append]
    congr 1
    funext z
    by_cases hz : z = dst
    · subst hz; simp
    · simp [Function.update_of_ne hz]
  | cons i tl ih =>
    have hi : i < Ng := hl i (.head _)
    rw [evalLoop_cons, bodyListRange_select_of_lt Ng _ .skip hi, eval_push_sound,
      ih (fun j hj ↦ hl j (.tail _ hj))]
    congr 1
    funext z
    by_cases hz : z = dst
    · subst hz; simp [List.reverse_cons, List.append_assoc]
    · simp [Function.update_of_ne hz]

theorem evalLoop_erase_pop (Ng dst : ℕ) (l : Stack) (hl : ∀ i ∈ l, i < Ng)
    (φ : Store ℕ) (hφ : φ dst = l) :
    evalLoop (bodyListRange Ng (fun i ↦ .pop i dst) .skip) l (φ, 0) =
      (Function.update φ dst [], 0) := by
  induction l generalizing φ with
  | nil =>
    simp only [evalLoop_nil]
    congr 1
    funext z
    by_cases hz : z = dst
    · subst hz; simp [hφ]
    · simp [Function.update_of_ne hz]
  | cons i tl ih =>
    have hi : i < Ng := hl i (.head _)
    rw [evalLoop_cons, bodyListRange_select_of_lt Ng _ .skip hi, eval_pop, hφ,
      popOp_cons_self_zero]
    rw [ih (fun j hj ↦ hl j (.tail _ hj)) _ (by simp)]
    simp

private theorem evalLoop_strip_blanks_seen (Ng bl : ℕ) (l : Stack) (hl : ∀ i ∈ l, i < Ng)
    (φ : Store ℕ) (hseen : (φ regSeen).head? = some 1) :
    ∃ sSeen : Stack, sSeen.head? = some 1 ∧
      evalLoop
        (bodyListRange Ng
          (fun i ↦
            if i = bl then
              .ifEq regSeen 1 (.push bl regRgt)
            else
              .seq (.push 1 regSeen) (.push i regRgt))
          .skip)
        l (φ, 0) =
        (Function.update (Function.update φ regSeen sSeen) regRgt (l.reverse ++ φ regRgt), 0) := by
  induction l generalizing φ with
  | nil =>
    refine ⟨φ regSeen, hseen, ?_⟩
    simp only [evalLoop_nil, List.reverse_nil, List.nil_append]
    congr 1
    funext z
    by_cases hz1 : z = regRgt
    · subst hz1; simp
    · by_cases hz2 : z = regSeen
      · subst hz2; simp
      · simp [Function.update_of_ne hz1]
  | cons i tl ih =>
    have hi : i < Ng := hl i (.head _)
    rw [evalLoop_cons, bodyListRange_select_of_lt Ng _ .skip hi]
    by_cases hibl : i = bl
    · subst hibl
      simp only [↓reduceIte, eval_ifEq, hseen, eval_push_sound]
      set φ₁ := Function.update φ regRgt (i :: φ regRgt)
      have hs₁ : (φ₁ regSeen).head? = some 1 := by simp [φ₁, hseen]
      rcases ih (fun j hj ↦ hl j (.tail _ hj)) φ₁ hs₁ with ⟨sSeen, hss, heq⟩
      refine ⟨sSeen, hss, ?_⟩
      rw [heq]
      congr 1
      funext z
      by_cases hz1 : z = regRgt
      · subst hz1; simp [φ₁, List.reverse_cons, List.append_assoc]
      · by_cases hz2 : z = regSeen
        · subst hz2; simp
        · simp [φ₁, Function.update_of_ne hz1, Function.update_of_ne hz2]
    · simp only [hibl, ↓reduceIte, eval_seq, eval_push_sound]
      set φ₁ := Function.update (Function.update φ regSeen (1 :: φ regSeen)) regRgt
        (i :: Function.update φ regSeen (1 :: φ regSeen) regRgt)
      have hφ₁rgt : φ₁ regRgt = i :: φ regRgt := by simp [φ₁]
      have hs₁ : (φ₁ regSeen).head? = some 1 := by simp [φ₁]
      rcases ih (fun j hj ↦ hl j (.tail _ hj)) φ₁ hs₁ with ⟨sSeen, hss, heq⟩
      refine ⟨sSeen, hss, ?_⟩
      rw [heq]
      congr 1
      funext z
      by_cases hz1 : z = regRgt
      · subst hz1; simp [hφ₁rgt, List.reverse_cons, List.append_assoc]
      · by_cases hz2 : z = regSeen
        · subst hz2; simp
        · simp [φ₁, Function.update_of_ne hz1, Function.update_of_ne hz2]

private theorem eval_removeTrailingBlanks {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (enc : Encoding Sym) {τ : State ℕ} {cHalt : TMCfg M}
    (hsim : Simulates M enc τ cHalt) (hg1 : τ.1 regG1 = []) (hseen0 : τ.1 regSeen = []) :
    CleanlySimulates M enc (eval (removeTrailingBlanksTerm M enc) τ) cHalt := by
  rcases τ with ⟨φ, err⟩
  rcases hsim with ⟨herr, hlft, hq, k, hrgt⟩
  rw [State.isSound_iff] at herr
  dsimp only at herr hlft hq hrgt hg1 hseen0
  subst herr
  let Ng := Fintype.card M.Γ
  let bl := (gammaEnc M enc M.blank).val
  let s := encodeTape M enc cHalt.v ++ List.replicate k bl
  have hsLt : ∀ i ∈ s, i < Ng := by
    intro i hi
    rcases List.mem_append.mp hi with hm | hm
    · exact mem_encodeTape_lt M enc hm
    · rw [(List.mem_replicate.mp hm).2]; exact (gammaEnc M enc M.blank).isLt
  have hsRevLt : ∀ i ∈ s.reverse, i < Ng := fun i hi ↦ hsLt i (List.mem_reverse.mp hi)
  simp only [removeTrailingBlanksTerm, eval_seq, eval_normal, eval_rofLoop, eval_forLoop]
  have hrgtS : φ regRgt = s := hrgt
  rw [hrgtS, evalLoop_copy_push Ng regG1 s.reverse hsRevLt φ]
  simp only [List.reverse_reverse, hg1, List.append_nil]
  set φ₁ := Function.update φ regG1 s
  have hφ₁g1 : φ₁ regG1 = s := by simp [φ₁]
  have hφ₁rgt : φ₁ regRgt = s := by simp [φ₁, hrgtS]
  rw [hφ₁g1, evalLoop_erase_pop Ng regRgt s hsLt φ₁ hφ₁rgt]
  set φ₂ := Function.update φ₁ regRgt []
  have hφ₂g1 : φ₂ regG1 = s := by simp [φ₂, hφ₁g1]
  dsimp only
  rw [hφ₂g1]
  have hsRevEq : s.reverse = List.replicate k bl ++ (encodeTape M enc cHalt.v).reverse := by
    simp [s, bl]
  rw [hsRevEq, evalLoop_append]
  have hdropBlanks : ∀ (m : ℕ),
      evalLoop
        (bodyListRange Ng
          (fun i ↦
            if i = bl then
              .ifEq regSeen 1 (.push bl regRgt)
            else
              .seq (.push 1 regSeen) (.push i regRgt))
          .skip)
        (List.replicate m bl) (φ₂, 0) = (φ₂, 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      have hblLt : bl < Ng := (gammaEnc M enc M.blank).isLt
      have hφ₂seen : φ₂ regSeen = [] := by simp [φ₂, φ₁, hseen0]
      rw [List.replicate_succ, evalLoop_cons, bodyListRange_select_of_lt Ng _ .skip hblLt]
      dsimp only [bl]
      simp only [↓reduceIte, eval_ifEq, hφ₂seen, List.head?_nil, reduceCtorEq]
      exact ihm
  rw [hdropBlanks k]
  rcases hrev : (encodeTape M enc cHalt.v).reverse with _ | ⟨i₀, itl⟩
  · have hvNil : encodeTape M enc cHalt.v = [] := List.reverse_eq_nil_iff.mp hrev
    simp only [evalLoop_nil]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp [φ₂, φ₁, hlft]
    · simp [φ₂, φ₁, hq]
    · simp [φ₂, hvNil]
  · have hi₀Lt : i₀ < Ng := by
      have : i₀ ∈ (encodeTape M enc cHalt.v).reverse := by simp [hrev]
      exact mem_encodeTape_lt M enc (List.mem_reverse.mp this)
    have hi₀Ne : i₀ ≠ bl := by
      intro hEq
      have hlast : (encodeTape M enc cHalt.v).getLast? = some i₀ := by
        rw [List.getLast?_eq_head?_reverse, hrev]
        rfl
      have hmap : (encodeTape M enc cHalt.v).getLast? =
          cHalt.v.getLast?.map (fun g ↦ (gammaEnc M enc g).val) :=
        getLast?_encodeTape M enc cHalt.v
      rw [hmap] at hlast
      rcases hgl : cHalt.v.getLast? with _ | g
      · simp [hgl] at hlast
      · rw [hgl] at hlast
        simp only [Option.map_some, Option.some.injEq] at hlast
        have hgEq : g = M.blank :=
          (gammaEnc M enc).injective (Fin.ext (hlast.trans hEq))
        exact cHalt.no_trailing_blank (by simp [hgl, hgEq])
    rw [evalLoop_cons, bodyListRange_select_of_lt Ng _ .skip hi₀Lt]
    dsimp only [bl] at hi₀Ne ⊢
    simp only [hi₀Ne, ↓reduceIte, eval_seq, eval_push_sound]
    set φ₃ := Function.update (Function.update φ₂ regSeen (1 :: φ₂ regSeen)) regRgt
      (i₀ :: Function.update φ₂ regSeen (1 :: φ₂ regSeen) regRgt)
    have hφ₃rgt : φ₃ regRgt = [i₀] := by simp [φ₃, φ₂]
    have hitlLt : ∀ j ∈ itl, j < Ng := by
      intro j hj
      have : j ∈ (encodeTape M enc cHalt.v).reverse := by simp [hrev, hj]
      exact mem_encodeTape_lt M enc (List.mem_reverse.mp this)
    have hφ₃seen : (φ₃ regSeen).head? = some 1 := by simp [φ₃]
    rcases evalLoop_strip_blanks_seen Ng bl itl hitlLt φ₃ hφ₃seen with ⟨sSeen, _, heq⟩
    rw [heq]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp [φ₃, φ₂, φ₁, hlft]
    · simp [φ₃, φ₂, φ₁, hq]
    · have hrev' : itl.reverse ++ [i₀] = encodeTape M enc cHalt.v := by
        have := congrArg List.reverse hrev
        simpa using this.symm
      simp [hφ₃rgt, hrev']

/-- The compiler $\llbracket M_p \rrbracket$ (`Listing 1`,
`Riscrittura_completezza_PTIME.tex:34-40`) translating a `PTIME TM` `M` with polynomial `p` and
encoding `enc` into a `ForNo` term. -/
@[expose]
noncomputable def compileTM {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (p : Polynomial ℕ) (enc : Encoding Sym) : RawTerm ℕ :=
  seqList
    [ polynomialTerm p,
      .push (stateEnc M M.q0).val regQ,
      .normal [regP] (.forLoop regP (.single (simulateTerm M enc))),
      removeTrailingBlanksTerm M enc ]

/-- The compiled term $\llbracket M_p \rrbracket$ belongs to `ForNo`. -/
theorem compileTM_isForNo {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (p : Polynomial ℕ) (enc : Encoding Sym) :
    (compileTM M p enc).IsForNo := by
  refine RawTerm.IsForNo.seqList ?_
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact polynomialTerm_isForNo p
  · exact .push _ _
  · refine RawTerm.IsForNo.normal (by simp) (simulateTerm_isSafe M enc)
      ⟨simulateTerm_not_writes_aux M enc (.inl rfl),
       simulateTerm_provisoReadOnlyLead M enc⟩
      ⟨?_, by simp, simulateTerm_leadsOnlyIn M enc [regP]⟩
    intro y hy
    simp only [List.mem_singleton] at hy
    subst hy
    exact simulateTerm_not_writes_aux M enc (.inl rfl)
  · exact removeTrailingBlanksTerm_isForNo M enc

/-- **Theorem 2 (`theorem:soundness-simulation`, `Riscrittura_completezza_PTIME.tex:117-121`)**:
for every `PTIME TM` `M` characterized by `p`, every input `w ∈ Sym*`, and the halting
configuration `cHalt` in which `M` halts from `startCfg w` within `p.eval w.length` steps,
`⟨⟦M_p⟧, (∅[rgt → ⟪w⟫], 0)⟩ ⇓ τ` with `τ ≅ cHalt`. -/
theorem theorem_2_soundness_simulation {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (p : Polynomial ℕ) (enc : Encoding Sym) (w : List Sym)
    {t : ℕ} (htle : t ≤ p.eval w.length) {cHalt : TMCfg M}
    (hhalt : cHalt.IsHalting) (hy : M.YieldsIn t (M.startCfg w) cHalt) :
    ∃ τ : State ℕ,
      Eval (compileTM M p enc) (initInputState enc regRgt w) τ ∧
        CleanlySimulates M enc τ cHalt := by
  let φ₀ : Store ℕ := Function.update emptyStore regRgt (encodeWord enc w)
  have hpoly : eval (polynomialTerm p) (φ₀, 0) =
      (Function.update φ₀ regP (List.replicate (p.eval w.length) 1), 0) := by
    have := eval_polynomialTerm p φ₀
    simpa [φ₀] using this
  let φ₁ := Function.update φ₀ regP (List.replicate (p.eval w.length) 1)
  let φ₂ := Function.update φ₁ regQ [(stateEnc M M.q0).val]
  have hsim0 : Simulates M enc (φ₂, 0) (M.startCfg w) := by
    refine ⟨State.isSound_mk_zero φ₂, ?_, ?_, 0, ?_⟩
    · simp [φ₂, φ₁, φ₀]
    · simp [φ₂]
    · simp [φ₂, φ₁, φ₀]
  have hlenP : t ≤ (φ₂ regP).length := by
    have hp2 : (φ₂ regP).length = p.eval w.length := by simp [φ₂, φ₁]
    rw [hp2]
    exact htle
  rcases theorem_1_simulate_iter M enc hy hhalt hlenP hsim0 with ⟨τ₁, hloop, hsim₁⟩
  have heLoop : eval (.normal [regP] (.forLoop regP (.single (simulateTerm M enc)))) (φ₂, 0) =
      τ₁ := by
    rw [eval_normal, eval_forLoop]
    exact (evalLoop_iff _ _).mp hloop
  have hg1 : τ₁.1 regG1 = [] := by
    have hnw : ¬ (RawTerm.forLoop regP (.single (simulateTerm M enc))).writes regG1 :=
      simulateTerm_not_writes_aux M enc (.inr (.inl rfl))
    have hro := eval_readOnly (.forLoop regP (.single (simulateTerm M enc))) hnw (φ₂, 0)
    rw [← eval_normal [regP], heLoop] at hro
    simpa [φ₂, φ₁, φ₀] using hro
  have hseen : τ₁.1 regSeen = [] := by
    have hnw : ¬ (RawTerm.forLoop regP (.single (simulateTerm M enc))).writes regSeen :=
      simulateTerm_not_writes_aux M enc (.inr (.inr rfl))
    have hro := eval_readOnly (.forLoop regP (.single (simulateTerm M enc))) hnw (φ₂, 0)
    rw [← eval_normal [regP], heLoop] at hro
    simpa [φ₂, φ₁, φ₀] using hro
  refine ⟨eval (removeTrailingBlanksTerm M enc) τ₁, ?_,
    eval_removeTrailingBlanks M enc hsim₁ hg1 hseen⟩
  rw [eval_iff]
  have hinit : initInputState enc regRgt w = (φ₀, 0) :=
    Prod.ext (initInputState_fst enc regRgt w) (initInputState_snd enc regRgt w)
  rw [hinit]
  simp only [compileTM, seqList, eval_seq]
  rw [hpoly]
  have hpushQ : eval (.push (stateEnc M M.q0).val regQ) (φ₁, 0) = (φ₂, 0) := by
    simp [φ₂, φ₁, φ₀]
  rw [hpushQ, heLoop]

/-- Explicit-encoding form of Corollary 1: for any `M` computing `f` within polynomial `p` and any
encoding `enc : Encoding Sym`, `compileTM M p enc` computes `f` on register `regRgt`. -/
theorem compileTM_computes {Sym : Type*} [Fintype Sym] (M : TuringMachine Sym)
    (p : Polynomial ℕ) (enc : Encoding Sym) {f : List Sym → List Sym}
    (hcomp : M.ComputesWithinPoly p f) :
    Computes (compileTM M p enc) regRgt regRgt enc f := by
  rw [computes_iff]
  intro w
  rcases hcomp w with ⟨t, htle, hy⟩
  have hhalt : (M.haltOutputCfg (f w)).IsHalting := rfl
  rcases theorem_2_soundness_simulation M p enc w htle hhalt hy with ⟨⟨φ, err⟩, heval, hclean⟩
  rcases hclean with ⟨herr, -, -, hrgt⟩
  rw [State.isSound_iff] at herr
  dsimp only at herr hrgt
  subst herr
  refine ⟨φ, heval, ?_⟩
  simpa using hrgt

/-- **Corollary 1 (`theorem:completenessPTM short`, `Riscrittura_completezza_PTIME.tex:125-127`)**:
every function $f : \mathrm{Sym}^* \to \mathrm{Sym}^*$ in $\mathsf{FPTIME}$ is computable in
`ForNo`. -/
theorem corollary_1_fptime_completeness {Sym : Type*} [Fintype Sym] {f : List Sym → List Sym}
    (hf : InFPTIME f) :
    ForNoComputable f := by
  rcases hf with ⟨M, p, hcomp⟩
  let enc : Encoding Sym := Fintype.equivFin Sym
  exact ⟨compileTM M p enc, regRgt, regRgt, enc,
    compileTM_isForNo M p enc, compileTM_computes M p enc hcomp⟩

end Papers.arxiv_2506_03382
