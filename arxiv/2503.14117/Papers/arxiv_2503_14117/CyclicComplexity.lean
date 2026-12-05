module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno P. Cavalar, Igor C. Oliveira,
   "Boolean Circuit Complexity and Two-Dimensional Cover Problems", arXiv:2503.14117,
   https://arxiv.org/abs/2503.14117, DOI: https://doi.org/10.1145/3718746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14117.DiscreteExamples
public import Papers.arxiv_2503_14117.DiscreteExamples
import CslibFrontier.Foundations.Data.ENat.IInf
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic Discrete Complexity and Propagation Specifications

This module formalizes the cyclic syntactic sequences, Lemma 16 (`l:convergence`),
and the canonical `k`-rule monotone propagation engine `PropSpec` from Section 2.5
(`ss:cyclic`) of Bruno P. Cavalar and Igor C. Oliveira, *"Boolean Circuit Complexity
and Two-Dimensional Cover Problems"* (`arXiv:2503.14117`).

## Main definitions

* `Papers.arxiv_2503_14117.CyclicOperand`, `CyclicInst`, `CyclicProg`, `CyclicUsesGens`,
  `evalOperand`, `evalInst`, `evalStep`, `evalAt`, `cyclicInterCount`.
* `Papers.arxiv_2503_14117.CyclicGenerates`, `CyclicReachable`, `CyclicWitness`,
  `cyclicDiscComp`, `cyclicInterComp`.
* `Papers.arxiv_2503_14117.PropSpec`, `evalBaseSel`, `evalPropLHS`, `evalPropRHS`,
  `propStep`, `propAt`, `evalPropSpec`.

## Main results

* Lemma 16 (`l:convergence`): `evalAt_eq_of_ge`, `evalAt_eq_evalAt_t`,
  `evalAt_subset_of_postfixed`, `evalAt_t_eq_evalInst`.
* Acyclic embedding: `cyclicGenerates_of_generatesFrom`, `cyclicInterComp_le_interComp`,
  `cyclicDiscComp_le_discComp`.
* Acyclic `PropSpec` simulation: `propAt_eq_of_ge`, `propSpec_acyclic_bounds`.
-/

public section

namespace Papers.arxiv_2503_14117

/-! ## 1. Cyclic Syntactic Sequences and Monotone Evaluation (`ss:cyclic`) -/

/-- Operand in a cyclic syntactic sequence of length `t`: either an internal wire index
`Fin t` or an external generator set `Finset Γ`. -/
abbrev CyclicOperand (Γ : Type*) (t : ℕ) := Fin t ⊕ Finset Γ

/-- Single instruction `lhs ⋆ rhs` in a cyclic syntactic sequence of length `t`. -/
@[ext] structure CyclicInst (Γ : Type*) (t : ℕ) where
  /-- Operation applied by this instruction (`∪` or `∩`). -/
  op : GateOp
  /-- Left operand (wire or generator). -/
  lhs : CyclicOperand Γ t
  /-- Right operand (wire or generator). -/
  rhs : CyclicOperand Γ t

/-- Cyclic syntactic sequence of length `t`: one instruction per wire `i : Fin t`. -/
abbrev CyclicProg (Γ : Type*) (t : ℕ) := Fin t → CyclicInst Γ t

/-- Every external generator referenced by `P` belongs to `B`. -/
def CyclicUsesGens {Γ : Type*} (B : Finset (Finset Γ)) {t : ℕ} (P : CyclicProg Γ t) : Prop :=
  ∀ i : Fin t,
    (∀ G : Finset Γ, (P i).lhs = .inr G → G ∈ B) ∧
    (∀ G : Finset Γ, (P i).rhs = .inr G → G ∈ B)

/-- Unfolding characterization of `CyclicUsesGens`. -/
theorem cyclicUsesGens_iff {Γ : Type*} (B : Finset (Finset Γ)) {t : ℕ} (P : CyclicProg Γ t) :
    CyclicUsesGens B P ↔
      ∀ i : Fin t,
        (∀ G : Finset Γ, (P i).lhs = .inr G → G ∈ B) ∧
        (∀ G : Finset Γ, (P i).rhs = .inr G → G ∈ B) := by rfl

/-- Evaluate a cyclic operand under current wire assignment `st : Fin t → Finset Γ`. -/
def evalOperand {Γ : Type*} {t : ℕ} (st : Fin t → Finset Γ) : CyclicOperand Γ t → Finset Γ
  | .inl i => st i
  | .inr G => G

/-- Evaluating an internal wire operand reads `st i`. -/
@[simp] theorem evalOperand_inl {Γ : Type*} {t : ℕ} (st : Fin t → Finset Γ) (i : Fin t) :
    evalOperand st (.inl i) = st i := by rfl

/-- Evaluating a generator operand returns `G`. -/
@[simp] theorem evalOperand_inr {Γ : Type*} {t : ℕ} (st : Fin t → Finset Γ) (G : Finset Γ) :
    evalOperand st (.inr G) = G := by rfl

/-- Evaluate a single cyclic instruction under current wire state `st`. -/
def evalInst {Γ : Type*} [DecidableEq Γ] {t : ℕ}
    (st : Fin t → Finset Γ) (inst : CyclicInst Γ t) : Finset Γ :=
  match inst.op with
  | .union => evalOperand st inst.lhs ∪ evalOperand st inst.rhs
  | .inter => evalOperand st inst.lhs ∩ evalOperand st inst.rhs

/-- Evaluation of a union cyclic instruction. -/
@[simp] theorem evalInst_union {Γ : Type*} [DecidableEq Γ] {t : ℕ}
    (st : Fin t → Finset Γ) (l r : CyclicOperand Γ t) :
    evalInst st ⟨.union, l, r⟩ = evalOperand st l ∪ evalOperand st r := by rfl

/-- Evaluation of an intersection cyclic instruction. -/
@[simp] theorem evalInst_inter {Γ : Type*} [DecidableEq Γ] {t : ℕ}
    (st : Fin t → Finset Γ) (l r : CyclicOperand Γ t) :
    evalInst st ⟨.inter, l, r⟩ = evalOperand st l ∩ evalOperand st r := by rfl

/-- One synchronous monotone update round `I_i^j = I_i^{j-1} ∪ evalInst I^{j-1} (P i)`. -/
def evalStep {Γ : Type*} [DecidableEq Γ] {t : ℕ}
    (P : CyclicProg Γ t) (st : Fin t → Finset Γ) : Fin t → Finset Γ :=
  fun i ↦ st i ∪ evalInst st (P i)

/-- Wire state `I^j` after `j` synchronous monotone update rounds from `I^0 = ∅`. -/
def evalAt {Γ : Type*} [DecidableEq Γ] {t : ℕ}
    (P : CyclicProg Γ t) : ℕ → (Fin t → Finset Γ)
  | 0 => fun _ ↦ ∅
  | j + 1 => evalStep P (evalAt P j)

/-- At round `0`, every wire is empty. -/
@[simp] theorem evalAt_zero {Γ : Type*} [DecidableEq Γ] {t : ℕ}
    (P : CyclicProg Γ t) (i : Fin t) : evalAt P 0 i = ∅ := by rfl

/-- Round `j + 1` adds `evalInst (evalAt P j) (P i)` to `evalAt P j i`. -/
@[simp] theorem evalAt_succ {Γ : Type*} [DecidableEq Γ] {t : ℕ}
    (P : CyclicProg Γ t) (j : ℕ) (i : Fin t) :
    evalAt P (j + 1) i = evalAt P j i ∪ evalInst (evalAt P j) (P i) := by rfl

/-- Number of intersection instructions in a cyclic syntactic sequence `P`. -/
def cyclicInterCount {Γ : Type*} {t : ℕ} (P : CyclicProg Γ t) : ℕ :=
  (Finset.univ.filter fun i : Fin t ↦ (P i).op == .inter).card

/-- Characterization of `cyclicInterCount`. -/
theorem cyclicInterCount_eq {Γ : Type*} {t : ℕ} (P : CyclicProg Γ t) :
    cyclicInterCount P = (Finset.univ.filter fun i : Fin t ↦ (P i).op == .inter).card := by rfl

/-! ## 2. Lemma 16 (`l:convergence`): Convergence in `≤ t` Rounds -/

/-- Wire values are monotonically increasing across rounds. -/
theorem evalAt_subset_succ {Γ : Type*} [DecidableEq Γ] {t : ℕ}
    (P : CyclicProg Γ t) (j : ℕ) (i : Fin t) :
    evalAt P j i ⊆ evalAt P (j + 1) i := by
  rw [evalAt_succ]; exact Finset.subset_union_left

/-- Monotonicity of `evalAt` across arbitrary round numbers `j₁ ≤ j₂`. -/
theorem evalAt_mono {Γ : Type*} [DecidableEq Γ] {t : ℕ}
    (P : CyclicProg Γ t) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) (i : Fin t) :
    evalAt P j₁ i ⊆ evalAt P j₂ i := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih => exact Finset.Subset.trans ih (evalAt_subset_succ P m i)

/-- `evalInst` is monotone in the wire state. -/
theorem evalInst_mono {Γ : Type*} [DecidableEq Γ] {t : ℕ}
    {st₁ st₂ : Fin t → Finset Γ} (h : ∀ i, st₁ i ⊆ st₂ i) (inst : CyclicInst Γ t) :
    evalInst st₁ inst ⊆ evalInst st₂ inst := by
  have hopd : ∀ opd : CyclicOperand Γ t, evalOperand st₁ opd ⊆ evalOperand st₂ opd := by
    rintro (r | G)
    · exact h r
    · exact Finset.Subset.refl G
  rcases inst with ⟨op, l, r⟩
  cases op
  · exact Finset.union_subset_union (hopd l) (hopd r)
  · exact Finset.inter_subset_inter (hopd l) (hopd r)

/-- Pointwise stabilization for a fixed element `v`: once `v`'s active wire set stops
growing at round `j`, it remains stable at round `j + 1`. -/
private theorem evalAt_mem_stabilize_step {Γ : Type*} [DecidableEq Γ] {t : ℕ}
    (P : CyclicProg Γ t) (v : Γ) (j : ℕ)
    (hstab : ∀ i : Fin t, v ∈ evalAt P (j + 1) i ↔ v ∈ evalAt P j i) :
    ∀ i : Fin t, v ∈ evalAt P (j + 2) i ↔ v ∈ evalAt P (j + 1) i := by
  intro i
  constructor
  · intro hv2
    rw [evalAt_succ] at hv2
    rcases Finset.mem_union.mp hv2 with hv1 | hinst
    · exact hv1
    · have hopd : ∀ opd : CyclicOperand Γ t,
          v ∈ evalOperand (evalAt P (j + 1)) opd ↔ v ∈ evalOperand (evalAt P j) opd := by
        rintro (r | G)
        · exact hstab r
        · exact Iff.rfl
      have hinst0 : v ∈ evalInst (evalAt P j) (P i) := by
        cases hop : (P i).op
        · have heq : P i = ⟨.union, (P i).lhs, (P i).rhs⟩ := by
            rcases hP : P i with ⟨op', l, r⟩; rw [hP] at hop; dsimp only at hop; subst hop; rfl
          rw [heq, evalInst_union, Finset.mem_union] at hinst ⊢
          exact hinst.imp (hopd _).mp (hopd _).mp
        · have heq : P i = ⟨.inter, (P i).lhs, (P i).rhs⟩ := by
            rcases hP : P i with ⟨op', l, r⟩; rw [hP] at hop; dsimp only at hop; subst hop; rfl
          rw [heq, evalInst_inter, Finset.mem_inter] at hinst ⊢
          exact ⟨(hopd _).mp hinst.1, (hopd _).mp hinst.2⟩
      rw [evalAt_succ]
      exact Finset.mem_union_right _ hinst0
  · exact fun hv1 ↦ evalAt_subset_succ P (j + 1) i hv1

private theorem evalAt_mem_stabilize_ge {Γ : Type*} [DecidableEq Γ] {t : ℕ}
    (P : CyclicProg Γ t) (v : Γ) {j₀ : ℕ}
    (hstab : ∀ i : Fin t, v ∈ evalAt P (j₀ + 1) i ↔ v ∈ evalAt P j₀ i) :
    ∀ j ≥ j₀, ∀ i : Fin t, v ∈ evalAt P (j + 1) i ↔ v ∈ evalAt P j i := by
  intro j hj
  induction hj with
  | refl => exact hstab
  | @step m _ ih => exact evalAt_mem_stabilize_step P v m ih

/-- **Lemma 16 (`l:convergence`, Convergence of the evaluation procedure)**:
for every cyclic syntactic sequence `P : CyclicProg Γ t` and every `j ≥ t`,
`evalAt P (j + 1) = evalAt P j`. -/
theorem evalAt_eq_of_ge {Γ : Type*} [DecidableEq Γ] {t : ℕ}
    (P : CyclicProg Γ t) {j : ℕ} (hj : t ≤ j) :
    evalAt P (j + 1) = evalAt P j := by
  funext i
  ext v
  suffices h_at_t : ∀ r : Fin t, v ∈ evalAt P (t + 1) r ↔ v ∈ evalAt P t r from
    evalAt_mem_stabilize_ge P v h_at_t j hj i
  by_contra hnot
  let active : ℕ → Finset (Fin t) := fun s ↦ Finset.univ.filter fun r : Fin t ↦ v ∈ evalAt P s r
  have hsub : ∀ s : ℕ, active s ⊆ active (s + 1) := fun s r hr ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, evalAt_subset_succ P s r (Finset.mem_filter.mp hr).2⟩
  have hstrict : ∀ s ≤ t, active s ≠ active (s + 1) := by
    intro s hs heq
    apply hnot
    have hstab_s : ∀ r : Fin t, v ∈ evalAt P (s + 1) r ↔ v ∈ evalAt P s r := by
      intro r
      have hiff := Finset.ext_iff.mp heq r
      simpa [active] using hiff.symm
    exact evalAt_mem_stabilize_ge P v hstab_s t hs
  have hcard_grow : ∀ s ≤ t + 1, s ≤ (active s).card := by
    intro s hs
    induction s with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hssub : active m ⊂ active (m + 1) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub m, hstrict m (by omega)⟩
      have hlt : (active m).card < (active (m + 1)).card := Finset.card_lt_card hssub
      have ihm := ih (by omega)
      omega
  have hbig : t + 1 ≤ (active (t + 1)).card := hcard_grow (t + 1) (le_refl _)
  have hsmall : (active (t + 1)).card ≤ t := by
    calc (active (t + 1)).card ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_le_univ _
      _ = t := Fintype.card_fin t
  omega

/-- Every round `j ≥ t` produces the exact same wire state as round `t`. -/
theorem evalAt_eq_evalAt_t {Γ : Type*} [DecidableEq Γ] {t : ℕ}
    (P : CyclicProg Γ t) {j : ℕ} (hj : t ≤ j) :
    evalAt P j = evalAt P t := by
  induction hj with
  | refl => rfl
  | @step m hm ih => rw [evalAt_eq_of_ge P hm, ih]

/-- Knaster–Tarski post-fixed-point upper bound for `evalAt`: if `evalInst target (P i) ⊆ target i`
for every wire `i`, then `evalAt P j i ⊆ target i` at every round `j`. -/
theorem evalAt_subset_of_postfixed {Γ : Type*} [DecidableEq Γ] {t : ℕ}
    (P : CyclicProg Γ t) {target : Fin t → Finset Γ}
    (hpost : ∀ i : Fin t, evalInst target (P i) ⊆ target i) :
    ∀ (j : ℕ) (i : Fin t), evalAt P j i ⊆ target i := by
  intro j
  induction j with
  | zero => intro _; exact Finset.empty_subset _
  | succ m ih =>
    intro i
    rw [evalAt_succ]
    exact Finset.union_subset (ih i) (Finset.Subset.trans (evalInst_mono ih (P i)) (hpost i))

/-- Exact fixed-point gate equation at convergence round `t`:
`evalAt P t i = evalInst (evalAt P t) (P i)` for every wire `i : Fin t`. -/
theorem evalAt_t_eq_evalInst {Γ : Type*} [DecidableEq Γ] {t : ℕ}
    (P : CyclicProg Γ t) (i : Fin t) :
    evalAt P t i = evalInst (evalAt P t) (P i) := by
  apply Finset.Subset.antisymm
  · have hall : ∀ j : ℕ, ∀ r : Fin t, evalAt P j r ⊆ evalInst (evalAt P t) (P r) := by
      intro j
      induction j with
      | zero => intro _; exact Finset.empty_subset _
      | succ m ih =>
        intro r
        have hle_t : ∀ u : Fin t, evalAt P m u ⊆ evalAt P t u := by
          intro u
          by_cases hmt : m ≤ t
          · exact evalAt_mono P hmt u
          · rw [evalAt_eq_evalAt_t P (by omega : t ≤ m)]
        rw [evalAt_succ]
        exact Finset.union_subset (ih r) (evalInst_mono hle_t (P r))
    exact hall t i
  · have hconv := congrFun (evalAt_eq_of_ge P (le_refl t)) i
    rw [evalAt_succ] at hconv
    rw [← hconv]
    exact Finset.subset_union_right

/-! ## 3. Cyclic Complexity Measures in `ℕ∞` and Acyclic Embedding -/

/-- `P : CyclicProg Γ t` (`0 < t`) generates `A` from `B` if all external generators lie
in `B` and the output wire `t - 1` stabilizes to `A`. -/
def CyclicGenerates {Γ : Type*} [DecidableEq Γ]
    (B : Finset (Finset Γ)) (A : Finset Γ) {t : ℕ} (ht : 0 < t) (P : CyclicProg Γ t) : Prop :=
  CyclicUsesGens B P ∧
  ∃ j₀ : ℕ, ∀ j ≥ j₀, evalAt P j ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ = A

/-- `CyclicGenerates B A ht P` holds iff `P` uses generators from `B` and evaluates to `A`
at round `t`. -/
theorem cyclicGenerates_iff_evalAt_t {Γ : Type*} [DecidableEq Γ]
    (B : Finset (Finset Γ)) (A : Finset Γ) {t : ℕ} (ht : 0 < t) (P : CyclicProg Γ t) :
    CyclicGenerates B A ht P ↔
      CyclicUsesGens B P ∧ evalAt P t ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ = A := by
  constructor
  · rintro ⟨hgens, j₀, hj₀⟩
    refine ⟨hgens, ?_⟩
    have hm : t ≤ max t j₀ := le_max_left t j₀
    rw [← evalAt_eq_evalAt_t P hm]
    exact hj₀ (max t j₀) (le_max_right t j₀)
  · rintro ⟨hgens, heval⟩
    refine ⟨hgens, t, fun j hj ↦ ?_⟩
    rw [evalAt_eq_evalAt_t P hj, heval]

/-- `A` is cyclic-reachable from `B` if some finite cyclic sequence generates `A` from `B`. -/
def CyclicReachable {Γ : Type*} [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) : Prop :=
  ∃ (t : ℕ) (ht : 0 < t) (P : CyclicProg Γ t), CyclicGenerates B A ht P

/-- Unfolding characterization of `CyclicReachable`. -/
theorem cyclicReachable_iff {Γ : Type*} [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) :
    CyclicReachable A B ↔
      ∃ (t : ℕ) (ht : 0 < t) (P : CyclicProg Γ t), CyclicGenerates B A ht P := by rfl

/-- Bundled witness of a cyclic syntactic sequence generating `A` from `B`. -/
structure CyclicWitness {Γ : Type*} [DecidableEq Γ]
    (B : Finset (Finset Γ)) (A : Finset Γ) where
  /-- Length `t > 0` of the cyclic syntactic sequence. -/
  len : ℕ
  /-- Positivity of `len`. -/
  len_pos : 0 < len
  /-- The cyclic program of length `len`. -/
  prog : CyclicProg Γ len
  /-- Proof that `prog` generates `A` from `B`. -/
  generates : CyclicGenerates B A len_pos prog

/-- Cyclic discrete complexity `D^∘(A | B) ∈ ℕ⁺ ∪ {∞}`: minimum length `t ≥ 1` of a cyclic
sequence generating `A` from `B`, or `⊤` if none exists. -/
noncomputable def cyclicDiscComp {Γ : Type*} [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) : ℕ∞ :=
  ⨅ w : CyclicWitness B A, (w.len : ℕ∞)

/-- Cyclic intersection complexity `D_∩^∘(A | B) ∈ ℕ ∪ {∞}`: minimum number of intersection
instructions in a cyclic sequence generating `A` from `B`, or `⊤` if none exists. -/
noncomputable def cyclicInterComp {Γ : Type*} [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) : ℕ∞ :=
  ⨅ w : CyclicWitness B A, (cyclicInterCount w.prog : ℕ∞)

/-- Any cyclic generating program gives an upper bound on `cyclicDiscComp`. -/
theorem cyclicDiscComp_le {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {t : ℕ} {ht : 0 < t} {P : CyclicProg Γ t}
    (hP : CyclicGenerates B A ht P) :
    cyclicDiscComp A B ≤ t :=
  iInf_le (fun w : CyclicWitness B A ↦ (w.len : ℕ∞)) ⟨t, ht, P, hP⟩

/-- A lower bound on `cyclicDiscComp` holds iff it bounds every cyclic generating program. -/
theorem le_cyclicDiscComp_iff {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {m : ℕ∞} :
    m ≤ cyclicDiscComp A B ↔
      ∀ (t : ℕ) (ht : 0 < t) (P : CyclicProg Γ t), CyclicGenerates B A ht P → m ≤ t := by
  simp only [cyclicDiscComp, le_iInf_iff]
  exact ⟨fun h t ht P hP ↦ h ⟨t, ht, P, hP⟩, fun h w ↦ h w.len w.len_pos w.prog w.generates⟩

/-- Any cyclic generating program gives an upper bound on `cyclicInterComp`. -/
theorem cyclicInterComp_le {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {t : ℕ} {ht : 0 < t} {P : CyclicProg Γ t}
    (hP : CyclicGenerates B A ht P) :
    cyclicInterComp A B ≤ cyclicInterCount P :=
  iInf_le (fun w : CyclicWitness B A ↦ (cyclicInterCount w.prog : ℕ∞)) ⟨t, ht, P, hP⟩

/-- A lower bound on `cyclicInterComp` holds iff it bounds every cyclic generating program. -/
theorem le_cyclicInterComp_iff {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {m : ℕ∞} :
    m ≤ cyclicInterComp A B ↔
      ∀ (t : ℕ) (ht : 0 < t) (P : CyclicProg Γ t),
        CyclicGenerates B A ht P → m ≤ cyclicInterCount P := by
  simp only [cyclicInterComp, le_iInf_iff]
  exact ⟨fun h t ht P hP ↦ h ⟨t, ht, P, hP⟩, fun h w ↦ h w.len w.len_pos w.prog w.generates⟩

/-- `cyclicInterComp A B` is finite iff `CyclicReachable A B`. -/
theorem cyclicInterComp_ne_top_iff {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} :
    cyclicInterComp A B ≠ ⊤ ↔ CyclicReachable A B := by
  rw [cyclicInterComp, ENat.iInf_natCast_ne_top]
  exact ⟨fun ⟨w⟩ ↦ ⟨w.len, w.len_pos, w.prog, w.generates⟩,
    fun ⟨t, ht, P, hP⟩ ↦ ⟨⟨t, ht, P, hP⟩⟩⟩

/-- Every cyclic-reachable target attains its minimum cyclic intersection complexity. -/
theorem exists_cyclicGenerates_interCount_eq_cyclicInterComp {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} (h : CyclicReachable A B) :
    ∃ (t : ℕ) (ht : 0 < t) (P : CyclicProg Γ t),
      CyclicGenerates B A ht P ∧ (cyclicInterCount P : ℕ∞) = cyclicInterComp A B := by
  have : Nonempty (CyclicWitness B A) := by
    rcases h with ⟨t, ht, P, hP⟩; exact ⟨⟨t, ht, P, hP⟩⟩
  obtain ⟨w, hw⟩ :=
    ENat.exists_eq_iInf (fun w : CyclicWitness B A ↦ (cyclicInterCount w.prog : ℕ∞))
  exact ⟨w.len, w.len_pos, w.prog, w.generates, hw⟩

/-- Every operand of step `i` in a valid acyclic sequence `P` comes from `B` or an earlier step. -/
private theorem endPool_take_mem {Γ : Type*} [DecidableEq Γ]
    (B : Finset (Finset Γ)) (P : List (GenStep Γ)) (hv : ValidSteps B P) :
    ∀ (i : ℕ) (hi : i < P.length),
      (P[i].lhs ∈ B ∨ ∃ (r : ℕ) (hr : r < i), P[i].lhs = (P[r]'(Nat.lt_trans hr hi)).eval) ∧
      (P[i].rhs ∈ B ∨ ∃ (r : ℕ) (hr : r < i), P[i].rhs = (P[r]'(Nat.lt_trans hr hi)).eval) := by
  have hpool : ∀ (avail : Finset (Finset Γ)) (Q : List (GenStep Γ)),
      ValidSteps avail Q →
      ∀ (i : ℕ) (hi : i < Q.length),
        (Q[i].lhs ∈ avail ∨
          ∃ (r : ℕ) (hr : r < i), Q[i].lhs = (Q[r]'(Nat.lt_trans hr hi)).eval) ∧
        (Q[i].rhs ∈ avail ∨
          ∃ (r : ℕ) (hr : r < i), Q[i].rhs = (Q[r]'(Nat.lt_trans hr hi)).eval) := by
    intro avail Q hvQ
    induction Q generalizing avail with
    | nil => intro i hi; exact absurd hi (Nat.not_lt_zero i)
    | cons s rest ih =>
      rw [validSteps_cons] at hvQ
      rcases hvQ with ⟨hl, hr, hrest⟩
      intro i hi
      cases i with
      | zero => exact ⟨Or.inl hl, Or.inl hr⟩
      | succ m =>
        have hm : m < rest.length := Nat.lt_of_succ_lt_succ hi
        rcases ih (insert s.eval avail) hrest m hm with ⟨hml, hmr⟩
        refine ⟨?_, ?_⟩
        · rcases hml with hins | ⟨r, hrm, heq⟩
          · rcases Finset.mem_insert.mp hins with hse | hb
            · exact Or.inr ⟨0, Nat.zero_lt_succ m, hse⟩
            · exact Or.inl hb
          · exact Or.inr ⟨r + 1, Nat.succ_lt_succ hrm, heq⟩
        · rcases hmr with hins | ⟨r, hrm, heq⟩
          · rcases Finset.mem_insert.mp hins with hse | hb
            · exact Or.inr ⟨0, Nat.zero_lt_succ m, hse⟩
            · exact Or.inl hb
          · exact Or.inr ⟨r + 1, Nat.succ_lt_succ hrm, heq⟩
  exact hpool B P hv

/-- Every acyclic generation sequence `P` embeds as an acyclic `CyclicProg` of the same length
and the exact same intersection count. -/
theorem cyclicGenerates_of_generatesFrom {Γ : Type*} [DecidableEq Γ]
    {B : Finset (Finset Γ)} {A : Finset Γ} {P : List (GenStep Γ)}
    (hP : GeneratesFrom B A P) :
    ∃ (t : ℕ) (ht : 0 < t) (Pc : CyclicProg Γ t),
      CyclicGenerates B A ht Pc ∧ t = P.length ∧ cyclicInterCount Pc = interCount P := by
  classical
  rcases (generatesFrom_iff B A P).mp hP with ⟨hne, hv, hlast⟩
  let t := P.length
  have ht : 0 < t := List.length_pos_iff_ne_nil.mpr hne
  have hdeps := endPool_take_mem B P hv
  let mkOpd : (i : Fin t) → (X : Finset Γ) →
      (X ∈ B ∨ ∃ (r : ℕ) (hr : r < i.val),
        X = (P[r]'(Nat.lt_trans hr i.isLt)).eval) →
      CyclicOperand Γ t := fun i X h ↦
    if hB : X ∈ B then .inr X
    else
      let hex : ∃ (r : ℕ), ∃ (hr : r < i.val), X = (P[r]'(Nat.lt_trans hr i.isLt)).eval :=
        h.resolve_left hB
      .inl ⟨Classical.choose hex, Nat.lt_trans (Classical.choose_spec hex).choose i.isLt⟩
  let Pc : CyclicProg Γ t := fun i ↦
    { op := (P[i.val]'i.isLt).op
      lhs := mkOpd i (P[i.val]'i.isLt).lhs (hdeps i.val i.isLt).1
      rhs := mkOpd i (P[i.val]'i.isLt).rhs (hdeps i.val i.isLt).2 }
  have hgens : CyclicUsesGens B Pc := by
    intro i
    refine ⟨?_, ?_⟩ <;> intro G hG <;> dsimp only [Pc, mkOpd] at hG
    · split_ifs at hG with hB; cases hG; exact hB
    · split_ifs at hG with hB; cases hG; exact hB
  have heval_i : ∀ (m : ℕ) (hm : m < t), evalAt Pc t ⟨m, hm⟩ = (P[m]'hm).eval := by
    intro m
    refine Nat.strong_induction_on m fun k ih hk ↦ ?_
    rw [evalAt_t_eq_evalInst]
    have hopd_eq : ∀ (X : Finset Γ)
        (h : X ∈ B ∨ ∃ (r : ℕ) (hr : r < k), X = (P[r]'(Nat.lt_trans hr hk)).eval),
        evalOperand (evalAt Pc t) (mkOpd ⟨k, hk⟩ X h) = X := by
      intro X h
      dsimp only [mkOpd]
      split_ifs with hB
      · rfl
      · dsimp only [evalOperand]
        let hex : ∃ (r : ℕ), ∃ (hr : r < k), X = (P[r]'(Nat.lt_trans hr hk)).eval :=
          h.resolve_left hB
        have hrk : Classical.choose hex < k := (Classical.choose_spec hex).choose
        have hXeq : X = (P[Classical.choose hex]'(Nat.lt_trans hrk hk)).eval :=
          (Classical.choose_spec hex).choose_spec
        rw [ih (Classical.choose hex) hrk (Nat.lt_trans hrk hk), ← hXeq]
    have hL := hopd_eq _ (hdeps k hk).1
    have hR := hopd_eq _ (hdeps k hk).2
    rcases hPk : P[k]'hk with ⟨op, l, r⟩
    cases op
    · have hPc : Pc ⟨k, hk⟩ = ⟨.union, mkOpd ⟨k, hk⟩ (P[k]'hk).lhs (hdeps k hk).1,
          mkOpd ⟨k, hk⟩ (P[k]'hk).rhs (hdeps k hk).2⟩ := by simp [Pc, hPk]
      rw [hPc, evalInst_union, hL, hR, hPk, GenStep.eval_union]
    · have hPc : Pc ⟨k, hk⟩ = ⟨.inter, mkOpd ⟨k, hk⟩ (P[k]'hk).lhs (hdeps k hk).1,
          mkOpd ⟨k, hk⟩ (P[k]'hk).rhs (hdeps k hk).2⟩ := by simp [Pc, hPk]
      rw [hPc, evalInst_inter, hL, hR, hPk, GenStep.eval_inter]
  have hout : evalAt Pc t ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ = A := by
    rw [heval_i (t - 1) (Nat.sub_lt ht Nat.one_pos), ← List.getLast_eq_getElem hne, hlast]
  have hcnt : cyclicInterCount Pc = interCount P := by
    rw [cyclicInterCount_eq]
    have hcard_list : ∀ (L : List (GenStep Γ)),
        (Finset.univ.filter fun i : Fin L.length ↦ (L[i.val]'i.isLt).op == .inter).card =
          interCount L := by
      intro L
      induction L with
      | nil => simp
      | cons s rest ih =>
        rw [interCount_cons]
        have hbij : (Finset.univ.filter fun i : Fin (s :: rest).length ↦
            ((s :: rest)[i.val]'i.isLt).op == .inter) =
            (if s.op == .inter then {0} else ∅) ∪
            ((Finset.univ.filter fun j : Fin rest.length ↦
              (rest[j.val]'j.isLt).op == .inter).image Fin.succ) := by
          ext i
          refine Fin.cases ?_ ?_ i
          · cases hs : s.op <;> simp [hs]
          · intro j; cases hs : s.op <;> simp
        rw [hbij, Finset.card_union_of_disjoint]
        · rw [Finset.card_image_of_injective _ (Fin.succ_injective _), ih]
          cases hs : s.op <;> simp
        · rw [Finset.disjoint_left]
          intro i hi₁ hi₂
          rcases Finset.mem_image.mp hi₂ with ⟨j, _, rfl⟩
          cases hs : s.op <;> simp [hs] at hi₁
    exact hcard_list P
  exact ⟨t, ht, Pc, (cyclicGenerates_iff_evalAt_t B A ht Pc).mpr ⟨hgens, hout⟩, rfl, hcnt⟩

/-- Every reachable target is cyclic-reachable. -/
theorem cyclicReachable_of_reachableFrom {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} (h : ReachableFrom A B) :
    CyclicReachable A B := by
  rcases (reachableFrom_iff A B).mp h with ⟨P, hP⟩
  rcases cyclicGenerates_of_generatesFrom hP with ⟨t, ht, Pc, hPc, _, _⟩
  exact ⟨t, ht, Pc, hPc⟩

/-- **Corollary 17 (lower half, `c:circ_versus_disc`)**:
for every `A` and `B`, `D_∩^∘(A | B) ≤ D_∩(A | B)`. -/
theorem cyclicInterComp_le_interComp {Γ : Type*} [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) :
    cyclicInterComp A B ≤ interComp A B := by
  rw [le_interComp_iff]
  intro P hP
  rcases cyclicGenerates_of_generatesFrom hP with ⟨_, _, Pc, hPc, _, hcnt⟩
  simpa [hcnt] using cyclicInterComp_le hPc

/-- Cyclic discrete complexity never exceeds acyclic discrete complexity:
`D^∘(A | B) ≤ D(A | B)`. -/
theorem cyclicDiscComp_le_discComp {Γ : Type*} [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) :
    cyclicDiscComp A B ≤ discComp A B := by
  rw [le_discComp_iff]
  intro P hP
  rcases cyclicGenerates_of_generatesFrom hP with ⟨t, ht, Pc, hPc, rfl, _⟩
  exact cyclicDiscComp_le hPc

/-! ## 4. Canonical `k`-Rule Monotone Propagation Engine (`PropSpec`) -/

/-- Canonical finite specification of a `k`-rule monotone propagation network over `B`:
`2k + 1` subsets of `B` (`baseE`, `baseH`, `baseOut`) and `2k + 1` subsets of `Fin k`
(`ruleE`, `ruleH`, `ruleOut`). -/
@[ext] structure PropSpec {Γ : Type*} (B : Finset (Finset Γ)) (k : ℕ) where
  /-- Generators feeding into the left union of intersection rule `i`. -/
  baseE : Fin k → ({G : Finset Γ // G ∈ B} → Bool)
  /-- Generators feeding into the right union of intersection rule `i`. -/
  baseH : Fin k → ({G : Finset Γ // G ∈ B} → Bool)
  /-- Generators feeding directly into the output union. -/
  baseOut : {G : Finset Γ // G ∈ B} → Bool
  /-- Earlier/cyclic intersection rules feeding into the left union of rule `i`. -/
  ruleE : Fin k → (Fin k → Bool)
  /-- Earlier/cyclic intersection rules feeding into the right union of rule `i`. -/
  ruleH : Fin k → (Fin k → Bool)
  /-- Intersection rules feeding into the output union. -/
  ruleOut : Fin k → Bool

/-- Evaluate a generator-subset selector `sel : {G // G ∈ B} → Bool` as `⋃_{g : sel g} g`. -/
def evalBaseSel {Γ : Type*} [DecidableEq Γ] {B : Finset (Finset Γ)}
    (sel : {G : Finset Γ // G ∈ B} → Bool) : Finset Γ :=
  (B.attach.filter fun g ↦ sel g).biUnion Subtype.val

/-- Membership characterization of `evalBaseSel`. -/
@[simp] theorem mem_evalBaseSel {Γ : Type*} [DecidableEq Γ] {B : Finset (Finset Γ)}
    (sel : {G : Finset Γ // G ∈ B} → Bool) (x : Γ) :
    x ∈ evalBaseSel sel ↔ ∃ g : {G : Finset Γ // G ∈ B}, sel g = true ∧ x ∈ g.1 := by
  simp [evalBaseSel]

/-- Left union input `P_i` of rule `i` in `PropSpec`. -/
def evalPropLHS {Γ : Type*} [DecidableEq Γ] {B : Finset (Finset Γ)} {k : ℕ}
    (S : PropSpec B k) (F : Fin k → Finset Γ) (i : Fin k) : Finset Γ :=
  evalBaseSel (S.baseE i) ∪ (Finset.univ.filter fun j : Fin k ↦ S.ruleE i j).biUnion F

/-- Right union input `Q_i` of rule `i` in `PropSpec`. -/
def evalPropRHS {Γ : Type*} [DecidableEq Γ] {B : Finset (Finset Γ)} {k : ℕ}
    (S : PropSpec B k) (F : Fin k → Finset Γ) (i : Fin k) : Finset Γ :=
  evalBaseSel (S.baseH i) ∪ (Finset.univ.filter fun j : Fin k ↦ S.ruleH i j).biUnion F

/-- Unfolding equality for `evalPropLHS`. -/
theorem evalPropLHS_eq {Γ : Type*} [DecidableEq Γ] {B : Finset (Finset Γ)} {k : ℕ}
    (S : PropSpec B k) (F : Fin k → Finset Γ) (i : Fin k) :
    evalPropLHS S F i =
      evalBaseSel (S.baseE i) ∪ (Finset.univ.filter fun j : Fin k ↦ S.ruleE i j).biUnion F := by
  rfl

/-- Unfolding equality for `evalPropRHS`. -/
theorem evalPropRHS_eq {Γ : Type*} [DecidableEq Γ] {B : Finset (Finset Γ)} {k : ℕ}
    (S : PropSpec B k) (F : Fin k → Finset Γ) (i : Fin k) :
    evalPropRHS S F i =
      evalBaseSel (S.baseH i) ∪ (Finset.univ.filter fun j : Fin k ↦ S.ruleH i j).biUnion F := by
  rfl

/-- Membership characterization of `evalPropLHS`. -/
theorem mem_evalPropLHS {Γ : Type*} [DecidableEq Γ] {B : Finset (Finset Γ)} {k : ℕ}
    (S : PropSpec B k) (F : Fin k → Finset Γ) (i : Fin k) (x : Γ) :
    x ∈ evalPropLHS S F i ↔
      (∃ g : {G : Finset Γ // G ∈ B}, S.baseE i g = true ∧ x ∈ g.1) ∨
      (∃ j : Fin k, S.ruleE i j = true ∧ x ∈ F j) := by
  simp [evalPropLHS]

/-- Membership characterization of `evalPropRHS`. -/
theorem mem_evalPropRHS {Γ : Type*} [DecidableEq Γ] {B : Finset (Finset Γ)} {k : ℕ}
    (S : PropSpec B k) (F : Fin k → Finset Γ) (i : Fin k) (x : Γ) :
    x ∈ evalPropRHS S F i ↔
      (∃ g : {G : Finset Γ // G ∈ B}, S.baseH i g = true ∧ x ∈ g.1) ∨
      (∃ j : Fin k, S.ruleH i j = true ∧ x ∈ F j) := by
  simp [evalPropRHS]

/-- Synchronous monotone rule-firing step for `PropSpec`. -/
def propStep {Γ : Type*} [DecidableEq Γ] {B : Finset (Finset Γ)} {k : ℕ}
    (S : PropSpec B k) (F : Fin k → Finset Γ) : Fin k → Finset Γ :=
  fun i ↦ F i ∪ (evalPropLHS S F i ∩ evalPropRHS S F i)

/-- State of the `k` intersection rules after `r` rounds, starting from `∅`. -/
def propAt {Γ : Type*} [DecidableEq Γ] {B : Finset (Finset Γ)} {k : ℕ}
    (S : PropSpec B k) : ℕ → (Fin k → Finset Γ)
  | 0 => fun _ ↦ ∅
  | r + 1 => propStep S (propAt S r)

/-- At round `0`, all `propAt` sets are empty. -/
@[simp] theorem propAt_zero {Γ : Type*} [DecidableEq Γ] {B : Finset (Finset Γ)} {k : ℕ}
    (S : PropSpec B k) (i : Fin k) : propAt S 0 i = ∅ := by rfl

/-- Step recurrence for `propAt`. -/
@[simp] theorem propAt_succ {Γ : Type*} [DecidableEq Γ] {B : Finset (Finset Γ)} {k : ℕ}
    (S : PropSpec B k) (r : ℕ) (i : Fin k) :
    propAt S (r + 1) i =
      propAt S r i ∪ (evalPropLHS S (propAt S r) i ∩ evalPropRHS S (propAt S r) i) := by rfl

/-- Final output set `Out = BaseOut ∪ ⋃_{j : ruleOut j} F_j^{(k)}` after `k` rounds. -/
def evalPropSpec {Γ : Type*} [DecidableEq Γ] {B : Finset (Finset Γ)} {k : ℕ}
    (S : PropSpec B k) : Finset Γ :=
  evalBaseSel S.baseOut ∪
    (Finset.univ.filter fun j : Fin k ↦ S.ruleOut j).biUnion (propAt S k)

/-- Unfolding equality for `evalPropSpec`. -/
theorem evalPropSpec_eq {Γ : Type*} [DecidableEq Γ] {B : Finset (Finset Γ)} {k : ℕ}
    (S : PropSpec B k) :
    evalPropSpec S =
      evalBaseSel S.baseOut ∪
        (Finset.univ.filter fun j : Fin k ↦ S.ruleOut j).biUnion (propAt S k) := by
  rfl

/-- Membership characterization of `evalPropSpec`. -/
theorem mem_evalPropSpec {Γ : Type*} [DecidableEq Γ] {B : Finset (Finset Γ)} {k : ℕ}
    (S : PropSpec B k) (x : Γ) :
    x ∈ evalPropSpec S ↔
      (∃ g : {G : Finset Γ // G ∈ B}, S.baseOut g = true ∧ x ∈ g.1) ∨
      (∃ j : Fin k, S.ruleOut j = true ∧ x ∈ propAt S k j) := by
  simp [evalPropSpec]

/-- Monotonicity of `propAt` from round `r` to `r + 1`. -/
theorem propAt_subset_succ {Γ : Type*} [DecidableEq Γ] {B : Finset (Finset Γ)} {k : ℕ}
    (S : PropSpec B k) (r : ℕ) (i : Fin k) :
    propAt S r i ⊆ propAt S (r + 1) i := by
  rw [propAt_succ]; exact Finset.subset_union_left

/-- Convergence of `propAt` in at most `k` rounds: `propAt S (k + 1) = propAt S k`. -/
theorem propAt_eq_of_ge {Γ : Type*} [DecidableEq Γ] {B : Finset (Finset Γ)} {k : ℕ}
    (S : PropSpec B k) : propAt S (k + 1) = propAt S k := by
  funext i
  ext v
  have hstep : ∀ r : ℕ,
      (∀ u : Fin k, v ∈ propAt S (r + 1) u ↔ v ∈ propAt S r u) →
      (∀ u : Fin k, v ∈ propAt S (r + 2) u ↔ v ∈ propAt S (r + 1) u) := by
    intro r hstab u
    constructor
    · intro hv2
      rw [propAt_succ] at hv2
      rcases Finset.mem_union.mp hv2 with hv1 | hint
      · exact hv1
      · rcases Finset.mem_inter.mp hint with ⟨hl, hr⟩
        have hl0 : v ∈ evalPropLHS S (propAt S r) u := by
          rw [mem_evalPropLHS] at hl ⊢
          exact hl.imp id fun ⟨j, hj, hvj⟩ ↦ ⟨j, hj, (hstab j).mp hvj⟩
        have hr0 : v ∈ evalPropRHS S (propAt S r) u := by
          rw [mem_evalPropRHS] at hr ⊢
          exact hr.imp id fun ⟨j, hj, hvj⟩ ↦ ⟨j, hj, (hstab j).mp hvj⟩
        rw [propAt_succ]
        exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hl0, hr0⟩)
    · exact fun hv1 ↦ propAt_subset_succ S (r + 1) u hv1
  have hge : ∀ r₀ : ℕ,
      (∀ u : Fin k, v ∈ propAt S (r₀ + 1) u ↔ v ∈ propAt S r₀ u) →
      ∀ r ≥ r₀, ∀ u : Fin k, v ∈ propAt S (r + 1) u ↔ v ∈ propAt S r u := by
    intro r₀ h0 r hr
    induction hr with
    | refl => exact h0
    | @step m _ ih => exact hstep m ih
  suffices hall : ∀ u : Fin k, v ∈ propAt S (k + 1) u ↔ v ∈ propAt S k u from hall i
  by_contra hnot
  let active : ℕ → Finset (Fin k) := fun r ↦ Finset.univ.filter fun u : Fin k ↦ v ∈ propAt S r u
  have hsub : ∀ r : ℕ, active r ⊆ active (r + 1) := fun r u hu ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ u,
      propAt_subset_succ S r u (Finset.mem_filter.mp hu).2⟩
  have hstrict : ∀ r ≤ k, active r ≠ active (r + 1) := by
    intro r hr heq
    apply hnot
    have hstab_r : ∀ u : Fin k, v ∈ propAt S (r + 1) u ↔ v ∈ propAt S r u := by
      intro u
      have hiff := Finset.ext_iff.mp heq u
      simpa [active] using hiff.symm
    exact hge r hstab_r k hr
  have hgrow : ∀ r ≤ k + 1, r ≤ (active r).card := by
    intro r hr
    induction r with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hssub : active m ⊂ active (m + 1) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub m, hstrict m (by omega)⟩
      have hlt : (active m).card < (active (m + 1)).card := Finset.card_lt_card hssub
      have ihm := ih (by omega)
      omega
  have hbig : k + 1 ≤ (active (k + 1)).card := hgrow (k + 1) (le_refl _)
  have hsmall : (active (k + 1)).card ≤ k := by
    calc (active (k + 1)).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
      _ = k := Fintype.card_fin k
  omega

/-- Every `PropSpec B k` can be evaluated acyclically from `insert ∅ B` using at most
`k ^ 2` intersections and at most `k ^ 2 * (2 * (B.card + k) + 4) + (B.card + k) + 1`
total steps. -/
theorem propSpec_acyclic_bounds {Γ : Type*} [DecidableEq Γ]
    {B : Finset (Finset Γ)} {k : ℕ} (S : PropSpec B k) :
    ∃ P : List (GenStep Γ),
      ValidSteps (insert ∅ B) P ∧
      evalPropSpec S ∈ endPool (insert ∅ B) P ∧
      interCount P ≤ k ^ 2 ∧
      P.length ≤ k ^ 2 * (2 * (B.card + k) + 4) + (B.card + k) + 1 := by
  have hbase_zero : ∀ (avail : Finset (Finset Γ)), insert ∅ B ⊆ avail →
      ∀ (sel : {G : Finset Γ // G ∈ B} → Bool),
        ∃ Q : List (GenStep Γ),
          ValidSteps avail Q ∧ evalBaseSel sel ∈ endPool avail Q ∧
          interCount Q = 0 ∧ Q.length ≤ B.card := by
    intro avail hsub sel
    obtain ⟨Q, hv, hm, hc, hlen⟩ := mem_endPool_biUnion_zero_inter_of_empty avail
      (hsub (Finset.mem_insert_self ∅ B))
      (B.attach.filter fun g ↦ sel g) Subtype.val
      (fun g _ ↦ hsub (Finset.mem_insert_of_mem g.2))
    refine ⟨Q, hv, hm, hc, hlen.trans ?_⟩
    calc (B.attach.filter fun g ↦ sel g).card ≤ B.attach.card := Finset.card_filter_le _ _
      _ = B.card := Finset.card_attach
  have hone_rule : ∀ (avail : Finset (Finset Γ)) (F : Fin k → Finset Γ),
      insert ∅ B ⊆ avail → (∀ j : Fin k, F j ∈ avail) →
      ∀ i : Fin k,
        ∃ Q : List (GenStep Γ),
          ValidSteps avail Q ∧
          propStep S F i ∈ endPool avail Q ∧
          interCount Q ≤ 1 ∧
          Q.length ≤ 2 * (B.card + k) + 4 := by
    intro avail F hsub hF i
    obtain ⟨Q₁, hv₁, hm₁, hc₁, hl₁⟩ := hbase_zero avail hsub (S.baseE i)
    have hsub₁ := Finset.Subset.trans hsub (subset_endPool avail Q₁)
    obtain ⟨Q₂, hv₂, hm₂, hc₂, hl₂⟩ := mem_endPool_biUnion_zero_inter_of_empty (endPool avail Q₁)
      (hsub₁ (Finset.mem_insert_self ∅ B))
      (Finset.univ.filter fun j : Fin k ↦ S.ruleE i j) F
      (fun j _ ↦ subset_endPool avail Q₁ (hF j))
    have hl₂k : Q₂.length ≤ k := hl₂.trans (by
      calc (Finset.univ.filter fun j : Fin k ↦ S.ruleE i j).card
          ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
        _ = k := Fintype.card_fin k)
    let pool₂ := endPool (endPool avail Q₁) Q₂
    let sL : GenStep Γ := ⟨.union, evalBaseSel (S.baseE i),
      (Finset.univ.filter fun j : Fin k ↦ S.ruleE i j).biUnion F⟩
    have hsL_eval : sL.eval = evalPropLHS S F i := GenStep.eval_union _ _
    let pool₃ := insert sL.eval pool₂
    have hsub₃ : insert ∅ B ⊆ pool₃ :=
      Finset.Subset.trans (Finset.Subset.trans hsub₁ (subset_endPool _ Q₂))
        (Finset.subset_insert _ _)
    obtain ⟨Q₄, hv₄, hm₄, hc₄, hl₄⟩ := hbase_zero pool₃ hsub₃ (S.baseH i)
    have hsub₄ := Finset.Subset.trans hsub₃ (subset_endPool pool₃ Q₄)
    obtain ⟨Q₅, hv₅, hm₅, hc₅, hl₅⟩ := mem_endPool_biUnion_zero_inter_of_empty (endPool pool₃ Q₄)
      (hsub₄ (Finset.mem_insert_self ∅ B))
      (Finset.univ.filter fun j : Fin k ↦ S.ruleH i j) F
      (fun j _ ↦ subset_endPool pool₃ Q₄
        (Finset.mem_insert_of_mem (subset_endPool _ Q₂ (subset_endPool avail Q₁ (hF j)))))
    have hl₅k : Q₅.length ≤ k := hl₅.trans (by
      calc (Finset.univ.filter fun j : Fin k ↦ S.ruleH i j).card
          ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
        _ = k := Fintype.card_fin k)
    let pool₅ := endPool (endPool pool₃ Q₄) Q₅
    let sR : GenStep Γ := ⟨.union, evalBaseSel (S.baseH i),
      (Finset.univ.filter fun j : Fin k ↦ S.ruleH i j).biUnion F⟩
    have hsR_eval : sR.eval = evalPropRHS S F i := GenStep.eval_union _ _
    let sI : GenStep Γ := ⟨.inter, sL.eval, sR.eval⟩
    let sU : GenStep Γ := ⟨.union, F i, sI.eval⟩
    have hsU_eval : sU.eval = propStep S F i := by
      simp [sU, sI, hsL_eval, hsR_eval, propStep]
    let Qall := Q₁ ++ Q₂ ++ [sL] ++ Q₄ ++ Q₅ ++ [sR, sI, sU]
    have hv_all : ValidSteps avail Qall := by
      dsimp only [Qall]
      rw [validSteps_append, validSteps_append, validSteps_append,
          validSteps_append, validSteps_append]
      refine ⟨⟨⟨⟨⟨hv₁, hv₂⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [endPool_append, validSteps_singleton]
        exact ⟨subset_endPool _ Q₂ hm₁, hm₂⟩
      · simpa [endPool_append, pool₂, pool₃] using hv₄
      · simpa [endPool_append, pool₂, pool₃] using hv₅
      · have hp₅ : endPool avail (Q₁ ++ Q₂ ++ [sL] ++ Q₄ ++ Q₅) = pool₅ := by
          simp [endPool_append, pool₂, pool₃, pool₅]
        rw [hp₅, validSteps_cons, validSteps_cons, validSteps_singleton]
        have hmL₅ : sL.eval ∈ pool₅ :=
          subset_endPool _ Q₅ (subset_endPool pool₃ Q₄ (Finset.mem_insert_self _ _))
        have hFi₅ : F i ∈ pool₅ :=
          subset_endPool _ Q₅ (subset_endPool pool₃ Q₄
            (Finset.mem_insert_of_mem (subset_endPool _ Q₂ (subset_endPool avail Q₁ (hF i)))))
        exact ⟨subset_endPool _ Q₅ hm₄, hm₅,
          Finset.mem_insert_of_mem hmL₅, Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hFi₅), Finset.mem_insert_self _ _⟩
    have hmem_all : propStep S F i ∈ endPool avail Qall := by
      dsimp only [Qall]
      rw [endPool_append, endPool_cons, endPool_cons, endPool_cons, endPool_nil, hsU_eval]
      exact Finset.mem_insert_self _ _
    have hcnt_all : interCount Qall ≤ 1 := by
      dsimp only [Qall]
      simp [hc₁, hc₂, hc₄, hc₅, sL, sR, sI, sU]
    have hlen_all : Qall.length ≤ 2 * (B.card + k) + 4 := by
      simp only [Qall, List.length_append, List.length_cons, List.length_nil]
      omega
    exact ⟨Qall, hv_all, hmem_all, hcnt_all, hlen_all⟩
  have hround : ∀ (avail : Finset (Finset Γ)) (F : Fin k → Finset Γ),
      insert ∅ B ⊆ avail → (∀ j : Fin k, F j ∈ avail) →
      ∀ L : List (Fin k),
        ∃ Q : List (GenStep Γ),
          ValidSteps avail Q ∧
          (∀ i ∈ L, propStep S F i ∈ endPool avail Q) ∧
          interCount Q ≤ L.length ∧
          Q.length ≤ L.length * (2 * (B.card + k) + 4) := by
    intro avail F hsub hF L
    induction L generalizing avail with
    | nil => exact ⟨[], by simp, fun _ h ↦ absurd h List.not_mem_nil, by simp, by simp⟩
    | cons i tl ih =>
      obtain ⟨Q₁, hv₁, hm₁, hc₁, hl₁⟩ := hone_rule avail F hsub hF i
      have hsub₁ := Finset.Subset.trans hsub (subset_endPool avail Q₁)
      have hF₁ : ∀ j : Fin k, F j ∈ endPool avail Q₁ :=
        fun j ↦ subset_endPool avail Q₁ (hF j)
      obtain ⟨Q₂, hv₂, hm₂, hc₂, hl₂⟩ := ih (endPool avail Q₁) hsub₁ hF₁
      refine ⟨Q₁ ++ Q₂, (validSteps_append avail Q₁ Q₂).mpr ⟨hv₁, hv₂⟩, ?_, ?_, ?_⟩
      · intro u hu
        rw [endPool_append]
        rcases List.mem_cons.mp hu with rfl | hutl
        · exact subset_endPool _ Q₂ hm₁
        · exact hm₂ u hutl
      · rw [interCount_append, List.length_cons]; omega
      · rw [List.length_append, List.length_cons, Nat.succ_mul]; omega
  have hiter : ∀ r : ℕ,
      ∃ P : List (GenStep Γ),
        ValidSteps (insert ∅ B) P ∧
        (∀ i : Fin k, propAt S r i ∈ endPool (insert ∅ B) P) ∧
        interCount P ≤ r * k ∧
        P.length ≤ r * k * (2 * (B.card + k) + 4) := by
    intro r
    induction r with
    | zero =>
      exact ⟨[], by simp,
        fun _ ↦ by rw [propAt_zero, endPool_nil]; exact Finset.mem_insert_self ∅ B,
        by simp, by simp⟩
    | succ m ih =>
      obtain ⟨P₁, hv₁, hm₁, hc₁, hl₁⟩ := ih
      obtain ⟨P₂, hv₂, hm₂, hc₂, hl₂⟩ := hround (endPool (insert ∅ B) P₁) (propAt S m)
        (subset_endPool (insert ∅ B) P₁) hm₁ (List.finRange k)
      refine ⟨P₁ ++ P₂, (validSteps_append _ P₁ P₂).mpr ⟨hv₁, hv₂⟩, ?_, ?_, ?_⟩
      · intro i
        rw [endPool_append]
        exact hm₂ i (List.mem_finRange i)
      · rw [List.length_finRange] at hc₂
        rw [interCount_append]
        calc interCount P₁ + interCount P₂ ≤ m * k + k := Nat.add_le_add hc₁ hc₂
          _ = (m + 1) * k := by ring
      · rw [List.length_finRange] at hl₂
        rw [List.length_append]
        calc P₁.length + P₂.length
            ≤ m * k * (2 * (B.card + k) + 4) + k * (2 * (B.card + k) + 4) := Nat.add_le_add hl₁ hl₂
          _ = (m + 1) * k * (2 * (B.card + k) + 4) := by ring
  obtain ⟨Pk, hvk, hmk, hck, hlk⟩ := hiter k
  have hsubk := subset_endPool (insert ∅ B) Pk
  obtain ⟨Qo₁, hvo₁, hmo₁, hco₁, hlo₁⟩ := hbase_zero (endPool (insert ∅ B) Pk) hsubk S.baseOut
  have hsubo₁ := Finset.Subset.trans hsubk (subset_endPool _ Qo₁)
  obtain ⟨Qo₂, hvo₂, hmo₂, hco₂, hlo₂⟩ :=
    mem_endPool_biUnion_zero_inter_of_empty (endPool (endPool (insert ∅ B) Pk) Qo₁)
      (hsubo₁ (Finset.mem_insert_self ∅ B))
      (Finset.univ.filter fun j : Fin k ↦ S.ruleOut j) (propAt S k)
      (fun j _ ↦ subset_endPool _ Qo₁ (hmk j))
  have hlo₂k : Qo₂.length ≤ k := hlo₂.trans (by
    calc (Finset.univ.filter fun j : Fin k ↦ S.ruleOut j).card
        ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
      _ = k := Fintype.card_fin k)
  let sOut : GenStep Γ := ⟨.union, evalBaseSel S.baseOut,
    (Finset.univ.filter fun j : Fin k ↦ S.ruleOut j).biUnion (propAt S k)⟩
  let Pfinal := Pk ++ Qo₁ ++ Qo₂ ++ [sOut]
  refine ⟨Pfinal, ?_, ?_, ?_, ?_⟩
  · dsimp only [Pfinal]
    rw [validSteps_append, validSteps_append, validSteps_append]
    refine ⟨⟨⟨hvk, hvo₁⟩, ?_⟩, ?_⟩
    · simpa [endPool_append] using hvo₂
    · rw [endPool_append, endPool_append, validSteps_singleton]
      exact ⟨subset_endPool _ Qo₂ hmo₁, hmo₂⟩
  · dsimp only [Pfinal]
    have hsOut : sOut.eval = evalPropSpec S := GenStep.eval_union _ _
    rw [endPool_append, endPool_cons, endPool_nil, hsOut]
    exact Finset.mem_insert_self _ _
  · dsimp only [Pfinal]
    have hcnt_eq : interCount (Pk ++ Qo₁ ++ Qo₂ ++ [sOut]) = interCount Pk := by
      simp [hco₁, hco₂, sOut]
    rw [hcnt_eq]
    calc interCount Pk ≤ k * k := hck
      _ = k ^ 2 := by ring
  · dsimp only [Pfinal]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hsq : k * k = k ^ 2 := by ring
    rw [hsq] at hlk
    omega

end Papers.arxiv_2503_14117
