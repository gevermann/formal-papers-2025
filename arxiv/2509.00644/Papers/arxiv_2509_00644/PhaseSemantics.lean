module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Suzuki, Katsuhiko Sano, "Undecidability
   of Linear Logics without Weakening", arXiv:2509.00644, https://arxiv.org/abs/2509.00644.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.LinearLogic.CLL.PhaseSemantics.Basic
public import Papers.arxiv_2509_00644.Syntax

/-!
# Phase Semantics and Soundness of Classical Linear Logic

This module formalizes Section 2.2 of Suzuki and Sano, *Undecidability of Linear Logics without
Weakening* (`arXiv:2509.00644`), reusing the canonical phase space and fact carriers
`Cslib.Logic.CLL.PhaseSpace` and `Cslib.Logic.CLL.PhaseSpace.Fact` from `Cslib`:

* `idempotentsOne`: the submonoid $\mathcal{I} = \{i \in {\sim\sim}\{1\} \mid i \cdot i = i\}$
  of idempotents in $[\mathbf{1}]$;
* `PhaseModel`, `interp`, `interpTensor`, `interpParr`, and `IsTrue`;
* `proposition_closure` (Proposition `\ref{closure}`, `main.tex:336-344`);
* `proposition_soundness` and `proposition_soundness_formula`
  (Proposition `\ref{soundness}`, `main.tex:358-360`);
* `lemma_inclusion` (Lemma `\ref{inclusion}`, `main.tex:363-365`).
-/

public section

namespace Papers.arxiv_2509_00644

open scoped Pointwise
open Cslib.Logic.CLL

universe u v

/-! ## Idempotents and Exponential Operations on Facts -/

/-- The set $\mathcal{I} = \{i \in {\sim\sim}\{1\} \mid i \cdot i = i\}$ of idempotent elements
belonging to the unit fact ${\sim\sim}\{1\}$ (Section 2.2, `main.tex:348`). -/
@[expose]
def idempotentsOne (M : Type u) [PhaseSpace M] : Set M :=
  {i | i ∈ (1 : PhaseSpace.Fact M) ∧ i * i = i}

/-- Characterization of `(1 : PhaseSpace.Fact M)` as the biorthogonal closure ${\sim\sim}\{1\}$. -/
theorem coe_one_fact_eq_biorth_singleton (M : Type u) [PhaseSpace M] :
    ((1 : PhaseSpace.Fact M) : Set M) =
      PhaseSpace.orthogonal (PhaseSpace.orthogonal ({(1 : M)} : Set M)) := by
  rw [PhaseSpace.orth_one_eq_bot]
  rfl

/-- `1` belongs to `idempotentsOne M`. -/
theorem one_mem_idempotentsOne (M : Type u) [PhaseSpace M] : (1 : M) ∈ idempotentsOne M :=
  ⟨PhaseSpace.one_mem_one, mul_one 1⟩

/-- `idempotentsOne M` is closed under multiplication. -/
theorem mul_mem_idempotentsOne {M : Type u} [PhaseSpace M] {x y : M}
    (hx : x ∈ idempotentsOne M) (hy : y ∈ idempotentsOne M) : x * y ∈ idempotentsOne M := by
  refine ⟨PhaseSpace.mul_mem_one hx.1 hy.1, ?_⟩
  calc
    (x * y) * (x * y) = (x * x) * (y * y) := by ac_rfl
    _ = x * y := by rw [hx.2, hy.2]

/-- The exponential fact $[\oc A] = {\sim\sim}([A] \cap \mathcal{I})$ using `idempotentsOne M`
(Section 2.2, `main.tex:354`). -/
@[expose]
def factBang {M : Type u} [PhaseSpace M] (X : PhaseSpace.Fact M) : PhaseSpace.Fact M :=
  PhaseSpace.dualFact (PhaseSpace.orthogonal ((X : Set M) ∩ idempotentsOne M))

/-- The dual exponential fact $[\wn A] = {\sim}({\sim}[A] \cap \mathcal{I})$ using
`idempotentsOne M` (Section 2.2, `main.tex:354`). -/
@[expose]
def factQuest {M : Type u} [PhaseSpace M] (X : PhaseSpace.Fact M) : PhaseSpace.Fact M :=
  PhaseSpace.dualFact (PhaseSpace.orthogonal (X : Set M) ∩ idempotentsOne M)

/-- Carrier of `factBang X`. -/
theorem coe_factBang {M : Type u} [PhaseSpace M] (X : PhaseSpace.Fact M) :
    ((factBang X : PhaseSpace.Fact M) : Set M) =
      PhaseSpace.orthogonal (PhaseSpace.orthogonal ((X : Set M) ∩ idempotentsOne M)) :=
  rfl

/-- Carrier of `factQuest X`. -/
theorem coe_factQuest {M : Type u} [PhaseSpace M] (X : PhaseSpace.Fact M) :
    ((factQuest X : PhaseSpace.Fact M) : Set M) =
      PhaseSpace.orthogonal (PhaseSpace.orthogonal (X : Set M) ∩ idempotentsOne M) :=
  rfl

/-- Negation duality `(factQuest X)ᗮ = factBang Xᗮ`. -/
theorem neg_factQuest {M : Type u} [PhaseSpace M] (X : PhaseSpace.Fact M) :
    PhaseSpace.Fact.neg (factQuest X) = factBang (PhaseSpace.Fact.neg X) :=
  SetLike.coe_injective rfl

/-- Negation duality `(factBang X)ᗮ = factQuest Xᗮ`. -/
theorem neg_factBang {M : Type u} [PhaseSpace M] (X : PhaseSpace.Fact M) :
    PhaseSpace.Fact.neg (factBang X) = factQuest (PhaseSpace.Fact.neg X) := by
  refine SetLike.coe_injective ?_
  change PhaseSpace.orthogonal
      (PhaseSpace.orthogonal (PhaseSpace.orthogonal ((X : Set M) ∩ idempotentsOne M))) =
    PhaseSpace.orthogonal (PhaseSpace.orthogonal (PhaseSpace.orthogonal (X : Set M)) ∩
      idempotentsOne M)
  rw [PhaseSpace.triple_orth, ← X.eq]

/-! ## Proposition `\ref{closure}` (`main.tex:336-344`) -/

/-- **Proposition `\ref{closure}`** (cf. Okada 1998, Lemma 1; `main.tex:336-344` of
`arXiv:2509.00644`): in any phase space, the biorthogonal closure ${\sim\sim}$ is extensive,
idempotent, monotone, and satisfies ${\sim\sim}X \cdot {\sim\sim}Y \subseteq {\sim\sim}(XY)$. -/
theorem proposition_closure {M : Type u} [PhaseSpace M] (X Y : Set M) :
    (X ⊆ PhaseSpace.orthogonal (PhaseSpace.orthogonal X)) ∧
    (PhaseSpace.orthogonal (PhaseSpace.orthogonal
      (PhaseSpace.orthogonal (PhaseSpace.orthogonal X))) ⊆
      PhaseSpace.orthogonal (PhaseSpace.orthogonal X)) ∧
    (X ⊆ Y → PhaseSpace.orthogonal (PhaseSpace.orthogonal X) ⊆
      PhaseSpace.orthogonal (PhaseSpace.orthogonal Y)) ∧
    (PhaseSpace.orthogonal (PhaseSpace.orthogonal X) *
      PhaseSpace.orthogonal (PhaseSpace.orthogonal Y) ⊆
      PhaseSpace.orthogonal (PhaseSpace.orthogonal (X * Y))) := by
  refine ⟨PhaseSpace.orth_extensive X, ?_, ?_, PhaseSpace.Fact.tensor_assoc_aux⟩
  · rw [PhaseSpace.triple_orth]
  · intro hXY
    exact PhaseSpace.orth_antitone (PhaseSpace.orth_antitone hXY)

/-! ## Phase Models and Formula Interpretation -/

/-- A phase model $\mathcal{P} = ((\mathcal{M}, \bot), v)$ consists of a phase space `M` together
with a valuation assigning a fact `val p` to each propositional variable `p`
(Section 2.2, `main.tex:346`). -/
@[ext]
structure PhaseModel (M : Type u) [PhaseSpace M] (α : Type v) : Type (max u v) where
  /-- Valuation assigning a fact to each propositional variable. -/
  val : α → PhaseSpace.Fact M

/-- Interpretation $[\cdot]_{\mathcal{P}} : \mathcal{L} \to \mathrm{Fact}(\mathcal{M})$ of
classical linear logic formulas in a phase model `P` (Section 2.2, `main.tex:348-355`). -/
@[expose]
def interp {M : Type u} [PhaseSpace M] {α : Type v}
    (P : PhaseModel M α) : Formula α → PhaseSpace.Fact M
  | .var p => P.val p
  | .one => 1
  | .bot => ⊥
  | .top => ⊤
  | .zero => 0
  | .neg A => PhaseSpace.Fact.neg (interp P A)
  | .tensor A B => PhaseSpace.Fact.tensor (interp P A) (interp P B)
  | .parr A B => PhaseSpace.Fact.parr (interp P A) (interp P B)
  | .amp A B => PhaseSpace.Fact.withh (interp P A) (interp P B)
  | .oplus A B => PhaseSpace.Fact.oplus (interp P A) (interp P B)
  | .lolli A B => PhaseSpace.Fact.linImpl (interp P A) (interp P B)
  | .bang A => factBang (interp P A)
  | .quest A => factQuest (interp P A)

/-- A formula $A \in \mathcal{L}$ is true in a phase model $\mathcal{P}$ if
$1 \in [A]_{\mathcal{P}}$ (Section 2.2, `main.tex:356`). -/
def IsTrue {M : Type u} [PhaseSpace M] {α : Type v}
    (P : PhaseModel M α) (A : Formula α) : Prop :=
  (interp P A).IsValid

/-- Characterization of `IsTrue`. -/
theorem isTrue_iff {M : Type u} [PhaseSpace M] {α : Type v}
    (P : PhaseModel M α) (A : Formula α) :
    IsTrue P A ↔ (1 : M) ∈ interp P A :=
  Iff.rfl

/-- Truth of an additive conjunction $A \with B$ in a phase model. -/
theorem isTrue_amp_iff {M : Type u} [PhaseSpace M] {α : Type v}
    (P : PhaseModel M α) (A B : Formula α) :
    IsTrue P (.amp A B) ↔ IsTrue P A ∧ IsTrue P B :=
  Iff.rfl

/-- Truth of a linear implication $A \multimap B$ in a phase model is equivalent to
$[A]_{\mathcal{P}} \subseteq [B]_{\mathcal{P}}$. -/
theorem isTrue_lolli_iff {M : Type u} [PhaseSpace M] {α : Type v}
    (P : PhaseModel M α) (A B : Formula α) :
    IsTrue P (.lolli A B) ↔ interp P A ≤ interp P B := by
  rw [isTrue_iff, interp, PhaseSpace.Fact.linImpl_iff_implies]
  constructor
  · intro h x hx
    have h1x := h x hx
    rwa [one_mul] at h1x
  · intro h x hx
    rw [one_mul]
    exact h hx

/-- If $A$ is true in a phase model $\mathcal{P}$, then $\oc A$ is true in $\mathcal{P}$. -/
theorem isTrue_bang_of_isTrue {M : Type u} [PhaseSpace M] {α : Type v}
    (P : PhaseModel M α) {A : Formula α} (hA : IsTrue P A) :
    IsTrue P (.bang A) :=
  PhaseSpace.orth_extensive _ ⟨hA, one_mem_idempotentsOne M⟩

private theorem tensor_comm_op {M : Type u} [PhaseSpace M] :
    Std.Commutative (PhaseSpace.Fact.tensor (P := M)) :=
  ⟨fun _ _ => PhaseSpace.Fact.tensor_comm⟩

private theorem tensor_assoc_op {M : Type u} [PhaseSpace M] :
    Std.Associative (PhaseSpace.Fact.tensor (P := M)) :=
  ⟨fun _ _ _ => PhaseSpace.Fact.tensor_assoc⟩

private theorem parr_comm_op {M : Type u} [PhaseSpace M] :
    Std.Commutative (PhaseSpace.Fact.parr (P := M)) :=
  ⟨fun _ _ => PhaseSpace.Fact.par_comm _ _⟩

private theorem parr_assoc_op {M : Type u} [PhaseSpace M] :
    Std.Associative (PhaseSpace.Fact.parr (P := M)) :=
  ⟨fun _ _ _ => PhaseSpace.Fact.par_assoc⟩

/-- Interpretation $[\bigotimes \Gamma]_{\mathcal{P}}$ of the multiplicative conjunction of a
finite multiset of formulas (Section 2.2, `main.tex:356`). -/
def interpTensor {M : Type u} [PhaseSpace M] {α : Type v}
    (P : PhaseModel M α) (Γ : Multiset (Formula α)) : PhaseSpace.Fact M :=
  let _ := tensor_comm_op (M := M)
  let _ := tensor_assoc_op (M := M)
  Multiset.fold PhaseSpace.Fact.tensor 1 (Γ.map (interp P))

/-- Interpretation $[\bigparr \Delta]_{\mathcal{P}}$ of the multiplicative disjunction of a
finite multiset of formulas (Section 2.2, `main.tex:356`). -/
def interpParr {M : Type u} [PhaseSpace M] {α : Type v}
    (P : PhaseModel M α) (Δ : Multiset (Formula α)) : PhaseSpace.Fact M :=
  let _ := parr_comm_op (M := M)
  let _ := parr_assoc_op (M := M)
  Multiset.fold PhaseSpace.Fact.parr ⊥ (Δ.map (interp P))

@[simp]
theorem interpTensor_zero {M : Type u} [PhaseSpace M] {α : Type v} (P : PhaseModel M α) :
    interpTensor P 0 = 1 := by
  let _ := tensor_comm_op (M := M)
  let _ := tensor_assoc_op (M := M)
  simp only [interpTensor, Multiset.map_zero, Multiset.fold_zero]

@[simp]
theorem interpTensor_cons {M : Type u} [PhaseSpace M] {α : Type v}
    (P : PhaseModel M α) (A : Formula α) (Γ : Multiset (Formula α)) :
    interpTensor P (A ::ₘ Γ) = PhaseSpace.Fact.tensor (interp P A) (interpTensor P Γ) := by
  let _ := tensor_comm_op (M := M)
  let _ := tensor_assoc_op (M := M)
  simp only [interpTensor, Multiset.map_cons, Multiset.fold_cons_left]

@[simp]
theorem interpTensor_singleton {M : Type u} [PhaseSpace M] {α : Type v}
    (P : PhaseModel M α) (A : Formula α) :
    interpTensor P {A} = interp P A := by
  rw [← Multiset.cons_zero, interpTensor_cons, interpTensor_zero, PhaseSpace.Fact.tensor_one]

@[simp]
theorem interpTensor_add {M : Type u} [PhaseSpace M] {α : Type v}
    (P : PhaseModel M α) (Γ Γ' : Multiset (Formula α)) :
    interpTensor P (Γ + Γ') = PhaseSpace.Fact.tensor (interpTensor P Γ) (interpTensor P Γ') := by
  induction Γ using Multiset.induction_on with
  | empty => simp only [Multiset.zero_add, interpTensor_zero, PhaseSpace.Fact.one_tensor]
  | cons A Γ ih =>
      rw [Multiset.cons_add, interpTensor_cons, interpTensor_cons, ih,
        PhaseSpace.Fact.tensor_assoc]

@[simp]
theorem interpParr_zero {M : Type u} [PhaseSpace M] {α : Type v} (P : PhaseModel M α) :
    interpParr P 0 = ⊥ := by
  let _ := parr_comm_op (M := M)
  let _ := parr_assoc_op (M := M)
  simp only [interpParr, Multiset.map_zero, Multiset.fold_zero]

@[simp]
theorem interpParr_cons {M : Type u} [PhaseSpace M] {α : Type v}
    (P : PhaseModel M α) (A : Formula α) (Δ : Multiset (Formula α)) :
    interpParr P (A ::ₘ Δ) = PhaseSpace.Fact.parr (interp P A) (interpParr P Δ) := by
  let _ := parr_comm_op (M := M)
  let _ := parr_assoc_op (M := M)
  simp only [interpParr, Multiset.map_cons, Multiset.fold_cons_left]

@[simp]
theorem interpParr_singleton {M : Type u} [PhaseSpace M] {α : Type v}
    (P : PhaseModel M α) (A : Formula α) :
    interpParr P {A} = interp P A := by
  rw [← Multiset.cons_zero, interpParr_cons, interpParr_zero, PhaseSpace.Fact.par_bot]

@[simp]
theorem interpParr_add {M : Type u} [PhaseSpace M] {α : Type v}
    (P : PhaseModel M α) (Δ Δ' : Multiset (Formula α)) :
    interpParr P (Δ + Δ') = PhaseSpace.Fact.parr (interpParr P Δ) (interpParr P Δ') := by
  induction Δ using Multiset.induction_on with
  | empty => simp only [Multiset.zero_add, interpParr_zero, PhaseSpace.Fact.bot_par]
  | cons A Δ ih =>
      rw [Multiset.cons_add, interpParr_cons, interpParr_cons, ih, PhaseSpace.Fact.par_assoc]

/-! ## Algebraic Helpers for Soundness -/

private theorem tensor_le_iff_le_parr_neg {M : Type u} [PhaseSpace M]
    (X Y Z : PhaseSpace.Fact M) :
    PhaseSpace.Fact.tensor X Y ≤ Z ↔ X ≤ PhaseSpace.Fact.parr (PhaseSpace.Fact.neg Y) Z := by
  change PhaseSpace.orthogonal (PhaseSpace.orthogonal ((X : Set M) * (Y : Set M))) ⊆ (Z : Set M) ↔
    (X : Set M) ⊆ PhaseSpace.orthogonal
      (PhaseSpace.orthogonal (PhaseSpace.orthogonal (Y : Set M)) *
        PhaseSpace.orthogonal (Z : Set M))
  rw [PhaseSpace.dual_dual_subset_Fact_iff, ← Y.eq]
  constructor
  · intro h x hx w hw
    rcases Set.mem_mul.mp hw with ⟨y, hy, z, hz, rfl⟩
    rw [← mul_assoc, mul_comm (x * y) z]
    exact hz (x * y) (h (Set.mul_mem_mul hx hy))
  · intro h w hw
    rcases Set.mem_mul.mp hw with ⟨x, hx, y, hy, rfl⟩
    apply PhaseSpace.of_Fact
    intro z hz
    rw [mul_comm (x * y) z, mul_comm x y, ← mul_assoc, mul_comm z y, mul_comm (y * z) x]
    exact h hx (y * z) (Set.mul_mem_mul hy hz)

private theorem le_parr_iff_tensor_neg_le {M : Type u} [PhaseSpace M]
    (X Y Z : PhaseSpace.Fact M) :
    X ≤ PhaseSpace.Fact.parr Y Z ↔
      PhaseSpace.Fact.tensor X (PhaseSpace.Fact.neg Y) ≤ Z := by
  rw [tensor_le_iff_le_parr_neg, PhaseSpace.Fact.neg_neg]

private theorem tensor_cut {M : Type u} [PhaseSpace M]
    {X Y A Z W : PhaseSpace.Fact M}
    (h₁ : X ≤ PhaseSpace.Fact.parr A Y) (h₂ : PhaseSpace.Fact.tensor A Z ≤ W) :
    PhaseSpace.Fact.tensor X Z ≤ PhaseSpace.Fact.parr Y W := by
  rw [le_parr_iff_tensor_neg_le] at h₁
  rw [PhaseSpace.Fact.par_comm Y W, le_parr_iff_tensor_neg_le, PhaseSpace.Fact.tensor_assoc]
  have h₅ : PhaseSpace.Fact.tensor Z (PhaseSpace.Fact.neg W) ≤ PhaseSpace.Fact.neg A := by
    rw [PhaseSpace.Fact.tensor_comm, tensor_le_iff_le_parr_neg,
      ← PhaseSpace.Fact.neg_tensor, PhaseSpace.Fact.neg_le_neg_iff, PhaseSpace.Fact.tensor_comm]
    exact h₂
  exact (PhaseSpace.Fact.tensor_le_tensor le_rfl h₅).trans h₁

private theorem tensor_parr_distrib_left {M : Type u} [PhaseSpace M]
    (X Y Z : PhaseSpace.Fact M) :
    PhaseSpace.Fact.tensor (PhaseSpace.Fact.parr X Y) Z ≤
      PhaseSpace.Fact.parr X (PhaseSpace.Fact.tensor Y Z) := by
  rw [le_parr_iff_tensor_neg_le,
    PhaseSpace.Fact.tensor_comm (X := PhaseSpace.Fact.parr X Y) (Y := Z),
    PhaseSpace.Fact.tensor_assoc, PhaseSpace.Fact.tensor_comm (X := Z)]
  have h : PhaseSpace.Fact.tensor (PhaseSpace.Fact.parr X Y) (PhaseSpace.Fact.neg X) ≤ Y := by
    rw [← le_parr_iff_tensor_neg_le]
  exact PhaseSpace.Fact.tensor_le_tensor h le_rfl

private theorem factBang_le_one {M : Type u} [PhaseSpace M] (X : PhaseSpace.Fact M) :
    factBang X ≤ 1 := by
  change PhaseSpace.orthogonal (PhaseSpace.orthogonal ((X : Set M) ∩ idempotentsOne M)) ⊆
    ((1 : PhaseSpace.Fact M) : Set M)
  rw [PhaseSpace.dual_dual_subset_Fact_iff]
  intro x hx
  exact hx.2.1

private theorem factBang_le_self {M : Type u} [PhaseSpace M] (X : PhaseSpace.Fact M) :
    factBang X ≤ X := by
  change PhaseSpace.orthogonal (PhaseSpace.orthogonal ((X : Set M) ∩ idempotentsOne M)) ⊆
    (X : Set M)
  rw [PhaseSpace.dual_dual_subset_Fact_iff]
  exact Set.inter_subset_left

private theorem factBang_le_tensor_self {M : Type u} [PhaseSpace M] (X : PhaseSpace.Fact M) :
    factBang X ≤ PhaseSpace.Fact.tensor (factBang X) (factBang X) := by
  change PhaseSpace.orthogonal (PhaseSpace.orthogonal ((X : Set M) ∩ idempotentsOne M)) ⊆
    ((PhaseSpace.Fact.tensor (factBang X) (factBang X) : PhaseSpace.Fact M) : Set M)
  rw [PhaseSpace.dual_dual_subset_Fact_iff]
  intro x hx
  have hmem : x ∈ factBang X := PhaseSpace.orth_extensive _ hx
  have hmul : x * x ∈ (factBang X : Set M) * (factBang X : Set M) :=
    Set.mul_mem_mul hmem hmem
  rw [hx.2.2] at hmul
  exact PhaseSpace.Fact.mul_subset_tensor hmul

private theorem factQuest_eq_neg_bang_neg {M : Type u} [PhaseSpace M] (X : PhaseSpace.Fact M) :
    factQuest X = PhaseSpace.Fact.neg (factBang (PhaseSpace.Fact.neg X)) := by
  rw [neg_factBang, PhaseSpace.Fact.neg_neg]

private theorem le_factBang_of_submonoid {M : Type u} [PhaseSpace M]
    (S : Set M) (hS : S ⊆ idempotentsOne M)
    {Y : PhaseSpace.Fact M} (hY : S ⊆ (Y : Set M)) :
    PhaseSpace.orthogonal (PhaseSpace.orthogonal S) ⊆ (factBang Y : Set M) := by
  rw [PhaseSpace.dual_dual_subset_Fact_iff]
  intro x hx
  exact PhaseSpace.orth_extensive _ ⟨hY hx, hS hx⟩

private theorem interpTensor_bang_eq_biorth_sub {M : Type u} [PhaseSpace M] {α : Type v}
    (P : PhaseModel M α) (Γ : Multiset (Formula α)) :
    ∃ S : Set M, S ⊆ idempotentsOne M ∧
      ((interpTensor P (Γ.map .bang) : PhaseSpace.Fact M) : Set M) =
        PhaseSpace.orthogonal (PhaseSpace.orthogonal S) := by
  induction Γ using Multiset.induction_on with
  | empty =>
      refine ⟨{1}, ?_, ?_⟩
      · intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        exact one_mem_idempotentsOne M
      · simp only [Multiset.map_zero, interpTensor_zero]
        exact coe_one_fact_eq_biorth_singleton M
  | cons A Γ ih =>
      rcases ih with ⟨S, hS, hEq⟩
      refine ⟨((interp P A : Set M) ∩ idempotentsOne M) * S, ?_, ?_⟩
      · intro x hx
        rcases Set.mem_mul.mp hx with ⟨a, ha, s, hs, rfl⟩
        exact mul_mem_idempotentsOne ha.2 (hS hs)
      · rw [Multiset.map_cons, interpTensor_cons]
        change PhaseSpace.orthogonal (PhaseSpace.orthogonal
          (((factBang (interp P A) : PhaseSpace.Fact M) : Set M) *
            ((interpTensor P (Γ.map .bang) : PhaseSpace.Fact M) : Set M))) =
          PhaseSpace.orthogonal (PhaseSpace.orthogonal
            (((interp P A : Set M) ∩ idempotentsOne M) * S))
        rw [coe_factBang, hEq]
        refine Set.Subset.antisymm ?_ ?_
        · rw [PhaseSpace.dual_dual_subset_dual_iff]
          exact PhaseSpace.Fact.tensor_assoc_aux
        · exact PhaseSpace.orth_antitone (PhaseSpace.orth_antitone
            (Set.mul_subset_mul (PhaseSpace.orth_extensive _) (PhaseSpace.orth_extensive _)))

private theorem neg_interpParr_quest {M : Type u} [PhaseSpace M] {α : Type v}
    (P : PhaseModel M α) (Δ : Multiset (Formula α)) :
    PhaseSpace.Fact.neg (interpParr P (Δ.map .quest)) =
      interpTensor P (Δ.map fun B => .bang (.neg B)) := by
  induction Δ using Multiset.induction_on with
  | empty =>
      simp only [Multiset.map_zero, interpParr_zero, interpTensor_zero, PhaseSpace.Fact.neg_bot]
  | cons B Δ ih =>
      rw [Multiset.map_cons, Multiset.map_cons, interpParr_cons, interpTensor_cons,
        PhaseSpace.Fact.neg_par, ih]
      change PhaseSpace.Fact.tensor (PhaseSpace.Fact.neg (factQuest (interp P B))) _ =
        PhaseSpace.Fact.tensor (factBang (PhaseSpace.Fact.neg (interp P B))) _
      rw [neg_factQuest]

/-! ## Proposition `\ref{soundness}` (`main.tex:358-360`) -/

/-- **Proposition `\ref{soundness}`** (cf. Okada 1998, Theorem 1; `main.tex:358-360` of
`arXiv:2509.00644`): $\mathbf{CLL}$ is sound for phase semantics; every provable sequent
$\Gamma \Rightarrow \Delta$ satisfies $[\bigotimes \Gamma]_{\mathcal{P}} \subseteq
[\bigparr \Delta]_{\mathcal{P}}$ in every phase model $\mathcal{P}$. -/
theorem proposition_soundness {M : Type u} [PhaseSpace M] {α : Type v}
    {Γ Δ : Multiset (Formula α)} (h : CLLProvable Γ Δ) (P : PhaseModel M α) :
    interpTensor P Γ ≤ interpParr P Δ := by
  induction h with
  | id A =>
      simp only [interpTensor_singleton, interpParr_singleton, le_refl]
  | cut A _ _ ih₁ ih₂ =>
      simp only [interpTensor_add, interpParr_add]
      rw [interpParr_cons] at ih₁
      rw [interpTensor_cons] at ih₂
      exact tensor_cut ih₁ ih₂
  | negR _ ih =>
      rw [interpTensor_cons, PhaseSpace.Fact.tensor_comm] at ih
      rw [interpParr_cons, interp]
      exact (tensor_le_iff_le_parr_neg _ _ _).mp ih
  | negL _ ih =>
      rw [interpParr_cons] at ih
      rw [interpTensor_cons, interp, PhaseSpace.Fact.tensor_comm]
      exact (le_parr_iff_tensor_neg_le _ _ _).mp ih
  | botR _ ih =>
      rw [interpParr_cons, interp, PhaseSpace.Fact.bot_par]
      exact ih
  | botL =>
      simp only [interpTensor_singleton, interpParr_zero, interp, le_refl]
  | oneR =>
      simp only [interpTensor_zero, interpParr_singleton, interp, le_refl]
  | oneL _ ih =>
      rw [interpTensor_cons, interp, PhaseSpace.Fact.one_tensor]
      exact ih
  | topR Γ Δ =>
      rw [interpParr_cons, interp, PhaseSpace.Fact.top_par]
      intro x _
      exact PhaseSpace.mem_top
  | zeroL Γ Δ =>
      rw [interpTensor_cons, interp, PhaseSpace.Fact.zero_tensor]
      exact PhaseSpace.zero_least_fact (interpParr P Δ).property
  | @tensorR A B Γ Δ Γ' Δ' _ _ ih₁ ih₂ =>
      let a := interp P A
      let b := interp P B
      let g := interpTensor P Γ
      let g' := interpTensor P Γ'
      let d := interpParr P Δ
      let d' := interpParr P Δ'
      have h₁ : g ≤ PhaseSpace.Fact.parr a d := by simpa only [interpParr_cons] using ih₁
      have h₂ : g' ≤ PhaseSpace.Fact.parr b d' := by simpa only [interpParr_cons] using ih₂
      rw [interpTensor_add, interpParr_cons, interpParr_add, interp]
      change PhaseSpace.Fact.tensor g g' ≤
        PhaseSpace.Fact.parr (PhaseSpace.Fact.tensor a b) (PhaseSpace.Fact.parr d d')
      have step1 : PhaseSpace.Fact.tensor g g' ≤
          PhaseSpace.Fact.tensor (PhaseSpace.Fact.parr d a) (PhaseSpace.Fact.parr d' b) := by
        rw [PhaseSpace.Fact.par_comm d a, PhaseSpace.Fact.par_comm d' b]
        exact PhaseSpace.Fact.tensor_le_tensor h₁ h₂
      have step2 : PhaseSpace.Fact.tensor (PhaseSpace.Fact.parr d a) (PhaseSpace.Fact.parr d' b) ≤
          PhaseSpace.Fact.parr d (PhaseSpace.Fact.tensor a (PhaseSpace.Fact.parr d' b)) :=
        tensor_parr_distrib_left d a (PhaseSpace.Fact.parr d' b)
      have step3 : PhaseSpace.Fact.tensor a (PhaseSpace.Fact.parr d' b) ≤
          PhaseSpace.Fact.parr d' (PhaseSpace.Fact.tensor a b) := by
        rw [PhaseSpace.Fact.tensor_comm (X := a), PhaseSpace.Fact.tensor_comm (X := a) (Y := b)]
        exact tensor_parr_distrib_left d' b a
      have step4 : PhaseSpace.Fact.parr d (PhaseSpace.Fact.parr d' (PhaseSpace.Fact.tensor a b)) =
          PhaseSpace.Fact.parr (PhaseSpace.Fact.tensor a b) (PhaseSpace.Fact.parr d d') := by
        rw [← PhaseSpace.Fact.par_assoc, PhaseSpace.Fact.par_comm]
      exact step1.trans (step2.trans ((PhaseSpace.Fact.par_le_par le_rfl step3).trans step4.le))
  | tensorL _ ih =>
      rw [interpTensor_cons, interpTensor_cons] at ih
      rw [interpTensor_cons, interp, PhaseSpace.Fact.tensor_assoc]
      exact ih
  | withR _ _ ih₁ ih₂ =>
      rw [interpParr_cons] at ih₁ ih₂
      rw [interpParr_cons, interp, PhaseSpace.Fact.with_par_distrib]
      exact fun x hx => ⟨ih₁ hx, ih₂ hx⟩
  | withL0 B _ ih =>
      rw [interpTensor_cons] at ih
      rw [interpTensor_cons, interp]
      exact (PhaseSpace.Fact.tensor_le_tensor Set.inter_subset_left le_rfl).trans ih
  | withL1 A _ ih =>
      rw [interpTensor_cons] at ih
      rw [interpTensor_cons, interp]
      exact (PhaseSpace.Fact.tensor_le_tensor Set.inter_subset_right le_rfl).trans ih
  | parrR _ ih =>
      rw [interpParr_cons, interpParr_cons] at ih
      rw [interpParr_cons, interp, PhaseSpace.Fact.par_assoc]
      exact ih
  | @parrL A B Γ Δ Γ' Δ' _ _ ih₁ ih₂ =>
      let a := interp P A
      let b := interp P B
      let g := interpTensor P Γ
      let g' := interpTensor P Γ'
      let d := interpParr P Δ
      let d' := interpParr P Δ'
      have h₁ : PhaseSpace.Fact.tensor a g ≤ d := by simpa only [interpTensor_cons] using ih₁
      have h₂ : PhaseSpace.Fact.tensor b g' ≤ d' := by simpa only [interpTensor_cons] using ih₂
      rw [interpTensor_cons, interpTensor_add, interpParr_add, interp]
      change PhaseSpace.Fact.tensor (PhaseSpace.Fact.parr a b) (PhaseSpace.Fact.tensor g g') ≤
        PhaseSpace.Fact.parr d d'
      have s1 : PhaseSpace.Fact.tensor (PhaseSpace.Fact.parr a b) (PhaseSpace.Fact.tensor g g') =
          PhaseSpace.Fact.tensor g (PhaseSpace.Fact.tensor (PhaseSpace.Fact.parr a b) g') := by
        rw [← PhaseSpace.Fact.tensor_assoc,
          PhaseSpace.Fact.tensor_comm (X := PhaseSpace.Fact.parr a b),
          PhaseSpace.Fact.tensor_assoc]
      have s2 : PhaseSpace.Fact.tensor (PhaseSpace.Fact.parr a b) g' ≤
          PhaseSpace.Fact.parr a (PhaseSpace.Fact.tensor b g') :=
        tensor_parr_distrib_left a b g'
      have s3 : PhaseSpace.Fact.tensor g (PhaseSpace.Fact.parr a d') ≤
          PhaseSpace.Fact.parr d' (PhaseSpace.Fact.tensor a g) := by
        rw [PhaseSpace.Fact.par_comm a d', PhaseSpace.Fact.tensor_comm (X := g)]
        exact tensor_parr_distrib_left d' a g
      rw [s1]
      calc
        PhaseSpace.Fact.tensor g (PhaseSpace.Fact.tensor (PhaseSpace.Fact.parr a b) g')
            ≤ PhaseSpace.Fact.tensor g (PhaseSpace.Fact.parr a (PhaseSpace.Fact.tensor b g')) :=
              PhaseSpace.Fact.tensor_le_tensor le_rfl s2
        _ ≤ PhaseSpace.Fact.tensor g (PhaseSpace.Fact.parr a d') :=
              PhaseSpace.Fact.tensor_le_tensor le_rfl (PhaseSpace.Fact.par_le_par le_rfl h₂)
        _ ≤ PhaseSpace.Fact.parr d' (PhaseSpace.Fact.tensor a g) := s3
        _ ≤ PhaseSpace.Fact.parr d' d := PhaseSpace.Fact.par_le_par le_rfl h₁
        _ = PhaseSpace.Fact.parr d d' := PhaseSpace.Fact.par_comm d' d
  | oplusR0 B _ ih =>
      rw [interpParr_cons] at ih
      rw [interpParr_cons, interp]
      exact ih.trans (PhaseSpace.Fact.par_le_par PhaseSpace.Fact.le_plus_left le_rfl)
  | oplusR1 A _ ih =>
      rw [interpParr_cons] at ih
      rw [interpParr_cons, interp]
      exact ih.trans (PhaseSpace.Fact.par_le_par PhaseSpace.Fact.le_plus_right le_rfl)
  | @oplusL A B Γ Δ _ _ ih₁ ih₂ =>
      rw [interpTensor_cons] at ih₁ ih₂
      rw [interpTensor_cons, interp, PhaseSpace.Fact.plus_tensor_distrib]
      change PhaseSpace.orthogonal (PhaseSpace.orthogonal
        (((PhaseSpace.Fact.tensor (interp P A) (interpTensor P Γ) : PhaseSpace.Fact M) : Set M) ∪
          ((PhaseSpace.Fact.tensor (interp P B) (interpTensor P Γ) : PhaseSpace.Fact M) : Set M))) ⊆
        (interpParr P Δ : Set M)
      rw [PhaseSpace.dual_dual_subset_Fact_iff]
      exact Set.union_subset ih₁ ih₂
  | lolliR _ ih =>
      rw [interpTensor_cons, interpParr_cons] at ih
      rw [interpParr_cons, interp, PhaseSpace.Fact.linImpl_of_par, PhaseSpace.Fact.par_assoc]
      rw [PhaseSpace.Fact.tensor_comm] at ih
      exact (tensor_le_iff_le_parr_neg _ _ _).mp ih
  | @lolliL A B Γ Δ Γ' Δ' _ _ ih₁ ih₂ =>
      let a := interp P A
      let b := interp P B
      let g := interpTensor P Γ
      let g' := interpTensor P Γ'
      let d := interpParr P Δ
      let d' := interpParr P Δ'
      have h₁ : g ≤ PhaseSpace.Fact.parr a d := by simpa only [interpParr_cons] using ih₁
      have h₂ : PhaseSpace.Fact.tensor b g' ≤ d' := by simpa only [interpTensor_cons] using ih₂
      rw [interpTensor_cons, interpTensor_add, interpParr_add, interp,
        PhaseSpace.Fact.linImpl_of_par]
      change PhaseSpace.Fact.tensor (PhaseSpace.Fact.parr (PhaseSpace.Fact.neg a) b)
        (PhaseSpace.Fact.tensor g g') ≤ PhaseSpace.Fact.parr d d'
      rw [← PhaseSpace.Fact.tensor_assoc]
      have s1 : PhaseSpace.Fact.tensor (PhaseSpace.Fact.parr (PhaseSpace.Fact.neg a) b) g ≤
          PhaseSpace.Fact.parr b (PhaseSpace.Fact.tensor (PhaseSpace.Fact.neg a) g) := by
        rw [PhaseSpace.Fact.par_comm]
        exact tensor_parr_distrib_left b (PhaseSpace.Fact.neg a) g
      have s2 : PhaseSpace.Fact.tensor (PhaseSpace.Fact.neg a) g ≤ d := by
        rw [PhaseSpace.Fact.tensor_comm]
        exact (le_parr_iff_tensor_neg_le g a d).mp h₁
      have s3 : PhaseSpace.Fact.tensor (PhaseSpace.Fact.parr b d) g' ≤
          PhaseSpace.Fact.parr d (PhaseSpace.Fact.tensor b g') := by
        rw [PhaseSpace.Fact.par_comm]
        exact tensor_parr_distrib_left d b g'
      calc
        PhaseSpace.Fact.tensor
            (PhaseSpace.Fact.tensor (PhaseSpace.Fact.parr (PhaseSpace.Fact.neg a) b) g) g'
            ≤ PhaseSpace.Fact.tensor
                (PhaseSpace.Fact.parr b (PhaseSpace.Fact.tensor (PhaseSpace.Fact.neg a) g)) g' :=
              PhaseSpace.Fact.tensor_le_tensor s1 le_rfl
        _ ≤ PhaseSpace.Fact.tensor (PhaseSpace.Fact.parr b d) g' :=
              PhaseSpace.Fact.tensor_le_tensor (PhaseSpace.Fact.par_le_par le_rfl s2) le_rfl
        _ ≤ PhaseSpace.Fact.parr d (PhaseSpace.Fact.tensor b g') := s3
        _ ≤ PhaseSpace.Fact.parr d d' := PhaseSpace.Fact.par_le_par le_rfl h₂
  | @bangW A Γ Δ _ ih =>
      rw [interpTensor_cons, interp]
      calc
        PhaseSpace.Fact.tensor (factBang (interp P A)) (interpTensor P Γ)
            ≤ PhaseSpace.Fact.tensor 1 (interpTensor P Γ) :=
              PhaseSpace.Fact.tensor_le_tensor (factBang_le_one _) le_rfl
        _ = interpTensor P Γ := PhaseSpace.Fact.one_tensor
        _ ≤ interpParr P Δ := ih
  | @bangC A Γ Δ _ ih =>
      rw [interpTensor_cons, interpTensor_cons] at ih
      rw [interpTensor_cons, interp]
      calc
        PhaseSpace.Fact.tensor (factBang (interp P A)) (interpTensor P Γ)
            ≤ PhaseSpace.Fact.tensor
                (PhaseSpace.Fact.tensor (factBang (interp P A)) (factBang (interp P A)))
                (interpTensor P Γ) :=
              PhaseSpace.Fact.tensor_le_tensor (factBang_le_tensor_self _) le_rfl
        _ = PhaseSpace.Fact.tensor (factBang (interp P A))
              (PhaseSpace.Fact.tensor (factBang (interp P A)) (interpTensor P Γ)) :=
              PhaseSpace.Fact.tensor_assoc
        _ ≤ interpParr P Δ := ih
  | @bangR A Γ Δ _ ih =>
      rw [interpParr_cons] at ih
      rw [interpParr_cons, interp]
      rw [PhaseSpace.Fact.par_comm, le_parr_iff_tensor_neg_le] at ih ⊢
      rw [neg_interpParr_quest, ← interpTensor_add] at ih ⊢
      have hmap : Γ.map Formula.bang + Δ.map (fun B => Formula.bang (.neg B)) =
          (Γ + Δ.map Formula.neg).map Formula.bang := by
        simp [Multiset.map_add, Multiset.map_map]
      rw [hmap] at ih ⊢
      rcases interpTensor_bang_eq_biorth_sub P (Γ + Δ.map Formula.neg) with ⟨S, hS, hEq⟩
      change ((interpTensor P ((Γ + Δ.map Formula.neg).map Formula.bang) :
        PhaseSpace.Fact M) : Set M) ⊆ (factBang (interp P A) : Set M)
      rw [hEq]
      refine le_factBang_of_submonoid S hS ?_
      exact (PhaseSpace.orth_extensive S).trans (hEq ▸ ih)
  | @bangL A Γ Δ _ ih =>
      rw [interpTensor_cons] at ih
      rw [interpTensor_cons, interp]
      exact (PhaseSpace.Fact.tensor_le_tensor (factBang_le_self _) le_rfl).trans ih
  | @questW A Γ Δ _ ih =>
      rw [interpParr_cons, interp, factQuest_eq_neg_bang_neg]
      rw [← PhaseSpace.Fact.bot_par (G := interpParr P Δ)] at ih
      refine ih.trans (PhaseSpace.Fact.par_le_par ?_ le_rfl)
      rw [← PhaseSpace.Fact.neg_one, PhaseSpace.Fact.neg_le_neg_iff]
      exact factBang_le_one _
  | @questC A Γ Δ _ ih =>
      rw [interpParr_cons, interpParr_cons, interp] at ih
      rw [interpParr_cons, interp]
      refine ih.trans ?_
      rw [← PhaseSpace.Fact.par_assoc]
      refine PhaseSpace.Fact.par_le_par ?_ le_rfl
      rw [factQuest_eq_neg_bang_neg, ← PhaseSpace.Fact.neg_tensor, PhaseSpace.Fact.neg_le_neg_iff]
      exact factBang_le_tensor_self _
  | @questR A Γ Δ _ ih =>
      rw [interpParr_cons] at ih
      rw [interpParr_cons, interp]
      refine ih.trans (PhaseSpace.Fact.par_le_par ?_ le_rfl)
      rw [factQuest_eq_neg_bang_neg, ← PhaseSpace.Fact.neg_neg (G := interp P A),
        PhaseSpace.Fact.neg_le_neg_iff]
      rw [PhaseSpace.Fact.neg_neg]
      exact factBang_le_self _
  | @questL A Γ Δ _ ih =>
      rw [interpTensor_cons] at ih
      rw [interpTensor_cons, interp, factQuest_eq_neg_bang_neg]
      rw [PhaseSpace.Fact.tensor_comm] at ih ⊢
      rw [tensor_le_iff_le_parr_neg, PhaseSpace.Fact.neg_neg]
      rw [tensor_le_iff_le_parr_neg] at ih
      rw [PhaseSpace.Fact.par_comm, le_parr_iff_tensor_neg_le] at ih ⊢
      rw [neg_interpParr_quest, ← interpTensor_add] at ih ⊢
      have hmap : Γ.map Formula.bang + Δ.map (fun B => Formula.bang (.neg B)) =
          (Γ + Δ.map Formula.neg).map Formula.bang := by
        simp [Multiset.map_add, Multiset.map_map]
      rw [hmap] at ih ⊢
      rcases interpTensor_bang_eq_biorth_sub P (Γ + Δ.map Formula.neg) with ⟨S, hS, hEq⟩
      change ((interpTensor P ((Γ + Δ.map Formula.neg).map Formula.bang) :
        PhaseSpace.Fact M) : Set M) ⊆
        (factBang (PhaseSpace.Fact.neg (interp P A)) : Set M)
      rw [hEq]
      refine le_factBang_of_submonoid S hS ?_
      exact (PhaseSpace.orth_extensive S).trans (hEq ▸ ih)

/-- **Proposition `\ref{soundness}`** (formula consequence; `main.tex:359-360` of
`arXiv:2509.00644`): if $\Rightarrow A$ is provable in $\mathbf{CLL}$, then $A$ is true in
every phase model $\mathcal{P}$. -/
theorem proposition_soundness_formula {M : Type u} [PhaseSpace M] {α : Type v}
    {A : Formula α} (h : CLLProvable 0 {A}) (P : PhaseModel M α) :
    IsTrue P A := by
  have hs := proposition_soundness h P
  rw [interpTensor_zero, interpParr_singleton] at hs
  exact hs PhaseSpace.one_mem_one

/-! ## Lemma `\ref{inclusion}` (`main.tex:363-374`) -/

/-- Pointwise set product of a list of subsets of a commutative monoid. -/
@[expose]
def listSetProd {M : Type u} [CommMonoid M] : List (Set M) → Set M
  | [] => {1}
  | X :: Xs => X * listSetProd Xs

private theorem one_mem_interpTensor_of_isTrue {M : Type u} [PhaseSpace M] {α : Type v}
    (P : PhaseModel M α) {Γ : Multiset (Formula α)} (hΓ : ∀ B ∈ Γ, IsTrue P B) :
    (1 : M) ∈ interpTensor P Γ := by
  induction Γ using Multiset.induction_on with
  | empty =>
      rw [interpTensor_zero]
      exact PhaseSpace.one_mem_one
  | cons B Γ ih =>
      rw [interpTensor_cons]
      have hB : (1 : M) ∈ interp P B := hΓ B (Multiset.mem_cons_self B Γ)
      have hRest : (1 : M) ∈ interpTensor P Γ :=
        ih fun C hC => hΓ C (Multiset.mem_cons_of_mem hC)
      have hmul : (1 : M) * 1 ∈ (interp P B : Set M) * (interpTensor P Γ : Set M) :=
        Set.mul_mem_mul hB hRest
      rw [mul_one] at hmul
      exact PhaseSpace.Fact.mul_subset_tensor hmul

private theorem listSetProd_subset_interpTensor {M : Type u} [PhaseSpace M] {α : Type v}
    (P : PhaseModel M α) (As : List (Formula α)) :
    listSetProd (As.map fun A => (interp P A : Set M)) ⊆
      (interpTensor P (Multiset.ofList As) : Set M) := by
  induction As with
  | nil =>
      intro x hx
      rw [List.map_nil, listSetProd, Set.mem_singleton_iff] at hx
      rw [hx, Multiset.coe_nil, interpTensor_zero]
      exact PhaseSpace.one_mem_one
  | cons A As ih =>
      intro x hx
      rw [List.map_cons, listSetProd] at hx
      rcases Set.mem_mul.mp hx with ⟨a, ha, r, hr, rfl⟩
      rw [← Multiset.cons_coe, interpTensor_cons]
      exact PhaseSpace.Fact.mul_subset_tensor (Set.mul_mem_mul ha (ih hr))

/-- **Lemma `\ref{inclusion}`** (`main.tex:363-365` of `arXiv:2509.00644`): if
$\Gamma, A_1, \ldots, A_n \Rightarrow C$ is provable in $\mathbf{CLL}$ and every $B \in \Gamma$
is true in a phase model $\mathcal{P}$, then $[A_1]_{\mathcal{P}} \cdots [A_n]_{\mathcal{P}}
\subseteq [C]_{\mathcal{P}}$. -/
theorem lemma_inclusion {M : Type u} [PhaseSpace M] {α : Type v}
    (P : PhaseModel M α) (Γ : Multiset (Formula α)) (As : List (Formula α)) (C : Formula α)
    (hprov : CLLProvable (Γ + Multiset.ofList As) {C})
    (hΓ : ∀ B ∈ Γ, IsTrue P B) :
    listSetProd (As.map fun A => (interp P A : Set M)) ⊆ (interp P C : Set M) := by
  have hs := proposition_soundness hprov P
  rw [interpTensor_add, interpParr_singleton] at hs
  intro x hx
  have h1 : (1 : M) ∈ interpTensor P Γ := one_mem_interpTensor_of_isTrue P hΓ
  have h2 : x ∈ interpTensor P (Multiset.ofList As) := listSetProd_subset_interpTensor P As hx
  have hmul : (1 : M) * x ∈
      (interpTensor P Γ : Set M) * (interpTensor P (Multiset.ofList As) : Set M) :=
    Set.mul_mem_mul h1 h2
  rw [one_mul] at hmul
  exact hs (PhaseSpace.Fact.mul_subset_tensor hmul)

private theorem prod_mem_listSetProd {M : Type u} [PhaseSpace M] {α : Type v}
    (P : PhaseModel M α) {xs : List M} {As : List (Formula α)}
    (hxs : List.Forall₂ (fun x A => x ∈ interp P A) xs As) :
    xs.prod ∈ listSetProd (As.map fun A => (interp P A : Set M)) := by
  induction hxs with
  | nil =>
      simp only [List.prod_nil, List.map_nil, listSetProd, Set.mem_singleton_iff]
  | cons ha _ ih =>
      simp only [List.prod_cons, List.map_cons, listSetProd]
      exact Set.mul_mem_mul ha ih

/-- Elementwise corollary of Lemma `\ref{inclusion}`: if `xᵢ ∈ [Aᵢ]_P` for each element of `As`,
then their product `xs.prod` belongs to `[C]_P`. -/
theorem lemma_inclusion_prod {M : Type u} [PhaseSpace M] {α : Type v}
    (P : PhaseModel M α) (Γ : Multiset (Formula α)) (As : List (Formula α)) (C : Formula α)
    (hprov : CLLProvable (Γ + Multiset.ofList As) {C})
    (hΓ : ∀ B ∈ Γ, IsTrue P B)
    (xs : List M) (hxs : List.Forall₂ (fun x A => x ∈ interp P A) xs As) :
    xs.prod ∈ interp P C :=
  lemma_inclusion P Γ As C hprov hΓ (prod_mem_listSetProd P hxs)

end Papers.arxiv_2509_00644
