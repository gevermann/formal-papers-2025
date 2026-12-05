module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Battilotti, Rosapia Lauro Grotto,
   "Establishing a pre-logical setting in a quantum model of psycho-analytic theory",
   arXiv:2511.04708 (v1), https://arxiv.org/abs/2511.04708. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_04708/README.md.
-/

public import Mathlib.Order.Closure
public import Papers.arxiv_2511_04708.BlochSpinModel
public import Papers.arxiv_2511_04708.InfiniteSingletons

/-!
# Modal Projectors, Directional Modalities, Non-Contradiction, Duality, and Excluded Middle

This module formalizes Subsection 3.3 (`\subsection{Introducing the modal projector}`), Section 4
(`\section{Components of the modality and their interpretations}`), and Section 5
(`\section{Shifting from pre-logic to logic}`) of Battilotti and Lauro Grotto
(`arXiv:2511.04708v1`) under standard Lean axioms:

1. **The S4 modal projector $\square$ (`\subsection{Introducing the modal projector}`)**:
   - `IsModalProjector box` models Equation (7):
     $\square \Gamma \vdash \square A \equiv \square \Gamma \vdash A$.
   - Derivation of the S4 necessity laws: reflexivity $\square A \vdash A$
     (`IsModalProjector.box_le`), transitivity $\square A \vdash \square \square A$
     (`IsModalProjector.le_box_box`), idempotence $\square \square A = \square A$ (Equation (8),
     `IsModalProjector.box_box_eq`), monotonicity (`IsModalProjector.mono`),
     equivalence with the S4 interior-operator laws (`isModalProjector_iff_s4`), and canonical
     connection to Mathlib's `ClosureOperator (OrderDual F)`
     (`IsModalProjector.toDualClosureOperator`, `isModalProjector_of_dualClosureOperator`).
2. **Infinite and finite interpretations of $\square$, directional modalities $\square_d$, and
   closedness of $\square_d A$ (`\section{Components of the modality and their interpretations}`)**:
   - Equations (9)–(12):
     `boxTotalInf`, `defmodinf_iff`, `defmodfinh_iff`, `boxDir`, and `defmodfin_iff`.
   - Closedness and uniqueness of $\square_d A$: $\square_d A = \square \square_d A$ for every
     direction $d$ (`modalBox_boxDir_eq`), uniqueness of the modal image of any directional
     reflection solution (`IsModalProjector.box_eq_of_directional_reflection`), characterization of
     closed solutions as least solutions
     (`IsModalProjector.directional_reflection_box_eq_self_iff_least`), and existence and
     uniqueness of the closed directional reflection solution
     (`IsModalProjector.existsUnique_closed_of_directional_reflection`).
3. **Positive and negative finite modalities, non-contradiction, orthogonal spin distributions, and
   neurotic negation (`\subsection{The positive and the negative finite cases}`)**:
   - Finite evaluations $\square_z A = A(p)$ (`boxPos`) and $\square_n A = A(n)$ (`boxNeg`) at the
     positive and negative witnesses $p$ and $n$ ($n \neq p$).
   - Non-contradiction $\square A, \square_n A \vdash \perp$ proved via the infinite singleton
     identity collapse (`modal_nonContradiction_of_isInfiniteSingleton`,
     `modal_nonContradiction_infinite_and_orth`), antipodal Bloch-sphere projectors
     (`quantum_nonContradiction_projUp_projDown`, `quantum_nonContradiction_blochProj_of_unit`),
     and distinct Pauli observables (`quantum_nonContradiction_pauliZ_pauliX`,
     `quantum_nonContradiction_pauliByAxis`).
   - Orthogonal outcome distributions $D_t^\perp$ (`SpinOutcome`, `SpinStats`,
     `SpinStats.IsProbDist`, `SpinStats.outcomeDomain`, `SpinStats.outcomeDomain_finite_card`,
     `SpinStats.perp`, `bornStats_isProbDist_of_unit`, `bornStats_blochKet`,
     `bornStats_blochKet_isProbDist`, `bornStats_pauliX_mulVec`).
   - Equation (14): modal negation $\neg \square A \equiv \square_n A$ and
     intuitionistic double-negation finitization (`doubleNeg_box_eq_finitePart`,
     `box_imp_doubleNeg_box`, `exists_doubleNeg_box_and_not_box`,
     `exists_doubleNeg_box_and_not_box_spinStats`).
4. **The irreal modality $\cancel{\square}$, possibility $\Diamond$, integration, and excluded
   middle (`\subsection{The irreal case}`, `\section{Shifting from pre-logic to logic}`)**:
   - Rejection witness $e$ (`boxIrreal`) and para-infinite impossibility operator
     $\cancel{\square}$ over the failure domain $N$ (Equation (15),
     `boxImpossible`, `defimp_iff`).
   - Duality equations (16)–(19): `existsDom_imp_iff_imp_not_mem_or`,
     `IsModalPossibility`, `isModalPossibility_iff_isModalProjector_toDual`,
     `IsModalPossibility.toClosureOperator`, `isModalPossibility_of_closureOperator`,
     `isModalPossibility_iff_closure`, `modalDia`, `isModalPossibility_modalDia`,
     `modalDia_iff_not_modalBox_not`, `existsDom_imp_dia_iff_not_mem_or`, and
     `existsDom_imp_dia_iff_mem_and`.
   - Separation of $\square$ and $\Diamond$ if and only if $T$ is not an infinite singleton
     (`exists_forallDom_not_iff_existsDom_iff_not_isInfiniteSingleton`).
   - Integration from missing elements on a null domain $N_t = \emptyset$ through existential
     dualization and symmetric-mode universalization on an intensional infinite singleton $D_t$
     to the finite additive conjunction $\Gamma \vdash A(\beta_1) \wedge \dots \wedge A(\beta_n)$
     (`integration_to_finite_conjunction`, `exists_integration_to_finite_conjunction_nontrivial`).
   - Excluded middle $1 \vdash \neg \Diamond A, \Diamond A$ ($1 \vdash \cancel{\square} A,
     \Diamond A$) in dual modal logic (`isModalPossibility_dual_of_isModalProjector`,
     `modal_excludedMiddle_dual`, `excludedMiddle_boxImpossible_not_or_existsDom`,
     `excludedMiddle_of_isInfiniteSingleton_failure`) and in the quantum singlet partial-trace
     model (`singlet_excludedMiddle_quantum_interpretation`).

## Main declarations

- `Papers.arxiv_2511_04708.IsModalProjector`,
  `Papers.arxiv_2511_04708.IsModalProjector.box_box_eq`,
  `Papers.arxiv_2511_04708.isModalProjector_iff_s4`,
  `Papers.arxiv_2511_04708.IsModalProjector.toDualClosureOperator`,
  `Papers.arxiv_2511_04708.isModalProjector_of_dualClosureOperator`
- `Papers.arxiv_2511_04708.modalBox`, `Papers.arxiv_2511_04708.boxDir`,
  `Papers.arxiv_2511_04708.modalBox_boxDir_eq`,
  `Papers.arxiv_2511_04708.IsModalProjector.box_eq_of_directional_reflection`,
  `Papers.arxiv_2511_04708.IsModalProjector.directional_reflection_box_eq_self_iff_least`,
  `Papers.arxiv_2511_04708.IsModalProjector.existsUnique_closed_of_directional_reflection`
- `Papers.arxiv_2511_04708.modal_nonContradiction_of_isInfiniteSingleton`,
  `Papers.arxiv_2511_04708.quantum_nonContradiction_projUp_projDown`,
  `Papers.arxiv_2511_04708.quantum_nonContradiction_blochProj_of_unit`,
  `Papers.arxiv_2511_04708.quantum_nonContradiction_pauliZ_pauliX`,
  `Papers.arxiv_2511_04708.quantum_nonContradiction_pauliByAxis`
- `Papers.arxiv_2511_04708.SpinOutcome`, `Papers.arxiv_2511_04708.SpinStats`,
  `Papers.arxiv_2511_04708.SpinStats.IsProbDist`,
  `Papers.arxiv_2511_04708.SpinStats.outcomeDomain_finite_card`,
  `Papers.arxiv_2511_04708.SpinStats.perp`,
  `Papers.arxiv_2511_04708.bornStats_isProbDist_of_unit`,
  `Papers.arxiv_2511_04708.bornStats_blochKet`,
  `Papers.arxiv_2511_04708.bornStats_pauliX_mulVec`,
  `Papers.arxiv_2511_04708.doubleNeg_box_eq_finitePart`,
  `Papers.arxiv_2511_04708.exists_doubleNeg_box_and_not_box_spinStats`
- `Papers.arxiv_2511_04708.boxImpossible`, `Papers.arxiv_2511_04708.defimp_iff`
- `Papers.arxiv_2511_04708.IsModalPossibility`,
  `Papers.arxiv_2511_04708.IsModalPossibility.toClosureOperator`,
  `Papers.arxiv_2511_04708.isModalPossibility_of_closureOperator`,
  `Papers.arxiv_2511_04708.isModalPossibility_iff_closure`,
  `Papers.arxiv_2511_04708.modalDia`,
  `Papers.arxiv_2511_04708.isModalPossibility_modalDia`,
  `Papers.arxiv_2511_04708.modalDia_iff_not_modalBox_not`,
  `Papers.arxiv_2511_04708.exists_forallDom_not_iff_existsDom_iff_not_isInfiniteSingleton`
- `Papers.arxiv_2511_04708.integration_to_finite_conjunction`,
  `Papers.arxiv_2511_04708.exists_integration_to_finite_conjunction_nontrivial`
- `Papers.arxiv_2511_04708.isModalPossibility_dual_of_isModalProjector`,
  `Papers.arxiv_2511_04708.modal_excludedMiddle_dual`,
  `Papers.arxiv_2511_04708.excludedMiddle_boxImpossible_not_or_existsDom`,
  `Papers.arxiv_2511_04708.singlet_excludedMiddle_quantum_interpretation`

## Source correspondence

- `giuliarosa.tex` (`arXiv:2511.04708v1`):
  - Equation (7), `\label{defmod}` (lines 294–295): `IsModalProjector`, `isModalProjector_iff`.
  - Equation (8), `\label{S4}` (lines 299–302): `IsModalProjector.box_le`,
    `IsModalProjector.le_box_box`, `IsModalProjector.box_box_eq`, `isModalProjector_iff_s4`,
    `IsModalProjector.toDualClosureOperator`, `isModalProjector_of_dualClosureOperator`.
  - Equations (9)–(12), `\label{defmodfin}`
    (lines 315–336): `boxTotalInf`, `defmodinf_iff`, `defmodfinh_iff`, `boxDir`, `defmodfin_iff`.
  - Proposition 2 (lines 339–345): `modalBox_boxDir_eq`,
    `IsModalProjector.box_eq_of_directional_reflection`,
    `IsModalProjector.directional_reflection_box_eq_self_iff_least`,
    `IsModalProjector.existsUnique_closed_of_directional_reflection`.
  - Proposition 3 (lines 415–426): `modal_nonContradiction_of_isInfiniteSingleton`,
    `quantum_nonContradiction_projUp_projDown`, `quantum_nonContradiction_blochProj_of_unit`,
    `quantum_nonContradiction_pauliZ_pauliX`, `quantum_nonContradiction_pauliByAxis`.
  - Orthogonal spin distributions and Equation (14), `\label{defneg}` (lines 258, 428–435):
    `SpinStats.IsProbDist`, `SpinStats.outcomeDomain_finite_card`, `SpinStats.perp`,
    `SpinStats.outcomeDomain_perp_of_pos`, `SpinStats.outcomeDomain_perp_up_one`,
    `SpinStats.outcomeDomain_perp_down_one`, `bornStats_isProbDist_of_unit`, `bornStats_blochKet`,
    `bornStats_blochKet_isProbDist`, `bornStats_pauliX_mulVec`, `doubleNeg_box_eq_finitePart`,
    `box_imp_doubleNeg_box`, `exists_doubleNeg_box_and_not_box`,
    `exists_doubleNeg_box_and_not_box_spinStats`.
  - Equation (15), `\label{defimp}` (lines 470–472): `boxImpossible`, `defimp_iff`.
  - Equations (16)–(19), `\label{defmoddual}` and separation of $\square$ and $\Diamond$
    (lines 488–511): `existsDom_imp_iff_imp_not_mem_or`, `IsModalPossibility`,
    `isModalPossibility_iff_isModalProjector_toDual`, `IsModalPossibility.toClosureOperator`,
    `isModalPossibility_of_closureOperator`, `isModalPossibility_iff_closure`, `modalDia`,
    `isModalPossibility_modalDia`, `modalDia_iff_not_modalBox_not`,
    `existsDom_imp_dia_iff_not_mem_or`, `existsDom_imp_dia_iff_mem_and`,
    `exists_forallDom_not_iff_existsDom_iff_not_isInfiniteSingleton`.
  - Subsection 5.2, integration pipeline (lines 518–546):
    `nullDomain_forallDom_iff`, `integration_to_finite_conjunction`,
    `exists_integration_to_finite_conjunction_nontrivial`.
  - Proposition 4 (lines 551–559): `isModalPossibility_dual_of_isModalProjector`,
    `modal_excludedMiddle_dual`, `excludedMiddle_boxImpossible_not_or_existsDom`,
    `excludedMiddle_of_isInfiniteSingleton_failure`,
    `singlet_excludedMiddle_quantum_interpretation`.

## Formalization Notes

None in the modal logic theorems of Subsections 3.3, 4.1–4.3, or 5.1–5.3 (the Pauli commutator
normalization discrepancy on line 562 is addressed in `BlochSpinModel.lean` and
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2511_04708

open Complex Matrix
open scoped Kronecker

section ModalProjectorS4

variable {F : Type*}

/-- Basic Logic reflection characterization of the necessity modality / abstract projector
$\square : F \to F$ on an entailment preorder $(F, \le)$:
$\forall \Gamma A,\; \square \Gamma \le \square A \leftrightarrow \square \Gamma \le A$. -/
def IsModalProjector [LE F] (box : F → F) : Prop :=
  ∀ Γ A : F, box Γ ≤ box A ↔ box Γ ≤ A

theorem isModalProjector_def [LE F] (box : F → F) :
    IsModalProjector box = ∀ Γ A : F, box Γ ≤ box A ↔ box Γ ≤ A := by
  rfl

@[simp]
theorem isModalProjector_iff [LE F] {box : F → F} :
    IsModalProjector box ↔ ∀ Γ A : F, box Γ ≤ box A ↔ box Γ ≤ A :=
  Iff.rfl

/-- Reflexivity (the S4 axiom $\mathrm{T}$): $\square A \le A$ for every $A : F$. -/
theorem IsModalProjector.box_le [Preorder F] {box : F → F} (hbox : IsModalProjector box) (A : F) :
    box A ≤ A :=
  (hbox A A).mp le_rfl

/-- Transitivity (the S4 axiom $4$): $\square A \le \square (\square A)$ for every $A : F$. -/
theorem IsModalProjector.le_box_box [Preorder F] {box : F → F} (hbox : IsModalProjector box)
    (A : F) : box A ≤ box (box A) :=
  (hbox A (box A)).mpr le_rfl

/-- Mutual entailment $\square (\square A) \le \square A \wedge \square A \le \square (\square A)$
in any preorder. -/
theorem IsModalProjector.box_box_equiv [Preorder F] {box : F → F} (hbox : IsModalProjector box)
    (A : F) : box (box A) ≤ box A ∧ box A ≤ box (box A) :=
  ⟨hbox.box_le (box A), hbox.le_box_box A⟩

/-- Idempotence of the modal projector in any partial order: $\square (\square A) = \square A$. -/
theorem IsModalProjector.box_box_eq [PartialOrder F] {box : F → F} (hbox : IsModalProjector box)
    (A : F) : box (box A) = box A :=
  le_antisymm (hbox.box_le (box A)) (hbox.le_box_box A)

/-- Monotonicity of the modal projector: $A \le B \implies \square A \le \square B$. -/
theorem IsModalProjector.mono [Preorder F] {box : F → F} (hbox : IsModalProjector box) :
    Monotone box := fun A B hAB ↦ (hbox A B).mpr ((hbox.box_le A).trans hAB)

/-- Equivalence of the Basic Logic reflection equation $\square \Gamma \le \square A \leftrightarrow
\square \Gamma \le A$ with the S4 interior-operator axioms ($\square A \le A$,
$\square A \le \square \square A$, and monotonicity of $\square$). -/
theorem isModalProjector_iff_s4 [Preorder F] (box : F → F) :
    IsModalProjector box ↔
      (∀ A : F, box A ≤ A) ∧ (∀ A : F, box A ≤ box (box A)) ∧ Monotone box := by
  refine ⟨fun h ↦ ⟨h.box_le, h.le_box_box, h.mono⟩, fun ⟨hT, h4, hmono⟩ Γ A ↦ ?_⟩
  exact ⟨fun h ↦ h.trans (hT A), fun h ↦ (h4 Γ).trans (hmono h)⟩

/-- The identity operator on any preorder is a modal projector. -/
theorem isModalProjector_id [Preorder F] : IsModalProjector (id : F → F) :=
  fun _ _ ↦ Iff.rfl

/-- Every modal projector `box` on a partial order `F` induces a canonical Mathlib
`ClosureOperator` on `OrderDual F`. -/
def IsModalProjector.toDualClosureOperator [PartialOrder F] {box : F → F}
    (hbox : IsModalProjector box) : ClosureOperator (OrderDual F) :=
  ClosureOperator.mk' (fun x : OrderDual F ↦ OrderDual.toDual (box (OrderDual.ofDual x)))
    (fun _ _ hxy ↦ hbox.mono hxy)
    (fun x ↦ hbox.box_le (OrderDual.ofDual x))
    (fun x ↦ hbox.le_box_box (OrderDual.ofDual x))

@[simp]
theorem IsModalProjector.toDualClosureOperator_apply [PartialOrder F] {box : F → F}
    (hbox : IsModalProjector box) (x : OrderDual F) :
    hbox.toDualClosureOperator x = OrderDual.toDual (box (OrderDual.ofDual x)) := by
  rfl

/-- Conversely, every Mathlib `ClosureOperator` on `OrderDual F` yields a modal projector on `F`.
-/
theorem isModalProjector_of_dualClosureOperator [PartialOrder F]
    (c : ClosureOperator (OrderDual F)) :
    IsModalProjector (fun x : F ↦ OrderDual.ofDual (c (OrderDual.toDual x))) := by
  rw [isModalProjector_iff_s4]
  refine ⟨fun A ↦ c.le_closure (OrderDual.toDual A),
    fun A ↦ (c.idempotent (OrderDual.toDual A)).le,
    fun A B hAB ↦ c.monotone hAB⟩

end ModalProjectorS4

section DirectionalModalities

variable {D U Time : Type*}

/-- Abstract quantifier representation of $\square A$ over the total container $T : \mathrm{Set}\ D$
of directions and the direction-indexed outcome domains $D_d : \mathrm{Set}\ U$:
$\square A \equiv (\forall d \in T) (\forall x \in D_d) A(d, x)$. -/
def boxTotalInf (T : Set D) (Dom : D → Set U) (A : D → U → Prop) : Prop :=
  forallDom T (fun d ↦ forallDom (Dom d) (A d))

theorem boxTotalInf_def (T : Set D) (Dom : D → Set U) (A : D → U → Prop) :
    boxTotalInf T Dom A = forallDom T (fun d ↦ forallDom (Dom d) (A d)) := by
  rfl

@[simp]
theorem boxTotalInf_iff {T : Set D} {Dom : D → Set U} {A : D → U → Prop} :
    boxTotalInf T Dom A ↔ ∀ d ∈ T, ∀ x ∈ Dom d, A d x := by
  simp [boxTotalInf]

/-- Concrete S4 modal projector $\square_T$ on direction-indexed formulas `D → Prop` induced by
universal quantification over a domain $T : \mathrm{Set}\ D$:
$(\square_T A)(d) := A(d) \wedge (\forall x \in T) A(x)$ (which on $d \in T$ is equivalent to
$(\forall x \in T) A(x)$). -/
def modalBox (T : Set D) (A : D → Prop) : D → Prop :=
  fun d ↦ A d ∧ forallDom T A

theorem modalBox_def (T : Set D) (A : D → Prop) :
    modalBox T A = fun d ↦ A d ∧ forallDom T A := by
  rfl

@[simp]
theorem modalBox_apply (T : Set D) (A : D → Prop) (d : D) :
    modalBox T A d ↔ A d ∧ ∀ x ∈ T, A x := by
  simp [modalBox]

/-- On any element $d \in T$ of the container $T$, $(\square_T A)(d)$ is equivalent to the
universal quantifier $(\forall x \in T) A(x)$. -/
theorem modalBox_apply_of_mem {T : Set D} (A : D → Prop) {d : D} (hd : d ∈ T) :
    modalBox T A d ↔ ∀ x ∈ T, A x := by
  simp only [modalBox_apply]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h d hd, h⟩⟩

/-- For every container $T : \mathrm{Set}\ D$, `modalBox T` satisfies the Basic Logic modal
projector equation `IsModalProjector (modalBox T)` on `D → Prop`. -/
theorem isModalProjector_modalBox (T : Set D) :
    IsModalProjector (modalBox T) := by
  rw [isModalProjector_iff_s4]
  refine ⟨fun A d h ↦ (modalBox_apply T A d).mp h |>.1, fun A d h ↦ ?_, fun A B hAB d h ↦ ?_⟩
  · obtain ⟨hAd, hall⟩ := (modalBox_apply T A d).mp h
    exact (modalBox_apply T (modalBox T A) d).mpr
      ⟨(modalBox_apply T A d).mpr ⟨hAd, hall⟩,
        fun x hx ↦ (modalBox_apply T A x).mpr ⟨hall x hx, hall⟩⟩
  · obtain ⟨hAd, hall⟩ := (modalBox_apply T A d).mp h
    exact (modalBox_apply T B d).mpr ⟨hAB d hAd, fun x hx ↦ hAB x (hall x hx)⟩

/-- Infinite interpretation of the modal projector reflection equation:
for a state map $s : D \to S$ and container $T : \mathrm{Set}\ S$,
$\square \Gamma \vdash (\forall d : s(d) \in T) A(d) \iff
\forall d,\; \square \Gamma \wedge s(d) \in T \to A(d)$. -/
theorem defmodinf_iff {S : Type*} (boxΓ : Prop) (s : D → S) (T : Set S) (A : D → Prop) :
    (boxΓ → ∀ d : D, s d ∈ T → A d) ↔ ∀ d : D, boxΓ ∧ s d ∈ T → A d :=
  ⟨fun h d ⟨hΓ, hd⟩ ↦ h hΓ d hd, fun h hΓ d hd ↦ h d ⟨hΓ, hd⟩⟩

/-- Finite Heisenberg-picture interpretation of the modal projector reflection equation:
for a temporal direction trajectory $d : \mathrm{Time} \to D$, state map $s : D \to S$, and
container $T : \mathrm{Set}\ S$,
$\square \Gamma \vdash (\forall_\omega t : s(d(t)) \in T) A(t) \iff
\forall t,\; s(d(t)) \in T \to (\square \Gamma \to A(t))$. -/
theorem defmodfinh_iff {S : Type*} (boxΓ : Prop) (d : Time → D) (s : D → S) (T : Set S)
    (A : Time → Prop) :
    (boxΓ → forallOmega {t : Time | s (d t) ∈ T} A) ↔
      ∀ t : Time, s (d t) ∈ T → (boxΓ → A t) := by
  simp only [forallOmega_iff, Set.mem_ofPred_eq]
  exact ⟨fun h t ht hΓ ↦ h hΓ t ht, fun h hΓ t ht ↦ h t ht hΓ⟩

/-- Directional modal operator $\square_d A$ in the Schrödinger picture:
given a fixed spin-observable assumption $\sigma_d : \mathrm{Prop}$ and a time-varying state
trajectory $s : \mathrm{Time} \to S$ in the container $T : \mathrm{Set}\ S$, $\square_d A$ is the
closed formula $\forall t : s(t) \in T,\; \sigma_d \to A(t)$ (constant across the outer domain). -/
def boxDir {S : Type*} (T : Set S) (σ : D → Prop) (s : Time → S) (d : D)
    (A : Time → Prop) : D → Prop :=
  fun _ ↦ ∀ t : Time, s t ∈ T → (σ d → A t)

theorem boxDir_def {S : Type*} (T : Set S) (σ : D → Prop) (s : Time → S) (d : D)
    (A : Time → Prop) :
    boxDir T σ s d A = fun _ ↦ ∀ t : Time, s t ∈ T → (σ d → A t) := by
  rfl

@[simp]
theorem boxDir_apply {S : Type*} (T : Set S) (σ : D → Prop) (s : Time → S) (d d' : D)
    (A : Time → Prop) :
    boxDir T σ s d A d' ↔ ∀ t : Time, s t ∈ T → (σ d → A t) :=
  Iff.rfl

/-- Schrödinger-picture reflection equation for $\square_d A$:
$\square \Gamma \vdash \square_d A \iff
\forall t,\; s(t) \in T \to (\square \Gamma \wedge \sigma_d \to A(t))$. -/
theorem defmodfin_iff {S : Type*} (T : Set D) (T_state : Set S) (σ : D → Prop)
    (s : Time → S) (d : D) (Γ : D → Prop) (A : Time → Prop) :
    (modalBox T Γ ≤ boxDir T_state σ s d A) ↔
      ∀ (d' : D) (t : Time), s t ∈ T_state → (modalBox T Γ d' ∧ σ d → A t) := by
  refine ⟨fun h d' t ht ⟨hΓ, hσ⟩ ↦ h d' hΓ t ht hσ, fun h d' hΓ t ht hσ ↦ h d' t ht ⟨hΓ, hσ⟩⟩

/-- Every directional modal formula $\square_d A$ is closed under the modal projector $\square$:
$\square_d A = \square (\square_d A)$ for every direction $d$. -/
@[simp]
theorem modalBox_boxDir_eq {S : Type*} (T : Set D) (T_state : Set S)
    (σ : D → Prop) (s : Time → S) (d : D) (A : Time → Prop) :
    modalBox T (boxDir T_state σ s d A) = boxDir T_state σ s d A := by
  ext d'
  simp only [modalBox_apply, boxDir_apply]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ ↦ h⟩⟩

/-- Any two solutions $B_1, B_2$ to the directional reflection equation
$\forall \Gamma,\; \square \Gamma \le B \leftrightarrow \forall t \in T,\; \square \Gamma \sqcap
\sigma_d \le A(t)$ have identical modal projections: $\square B_1 = \square B_2$. -/
theorem IsModalProjector.box_eq_of_directional_reflection {F : Type*}
    [SemilatticeInf F] {box : F → F} (hbox : IsModalProjector box) {B₁ B₂ σd : F}
    {T_time : Set Time} {A : Time → F}
    (hB₁ : ∀ Γ : F, box Γ ≤ B₁ ↔ ∀ t ∈ T_time, box Γ ⊓ σd ≤ A t)
    (hB₂ : ∀ Γ : F, box Γ ≤ B₂ ↔ ∀ t ∈ T_time, box Γ ⊓ σd ≤ A t) :
    box B₁ = box B₂ := by
  apply le_antisymm
  · exact (hbox B₁ B₂).mpr ((hB₂ B₁).mpr ((hB₁ B₁).mp (hbox.box_le B₁)))
  · exact (hbox B₂ B₁).mpr ((hB₁ B₂).mpr ((hB₂ B₂).mp (hbox.box_le B₂)))

/-- A solution $B$ to the directional reflection equation is closed under $\square$
($\square B = B$) if and only if $B$ is the least solution to that directional reflection equation.
-/
theorem IsModalProjector.directional_reflection_box_eq_self_iff_least {F : Type*}
    [SemilatticeInf F] {box : F → F} (hbox : IsModalProjector box) {B σd : F}
    {T_time : Set Time} {A : Time → F}
    (hB : ∀ Γ : F, box Γ ≤ B ↔ ∀ t ∈ T_time, box Γ ⊓ σd ≤ A t) :
    box B = B ↔
      ∀ B' : F, (∀ Γ : F, box Γ ≤ B' ↔ ∀ t ∈ T_time, box Γ ⊓ σd ≤ A t) → B ≤ B' := by
  refine ⟨fun hclosed B' hB' ↦ ?_, fun hmin ↦ ?_⟩
  · have hle : box B ≤ B' := (hB' B).mpr ((hB B).mp (hbox.box_le B))
    rwa [hclosed] at hle
  · have hboxB : ∀ Γ : F, box Γ ≤ box B ↔ ∀ t ∈ T_time, box Γ ⊓ σd ≤ A t :=
      fun Γ ↦ (hbox Γ B).trans (hB Γ)
    exact le_antisymm (hbox.box_le B) (hmin (box B) hboxB)

/-- Existence and uniqueness of a closed solution $B = \square B$ to the directional reflection
equation whenever the unboxed temporal implication $C$ exists: $B = \square C$ is the unique
$\square$-closed element satisfying $\forall \Gamma,\; \square \Gamma \le B \leftrightarrow
\forall t \in T,\; \square \Gamma \sqcap \sigma_d \le A(t)$. -/
theorem IsModalProjector.existsUnique_closed_of_directional_reflection {F : Type*}
    [SemilatticeInf F] {box : F → F} (hbox : IsModalProjector box) {C σd : F}
    {T_time : Set Time} {A : Time → F}
    (hC : ∀ X : F, X ≤ C ↔ ∀ t ∈ T_time, X ⊓ σd ≤ A t) :
    ∃! B : F, box B = B ∧ (∀ Γ : F, box Γ ≤ B ↔ ∀ t ∈ T_time, box Γ ⊓ σd ≤ A t) := by
  have hboxC : ∀ Γ : F, box Γ ≤ box C ↔ ∀ t ∈ T_time, box Γ ⊓ σd ≤ A t :=
    fun Γ ↦ (hbox Γ C).trans (hC (box Γ))
  refine ⟨box C, ⟨hbox.box_box_eq C, hboxC⟩, ?_⟩
  rintro B ⟨hclosed, hB⟩
  have heq := hbox.box_eq_of_directional_reflection hB hboxC
  rwa [hclosed, hbox.box_box_eq C] at heq

end DirectionalModalities

section PositiveNegativeAndNonContradiction

variable {U Time : Type*}

/-- Finite evaluation of the positive modality $\square_z A = A(p)$ at the positive witness $p$. -/
def boxPos (p : U) (A : U → Prop) : Prop :=
  A p

theorem boxPos_def (p : U) (A : U → Prop) :
    boxPos p A = A p := by
  rfl

@[simp]
theorem boxPos_iff {p : U} {A : U → Prop} :
    boxPos p A ↔ A p :=
  Iff.rfl

/-- Finite evaluation of the negative modality (abstract antiprojector) $\square_n A = A(n)$ at the
negative witness $n$. -/
def boxNeg (n : U) (A : U → Prop) : Prop :=
  A n

theorem boxNeg_def (n : U) (A : U → Prop) :
    boxNeg n A = A n := by
  rfl

@[simp]
theorem boxNeg_iff {n : U} {A : U → Prop} :
    boxNeg n A ↔ A n :=
  Iff.rfl

/-- Neurotic negation $\neg (\square A) \equiv \square_n A$ defined on modal formulas via the
negative witness $n$. -/
def modalNeg (n : U) (A : U → Prop) : Prop :=
  boxNeg n A

theorem modalNeg_def (n : U) (A : U → Prop) :
    modalNeg n A = boxNeg n A := by
  rfl

@[simp]
theorem modalNeg_iff {n : U} {A : U → Prop} :
    modalNeg n A ↔ A n :=
  Iff.rfl

/-- Non-contradiction law $\square A, \square_n A \vdash \perp$ via the infinite singleton $T$:
given an infinite singleton $T : \mathrm{Set}\ U$, orthogonal witnesses $p, n : U$ ($n \neq p$),
and a state-characterizing formula $A : U \to \mathrm{Prop}$ on $T$ (so $A(w) \to w \in T$),
if both the finite positive evaluation $\square A \equiv A(p)$ and the finite negative evaluation
$\square_n A \equiv A(n)$ hold, then for any element $z \in T$ the infinite-singleton identity
equivalence $(\exists x \in T) (x = z) \equiv (\forall x \in T) (x = z)$ yields both $z = p$ and
$z = n$ (hence $z \neq p$), deriving $\perp$ (`False`). -/
theorem modal_nonContradiction_of_isInfiniteSingleton {T : Set U} (hT : IsInfiniteSingleton T)
    {p n : U} (hnp : n ≠ p) {A : U → Prop} (hAT : ∀ w, A w → w ∈ T)
    (hBox : boxPos p A) (hBoxNeg : boxNeg n A) : False := by
  obtain ⟨z, hz⟩ := hT.nonempty
  have hpT : p ∈ T := hAT p hBox
  have hnT : n ∈ T := hAT n hBoxNeg
  have hzp : z = p := eq_of_mem_of_isInfiniteSingleton hT hz hpT
  have hzn : z = n := eq_of_mem_of_isInfiniteSingleton hT hz hnT
  have hz_ne_p : z ≠ p := hzn ▸ hnp
  exact hz_ne_p hzp

/-- Direct infinite/finite non-contradiction $\square A, \square_n A \vdash \perp$: if $\square A$
holds in its infinite form $(\forall x \in T) A(x)$ over a domain $T$ containing the negative
witness $n$, and $\square_n A$ is the orthogonal negation $\neg A(n)$, then $\square A$ and
$\square_n A$ derive $\perp$. -/
theorem modal_nonContradiction_infinite_and_orth {T : Set U} {n : U} (hn : n ∈ T)
    {A : U → Prop} (hBox : forallDom T A) (hBoxNeg : ¬A n) : False :=
  hBoxNeg (forallDom_iff.mp hBox n hn)

/-- Quantum projector form of the non-contradiction law: no nonzero quantum state vector
$\psi \in \mathbb{C}^2$ can simultaneously satisfy the positive projector condition
$P_\uparrow \psi = \psi$ and the switched antiprojector condition
$P_\downarrow \psi = (\sigma_X P_\uparrow \sigma_X)\psi = \psi$. -/
theorem quantum_nonContradiction_projUp_projDown {ψ : Fin 2 → ℂ}
    (hUp : projUp.mulVec ψ = ψ) (hDown : projDown.mulVec ψ = ψ) : ψ = 0 := by
  ext i
  fin_cases i
  · have h0 := congr_fun hDown 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0.symm
  · have h1 := congr_fun hUp 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1.symm

/-- General directional antipodal projector form of the non-contradiction law: for any unit
direction $d \in S^2$, no nonzero state vector $\psi \in \mathbb{C}^2$ can simultaneously satisfy
$P_{\uparrow_d}\psi = \psi$ and $P_{\downarrow_d}\psi = \psi$. -/
theorem quantum_nonContradiction_blochProj_of_unit {d : Fin 3 → ℝ} (hd : d ⬝ᵥ d = 1)
    {ψ : Fin 2 → ℂ} (hUp : (blochProjUp d).mulVec ψ = ψ)
    (hDown : (blochProjDown d).mulVec ψ = ψ) : ψ = 0 :=
  blochProjUp_blochProjDown_eigenvector_incompatibility hd hUp hDown

/-- Quantum observable incompatibility form of the non-contradiction law between $\sigma_Z$ and
$\sigma_X$: no nonzero quantum state vector $\psi \in \mathbb{C}^2$ can simultaneously be a
$+1$-eigenvector of $\sigma_Z$ ($\sigma_Z \psi = \psi$) and a $+1$-eigenvector of $\sigma_X$
($\sigma_X \psi = \psi$). -/
theorem quantum_nonContradiction_pauliZ_pauliX {ψ : Fin 2 → ℂ}
    (hZ : pauliZ.mulVec ψ = ψ) (hX : pauliX.mulVec ψ = ψ) : ψ = 0 := by
  have h1 : ψ 1 = 0 := by
    have hz1 := congr_fun hZ 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliZ_apply_one_zero,
      pauliZ_apply_one_one, zero_mul, neg_mul, one_mul, zero_add] at hz1
    have hadd : ψ 1 + ψ 1 = 0 := by
      calc
        ψ 1 + ψ 1 = -ψ 1 + ψ 1 := by nth_rw 1 [← hz1]
        _ = 0 := neg_add_cancel (ψ 1)
    exact (mul_eq_zero.mp (by simpa [two_mul] using hadd)).resolve_left two_ne_zero
  have h0 : ψ 0 = 0 := by
    have hx0 := congr_fun hX 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliX_apply_zero_zero,
      pauliX_apply_zero_one, zero_mul, one_mul, zero_add] at hx0
    exact hx0.symm.trans h1
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- General Pauli observable incompatibility form of the non-contradiction law: for any two
distinct spin axes $i \neq j$ and arbitrary eigenvalues $\mu_1, \mu_2 \in \mathbb{C}$, no
nonzero state vector $\psi \in \mathbb{C}^2$ is simultaneously a $\mu_1$-eigenvector of
$\sigma_i$ and a $\mu_2$-eigenvector of $\sigma_j$. -/
theorem quantum_nonContradiction_pauliByAxis {i j : SpinAxis} (hij : i ≠ j) {μ₁ μ₂ : ℂ}
    {ψ : Fin 2 → ℂ} (h₁ : (pauliByAxis i).mulVec ψ = μ₁ • ψ)
    (h₂ : (pauliByAxis j).mulVec ψ = μ₂ • ψ) : ψ = 0 :=
  pauliByAxis_eigenvector_incompatibility hij h₁ h₂

/-- Possible spin measurement outcomes $\uparrow$ and $\downarrow$ along a direction. -/
inductive SpinOutcome : Type
  /-- Spin-up outcome $\uparrow$. -/
  | up : SpinOutcome
  /-- Spin-down outcome $\downarrow$. -/
  | down : SpinOutcome
  deriving DecidableEq, Repr

/-- Spin measurement statistics $(\alpha, \beta) = (P(\uparrow), P(\downarrow))$ at a given instant
$t$. -/
@[ext]
structure SpinStats where
  /-- Probability $\alpha = P(\uparrow)$ of measuring spin up. -/
  probUp : ℝ
  /-- Probability $\beta = P(\downarrow)$ of measuring spin down. -/
  probDown : ℝ

namespace SpinStats

/-- Predicate asserting that `s : SpinStats` is a valid two-outcome probability distribution:
$\alpha \ge 0$, $\beta \ge 0$, and $\alpha + \beta = 1$. -/
def IsProbDist (s : SpinStats) : Prop :=
  0 ≤ s.probUp ∧ 0 ≤ s.probDown ∧ s.probUp + s.probDown = 1

theorem isProbDist_def (s : SpinStats) :
    s.IsProbDist = (0 ≤ s.probUp ∧ 0 ≤ s.probDown ∧ s.probUp + s.probDown = 1) := by
  rfl

@[simp]
theorem isProbDist_iff {s : SpinStats} :
    s.IsProbDist ↔ 0 ≤ s.probUp ∧ 0 ≤ s.probDown ∧ s.probUp + s.probDown = 1 :=
  Iff.rfl

/-- The finite outcome domain $D_t = \{(s_i, P\{X_d = s_i\}) \mid P\{X_d = s_i\} > 0\}$ containing
the outcomes with strictly positive probability. -/
def outcomeDomain (s : SpinStats) : Set (SpinOutcome × ℝ) :=
  {p : SpinOutcome × ℝ |
    (p = (.up, s.probUp) ∧ 0 < s.probUp) ∨ (p = (.down, s.probDown) ∧ 0 < s.probDown)}

theorem outcomeDomain_def (s : SpinStats) :
    s.outcomeDomain = {p : SpinOutcome × ℝ |
      (p = (.up, s.probUp) ∧ 0 < s.probUp) ∨ (p = (.down, s.probDown) ∧ 0 < s.probDown)} := by
  rfl

@[simp]
theorem mem_outcomeDomain_iff {s : SpinStats} {p : SpinOutcome × ℝ} :
    p ∈ s.outcomeDomain ↔
      (p = (.up, s.probUp) ∧ 0 < s.probUp) ∨ (p = (.down, s.probDown) ∧ 0 < s.probDown) :=
  Iff.rfl

/-- Orthogonal outcome distribution $D_t^\perp$ obtained by swapping the probabilities of
$\uparrow$ and $\downarrow$: $(\alpha, \beta) \mapsto (\beta, \alpha)$. -/
def perp (s : SpinStats) : SpinStats where
  probUp := s.probDown
  probDown := s.probUp

@[simp]
theorem perp_probUp (s : SpinStats) : s.perp.probUp = s.probDown := by
  rfl

@[simp]
theorem perp_probDown (s : SpinStats) : s.perp.probDown = s.probUp := by
  rfl

/-- Applying the orthogonal swap twice returns the original spin statistics:
$(D_t^\perp)^\perp = D_t$. -/
@[simp]
theorem perp_perp (s : SpinStats) : s.perp.perp = s := by
  ext <;> rfl

/-- The orthogonal swap preserves valid spin probability distributions. -/
theorem IsProbDist.perp {s : SpinStats} (hs : s.IsProbDist) : s.perp.IsProbDist :=
  ⟨hs.2.1, hs.1, by rw [perp_probUp, perp_probDown, add_comm]; exact hs.2.2⟩

/-- For every valid spin probability distribution, the positive-probability outcome domain $D_t$ is
a finite set of cardinality $1$ or $2$. -/
theorem outcomeDomain_finite_card {s : SpinStats} (hs : s.IsProbDist) :
    ∃ t : Finset (SpinOutcome × ℝ),
      (t : Set (SpinOutcome × ℝ)) = s.outcomeDomain ∧ (t.card = 1 ∨ t.card = 2) := by
  by_cases hup : 0 < s.probUp
  · by_cases hdn : 0 < s.probDown
    · refine ⟨{(.up, s.probUp), (.down, s.probDown)}, ?_, Or.inr ?_⟩
      · ext p; simp [hup, hdn]
      · simp
    · refine ⟨{(.up, s.probUp)}, ?_, Or.inl (Finset.card_singleton _)⟩
      ext p; simp [hup, hdn]
  · by_cases hdn : 0 < s.probDown
    · refine ⟨{(.down, s.probDown)}, ?_, Or.inl (Finset.card_singleton _)⟩
      ext p; simp [hup, hdn]
    · exfalso
      have hu0 : s.probUp = 0 := le_antisymm (not_lt.mp hup) hs.1
      have hd0 : s.probDown = 0 := le_antisymm (not_lt.mp hdn) hs.2.1
      linarith [hs.2.2]

/-- When both $\alpha > 0$ and $\beta > 0$, $D_t = \{(\uparrow, \alpha), (\downarrow, \beta)\}$ and
$D_t^\perp = \{(\uparrow, \beta), (\downarrow, \alpha)\}$. -/
theorem outcomeDomain_perp_of_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (SpinStats.mk α β).outcomeDomain = {(.up, α), (.down, β)} ∧
      (SpinStats.mk α β).perp.outcomeDomain = {(.up, β), (.down, α)} := by
  constructor
  · ext p
    simp [hα, hβ]
  · ext p
    simp [hα, hβ]

/-- When $D_t = \{(\uparrow, 1)\}$ ($\alpha = 1, \beta = 0$), the orthogonal outcome domain is
$D_t^\perp = \{(\downarrow, 1)\}$. -/
theorem outcomeDomain_perp_up_one :
    (SpinStats.mk 1 0).outcomeDomain = {(.up, 1)} ∧
      (SpinStats.mk 1 0).perp.outcomeDomain = {(.down, 1)} := by
  constructor
  · ext p
    simp
  · ext p
    simp

/-- When $D_t = \{(\downarrow, 1)\}$ ($\alpha = 0, \beta = 1$), the orthogonal outcome domain is
$D_t^\perp = \{(\uparrow, 1)\}$. -/
theorem outcomeDomain_perp_down_one :
    (SpinStats.mk 0 1).outcomeDomain = {(.down, 1)} ∧
      (SpinStats.mk 0 1).perp.outcomeDomain = {(.up, 1)} := by
  constructor
  · ext p
    simp
  · ext p
    simp

end SpinStats

/-- Born-rule spin-up and spin-down probabilities $(\|\psi_0\|^2, \|\psi_1\|^2)$ of a state vector
$\psi \in \mathbb{C}^2$ in the $\sigma_Z$ computational basis. -/
noncomputable def bornStats (ψ : Fin 2 → ℂ) : SpinStats where
  probUp := Complex.normSq (ψ 0)
  probDown := Complex.normSq (ψ 1)

@[simp]
theorem bornStats_probUp (ψ : Fin 2 → ℂ) : (bornStats ψ).probUp = Complex.normSq (ψ 0) := by
  rfl

@[simp]
theorem bornStats_probDown (ψ : Fin 2 → ℂ) : (bornStats ψ).probDown = Complex.normSq (ψ 1) := by
  rfl

/-- Every unit state vector $\psi \in \mathbb{C}^2$ ($\langle \psi, \psi \rangle = 1$) induces a
valid Born-rule spin probability distribution. -/
theorem bornStats_isProbDist_of_unit {ψ : Fin 2 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    (bornStats ψ).IsProbDist := by
  refine ⟨Complex.normSq_nonneg _, Complex.normSq_nonneg _, ?_⟩
  have hre := congr_arg Complex.re hψ
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, star_def, add_re, mul_re, conj_re,
    conj_im, neg_mul, sub_neg_eq_add, one_re] at hre
  simpa only [bornStats_probUp, bornStats_probDown, Complex.normSq_apply] using hre

/-- Explicit Born-rule probabilities of a general Bloch-sphere pure state `blochKet α β`:
$(\cos^2(\alpha/2), \sin^2(\alpha/2))$. -/
theorem bornStats_blochKet (α β : ℝ) :
    bornStats (blochKet α β) = ⟨Real.cos (α / 2) ^ 2, Real.sin (α / 2) ^ 2⟩ := by
  ext
  · simp only [bornStats_probUp, blochKet_zero, Complex.normSq_ofReal, sq]
  · simp only [bornStats_probDown, blochKet_one, map_mul, Complex.normSq_ofReal]
    have hphase : Complex.normSq ((Real.cos β : ℂ) + Complex.I * (Real.sin β : ℂ)) = 1 := by
      simp only [Complex.normSq_apply, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im,
        ofReal_im, mul_zero, sub_zero, add_zero, add_im, mul_im, one_mul, zero_add]
      nlinarith [Real.cos_sq_add_sin_sq β]
    rw [hphase, one_mul, sq]

/-- Every Bloch-sphere pure state `blochKet α β` has a valid Born-rule spin probability
distribution. -/
theorem bornStats_blochKet_isProbDist (α β : ℝ) : (bornStats (blochKet α β)).IsProbDist :=
  bornStats_isProbDist_of_unit (star_blochKet_dotProduct_self α β)

/-- Applying the antiprojector observable $\sigma_X$ to any state vector $\psi \in \mathbb{C}^2$
swaps its Born-rule spin outcome statistics to the orthogonal distribution
$(\mathrm{bornStats}\ \psi)^\perp$. -/
@[simp]
theorem bornStats_pauliX_mulVec (ψ : Fin 2 → ℂ) :
    bornStats (pauliX.mulVec ψ) = (bornStats ψ).perp := by
  ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Finite positive evaluation $A(p)(t) = (\forall_\omega x \in D_t) A(x)$ of a formula $A$ on the
spin measurement outcome domain $D_t$ at time $t$. -/
def finitePosEval (s : Time → SpinStats) (A : SpinOutcome × ℝ → Prop) (t : Time) : Prop :=
  forallOmega (s t).outcomeDomain A

theorem finitePosEval_def (s : Time → SpinStats) (A : SpinOutcome × ℝ → Prop) (t : Time) :
    finitePosEval s A t = forallOmega (s t).outcomeDomain A := by
  rfl

@[simp]
theorem finitePosEval_iff {s : Time → SpinStats} {A : SpinOutcome × ℝ → Prop} {t : Time} :
    finitePosEval s A t ↔ ∀ x ∈ (s t).outcomeDomain, A x := by
  simp [finitePosEval]

/-- Finite negative evaluation $\neg \square A = \square_n A = A(n)(t) =
(\forall_\omega x \in D_t^\perp) A(x)$ on the orthogonal outcome domain $D_t^\perp$ at time $t$. -/
def finiteNegEval (s : Time → SpinStats) (A : SpinOutcome × ℝ → Prop) (t : Time) : Prop :=
  forallOmega (s t).perp.outcomeDomain A

theorem finiteNegEval_def (s : Time → SpinStats) (A : SpinOutcome × ℝ → Prop) (t : Time) :
    finiteNegEval s A t = forallOmega (s t).perp.outcomeDomain A := by
  rfl

@[simp]
theorem finiteNegEval_iff {s : Time → SpinStats} {A : SpinOutcome × ℝ → Prop} {t : Time} :
    finiteNegEval s A t ↔ ∀ x ∈ (s t).perp.outcomeDomain, A x := by
  simp [finiteNegEval]

/-- Applying the modal negation operation $s \mapsto s^\perp$ twice ($\neg \square_n A =
\neg \neg \square A$) recovers the finite measurement formula
$A(p)(t) = (\forall_\omega x \in D_t) A(x)$ (the finite part of $\square A$). -/
theorem doubleNeg_box_eq_finitePart (s : Time → SpinStats) (A : SpinOutcome × ℝ → Prop)
    (t : Time) :
    finiteNegEval (fun τ ↦ (s τ).perp) A t = finitePosEval s A t := by
  rw [finiteNegEval_def, finitePosEval_def]
  simp

/-- Intuitionistic double-negation introduction for $\square A$: whenever the finite outcome domain
$D_t$ is contained in the full pure-state domain $D_{\text{pure}}(t)$, the infinite pure-state
representation $(\forall x \in D_{\text{pure}}(t)) A(x)$ entails its double-negated finite part
$\neg \neg \square A(t) = (\forall_\omega x \in D_t) A(x)$. -/
theorem box_imp_doubleNeg_box {s : Time → SpinStats} {Dpure : Time → Set (SpinOutcome × ℝ)}
    {t : Time} (hsub : (s t).outcomeDomain ⊆ Dpure t) (A : SpinOutcome × ℝ → Prop) :
    forallDom (Dpure t) A → finiteNegEval (fun τ ↦ (s τ).perp) A t := by
  rw [doubleNeg_box_eq_finitePart]
  exact forallDom_imp_forallOmega hsub A

/-- Failure of double-negation elimination ($\neg \neg \square A \not\vdash \square A$): whenever
the pure-state domain $D_{\text{pure}}(t)$ is not exhausted by the finite measurement outcomes
$D_t$, there exists a formula $A$ for which the double negation $\neg \neg \square A(t)$ holds while
the full infinite representation $\square A(t) = (\forall x \in D_{\text{pure}}(t)) A(x)$ fails. -/
theorem exists_doubleNeg_box_and_not_box {s : Time → SpinStats}
    {Dpure : Time → Set (SpinOutcome × ℝ)} {t : Time}
    (hnot : ¬Dpure t ⊆ (s t).outcomeDomain) :
    ∃ A : SpinOutcome × ℝ → Prop,
      finiteNegEval (fun τ ↦ (s τ).perp) A t ∧ ¬forallDom (Dpure t) A := by
  simp only [doubleNeg_box_eq_finitePart]
  exact exists_forallOmega_and_not_forallDom_of_not_subset hnot

/-- Non-vacuity separation witness for double-negation finitization on `SpinStats`: there exist a
valid spin-statistics trajectory `s`, a pure-state domain family `Dpure`, an instant `t`, and a
formula `A` such that `(s t).outcomeDomain ⊆ Dpure t`, `finiteNegEval (fun τ ↦ (s τ).perp) A t`
holds, and `forallDom (Dpure t) A` fails. -/
theorem exists_doubleNeg_box_and_not_box_spinStats :
    ∃ (s : Unit → SpinStats) (Dpure : Unit → Set (SpinOutcome × ℝ)) (t : Unit)
      (A : SpinOutcome × ℝ → Prop),
      (s t).IsProbDist ∧
      (s t).outcomeDomain ⊆ Dpure t ∧
      finiteNegEval (fun τ ↦ (s τ).perp) A t ∧
      ¬forallDom (Dpure t) A := by
  refine ⟨fun _ ↦ SpinStats.mk 1 0, fun _ ↦ Set.univ, (), fun p ↦ p = (.up, 1),
    ⟨by norm_num, le_rfl, by norm_num⟩, Set.subset_univ _, ?_, ?_⟩
  · rw [doubleNeg_box_eq_finitePart, finitePosEval_iff, SpinStats.outcomeDomain_perp_up_one.1]
    intro x hx
    exact hx
  · intro h
    have hdown := forallDom_iff.mp h (.down, 0) (Set.mem_univ _)
    cases hdown

end PositiveNegativeAndNonContradiction

section IrrealDualityAndIntegration

variable {U F : Type*}

/-- Finite evaluation of the irreal antiprojector $\square_y A = A(e)$ at the rejection witness $e$.
-/
def boxIrreal (e : U) (A : U → Prop) : Prop :=
  A e

theorem boxIrreal_def (e : U) (A : U → Prop) :
    boxIrreal e A = A e := by
  rfl

@[simp]
theorem boxIrreal_iff {e : U} {A : U → Prop} :
    boxIrreal e A ↔ A e :=
  Iff.rfl

/-- Para-infinite impossibility operator $\cancel{\square} A := (\forall z \in N) A(z)$ over the
container of failures $N : \mathrm{Set}\ U$. -/
def boxImpossible (N : Set U) (A : U → Prop) : Prop :=
  forallDom N A

theorem boxImpossible_def (N : Set U) (A : U → Prop) :
    boxImpossible N A = forallDom N A := by
  rfl

@[simp]
theorem boxImpossible_iff {N : Set U} {A : U → Prop} :
    boxImpossible N A ↔ ∀ z ∈ N, A z := by
  simp [boxImpossible]

/-- Basic Logic reflection equation for the impossibility operator $\cancel{\square}$:
for any closed/boxed premise $\Gamma$ ($\square \Gamma \leftrightarrow \Gamma$),
$\square \Gamma \vdash \cancel{\square} A \iff \forall z,\; \Gamma \wedge z \in N \to A(z)$. -/
theorem defimp_iff {Γ boxΓ : Prop} (hclosed : boxΓ ↔ Γ) (N : Set U) (A : U → Prop) :
    (boxΓ → boxImpossible N A) ↔ ∀ z : U, Γ ∧ z ∈ N → A z := by
  rw [hclosed]
  exact defforall_iff Γ N A

/-- Multiple-conclusion / classical switching of the universal quantifier reflection equation across
the turnstile:
$(\exists x \in D) A(x) \vdash \Delta \iff \forall z,\; (A(z) \to z \notin D \vee \Delta)$. -/
theorem existsDom_imp_iff_imp_not_mem_or (D : Set U) (A : U → Prop) (Δ : Prop) :
    (existsDom D A → Δ) ↔ ∀ z : U, A z → z ∉ D ∨ Δ := by
  rw [defexists_iff]
  refine ⟨fun h z hAz ↦ ?_, fun h z ⟨hAz, hzD⟩ ↦ (h z hAz).resolve_left (not_not.mpr hzD)⟩
  by_cases hz : z ∈ D
  · exact Or.inr (h z ⟨hAz, hz⟩)
  · exact Or.inl hz

/-- Basic Logic reflection characterization of the possibility modality $\Diamond : F \to F$ on an
entailment preorder $(F, \le)$:
$\forall A \Delta : F,\; \Diamond A \le \Diamond \Delta \leftrightarrow A \le \Diamond \Delta$. -/
def IsModalPossibility [LE F] (dia : F → F) : Prop :=
  ∀ A Δ : F, dia A ≤ dia Δ ↔ A ≤ dia Δ

theorem isModalPossibility_def [LE F] (dia : F → F) :
    IsModalPossibility dia = ∀ A Δ : F, dia A ≤ dia Δ ↔ A ≤ dia Δ := by
  rfl

@[simp]
theorem isModalPossibility_iff [LE F] {dia : F → F} :
    IsModalPossibility dia ↔ ∀ A Δ : F, dia A ≤ dia Δ ↔ A ≤ dia Δ :=
  Iff.rfl

/-- Order-duality between `IsModalPossibility` and `IsModalProjector`: an operator
$\Diamond : F \to F$ satisfies the possibility reflection equation on $(F, \le)$ if and only if it
satisfies the necessity projector equation on the dual order $F^{\mathrm{od}}$. -/
theorem isModalPossibility_iff_isModalProjector_toDual [LE F] (dia : F → F) :
    IsModalPossibility dia ↔
      IsModalProjector (fun x : OrderDual F ↦ OrderDual.toDual (dia (OrderDual.ofDual x))) :=
  ⟨fun h Γ A ↦ h (OrderDual.ofDual A) (OrderDual.ofDual Γ),
    fun h A Δ ↦ h (OrderDual.toDual Δ) (OrderDual.toDual A)⟩

/-- Dual reflexivity of possibility: $A \le \Diamond A$ for every $A : F$. -/
theorem IsModalPossibility.le_dia [Preorder F] {dia : F → F} (hdia : IsModalPossibility dia)
    (A : F) : A ≤ dia A :=
  (hdia A A).mp le_rfl

/-- Dual transitivity of possibility: $\Diamond (\Diamond A) \le \Diamond A$ for every $A : F$. -/
theorem IsModalPossibility.dia_dia_le [Preorder F] {dia : F → F} (hdia : IsModalPossibility dia)
    (A : F) : dia (dia A) ≤ dia A :=
  (hdia (dia A) A).mpr le_rfl

/-- Idempotence of the possibility operator in any partial order:
$\Diamond (\Diamond A) = \Diamond A$. -/
theorem IsModalPossibility.dia_dia_eq [PartialOrder F] {dia : F → F}
    (hdia : IsModalPossibility dia) (A : F) : dia (dia A) = dia A :=
  le_antisymm (hdia.dia_dia_le A) (hdia.le_dia (dia A))

/-- Monotonicity of the possibility operator: $A \le B \implies \Diamond A \le \Diamond B$. -/
theorem IsModalPossibility.mono [Preorder F] {dia : F → F} (hdia : IsModalPossibility dia) :
    Monotone dia := fun A B hAB ↦ (hdia A B).mpr (hAB.trans (hdia.le_dia B))

/-- Equivalence of the possibility reflection equation
$\Diamond A \le \Diamond \Delta \leftrightarrow A \le \Diamond \Delta$ with the closure-operator
axioms ($A \le \Diamond A$, $\Diamond \Diamond A \le \Diamond A$, and monotonicity of $\Diamond$).
-/
theorem isModalPossibility_iff_closure [Preorder F] (dia : F → F) :
    IsModalPossibility dia ↔
      (∀ A : F, A ≤ dia A) ∧ (∀ A : F, dia (dia A) ≤ dia A) ∧ Monotone dia := by
  refine ⟨fun h ↦ ⟨h.le_dia, h.dia_dia_le, h.mono⟩, fun ⟨hT, h4, hmono⟩ A Δ ↦ ?_⟩
  exact ⟨fun h ↦ (hT A).trans h, fun h ↦ (hmono h).trans (h4 Δ)⟩

/-- Every modal possibility operator `dia` on a partial order `F` induces a canonical Mathlib
`ClosureOperator F`. -/
def IsModalPossibility.toClosureOperator [PartialOrder F] {dia : F → F}
    (hdia : IsModalPossibility dia) : ClosureOperator F :=
  ClosureOperator.mk' dia hdia.mono hdia.le_dia hdia.dia_dia_le

@[simp]
theorem IsModalPossibility.toClosureOperator_apply [PartialOrder F] {dia : F → F}
    (hdia : IsModalPossibility dia) (x : F) : hdia.toClosureOperator x = dia x := by
  rfl

/-- Conversely, every Mathlib `ClosureOperator F` satisfies `IsModalPossibility`. -/
theorem isModalPossibility_of_closureOperator [PartialOrder F] (c : ClosureOperator F) :
    IsModalPossibility c := by
  rw [isModalPossibility_iff_closure]
  exact ⟨c.le_closure, fun A ↦ (c.idempotent A).le, c.monotone⟩

/-- Concrete S4 modal possibility operator $\Diamond_T$ on direction-indexed formulas `D → Prop`
induced by existential quantification over a domain $T : \mathrm{Set}\ D$:
$(\Diamond_T A)(d) := A(d) \vee (\exists x \in T) A(x)$. -/
def modalDia {D : Type*} (T : Set D) (A : D → Prop) : D → Prop :=
  fun d ↦ A d ∨ existsDom T A

theorem modalDia_def {D : Type*} (T : Set D) (A : D → Prop) :
    modalDia T A = fun d ↦ A d ∨ existsDom T A := by
  rfl

@[simp]
theorem modalDia_apply {D : Type*} (T : Set D) (A : D → Prop) (d : D) :
    modalDia T A d ↔ A d ∨ ∃ x ∈ T, A x := by
  simp [modalDia]

/-- For every container $T : \mathrm{Set}\ D$, `modalDia T` satisfies the possibility reflection
equation `IsModalPossibility (modalDia T)` on `D → Prop`. -/
theorem isModalPossibility_modalDia {D : Type*} (T : Set D) :
    IsModalPossibility (modalDia T) := by
  rw [isModalPossibility_iff_closure]
  refine ⟨fun A d hA ↦ (modalDia_apply T A d).mpr (Or.inl hA), fun A d h ↦ ?_,
    fun A B hAB d h ↦ ?_⟩
  · rcases (modalDia_apply T (modalDia T A) d).mp h with hA | ⟨x, hx, hAx⟩
    · exact hA
    · rcases (modalDia_apply T A x).mp hAx with hAx' | hex
      · exact (modalDia_apply T A d).mpr (Or.inr ⟨x, hx, hAx'⟩)
      · exact (modalDia_apply T A d).mpr (Or.inr hex)
  · exact (modalDia_apply T B d).mpr
      (((modalDia_apply T A d).mp h).imp (hAB d) fun ⟨x, hx, hAx⟩ ↦ ⟨x, hx, hAB x hAx⟩)

/-- Classical De Morgan duality between `modalDia` and `modalBox`:
$(\Diamond_T A)(d) \leftrightarrow \neg (\square_T (\neg A))(d)$. -/
theorem modalDia_iff_not_modalBox_not {D : Type*} (T : Set D) (A : D → Prop) (d : D) :
    modalDia T A d ↔ ¬modalBox T (fun x ↦ ¬A x) d := by
  simp only [modalDia_apply, modalBox_apply]
  push Not
  exact or_iff_not_imp_left

/-- Possibility as an abstract quantifier on $T$ with membership exclusion:
$(\exists x \in T) A(x) \vdash \Diamond \Delta \iff
\forall \xi,\; (A(\xi) \to \xi \notin T \vee \Diamond \Delta)$. -/
theorem existsDom_imp_dia_iff_not_mem_or (T : Set U) (A : U → Prop) (diaΔ : Prop) :
    (existsDom T A → diaΔ) ↔ ∀ ξ : U, A ξ → ξ ∉ T ∨ diaΔ :=
  existsDom_imp_iff_imp_not_mem_or T A diaΔ

/-- Possibility as an abstract quantifier on $T$ with positive membership:
$(\exists x \in T) A(x) \vdash \Diamond \Delta \iff
\forall \xi,\; (\xi \in T \wedge A(\xi) \to \Diamond \Delta)$. -/
theorem existsDom_imp_dia_iff_mem_and (T : Set U) (A : U → Prop) (diaΔ : Prop) :
    (existsDom T A → diaΔ) ↔ ∀ ξ : U, ξ ∈ T ∧ A ξ → diaΔ := by
  rw [defexists_iff]
  exact ⟨fun h ξ ⟨hξ, hA⟩ ↦ h ξ ⟨hA, hξ⟩, fun h ξ ⟨hA, hξ⟩ ↦ h ξ ⟨hξ, hA⟩⟩

/-- Standard negation of $(\exists x \in T) A(x)$ as $\forall x,\; \neg(x \in T \wedge A(x))$. -/
theorem not_existsDom_iff (T : Set U) (A : U → Prop) :
    ¬existsDom T A ↔ ∀ x : U, ¬(x ∈ T ∧ A x) := by
  simp

/-- When primitive rejection is defined as the complement $N = T^c$ ($x \in N \leftrightarrow
x \notin T$), universal quantification of $A$ over the rejection domain $N$ is
$\cancel{\square} A = (\forall x \in T^c) A(x)$. -/
theorem boxImpossible_compl_iff (T : Set U) (A : U → Prop) :
    boxImpossible Tᶜ A ↔ ∀ x : U, x ∉ T → A x := by
  simp [boxImpossible_iff]

/-- Separation of $\square$ and $\Diamond$: for the abstract quantifiers
$\square_T A = (\forall x \in T) A(x)$ and $\Diamond_T A = (\exists x \in T) A(x)$ on the domain
$T$, $\square_T$ and $\Diamond_T$ differ on at least one formula $A$ if and only if $T$ is not an
infinite singleton (`¬IsInfiniteSingleton T`). -/
theorem exists_forallDom_not_iff_existsDom_iff_not_isInfiniteSingleton (T : Set U) :
    (∃ A : U → Prop, ¬(forallDom T A ↔ existsDom T A)) ↔ ¬IsInfiniteSingleton T := by
  simp

/-- On a null domain $N_t = \emptyset$, universal quantification $(\forall i \in \emptyset) \beta_i$
is vacuously true and carries zero object information. -/
theorem nullDomain_forallDom_iff (β : U → Prop) :
    forallDom (∅ : Set U) β ↔ True := by
  simp

/-- Integration from existential realization to finite additive conjunction: once an existential
datum $(\exists x \in D_t) A(x)$ is formed on an intensional infinite singleton $D_t$ relative to
a formula family $\mathcal{F}$ (`hD : IsInfiniteSingletonOn ℱ Dt`, `hA : A ∈ ℱ`) under a context
$\Gamma$ ($\Gamma \to (\exists x \in D_t) A(x)$), the symmetric-mode equivalence converts it into
the universal thing-presentation $\Gamma \to (\forall x \in D_t) A(x)$, and naming any finite
family of detected elements $s : \mathrm{Finset}\ U$ in $D_t$ (`hs : (s : Set U) ⊆ Dt`) yields the
finite conjunction (word-presentation) $\Gamma \to \bigwedge_{\beta \in s} A(\beta)$. -/
theorem integration_to_finite_conjunction {Γ : Prop} {ℱ : Set (U → Prop)} {Dt : Set U}
    (hD : IsInfiniteSingletonOn ℱ Dt) {A : U → Prop} (hA : A ∈ ℱ) (hex : Γ → existsDom Dt A)
    {s : Finset U} (hs : (s : Set U) ⊆ Dt) :
    (Γ → forallDom Dt A) ∧ (Γ → ∀ β ∈ s, A β) := by
  have huniv : Γ → forallDom Dt A := fun hΓ ↦
    forallDom_iff.mpr ((isInfiniteSingletonOn_iff.mp hD A hA).mpr (existsDom_iff.mp (hex hΓ)))
  refine ⟨huniv, fun hΓ β hβ ↦ forallOmega_iff.mp (forallDom_imp_forallOmega hs A (huniv hΓ)) β hβ⟩

/-- Non-vacuity of `integration_to_finite_conjunction` on an infinite domain with multiple named
elements (`s.card ≥ 2`): on `Dt = Set.univ : Set ℕ` with `ℱ = indistinguishableFormulas Set.univ`
and `s = {0, 1}`, all hypotheses of `integration_to_finite_conjunction` hold jointly and yield the
finite conjunction over `s`. -/
theorem exists_integration_to_finite_conjunction_nontrivial :
    ∃ (ℱ : Set (ℕ → Prop)) (Dt : Set ℕ) (A : ℕ → Prop) (s : Finset ℕ),
      Dt.Infinite ∧ 2 ≤ s.card ∧ (s : Set ℕ) ⊆ Dt ∧
        IsInfiniteSingletonOn ℱ Dt ∧ A ∈ ℱ ∧ (True → existsDom Dt A) ∧
        (True → forallDom Dt A) ∧ (True → ∀ β ∈ s, A β) := by
  let ℱ := indistinguishableFormulas (Set.univ : Set ℕ)
  let Dt : Set ℕ := Set.univ
  let A : ℕ → Prop := fun _ ↦ True
  let s : Finset ℕ := {0, 1}
  have hD : IsInfiniteSingletonOn ℱ Dt := isInfiniteSingletonOn_indistinguishable Set.univ_nonempty
  have hA : A ∈ ℱ := mem_indistinguishableFormulas_iff.mpr fun _ _ _ _ ↦ Iff.rfl
  have hex : True → existsDom Dt A := fun _ ↦ existsDom_iff.mpr ⟨0, trivial, trivial⟩
  have hs : (s : Set ℕ) ⊆ Dt := Set.subset_univ _
  have hint := integration_to_finite_conjunction hD hA hex hs
  exact ⟨ℱ, Dt, A, s, Set.infinite_univ, by decide, hs, hD, hA, hex, hint.1, hint.2⟩

/-- In any Boolean algebra, the De Morgan dual $\Diamond x := (\square x^c)^c$ of a modal
projector $\square$ satisfies the possibility reflection law `IsModalPossibility`. -/
theorem isModalPossibility_dual_of_isModalProjector {B : Type*} [BooleanAlgebra B]
    {box : B → B} (hbox : IsModalProjector box) :
    IsModalPossibility (fun x : B ↦ (box xᶜ)ᶜ) := by
  intro A Δ
  rw [compl_le_compl_iff_le, le_compl_iff_le_compl]
  exact hbox Δᶜ Aᶜ

/-- Excluded middle law $1 \vdash \neg \Diamond A, \Diamond A$ in any Boolean algebra equipped with
a modal projector $\square$ (`hbox : IsModalProjector box`) and its De Morgan dual possibility
operator $\Diamond x = (\square x^c)^c$: $\Diamond$ is a modal possibility operator,
$(\Diamond A)^c = \square A^c$, $\top \le \square A^c \sqcup \Diamond A$, and
$\top \le (\Diamond A)^c \sqcup \Diamond A$. -/
theorem modal_excludedMiddle_dual {B : Type*} [BooleanAlgebra B] {box : B → B}
    (hbox : IsModalProjector box) (A : B) :
    let dia := fun x : B ↦ (box xᶜ)ᶜ
    IsModalPossibility dia ∧ (dia A)ᶜ = box Aᶜ ∧ ⊤ ≤ box Aᶜ ⊔ dia A ∧ ⊤ ≤ (dia A)ᶜ ⊔ dia A := by
  intro dia
  refine ⟨isModalPossibility_dual_of_isModalProjector hbox, compl_compl (box Aᶜ), ?_, ?_⟩
  · change ⊤ ≤ box Aᶜ ⊔ (box Aᶜ)ᶜ
    simp
  · simp

/-- Equivalence of impossibility of the negated predicate with negated possibility, and the
resulting excluded middle disjunction $\cancel{\square} (\neg A) \vee \Diamond A$. -/
theorem excludedMiddle_boxImpossible_not_or_existsDom (T : Set U) (A : U → Prop) :
    (boxImpossible T (fun x ↦ ¬A x) ↔ ¬existsDom T A) ∧
      (boxImpossible T (fun x ↦ ¬A x) ∨ existsDom T A) := by
  have hiff : boxImpossible T (fun x ↦ ¬A x) ↔ ¬existsDom T A := by
    simp [boxImpossible_iff, existsDom_iff]
  exact ⟨hiff, (Classical.em (existsDom T A)).symm.imp_left hiff.mpr⟩

/-- When the failure domain $N$ is an intensional infinite singleton on a formula family
$\mathcal{F}$ (`hN : IsInfiniteSingletonOn ℱ N`, `hA : A ∈ ℱ`) and $N \cup T$ covers a witness
$z \in N \cup T$ satisfying $A(z)$, the pre-logical excluded middle
$\cancel{\square} A \vee \Diamond A$ holds directly by displacement on $N$ or existential
introduction on $T$. -/
theorem excludedMiddle_of_isInfiniteSingleton_failure {ℱ : Set (U → Prop)} {N T : Set U}
    (hN : IsInfiniteSingletonOn ℱ N) {A : U → Prop} (hA : A ∈ ℱ) {z : U} (hz : z ∈ N ∪ T)
    (hAz : A z) : boxImpossible N A ∨ existsDom T A := by
  rcases hz with hzN | hzT
  · exact Or.inl (boxImpossible_iff.mpr (displacement_of_isInfiniteSingletonOn hN hA hzN hAz))
  · exact Or.inr (existsDom_iff.mpr ⟨z, hzT, hAz⟩)

/-- Quantum-modal synthesis of the excluded middle law $1 \vdash \cancel{\square} A, \Diamond A$:
in the quantum model of modal operators where $1$ is the two-qubit singlet state `singletDensity`
and $\perp$ is the maximally mixed state `maximallyMixedState`,
(1) the Kleinian position duality $*$ exchanges $1$ and $\perp$,
(2) `singletDensity` is a pure, swap-invariant density matrix,
(3) the singlet state $1$ is direction-independent under all $\mathrm{SU}(2)$ spin rotations
    ($(U \otimes U)|\Psi^-\rangle = |\Psi^-\rangle$ for $\det U = 1$),
(4) tracing out either particle leaves the other particle in the maximally mixed state
    $\perp = \frac{1}{2} I_2$, and
(5) it is impossible (`boxImpossible` / `¬existsDom`) for either reduced state of the singlet to
    coincide with any pure Bloch-sphere projector $P_{\uparrow_d}$ on the unit sphere $S^2$. -/
theorem singlet_excludedMiddle_quantum_interpretation :
    let sphere : Set (Fin 3 → ℝ) := {d | d ⬝ᵥ d = 1}
    KleinianPosition.one.dual = KleinianPosition.bot ∧
      KleinianPosition.bot.dual = KleinianPosition.one ∧
      singletDensity.IsDensityMatrix ∧
      singletDensity * singletDensity = singletDensity ∧
      singletDensity.submatrix Prod.swap Prod.swap = singletDensity ∧
      (∀ U : Matrix (Fin 2) (Fin 2) ℂ, U.det = 1 →
        (U ⊗ₖ U).mulVec singletKet = singletKet) ∧
      Matrix.partialTraceRight singletDensity = maximallyMixedState ∧
      Matrix.partialTraceLeft singletDensity = maximallyMixedState ∧
      boxImpossible sphere
        (fun d ↦ Matrix.partialTraceRight singletDensity ≠ blochProjUp d) ∧
      ¬existsDom sphere
        (fun d ↦ Matrix.partialTraceRight singletDensity = blochProjUp d) ∧
      boxImpossible sphere
        (fun d ↦ Matrix.partialTraceLeft singletDensity ≠ blochProjUp d) ∧
      ¬existsDom sphere
        (fun d ↦ Matrix.partialTraceLeft singletDensity = blochProjUp d) := by
  intro sphere
  have hR : boxImpossible sphere
      (fun d ↦ Matrix.partialTraceRight singletDensity ≠ blochProjUp d) := by
    rw [boxImpossible_iff]
    intro d hd
    rw [partialTraceRight_singletDensity]
    exact maximallyMixedState_ne_blochProjUp_of_unit hd
  have hL : boxImpossible sphere
      (fun d ↦ Matrix.partialTraceLeft singletDensity ≠ blochProjUp d) := by
    rw [boxImpossible_iff]
    intro d hd
    rw [partialTraceLeft_singletDensity]
    exact maximallyMixedState_ne_blochProjUp_of_unit hd
  refine ⟨KleinianPosition.dual_one, KleinianPosition.dual_bot, isDensityMatrix_singletDensity,
    singletDensity_mul_singletDensity, singletDensity_submatrix_swap,
    fun _ hU ↦ kronecker_self_mulVec_singletKet_of_det_eq_one hU,
    partialTraceRight_singletDensity, partialTraceLeft_singletDensity,
    hR, (excludedMiddle_boxImpossible_not_or_existsDom sphere _).1.mp hR,
    hL, (excludedMiddle_boxImpossible_not_or_existsDom sphere _).1.mp hL⟩

end IrrealDualityAndIntegration

end Papers.arxiv_2511_04708
