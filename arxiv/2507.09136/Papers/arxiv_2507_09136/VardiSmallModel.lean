module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Kudinov, M. Rybakov, "Complexity of the
   variable-free fragments of non-normal modal logics (extended version)", arXiv:2507.09136,
   https://arxiv.org/abs/2507.09136. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_09136/README.md.
-/

public import Papers.arxiv_2507_09136.LogicsAndFragments

import Mathlib.Tactic

/-!
# Vardi's Small-Model Theorem and Witness Tables for Non-Normal Modal Logics

Unconditional formalization under standard Lean axioms of Vardi's (1989) polynomial-size
neighborhood model theorem and witness-table characterization for all 16 non-normal modal logics
`nonNormalLogic spec` ($\mathrm{E}$, $\mathrm{EM}$, $\mathrm{EN}$, $\mathrm{EMN}$, with $+4$ and/or
$+\mathrm{D}$):

- **Frame characterization & soundness**: `SatisfiesFrameSpec spec F` characterizes the
  neighborhood frame conditions matching `spec.axioms`, yielding soundness
  (`nbhdValidOnFrame_of_mem_nonNormalLogic`), consistency of every `nonNormalLogic spec` via the
  one-world frame `unitFrame` (`isConsistentLogic_nonNormalLogic`), and canonical frames
  `canonicalFrame spec` (`isCanonicalFrame_canonicalFrame`, `satisfiesFrameSpec_canonicalFrame`).
- **Subformula-closure extension & witness tables**: `subformulaExtList φ` extends
  `φ.subformulaList` with $\top$, $\bot$, and $\neg \psi, \neg \Diamond \psi$ for every
  $\Diamond \psi$ subformula; `ValidWitness spec φ` captures polynomial-size witness tables on
  $1 \le m \le |\mathrm{ext}(\varphi)|^2 + 2$ worlds satisfying the Boolean and modal frame
  conditions (`cong_ok`, `mono_ok`, `nec_ok`, `serial_ok`, `trans_nonMono_ok`, `trans_mono_ok`).
- **Soundness & completeness of witness tables**:
  - `witness_implies_not_mem`: any `ValidWitness spec φ` induces a neighborhood model
    (`witnessFrame`, `witnessVal`) satisfying `SatisfiesFrameSpec spec` and refuting $\varphi$ at
    world $0$ (using explicit iterative transitive closure when `spec.hasM` and `spec.has4` both
    hold), so $\varphi \notin \mathrm{nonNormalLogic}\; \mathrm{spec}$.
  - `not_mem_implies_small_witness`: if $\varphi \notin \mathrm{nonNormalLogic}\; \mathrm{spec}$,
    selecting one falsifying MCS and one separating MCS per non-inclusion pair in
    `subformulaExtList φ` from `canonicalFrame spec` produces a `ValidWitness spec φ` with at most
    $|\mathrm{ext}(\varphi)|^2 + 1$ worlds.
  - `not_mem_nonNormalLogic_iff_validWitness` and `not_mem_nonNormalLogic_iff_exists_small_frame`:
    exact equivalence between non-theoremhood, existence of a witness table, and refutability on a
    polynomial-size neighborhood frame.

## Main declarations

- `SatisfiesFrameSpec`, `satisfiesFrameSpec_iff_valid_axioms`,
  `nbhdValidOnFrame_of_mem_nonNormalLogic`.
- `unitFrame`, `satisfiesFrameSpec_unitFrame`, `isConsistentLogic_nonNormalLogic`.
- `canonicalFrame`, `isCanonicalFrame_canonicalFrame`, `satisfiesFrameSpec_canonicalFrame`,
  `exists_canonical_countermodel`.
- `subformulaExtList`, `boxPair`, `ValidWitness`.
- `witnessFrame`, `witnessVal`, `exists_model_of_validWitness`, `witness_implies_not_mem`.
- `not_mem_implies_small_witness`, `not_mem_nonNormalLogic_iff_validWitness`,
  `not_mem_nonNormalLogic_iff_exists_small_fin_frame`,
  `not_mem_nonNormalLogic_iff_exists_small_frame`.

## Source correspondence

- `main-3-eng-ds-3-arXiv.tex` (citing Vardi 1989 for
  $\mathrm{coNP}$-completeness of $\mathrm{E}, \mathrm{EM}, \mathrm{EN}, \mathrm{EMN}$ and
  their $+4$ / $+\mathrm{D}$ extensions): all small-model and witness-table theorems above.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_09136

/-! ### Frame Conditions, Soundness, and Canonical Frames -/

/-- Frame condition corresponding to a `LogicSpec`: monotonicity for `hasM`, necessitation
$\bm{\Box} W = W$ for `hasN`, transitivity for `has4`, and seriality $\bm{\Box} \emptyset =
\emptyset$ for `hasD`. -/
def SatisfiesFrameSpec (spec : LogicSpec) {W : Type*} (F : NeighborhoodFrame W) : Prop :=
  (spec.hasM = true → F.IsMonotonic) ∧
  (spec.hasN = true → F.box Set.univ = Set.univ) ∧
  (spec.has4 = true → F.IsTransitive) ∧
  (spec.hasD = true → F.box ∅ = ∅)

/-- Definitional expansion of `SatisfiesFrameSpec`. -/
lemma satisfiesFrameSpec_def (spec : LogicSpec) {W : Type*} (F : NeighborhoodFrame W) :
    SatisfiesFrameSpec spec F =
      ((spec.hasM = true → F.IsMonotonic) ∧
       (spec.hasN = true → F.box Set.univ = Set.univ) ∧
       (spec.has4 = true → F.IsTransitive) ∧
       (spec.hasD = true → F.box ∅ = ∅)) := rfl

/-- Characterization of `SatisfiesFrameSpec`. -/
@[simp, grind =] theorem satisfiesFrameSpec_iff {spec : LogicSpec} {W : Type*}
    {F : NeighborhoodFrame W} :
    SatisfiesFrameSpec spec F ↔
      (spec.hasM = true → F.IsMonotonic) ∧
      (spec.hasN = true → F.box Set.univ = Set.univ) ∧
      (spec.has4 = true → F.IsTransitive) ∧
      (spec.hasD = true → F.box ∅ = ∅) := Iff.rfl

/-- Extract monotonicity from `SatisfiesFrameSpec` when `spec.hasM = true`. -/
theorem SatisfiesFrameSpec.isMonotonic {spec : LogicSpec} {W : Type*} {F : NeighborhoodFrame W}
    (hF : SatisfiesFrameSpec spec F) (hM : spec.hasM = true) : F.IsMonotonic := hF.1 hM

/-- Extract $\bm{\Box} W = W$ from `SatisfiesFrameSpec` when `spec.hasN = true`. -/
theorem SatisfiesFrameSpec.box_univ {spec : LogicSpec} {W : Type*} {F : NeighborhoodFrame W}
    (hF : SatisfiesFrameSpec spec F) (hN : spec.hasN = true) : F.box Set.univ = Set.univ :=
  hF.2.1 hN

/-- Extract transitivity from `SatisfiesFrameSpec` when `spec.has4 = true`. -/
theorem SatisfiesFrameSpec.isTransitive {spec : LogicSpec} {W : Type*} {F : NeighborhoodFrame W}
    (hF : SatisfiesFrameSpec spec F) (h4 : spec.has4 = true) : F.IsTransitive := hF.2.2.1 h4

/-- Extract $\bm{\Box} \emptyset = \emptyset$ from `SatisfiesFrameSpec` when `spec.hasD = true`. -/
theorem SatisfiesFrameSpec.box_empty {spec : LogicSpec} {W : Type*} {F : NeighborhoodFrame W}
    (hF : SatisfiesFrameSpec spec F) (hD : spec.hasD = true) : F.box ∅ = ∅ := hF.2.2.2 hD

/-- Frame correspondence for `axN`: $F \models \Box \top \iff \bm{\Box} W = W$. -/
theorem nbhdValidOnFrame_axN_iff {W : Type*} (F : NeighborhoodFrame W) :
    axN.NbhdValidOnFrame F ↔ F.box Set.univ = Set.univ := by
  rw [axN_def, ModalFormula.nbhdValidOnFrame_iff]
  constructor
  · intro h
    ext w
    simp only [Set.mem_univ, iff_true]
    have hv := h (fun _ ↦ ∅) w
    rwa [ModalFormula.nbhdSatisfies_box, ModalFormula.nbhdTruthSet_top] at hv
  · intro h V w
    rw [ModalFormula.nbhdSatisfies_box, ModalFormula.nbhdTruthSet_top, h]
    trivial

/-- Frame correspondence for `axD`: $F \models \Diamond \top \iff \bm{\Box} \emptyset = \emptyset$.
-/
theorem nbhdValidOnFrame_axD_iff {W : Type*} (F : NeighborhoodFrame W) :
    axD.NbhdValidOnFrame F ↔ F.box ∅ = ∅ := by
  rw [axD_def, ModalFormula.nbhdValidOnFrame_iff]
  constructor
  · intro h
    ext w
    simp only [Set.mem_empty_iff_false, iff_false]
    have hv := h (fun _ ↦ ∅) w
    rwa [ModalFormula.nbhdSatisfies_dia, ModalFormula.nbhdTruthSet_top, Set.compl_univ] at hv
  · intro h V w
    rw [ModalFormula.nbhdSatisfies_dia, ModalFormula.nbhdTruthSet_top, Set.compl_univ, h]
    exact id

/-- A neighborhood frame `F` satisfies `SatisfiesFrameSpec spec F` iff every axiom in `spec.axioms`
is valid on `F`. -/
theorem satisfiesFrameSpec_iff_valid_axioms {spec : LogicSpec} {W : Type*}
    (F : NeighborhoodFrame W) :
    SatisfiesFrameSpec spec F ↔ ∀ ψ ∈ spec.axioms, ψ.NbhdValidOnFrame F := by
  have hMiff : (ModalLogic.axM 0 1).NbhdValidOnFrame F ↔ F.IsMonotonic :=
    NeighborhoodFrame.isMonotonic_iff_valid_axiomM (by decide : (0 : ℕ) ≠ 1) F
  have h4iff : (ModalLogic.axFour 0).NbhdValidOnFrame F ↔ F.IsTransitive :=
    NeighborhoodFrame.isTransitive_iff_valid_axiomFour 0 F
  constructor
  · intro hF ψ hψ
    rw [LogicSpec.axioms_def, Set.mem_ofPred_eq] at hψ
    rcases hψ with ⟨hM, rfl⟩ | ⟨hN, rfl⟩ | ⟨h4, rfl⟩ | ⟨hD, rfl⟩
    · exact hMiff.mpr (hF.isMonotonic hM)
    · exact (nbhdValidOnFrame_axN_iff F).mpr (hF.box_univ hN)
    · exact h4iff.mpr (hF.isTransitive h4)
    · exact (nbhdValidOnFrame_axD_iff F).mpr (hF.box_empty hD)
  · intro hval
    refine ⟨fun hM ↦ hMiff.mp (hval _ ?_), fun hN ↦ (nbhdValidOnFrame_axN_iff F).mp (hval _ ?_),
      fun h4 ↦ h4iff.mp (hval _ ?_), fun hD ↦ (nbhdValidOnFrame_axD_iff F).mp (hval _ ?_)⟩
    · rw [LogicSpec.axioms_def, Set.mem_ofPred_eq]; exact Or.inl ⟨hM, rfl⟩
    · rw [LogicSpec.axioms_def, Set.mem_ofPred_eq]; exact Or.inr (Or.inl ⟨hN, rfl⟩)
    · rw [LogicSpec.axioms_def, Set.mem_ofPred_eq]; exact Or.inr (Or.inr (Or.inl ⟨h4, rfl⟩))
    · rw [LogicSpec.axioms_def, Set.mem_ofPred_eq]; exact Or.inr (Or.inr (Or.inr ⟨hD, rfl⟩))

/-- Soundness of `nonNormalLogic spec`: if `F` satisfies `SatisfiesFrameSpec spec F`, then every
theorem of `nonNormalLogic spec` is valid on `F`. -/
theorem nbhdValidOnFrame_of_mem_nonNormalLogic {spec : LogicSpec} {W : Type*}
    {F : NeighborhoodFrame W} (hF : SatisfiesFrameSpec spec F) {ψ : ModalFormula ℕ}
    (hψ : ψ ∈ nonNormalLogic spec) : ψ.NbhdValidOnFrame F := by
  rw [nonNormalLogic_def] at hψ
  exact ModalLogic.nbhdValidOnFrame_of_mem_ofAxioms
    ((satisfiesFrameSpec_iff_valid_axioms F).mp hF) hψ

/-- One-world neighborhood frame on `Unit` with $\bm{\Box} X = \mathrm{univ}$ iff
$X = \mathrm{univ}$ and $\emptyset$ otherwise. -/
def unitFrame : NeighborhoodFrame Unit where
  box X := { _u : Unit | X = Set.univ }

/-- Definitional expansion of `unitFrame`. -/
lemma unitFrame_def : unitFrame = ⟨fun X ↦ { _u : Unit | X = Set.univ }⟩ := rfl

/-- `unitFrame` satisfies `SatisfiesFrameSpec spec` for every `spec : LogicSpec`. -/
theorem satisfiesFrameSpec_unitFrame (spec : LogicSpec) :
    SatisfiesFrameSpec spec unitFrame := by
  have hbox_univ : unitFrame.box Set.univ = Set.univ := by
    ext u; simp [unitFrame_def]
  have hbox_empty : unitFrame.box ∅ = ∅ := by
    ext u
    simp only [unitFrame_def, Set.mem_empty_iff_false, iff_false]
    intro heq
    have hmem : () ∈ (∅ : Set Unit) := heq ▸ Set.mem_univ ()
    exact hmem
  refine ⟨?_, fun _ ↦ hbox_univ, ?_, fun _ ↦ hbox_empty⟩
  · intro _ X Y hXY u hu
    rw [unitFrame_def, Set.mem_ofPred_eq] at hu ⊢
    exact Set.eq_univ_of_univ_subset (hu ▸ hXY)
  · intro _ X u hu
    rw [unitFrame_def, Set.mem_ofPred_eq] at hu
    rw [hu, hbox_univ, hbox_univ]
    trivial

/-- Every one of the 16 non-normal logics `nonNormalLogic spec` is consistent ($\bot \notin L$). -/
theorem isConsistentLogic_nonNormalLogic (spec : LogicSpec) :
    ModalLogic.IsConsistentLogic (nonNormalLogic spec) := by
  rw [ModalLogic.isConsistentLogic_def]
  intro hbot
  have hval := nbhdValidOnFrame_of_mem_nonNormalLogic (satisfiesFrameSpec_unitFrame spec) hbot
  exact (ModalFormula.nbhdSatisfies_bot unitFrame (fun _ ↦ ∅) ()) (hval (fun _ ↦ ∅) ())

/-- The canonical carrier `ModalLogic.MCS (nonNormalLogic spec)` is nonempty for every `spec`. -/
theorem nonempty_mcs_nonNormalLogic (spec : LogicSpec) :
    Nonempty (ModalLogic.MCS (nonNormalLogic spec)) :=
  ModalLogic.nonempty_mcs_of_isConsistentLogic (isClosed_nonNormalLogic spec)
    (isConsistentLogic_nonNormalLogic spec)

/-- Canonical neighborhood frame for `nonNormalLogic spec`: the supplemented minimal canonical
frame when `spec.hasM = true`, and the minimal canonical frame otherwise. -/
noncomputable def canonicalFrame (spec : LogicSpec) :
    NeighborhoodFrame (ModalLogic.MCS (nonNormalLogic spec)) :=
  if spec.hasM then (ModalLogic.minCanonicalFrame (nonNormalLogic spec)).supplement
  else ModalLogic.minCanonicalFrame (nonNormalLogic spec)

/-- Definitional expansion of `canonicalFrame`. -/
lemma canonicalFrame_def (spec : LogicSpec) :
    canonicalFrame spec =
      if spec.hasM then (ModalLogic.minCanonicalFrame (nonNormalLogic spec)).supplement
      else ModalLogic.minCanonicalFrame (nonNormalLogic spec) := rfl

/-- `canonicalFrame spec` is a canonical frame for `nonNormalLogic spec`. -/
theorem isCanonicalFrame_canonicalFrame (spec : LogicSpec) :
    ModalLogic.IsCanonicalFrame (nonNormalLogic spec) (canonicalFrame spec) := by
  have hL := isClosed_nonNormalLogic spec
  cases hM : spec.hasM
  · rw [canonicalFrame_def, hM]
    simpa using ModalLogic.isCanonicalFrame_minCanonicalFrame hL
  · rw [canonicalFrame_def, hM]
    have hEM : ModalLogic.logicEM ⊆ nonNormalLogic spec := by
      rw [nonNormalLogic_def]
      refine ModalLogic.ofAxioms_subset (ModalLogic.isClosed_ofAxioms _) ?_
      rintro _ rfl
      refine ModalLogic.subset_ofAxioms _ ?_
      rw [LogicSpec.axioms_def, Set.mem_ofPred_eq]
      exact Or.inl ⟨hM, rfl⟩
    simpa using ModalLogic.isCanonicalFrame_supplement_minCanonicalFrame hL hEM

/-- `canonicalFrame spec` satisfies `SatisfiesFrameSpec spec` for every `spec : LogicSpec`. -/
theorem satisfiesFrameSpec_canonicalFrame (spec : LogicSpec) :
    SatisfiesFrameSpec spec (canonicalFrame spec) := by
  let L := nonNormalLogic spec
  have hL : ModalLogic.IsClosed L := isClosed_nonNormalLogic spec
  have hcan : ModalLogic.IsCanonicalFrame L (canonicalFrame spec) :=
    isCanonicalFrame_canonicalFrame spec
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hM
    rw [canonicalFrame_def, hM]
    simpa using (ModalLogic.minCanonicalFrame L).isMonotonic_supplement
  · intro hN
    have haxN : axN ∈ L := by
      dsimp only [L]; rw [nonNormalLogic_def]
      refine ModalLogic.subset_ofAxioms _ ?_
      rw [LogicSpec.axioms_def, Set.mem_ofPred_eq]
      exact Or.inr (Or.inl ⟨hN, rfl⟩)
    conv_lhs => rw [← ModalLogic.proofSet_top hL]
    rw [hcan .top, ← axN_def]
    ext Γ
    simp only [ModalLogic.mem_proofSet_iff]
    exact ⟨fun _ ↦ Set.mem_univ Γ, fun _ ↦ Γ.2.mem_of_mem_logic hL haxN⟩
  · intro h4
    have hE4 : ModalLogic.logicE4 ⊆ L := by
      dsimp only [L]; rw [nonNormalLogic_def]
      refine ModalLogic.ofAxioms_subset (ModalLogic.isClosed_ofAxioms _) ?_
      rintro _ rfl
      refine ModalLogic.subset_ofAxioms _ ?_
      rw [LogicSpec.axioms_def, Set.mem_ofPred_eq]
      exact Or.inr (Or.inr (Or.inl ⟨h4, rfl⟩))
    have htrans := ModalLogic.isTransitive_minCanonicalFrame hL hE4
    cases hM : spec.hasM
    · rw [canonicalFrame_def, hM]; simpa using htrans
    · rw [canonicalFrame_def, hM]; simpa using htrans.supplement
  · intro hD
    have haxD : axD ∈ L := by
      dsimp only [L]; rw [nonNormalLogic_def]
      refine ModalLogic.subset_ofAxioms _ ?_
      rw [LogicSpec.axioms_def, Set.mem_ofPred_eq]
      exact Or.inr (Or.inr (Or.inr ⟨hD, rfl⟩))
    have hre : ((ModalFormula.top : ModalFormula ℕ).neg.iff .bot) ∈ L :=
      hL.taut fun _ _ ↦ rfl
    have hboxeq : ((ModalFormula.top : ModalFormula ℕ).neg.box.iff
        (ModalFormula.bot : ModalFormula ℕ).box) ∈ L := hL.re hre
    have htdia : (((ModalFormula.top : ModalFormula ℕ).neg.box.iff
        (ModalFormula.bot : ModalFormula ℕ).box).nbhdImp
        (axD.nbhdImp (ModalFormula.bot : ModalFormula ℕ).box.neg)).IsTautology := by
      intro v b
      rw [axD_def]
      simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_iff,
        ModalFormula.propEval_box, ModalFormula.propEval_dia, ModalFormula.propEval_neg]
      cases b (ModalFormula.top : ModalFormula ℕ).neg <;>
        cases b (ModalFormula.bot : ModalFormula ℕ) <;> rfl
    have hnotbox : (ModalFormula.bot : ModalFormula ℕ).box.neg ∈ L :=
      hL.mp (hL.mp (hL.taut htdia) hboxeq) haxD
    conv_lhs => rw [← ModalLogic.proofSet_bot hL]
    rw [hcan .bot]
    ext Γ
    simp only [ModalLogic.mem_proofSet_iff]
    exact ⟨fun h ↦ False.elim (((Γ.2.neg_mem_iff hL _).mp
      (Γ.2.mem_of_mem_logic hL hnotbox)) h), False.elim⟩

/-- Every non-theorem $\varphi \notin \mathrm{nonNormalLogic}\; \mathrm{spec}$ is falsified at some
MCS world `w₀` in the canonical model `(canonicalFrame spec, ModalLogic.canonicalVal _)`. -/
theorem exists_canonical_countermodel {spec : LogicSpec} {φ : ModalFormula ℕ}
    (hnot : φ ∉ nonNormalLogic spec) :
    ∃ w₀ : ModalLogic.MCS (nonNormalLogic spec),
      ¬ φ.NbhdSatisfies (canonicalFrame spec)
          (ModalLogic.canonicalVal (nonNormalLogic spec)) w₀ := by
  let L := nonNormalLogic spec
  have hL := isClosed_nonNormalLogic spec
  have hnd : ¬ ModalLogic.Derives L ∅ φ := by
    rwa [ModalLogic.derives_empty_iff hL]
  have hcons : ModalLogic.IsConsistent L (insert φ.neg ∅) :=
    (ModalLogic.not_derives_iff_isConsistent_insert_neg hL ∅ φ).mp hnd
  obtain ⟨Δ, hΔsub, hΔmcs⟩ := ModalLogic.exists_mcs_superset hcons
  refine ⟨⟨Δ, hΔmcs⟩, ?_⟩
  rw [ModalFormula.nbhdSatisfies_iff,
    ModalLogic.truthLemma hL (isCanonicalFrame_canonicalFrame spec) φ,
    ModalLogic.mem_proofSet_iff]
  have hneg : φ.neg ∈ Δ := hΔsub (Set.mem_insert φ.neg ∅)
  exact (hΔmcs.neg_mem_iff hL φ).mp hneg

/-! ### Subformula Extension Lists and Witness Tables -/

/-- Computable structural equality on `ModalFormula ℕ`. -/
def formulaBEq : ModalFormula ℕ → ModalFormula ℕ → Bool
  | .var m, .var n => m == n
  | .top, .top => true
  | .bot, .bot => true
  | .and a₁ b₁, .and a₂ b₂ => formulaBEq a₁ a₂ && formulaBEq b₁ b₂
  | .or a₁ b₁, .or a₂ b₂ => formulaBEq a₁ a₂ && formulaBEq b₁ b₂
  | .neg a₁, .neg a₂ => formulaBEq a₁ a₂
  | .box a₁, .box a₂ => formulaBEq a₁ a₂
  | .dia a₁, .dia a₂ => formulaBEq a₁ a₂
  | _, _ => false

/-- `formulaBEq a b = true` holds iff `a = b`. -/
theorem formulaBEq_eq_true_iff (a b : ModalFormula ℕ) : formulaBEq a b = true ↔ a = b := by
  induction a generalizing b with
  | var m => cases b <;> simp [formulaBEq]
  | top => cases b <;> simp [formulaBEq]
  | bot => cases b <;> simp [formulaBEq]
  | and a₁ a₂ ih₁ ih₂ => cases b <;> simp [formulaBEq, ih₁, ih₂]
  | or a₁ a₂ ih₁ ih₂ => cases b <;> simp [formulaBEq, ih₁, ih₂]
  | neg a₁ ih => cases b <;> simp [formulaBEq, ih]
  | box a₁ ih => cases b <;> simp [formulaBEq, ih]
  | dia a₁ ih => cases b <;> simp [formulaBEq, ih]

/-- Computable index lookup in a list of `ModalFormula ℕ`. -/
def findFinIdx? (a : ModalFormula ℕ) : (l : List (ModalFormula ℕ)) → Option (Fin l.length)
  | [] => none
  | x :: xs =>
    if formulaBEq a x then some ⟨0, Nat.zero_lt_succ _⟩
    else (findFinIdx? a xs).map Fin.succ

/-- If `findFinIdx? a l = some j`, then `l[j.1] = a`. -/
theorem getElem_of_findFinIdx?_eq_some {a : ModalFormula ℕ} {l : List (ModalFormula ℕ)}
    {j : Fin l.length} (h : findFinIdx? a l = some j) : l[j.1] = a := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons x xs ih =>
    simp only [findFinIdx?] at h
    split_ifs at h with hbeq
    · simp only [Option.some.injEq] at h
      subst h
      exact ((formulaBEq_eq_true_iff a x).mp hbeq).symm
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨k, hk, rfl⟩
      exact ih hk

/-- If `a ∈ l`, then `findFinIdx? a l` returns `some j` with `l[j.1] = a`. -/
theorem exists_findFinIdx?_of_mem {a : ModalFormula ℕ} {l : List (ModalFormula ℕ)}
    (ha : a ∈ l) : ∃ j : Fin l.length, findFinIdx? a l = some j ∧ l[j.1] = a := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases hbeq : formulaBEq a x = true
    · refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_, ((formulaBEq_eq_true_iff a x).mp hbeq).symm⟩
      simp [findFinIdx?, hbeq]
    · have hne : a ≠ x := fun h ↦ hbeq ((formulaBEq_eq_true_iff a x).mpr h)
      have hmem : a ∈ xs := (List.mem_cons.mp ha).resolve_left hne
      rcases ih hmem with ⟨k, hk, hget⟩
      refine ⟨k.succ, ?_, hget⟩
      simp [findFinIdx?, hbeq, hk]

/-- When `l.Nodup`, `findFinIdx? a l = some j` iff `l[j.1] = a`. -/
theorem findFinIdx?_eq_some_iff_of_nodup {a : ModalFormula ℕ} {l : List (ModalFormula ℕ)}
    (hl : l.Nodup) {j : Fin l.length} :
    findFinIdx? a l = some j ↔ l[j.1] = a := by
  refine ⟨getElem_of_findFinIdx?_eq_some, fun hget ↦ ?_⟩
  have ha : a ∈ l := hget ▸ List.getElem_mem j.2
  rcases exists_findFinIdx?_of_mem ha with ⟨k, hk, hkget⟩
  have hkj : k.1 = j.1 := hl.getElem_inj_iff.mp (hkget.trans hget.symm)
  rw [Fin.ext hkj] at hk
  exact hk

/-- Computable Boolean membership test on `List (ModalFormula ℕ)` via `formulaBEq`. -/
def memByBEq (x : ModalFormula ℕ) : List (ModalFormula ℕ) → Bool
  | [] => false
  | y :: ys => formulaBEq x y || memByBEq x ys

private lemma memByBEq_eq_true_iff (x : ModalFormula ℕ) (l : List (ModalFormula ℕ)) :
    memByBEq x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memByBEq]
  | cons y ys ih => simp [memByBEq, formulaBEq_eq_true_iff, ih]

/-- Deduplicating left-preserving append on `List (ModalFormula ℕ)`. -/
def appendUnique (acc : List (ModalFormula ℕ)) :
    List (ModalFormula ℕ) → List (ModalFormula ℕ)
  | [] => acc
  | x :: xs =>
    if memByBEq x acc then appendUnique acc xs else appendUnique (acc ++ [x]) xs

private lemma mem_appendUnique (acc xs : List (ModalFormula ℕ)) (y : ModalFormula ℕ) :
    y ∈ appendUnique acc xs ↔ y ∈ acc ∨ y ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [appendUnique]
  | cons x xs ih =>
    simp only [appendUnique]
    split_ifs with h
    · rw [ih]
      have hx : x ∈ acc := (memByBEq_eq_true_iff x acc).mp h
      simp only [List.mem_cons]
      exact ⟨fun h1 ↦ h1.elim Or.inl (fun h2 ↦ Or.inr (Or.inr h2)),
        fun h1 ↦ h1.elim Or.inl (fun h2 ↦ h2.elim (fun e ↦ Or.inl (e ▸ hx)) Or.inr)⟩
    · rw [ih]
      simp only [List.mem_append, List.mem_cons]
      tauto

private lemma nodup_appendUnique (acc xs : List (ModalFormula ℕ)) (hacc : acc.Nodup) :
    (appendUnique acc xs).Nodup := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [appendUnique]
    split_ifs with h
    · exact ih acc hacc
    · have hx : x ∉ acc := fun hx' ↦ h ((memByBEq_eq_true_iff x acc).mpr hx')
      refine ih (acc ++ [x]) (List.nodup_append.mpr ⟨hacc, List.nodup_singleton x, ?_⟩)
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact fun e ↦ hx (e ▸ ha)

private lemma length_appendUnique_le (acc xs : List (ModalFormula ℕ)) :
    (appendUnique acc xs).length ≤ acc.length + xs.length := by
  induction xs generalizing acc with
  | nil => simp [appendUnique]
  | cons x xs ih =>
    simp only [appendUnique]
    split_ifs
    · exact (ih acc).trans (by simp)
    · exact (ih (acc ++ [x])).trans (by simp; omega)

private lemma exists_cons_appendUnique (x₀ : ModalFormula ℕ) (acc₀ xs : List (ModalFormula ℕ)) :
    ∃ tl, appendUnique (x₀ :: acc₀) xs = x₀ :: tl := by
  induction xs generalizing acc₀ with
  | nil => exact ⟨acc₀, rfl⟩
  | cons x xs ih =>
    simp only [appendUnique]
    split_ifs
    · exact ih acc₀
    · simpa [List.cons_append] using ih (acc₀ ++ [x])

/-- Extra negations $\neg \psi$ and $\neg \Diamond \psi$ added for each $\Diamond \psi$ in a
formula list. -/
def diaClosureExtras : List (ModalFormula ℕ) → List (ModalFormula ℕ)
  | [] => []
  | .dia ψ :: xs => ψ.neg :: (ModalFormula.dia ψ).neg :: diaClosureExtras xs
  | _ :: xs => diaClosureExtras xs

private lemma mem_diaClosureExtras_iff (l : List (ModalFormula ℕ)) (α : ModalFormula ℕ) :
    α ∈ diaClosureExtras l ↔
      ∃ ψ : ModalFormula ℕ,
        ModalFormula.dia ψ ∈ l ∧ (α = ψ.neg ∨ α = (ModalFormula.dia ψ).neg) := by
  induction l with
  | nil => simp [diaClosureExtras]
  | cons x xs ih =>
    cases x with
    | dia ψ =>
      simp only [diaClosureExtras, List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | ⟨ψ', hψ', hα⟩)
        · exact ⟨ψ, Or.inl rfl, Or.inl rfl⟩
        · exact ⟨ψ, Or.inl rfl, Or.inr rfl⟩
        · exact ⟨ψ', Or.inr hψ', hα⟩
      · rintro ⟨ψ', (h | h), hα⟩
        · cases h; exact hα.elim Or.inl (fun e ↦ Or.inr (Or.inl e))
        · exact Or.inr (Or.inr ⟨ψ', h, hα⟩)
    | var _ | top | bot | and _ _ | or _ _ | neg _ | box _ =>
      simp only [diaClosureExtras, List.mem_cons, ih]
      constructor
      · rintro ⟨ψ', hψ', hα⟩; exact ⟨ψ', Or.inr hψ', hα⟩
      · rintro ⟨ψ', (h | h), hα⟩
        · cases h
        · exact ⟨ψ', h, hα⟩

private lemma length_diaClosureExtras_le (l : List (ModalFormula ℕ)) :
    (diaClosureExtras l).length ≤ 2 * l.length := by
  induction l with
  | nil => simp [diaClosureExtras]
  | cons x xs ih =>
    cases x <;> simp only [diaClosureExtras, List.length_cons] at ih ⊢ <;> omega

/-- Extended deduplicated subformula list of `φ`, starting with `φ` and containing all subformulas
of `φ`, $\top$, $\bot$, and for every $\Diamond \psi$ subformula of `φ`, both $\neg \psi$ and
$\neg \Diamond \psi$. -/
def subformulaExtList (φ : ModalFormula ℕ) : List (ModalFormula ℕ) :=
  appendUnique [] (φ.subformulaList ++ diaClosureExtras φ.subformulaList ++ [.top, .bot])

/-- Definitional expansion of `subformulaExtList`. -/
lemma subformulaExtList_def (φ : ModalFormula ℕ) :
    subformulaExtList φ =
      appendUnique []
        (φ.subformulaList ++ diaClosureExtras φ.subformulaList ++ [.top, .bot]) := rfl

/-- `subformulaExtList φ` has `φ` as its head element. -/
theorem exists_cons_subformulaExtList (φ : ModalFormula ℕ) :
    ∃ tl : List (ModalFormula ℕ), subformulaExtList φ = φ :: tl := by
  have hsub : ∃ rest : List (ModalFormula ℕ), φ.subformulaList = φ :: rest := by
    cases φ <;> rw [ModalFormula.subformulaList_def] <;> exact ⟨_, rfl⟩
  rcases hsub with ⟨rest, hrest⟩
  rw [subformulaExtList_def, hrest]
  simp only [List.cons_append, appendUnique, memByBEq, Bool.false_eq_true, ↓reduceIte,
    List.nil_append]
  exact exists_cons_appendUnique φ [] _

/-- `(subformulaExtList φ).length` is strictly positive. -/
theorem length_subformulaExtList_pos (φ : ModalFormula ℕ) : 0 < (subformulaExtList φ).length := by
  rcases exists_cons_subformulaExtList φ with ⟨tl, h⟩
  rw [h]
  simp

/-- The head element `(subformulaExtList φ)[0]` equals `φ`. -/
theorem head_subformulaExtList (φ : ModalFormula ℕ) :
    (subformulaExtList φ)[0]'(length_subformulaExtList_pos φ) = φ := by
  obtain ⟨tl, htl⟩ := exists_cons_subformulaExtList φ
  simp [htl]

/-- `subformulaExtList φ` has no duplicate formulas. -/
theorem nodup_subformulaExtList (φ : ModalFormula ℕ) : (subformulaExtList φ).Nodup :=
  nodup_appendUnique [] _ List.nodup_nil

/-- Length bound on `subformulaExtList φ`: at most `3 * φ.subformulaList.length + 2`. -/
theorem length_subformulaExtList_le (φ : ModalFormula ℕ) :
    (subformulaExtList φ).length ≤ 3 * φ.subformulaList.length + 2 := by
  rw [subformulaExtList_def]
  have h1 := length_appendUnique_le []
    (φ.subformulaList ++ diaClosureExtras φ.subformulaList ++ [.top, .bot])
  have h2 := length_diaClosureExtras_le φ.subformulaList
  simp only [List.length_nil, List.length_append, List.length_cons, zero_add] at h1 ⊢
  omega

/-- Membership characterization for `subformulaExtList φ`. -/
theorem mem_subformulaExtList_iff (φ α : ModalFormula ℕ) :
    α ∈ subformulaExtList φ ↔
      α ∈ φ.subformulaList ∨
      (∃ ψ : ModalFormula ℕ, ModalFormula.dia ψ ∈ φ.subformulaList ∧
        (α = ψ.neg ∨ α = (ModalFormula.dia ψ).neg)) ∨
      α = .top ∨ α = .bot := by
  rw [subformulaExtList_def, mem_appendUnique]
  simp only [List.not_mem_nil, false_or, List.mem_append, mem_diaClosureExtras_iff,
    List.mem_cons, or_false]
  exact or_assoc

/-- Every subformula of `φ` lies in `subformulaExtList φ`. -/
theorem mem_subformulaExtList_of_mem_subformulaList {φ α : ModalFormula ℕ}
    (h : α ∈ φ.subformulaList) : α ∈ subformulaExtList φ :=
  (mem_subformulaExtList_iff φ α).mpr (Or.inl h)

/-- `φ` lies in `subformulaExtList φ`. -/
theorem self_mem_subformulaExtList (φ : ModalFormula ℕ) : φ ∈ subformulaExtList φ :=
  mem_subformulaExtList_of_mem_subformulaList φ.self_mem_subformulaList

/-- $\top$ lies in `subformulaExtList φ`. -/
theorem top_mem_subformulaExtList (φ : ModalFormula ℕ) :
    (ModalFormula.top : ModalFormula ℕ) ∈ subformulaExtList φ :=
  (mem_subformulaExtList_iff φ .top).mpr (Or.inr (Or.inr (Or.inl rfl)))

/-- $\bot$ lies in `subformulaExtList φ`. -/
theorem bot_mem_subformulaExtList (φ : ModalFormula ℕ) :
    (ModalFormula.bot : ModalFormula ℕ) ∈ subformulaExtList φ :=
  (mem_subformulaExtList_iff φ .bot).mpr (Or.inr (Or.inr (Or.inr rfl)))

/-- Immediate-subformula closure of `subformulaExtList φ` for conjunction, disjunction, negation,
box, and diamond, together with $\neg \psi, \neg \Diamond \psi \in \mathrm{ext}(\varphi)$ for
every $\Diamond \psi \in \mathrm{ext}(\varphi)$. -/
theorem isSubformulaClosed_subformulaExtList (φ : ModalFormula ℕ) :
    ModalFormula.IsSubformulaClosed {α | α ∈ subformulaExtList φ} := by
  have hS := ModalFormula.isSubformulaClosed_setOf_mem_subformulaList φ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α β h
    rcases (mem_subformulaExtList_iff φ (α.and β)).mp h with h1 | ⟨ψ, _, h2 | h2⟩ | h2 | h2
    · exact ⟨mem_subformulaExtList_of_mem_subformulaList (hS.and_left h1),
        mem_subformulaExtList_of_mem_subformulaList (hS.and_right h1)⟩
    · cases h2
    · cases h2
    · cases h2
    · cases h2
  · intro α β h
    rcases (mem_subformulaExtList_iff φ (α.or β)).mp h with h1 | ⟨ψ, _, h2 | h2⟩ | h2 | h2
    · exact ⟨mem_subformulaExtList_of_mem_subformulaList (hS.or_left h1),
        mem_subformulaExtList_of_mem_subformulaList (hS.or_right h1)⟩
    · cases h2
    · cases h2
    · cases h2
    · cases h2
  · intro α h
    rcases (mem_subformulaExtList_iff φ α.neg).mp h with h1 | ⟨ψ, hψ, h2 | h2⟩ | h2 | h2
    · exact mem_subformulaExtList_of_mem_subformulaList (hS.of_neg h1)
    · cases h2
      exact mem_subformulaExtList_of_mem_subformulaList (hS.of_dia hψ)
    · cases h2
      exact mem_subformulaExtList_of_mem_subformulaList hψ
    · cases h2
    · cases h2
  · intro α h
    rcases (mem_subformulaExtList_iff φ α.box).mp h with h1 | ⟨ψ, _, h2 | h2⟩ | h2 | h2
    · exact mem_subformulaExtList_of_mem_subformulaList (hS.of_box h1)
    · cases h2
    · cases h2
    · cases h2
    · cases h2
  · intro α h
    rcases (mem_subformulaExtList_iff φ α.dia).mp h with h1 | ⟨ψ, _, h2 | h2⟩ | h2 | h2
    · exact mem_subformulaExtList_of_mem_subformulaList (hS.of_dia h1)
    · cases h2
    · cases h2
    · cases h2
    · cases h2

/-- If `.dia ψ ∈ subformulaExtList φ`, then `ψ.neg ∈ subformulaExtList φ` and
`(.dia ψ).neg ∈ subformulaExtList φ`. -/
theorem dia_negs_mem_subformulaExtList {φ ψ : ModalFormula ℕ}
    (h : ψ.dia ∈ subformulaExtList φ) :
    ψ.neg ∈ subformulaExtList φ ∧ ψ.dia.neg ∈ subformulaExtList φ := by
  rcases (mem_subformulaExtList_iff φ ψ.dia).mp h with h1 | ⟨χ, _, h2 | h2⟩ | h2 | h2
  · exact ⟨(mem_subformulaExtList_iff φ ψ.neg).mpr (Or.inr (Or.inl ⟨ψ, h1, Or.inl rfl⟩)),
      (mem_subformulaExtList_iff φ ψ.dia.neg).mpr (Or.inr (Or.inl ⟨ψ, h1, Or.inr rfl⟩))⟩
  · cases h2
  · cases h2
  · cases h2
  · cases h2

/-- Modal polarity pair associated with entry `i` of `subformulaExtList φ`:
for $\Box \psi$, `(X_ψ, X_{□ψ})`; for $\Diamond \psi$, `(X_ψᶜ, X_{◇ψ}ᶜ)`. -/
def boxPair (φ : ModalFormula ℕ) {m : ℕ}
    (val : Fin m → Fin (subformulaExtList φ).length → Bool)
    (i : Fin (subformulaExtList φ).length) : Option (Set (Fin m) × Set (Fin m)) :=
  match (subformulaExtList φ)[i.1] with
  | .box ψ =>
    (findFinIdx? ψ (subformulaExtList φ)).map fun j ↦
      ({u | val u j = true}, {u | val u i = true})
  | .dia ψ =>
    (findFinIdx? ψ (subformulaExtList φ)).map fun j ↦
      ({u | val u j = true}ᶜ, {u | val u i = true}ᶜ)
  | _ => none

/-- Definitional expansion of `boxPair`. -/
lemma boxPair_def (φ : ModalFormula ℕ) {m : ℕ}
    (val : Fin m → Fin (subformulaExtList φ).length → Bool)
    (i : Fin (subformulaExtList φ).length) :
    boxPair φ val i =
      match (subformulaExtList φ)[i.1] with
      | .box ψ =>
        (findFinIdx? ψ (subformulaExtList φ)).map fun j ↦
          ({u | val u j = true}, {u | val u i = true})
      | .dia ψ =>
        (findFinIdx? ψ (subformulaExtList φ)).map fun j ↦
          ({u | val u j = true}ᶜ, {u | val u i = true}ᶜ)
      | _ => none := rfl

/-- Characterization of `boxPair φ val i = some (X, B)`. -/
theorem boxPair_eq_some_iff {φ : ModalFormula ℕ} {m : ℕ}
    {val : Fin m → Fin (subformulaExtList φ).length → Bool}
    {i : Fin (subformulaExtList φ).length} {X B : Set (Fin m)} :
    boxPair φ val i = some (X, B) ↔
      (∃ (ψ : ModalFormula ℕ) (j : Fin (subformulaExtList φ).length),
        (subformulaExtList φ)[i.1] = .box ψ ∧ (subformulaExtList φ)[j.1] = ψ ∧
        X = {u | val u j = true} ∧ B = {u | val u i = true}) ∨
      (∃ (ψ : ModalFormula ℕ) (j : Fin (subformulaExtList φ).length),
        (subformulaExtList φ)[i.1] = .dia ψ ∧ (subformulaExtList φ)[j.1] = ψ ∧
        X = {u | val u j = true}ᶜ ∧ B = {u | val u i = true}ᶜ) := by
  have hnodup := nodup_subformulaExtList φ
  rw [boxPair_def]
  cases hi : (subformulaExtList φ)[i.1] with
  | var _ | top | bot | and _ _ | or _ _ | neg _ => simp
  | box ψ =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨j, hj, rfl, rfl⟩
      exact Or.inl ⟨ψ, j, rfl, getElem_of_findFinIdx?_eq_some hj, rfl, rfl⟩
    · rintro (⟨ψ', j, heq, hj, rfl, rfl⟩ | ⟨ψ', j, heq, _⟩)
      · cases heq
        exact ⟨j, (findFinIdx?_eq_some_iff_of_nodup hnodup).mpr hj, rfl, rfl⟩
      · cases heq
  | dia ψ =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨j, hj, rfl, rfl⟩
      exact Or.inr ⟨ψ, j, rfl, getElem_of_findFinIdx?_eq_some hj, rfl, rfl⟩
    · rintro (⟨ψ', j, heq, _⟩ | ⟨ψ', j, heq, hj, rfl, rfl⟩)
      · cases heq
      · cases heq
        exact ⟨j, (findFinIdx?_eq_some_iff_of_nodup hnodup).mpr hj, rfl, rfl⟩

/-- A polynomial-size Vardi witness table refuting `φ` under the logic specification `spec`:
a truth assignment `val` on `1 ≤ m ≤ |subformulaExtList φ|^2 + 2` worlds falsifying `φ` at world
`0` and satisfying Boolean consistency and all modal conditions (`E`, `M`, `N`, `D`, `4`). -/
structure ValidWitness (spec : LogicSpec) (φ : ModalFormula ℕ) where
  /-- Number of worlds in the finite countermodel. -/
  m : ℕ
  /-- The witness model is nonempty. -/
  hm_pos : 1 ≤ m
  /-- Polynomial upper bound on the number of worlds. -/
  hm_bound : m ≤ (subformulaExtList φ).length ^ 2 + 2
  /-- Truth assignment over `Fin m × Fin (subformulaExtList φ).length`. -/
  val : Fin m → Fin (subformulaExtList φ).length → Bool
  /-- Target formula `φ` (at index `0`) is false at world `0`. -/
  root_false : val ⟨0, hm_pos⟩ ⟨0, length_subformulaExtList_pos φ⟩ = false
  /-- Consistency for $\top$. -/
  top_ok : ∀ (u : Fin m) (i : Fin (subformulaExtList φ).length),
    (subformulaExtList φ)[i.1] = .top → val u i = true
  /-- Consistency for $\bot$. -/
  bot_ok : ∀ (u : Fin m) (i : Fin (subformulaExtList φ).length),
    (subformulaExtList φ)[i.1] = .bot → val u i = false
  /-- Consistency for conjunction. -/
  and_ok : ∀ (u : Fin m) (i j₁ j₂ : Fin (subformulaExtList φ).length)
    (α β : ModalFormula ℕ),
    (subformulaExtList φ)[i.1] = .and α β →
    (subformulaExtList φ)[j₁.1] = α → (subformulaExtList φ)[j₂.1] = β →
    val u i = (val u j₁ && val u j₂)
  /-- Consistency for disjunction. -/
  or_ok : ∀ (u : Fin m) (i j₁ j₂ : Fin (subformulaExtList φ).length)
    (α β : ModalFormula ℕ),
    (subformulaExtList φ)[i.1] = .or α β →
    (subformulaExtList φ)[j₁.1] = α → (subformulaExtList φ)[j₂.1] = β →
    val u i = (val u j₁ || val u j₂)
  /-- Consistency for negation. -/
  neg_ok : ∀ (u : Fin m) (i j : Fin (subformulaExtList φ).length) (α : ModalFormula ℕ),
    (subformulaExtList φ)[i.1] = .neg α → (subformulaExtList φ)[j.1] = α →
    val u i = !(val u j)
  /-- Congruence `(E)`: $X_i = X_j \implies B_i = B_j$. -/
  cong_ok : ∀ (i j : Fin (subformulaExtList φ).length) (Xi Bi Xj Bj : Set (Fin m)),
    boxPair φ val i = some (Xi, Bi) → boxPair φ val j = some (Xj, Bj) →
    Xi = Xj → Bi = Bj
  /-- Monotonicity `(M)`: $X_i \subseteq X_j \implies B_i \subseteq B_j$. -/
  mono_ok : spec.hasM = true →
    ∀ (i j : Fin (subformulaExtList φ).length) (Xi Bi Xj Bj : Set (Fin m)),
      boxPair φ val i = some (Xi, Bi) → boxPair φ val j = some (Xj, Bj) →
      Xi ⊆ Xj → Bi ⊆ Bj
  /-- Necessitation `(N)`: $X_i = W \implies B_i = W$. -/
  nec_ok : spec.hasN = true →
    ∀ (i : Fin (subformulaExtList φ).length) (Xi Bi : Set (Fin m)),
      boxPair φ val i = some (Xi, Bi) → Xi = Set.univ → Bi = Set.univ
  /-- Seriality `(D)`: $X_i = \emptyset \implies B_i = \emptyset$. -/
  serial_ok : spec.hasD = true →
    ∀ (i : Fin (subformulaExtList φ).length) (Xi Bi : Set (Fin m)),
      boxPair φ val i = some (Xi, Bi) → Xi = ∅ → Bi = ∅
  /-- Non-monotonic transitivity `(4, ¬M)`: $B_i = X_j \implies B_i \subseteq B_j$. -/
  trans_nonMono_ok : spec.has4 = true → spec.hasM = false →
    ∀ (i j : Fin (subformulaExtList φ).length) (Xi Bi Xj Bj : Set (Fin m)),
      boxPair φ val i = some (Xi, Bi) → boxPair φ val j = some (Xj, Bj) →
      Bi = Xj → Bi ⊆ Bj
  /-- Monotonic transitivity `(4, M)`: $B_i \subseteq X_j \implies B_i \subseteq B_j$. -/
  trans_mono_ok : spec.has4 = true → spec.hasM = true →
    ∀ (i j : Fin (subformulaExtList φ).length) (Xi Bi Xj Bj : Set (Fin m)),
      boxPair φ val i = some (Xi, Bi) → boxPair φ val j = some (Xj, Bj) →
      Bi ⊆ Xj → Bi ⊆ Bj

/-! ### Soundness of Witness Tables: Finite Frame Construction -/

/-- One-step neighborhood box operator for constructing a monotonic witness frame. -/
def witnessStep0 (spec : LogicSpec) (φ : ModalFormula ℕ) (w : ValidWitness spec φ)
    (Y : Set (Fin w.m)) : Set (Fin w.m) :=
  {u | (spec.hasN = true ∧ Y = Set.univ) ∨
    ∃ (i : Fin (subformulaExtList φ).length) (Xi Bi : Set (Fin w.m)),
      boxPair φ w.val i = some (Xi, Bi) ∧ Xi ⊆ Y ∧ u ∈ Bi}

/-- Iterative transitivity closure step for monotonic `4`-witness frames. -/
def witnessIterBox (spec : LogicSpec) (φ : ModalFormula ℕ) (w : ValidWitness spec φ) :
    ℕ → Set (Fin w.m) → Set (Fin w.m)
  | 0, Y => witnessStep0 spec φ w Y
  | n + 1, Y =>
    witnessIterBox spec φ w n Y ∪
      {u | ∃ Z : Set (Fin w.m),
        witnessIterBox spec φ w n Z ⊆ Y ∧ u ∈ witnessIterBox spec φ w n Z}

private lemma witnessStep0_mono (spec : LogicSpec) (φ : ModalFormula ℕ) (w : ValidWitness spec φ)
    {Y₁ Y₂ : Set (Fin w.m)} (hY : Y₁ ⊆ Y₂) :
    witnessStep0 spec φ w Y₁ ⊆ witnessStep0 spec φ w Y₂ := by
  rintro u (⟨hN, hY1⟩ | ⟨i, Xi, Bi, hbp, hXi, hu⟩)
  · exact Or.inl ⟨hN, Set.eq_univ_of_univ_subset (hY1 ▸ hY)⟩
  · exact Or.inr ⟨i, Xi, Bi, hbp, hXi.trans hY, hu⟩

private lemma witnessIterBox_mono (spec : LogicSpec) (φ : ModalFormula ℕ)
    (w : ValidWitness spec φ) (n : ℕ) {Y₁ Y₂ : Set (Fin w.m)} (hY : Y₁ ⊆ Y₂) :
    witnessIterBox spec φ w n Y₁ ⊆ witnessIterBox spec φ w n Y₂ := by
  induction n generalizing Y₁ Y₂ with
  | zero => exact witnessStep0_mono spec φ w hY
  | succ n ih =>
    rintro u (hu | ⟨Z, hZ, huZ⟩)
    · exact Or.inl (ih hY hu)
    · exact Or.inr ⟨Z, hZ.trans hY, huZ⟩

private lemma witnessStep0_empty_eq (spec : LogicSpec) (φ : ModalFormula ℕ)
    (w : ValidWitness spec φ) (hD : spec.hasD = true) :
    witnessStep0 spec φ w ∅ = ∅ := by
  ext u
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro (⟨_, huniv⟩ | ⟨i, Xi, Bi, hbp, hXi, hu⟩)
  · have hmem : (⟨0, w.hm_pos⟩ : Fin w.m) ∈ (∅ : Set (Fin w.m)) := huniv ▸ Set.mem_univ _
    exact hmem
  · have hXi_empty : Xi = ∅ := Set.Subset.antisymm hXi (Set.empty_subset _)
    have hBi_empty : Bi = ∅ := w.serial_ok hD i Xi Bi hbp hXi_empty
    rw [hBi_empty] at hu
    exact hu

private lemma witnessIterBox_empty_eq (spec : LogicSpec) (φ : ModalFormula ℕ)
    (w : ValidWitness spec φ) (hD : spec.hasD = true) (n : ℕ) :
    witnessIterBox spec φ w n ∅ = ∅ := by
  induction n with
  | zero => exact witnessStep0_empty_eq spec φ w hD
  | succ n ih =>
    ext u
    simp only [witnessIterBox, Set.mem_union, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false]
    rintro (hu | ⟨Z, hZ, huZ⟩)
    · rw [ih] at hu; exact hu
    · exact hZ huZ

private lemma witnessStep0_pair_subset (spec : LogicSpec) (φ : ModalFormula ℕ)
    (w : ValidWitness spec φ) (hM : spec.hasM = true)
    {j : Fin (subformulaExtList φ).length} {Xj Bj : Set (Fin w.m)}
    (hbpj : boxPair φ w.val j = some (Xj, Bj)) :
    witnessStep0 spec φ w Xj ⊆ Bj := by
  rintro u (⟨hN, hXj⟩ | ⟨i, Xi, Bi, hbpi, hXi, hu⟩)
  · rw [w.nec_ok hN j Xj Bj hbpj hXj]
    trivial
  · exact w.mono_ok hM i j Xi Bi Xj Bj hbpi hbpj hXi hu

private lemma witnessIterBox_invariant (spec : LogicSpec) (φ : ModalFormula ℕ)
    (w : ValidWitness spec φ) (h4 : spec.has4 = true) (hM : spec.hasM = true) :
    ∀ (n : ℕ) (Z : Set (Fin w.m)) (j : Fin (subformulaExtList φ).length)
      (Xj Bj : Set (Fin w.m)),
      boxPair φ w.val j = some (Xj, Bj) →
      witnessIterBox spec φ w n Z ⊆ Xj →
      witnessIterBox spec φ w n Z ⊆ Bj := by
  intro n
  induction n with
  | zero =>
    intro Z j Xj Bj hbpj hZ u hu
    rcases hu with ⟨hN, rfl⟩ | ⟨i, Xi, Bi, hbpi, hXiZ, hu⟩
    · have huniv : Set.univ ⊆ Xj := fun v _ ↦ hZ (Or.inl ⟨hN, rfl⟩)
      rw [w.nec_ok hN j Xj Bj hbpj (Set.eq_univ_of_univ_subset huniv)]
      trivial
    · have hBi_sub : Bi ⊆ Xj := fun v hv ↦ hZ (Or.inr ⟨i, Xi, Bi, hbpi, hXiZ, hv⟩)
      exact w.trans_mono_ok h4 hM i j Xi Bi Xj Bj hbpi hbpj hBi_sub hu
  | succ n ih =>
    intro Z j Xj Bj hbpj hZ u hu
    rcases hu with hu | ⟨Z', hZ'sub, huZ'⟩
    · have hn_sub : witnessIterBox spec φ w n Z ⊆ Xj :=
        fun v hv ↦ hZ (Or.inl hv)
      exact ih Z j Xj Bj hbpj hn_sub hu
    · have hn_sub : witnessIterBox spec φ w n Z' ⊆ Xj :=
        fun v hv ↦ hZ (Or.inr ⟨Z', hZ'sub, hv⟩)
      exact ih Z' j Xj Bj hbpj hn_sub huZ'

private lemma witnessIterBox_pair_subset (spec : LogicSpec) (φ : ModalFormula ℕ)
    (w : ValidWitness spec φ) (h4 : spec.has4 = true) (hM : spec.hasM = true)
    (n : ℕ) {j : Fin (subformulaExtList φ).length} {Xj Bj : Set (Fin w.m)}
    (hbpj : boxPair φ w.val j = some (Xj, Bj)) :
    witnessIterBox spec φ w n Xj ⊆ Bj := by
  induction n with
  | zero => exact witnessStep0_pair_subset spec φ w hM hbpj
  | succ n ih =>
    rintro u (hu | ⟨Z', hZ'sub, huZ'⟩)
    · exact ih hu
    · exact witnessIterBox_invariant spec φ w h4 hM n Z' j Xj Bj hbpj hZ'sub huZ'

/-- Neighborhood frame on `Fin w.m` constructed from a `ValidWitness spec φ`. -/
noncomputable def witnessFrame (spec : LogicSpec) (φ : ModalFormula ℕ)
    (w : ValidWitness spec φ) : NeighborhoodFrame (Fin w.m) where
  box Y := by
    classical
    exact
      if spec.hasM then
        if spec.has4 then ⋃ n : ℕ, witnessIterBox spec φ w n Y
        else witnessStep0 spec φ w Y
      else
        if h : ∃ p : Fin (subformulaExtList φ).length × Set (Fin w.m),
            boxPair φ w.val p.1 = some (Y, p.2) then
          h.choose.2
        else if spec.hasN ∧ Y = Set.univ then Set.univ
        else if spec.has4 ∧ Y ≠ ∅ then Y
        else ∅

private lemma witnessFrame_box_of_nonMono_none (spec : LogicSpec) (φ : ModalFormula ℕ)
    (w : ValidWitness spec φ) (hMf : spec.hasM = false) (Y : Set (Fin w.m))
    (h₁ : ¬ ∃ p : Fin (subformulaExtList φ).length × Set (Fin w.m),
      boxPair φ w.val p.1 = some (Y, p.2)) :
    (witnessFrame spec φ w).box Y =
      if spec.hasN = true ∧ Y = Set.univ then Set.univ
      else if spec.has4 = true ∧ Y ≠ ∅ then Y
      else ∅ := by
  classical
  simp only [witnessFrame, hMf, Bool.false_eq_true, ↓reduceIte]
  exact dite_eq_right_iff.mpr fun hex ↦ absurd hex h₁

/-- `witnessFrame spec φ w` satisfies `SatisfiesFrameSpec spec`. -/
theorem satisfiesFrameSpec_witnessFrame (spec : LogicSpec) (φ : ModalFormula ℕ)
    (w : ValidWitness spec φ) : SatisfiesFrameSpec spec (witnessFrame spec φ w) := by
  classical
  have hN_univ : spec.hasN = true → (witnessFrame spec φ w).box Set.univ = Set.univ := by
    intro hN
    ext u
    simp only [Set.mem_univ, iff_true]
    by_cases hM : spec.hasM = true
    · by_cases h4 : spec.has4 = true
      · simp only [witnessFrame, hM, h4, ↓reduceIte, Set.mem_iUnion]
        exact ⟨0, Or.inl ⟨hN, rfl⟩⟩
      · have h4f : spec.has4 = false := Bool.eq_false_iff.mpr h4
        simp only [witnessFrame, hM, h4f, Bool.false_eq_true, ↓reduceIte]
        exact Or.inl ⟨hN, rfl⟩
    · have hMf : spec.hasM = false := Bool.eq_false_iff.mpr hM
      by_cases h : ∃ p : Fin (subformulaExtList φ).length × Set (Fin w.m),
          boxPair φ w.val p.1 = some (Set.univ, p.2)
      · simp only [witnessFrame, hMf, Bool.false_eq_true, ↓reduceIte, h, ↓reduceDIte]
        rw [w.nec_ok hN h.choose.1 Set.univ h.choose.2 h.choose_spec rfl]
        trivial
      · rw [witnessFrame_box_of_nonMono_none spec φ w hMf Set.univ h,
          ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hN, rfl⟩ hn)]
        trivial
  refine ⟨?_, hN_univ, ?_, ?_⟩
  · intro hM Y₁ Y₂ hY u hu
    by_cases h4 : spec.has4 = true
    · simp only [witnessFrame, hM, h4, ↓reduceIte, Set.mem_iUnion] at hu ⊢
      rcases hu with ⟨n, hn⟩
      exact ⟨n, witnessIterBox_mono spec φ w n hY hn⟩
    · have h4f : spec.has4 = false := Bool.eq_false_iff.mpr h4
      simp only [witnessFrame, hM, h4f, Bool.false_eq_true, ↓reduceIte] at hu ⊢
      exact witnessStep0_mono spec φ w hY hu
  · intro h4 Y u hu
    by_cases hM : spec.hasM = true
    · simp only [witnessFrame, hM, h4, ↓reduceIte, Set.mem_iUnion] at hu ⊢
      rcases hu with ⟨n, hn⟩
      refine ⟨n + 1, Or.inr ⟨Y, ?_, hn⟩⟩
      intro v hv
      exact Set.mem_iUnion.mpr ⟨n, hv⟩
    · have hMf : spec.hasM = false := Bool.eq_false_iff.mpr hM
      by_cases h₁ : ∃ p : Fin (subformulaExtList φ).length × Set (Fin w.m),
          boxPair φ w.val p.1 = some (Y, p.2)
      · have hY : (witnessFrame spec φ w).box Y = h₁.choose.2 := by
          simp only [witnessFrame, hMf, Bool.false_eq_true, ↓reduceIte, h₁, ↓reduceDIte]
        rw [hY] at hu ⊢
        by_cases h₁' : ∃ p : Fin (subformulaExtList φ).length × Set (Fin w.m),
            boxPair φ w.val p.1 = some (h₁.choose.2, p.2)
        · simp only [witnessFrame, hMf, Bool.false_eq_true, ↓reduceIte, h₁', ↓reduceDIte]
          exact w.trans_nonMono_ok h4 hMf h₁.choose.1 h₁'.choose.1 Y h₁.choose.2
            h₁.choose.2 h₁'.choose.2 h₁.choose_spec h₁'.choose_spec rfl hu
        · rw [witnessFrame_box_of_nonMono_none spec φ w hMf h₁.choose.2 h₁']
          by_cases h₂' : spec.hasN = true ∧ h₁.choose.2 = Set.univ
          · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h₂' hn)]; trivial
          · have hne : h₁.choose.2 ≠ ∅ := fun hemp ↦ by
              have hu' : u ∈ h₁.choose.2 := hu
              rw [hemp] at hu'
              exact hu'
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h₂'),
              ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨h4, hne⟩ hn)]
            exact hu
      · have hY := witnessFrame_box_of_nonMono_none spec φ w hMf Y h₁
        by_cases h₂ : spec.hasN = true ∧ Y = Set.univ
        · rw [h₂.2, hN_univ h₂.1, hN_univ h₂.1]; trivial
        · by_cases h₃ : spec.has4 = true ∧ Y ≠ ∅
          · have hYeq : (witnessFrame spec φ w).box Y = Y := by
              rw [hY, ite_eq_right_iff.mpr (fun h ↦ absurd h h₂),
                ite_eq_left_iff.mpr (fun hn ↦ absurd h₃ hn)]
            rw [hYeq] at hu
            rw [hYeq, hYeq]
            exact hu
          · have hYeq : (witnessFrame spec φ w).box Y = ∅ := by
              rw [hY, ite_eq_right_iff.mpr (fun h ↦ absurd h h₂),
                ite_eq_right_iff.mpr (fun h ↦ absurd h h₃)]
            rw [hYeq] at hu
            exact False.elim hu
  · intro hD
    ext u
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hu
    by_cases hM : spec.hasM = true
    · by_cases h4 : spec.has4 = true
      · simp only [witnessFrame, hM, h4, ↓reduceIte, Set.mem_iUnion] at hu
        rcases hu with ⟨n, hn⟩
        rw [witnessIterBox_empty_eq spec φ w hD n] at hn
        exact hn
      · have h4f : spec.has4 = false := Bool.eq_false_iff.mpr h4
        simp only [witnessFrame, hM, h4f, Bool.false_eq_true, ↓reduceIte] at hu
        rw [witnessStep0_empty_eq spec φ w hD] at hu
        exact hu
    · have hMf : spec.hasM = false := Bool.eq_false_iff.mpr hM
      by_cases h₁ : ∃ p : Fin (subformulaExtList φ).length × Set (Fin w.m),
          boxPair φ w.val p.1 = some (∅, p.2)
      · simp only [witnessFrame, hMf, Bool.false_eq_true, ↓reduceIte, h₁, ↓reduceDIte] at hu
        rw [w.serial_ok hD h₁.choose.1 ∅ h₁.choose.2 h₁.choose_spec rfl] at hu
        exact hu
      · have hne : (∅ : Set (Fin w.m)) ≠ Set.univ := fun heq ↦ by
          have hmem : (⟨0, w.hm_pos⟩ : Fin w.m) ∈ (∅ : Set (Fin w.m)) := heq ▸ Set.mem_univ _
          exact hmem
        have h₂ : ¬ (spec.hasN = true ∧ (∅ : Set (Fin w.m)) = Set.univ) := fun h ↦ hne h.2
        have h₃ : ¬ (spec.has4 = true ∧ (∅ : Set (Fin w.m)) ≠ ∅) := fun h ↦ h.2 rfl
        rw [witnessFrame_box_of_nonMono_none spec φ w hMf ∅ h₁,
          ite_eq_right_iff.mpr (fun h ↦ absurd h h₂),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h₃)] at hu
        exact hu

/-- On any modal pair `(Xj, Bj)` given by `boxPair`, `witnessFrame` maps `Xj` to `Bj`. -/
theorem witnessFrame_box_eq_of_boxPair (spec : LogicSpec) (φ : ModalFormula ℕ)
    (w : ValidWitness spec φ) {j : Fin (subformulaExtList φ).length} {Xj Bj : Set (Fin w.m)}
    (hbpj : boxPair φ w.val j = some (Xj, Bj)) :
    (witnessFrame spec φ w).box Xj = Bj := by
  classical
  by_cases hM : spec.hasM = true
  · by_cases h4 : spec.has4 = true
    · simp only [witnessFrame, hM, h4, ↓reduceIte]
      apply Set.Subset.antisymm
      · intro u hu
        rcases Set.mem_iUnion.mp hu with ⟨n, hn⟩
        exact witnessIterBox_pair_subset spec φ w h4 hM n hbpj hn
      · intro u hu
        exact Set.mem_iUnion.mpr ⟨0, Or.inr ⟨j, Xj, Bj, hbpj, Set.Subset.rfl, hu⟩⟩
    · have h4f : spec.has4 = false := Bool.eq_false_iff.mpr h4
      simp only [witnessFrame, hM, h4f, Bool.false_eq_true, ↓reduceIte]
      apply Set.Subset.antisymm
      · exact witnessStep0_pair_subset spec φ w hM hbpj
      · intro u hu
        exact Or.inr ⟨j, Xj, Bj, hbpj, Set.Subset.rfl, hu⟩
  · have hMf : spec.hasM = false := Bool.eq_false_iff.mpr hM
    have hex : ∃ p : Fin (subformulaExtList φ).length × Set (Fin w.m),
        boxPair φ w.val p.1 = some (Xj, p.2) := ⟨(j, Bj), hbpj⟩
    simp only [witnessFrame, hMf, Bool.false_eq_true, ↓reduceIte, hex, ↓reduceDIte]
    exact w.cong_ok hex.choose.1 j Xj hex.choose.2 Xj Bj hex.choose_spec hbpj rfl

/-- Valuation on `Fin w.m` induced by a `ValidWitness spec φ`. -/
def witnessVal (φ : ModalFormula ℕ) {spec : LogicSpec} (w : ValidWitness spec φ) (k : ℕ) :
    Set (Fin w.m) :=
  match findFinIdx? (.var k) (subformulaExtList φ) with
  | some i => {u | w.val u i = true}
  | none => ∅

/-- Definitional expansion of `witnessVal`. -/
lemma witnessVal_def (φ : ModalFormula ℕ) {spec : LogicSpec} (w : ValidWitness spec φ) (k : ℕ) :
    witnessVal φ w k =
      match findFinIdx? (.var k) (subformulaExtList φ) with
      | some i => {u | w.val u i = true}
      | none => ∅ := rfl

private lemma witness_truthSet_eq (spec : LogicSpec) (φ : ModalFormula ℕ)
    (w : ValidWitness spec φ) (ψ : ModalFormula ℕ) (i : Fin (subformulaExtList φ).length)
    (hi : (subformulaExtList φ)[i.1] = ψ) :
    ψ.nbhdTruthSet (witnessFrame spec φ w) (witnessVal φ w) = {u | w.val u i = true} := by
  have hS := isSubformulaClosed_subformulaExtList φ
  have hnodup := nodup_subformulaExtList φ
  induction ψ generalizing i with
  | var k =>
    rw [ModalFormula.nbhdTruthSet_var, witnessVal_def]
    have hfind : findFinIdx? (.var k) (subformulaExtList φ) = some i :=
      (findFinIdx?_eq_some_iff_of_nodup hnodup).mpr hi
    rw [hfind]
  | top =>
    rw [ModalFormula.nbhdTruthSet_top]
    ext u
    simp [w.top_ok u i hi]
  | bot =>
    rw [ModalFormula.nbhdTruthSet_bot]
    ext u
    simp [w.bot_ok u i hi]
  | and α β ihα ihβ =>
    have hmem : α.and β ∈ subformulaExtList φ := hi ▸ List.getElem_mem i.2
    obtain ⟨j₁, _, hj₁⟩ := exists_findFinIdx?_of_mem (hS.and_left hmem)
    obtain ⟨j₂, _, hj₂⟩ := exists_findFinIdx?_of_mem (hS.and_right hmem)
    rw [ModalFormula.nbhdTruthSet_and, ihα j₁ hj₁, ihβ j₂ hj₂]
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, w.and_ok u i j₁ j₂ α β hi hj₁ hj₂,
      Bool.and_eq_true]
  | or α β ihα ihβ =>
    have hmem : α.or β ∈ subformulaExtList φ := hi ▸ List.getElem_mem i.2
    obtain ⟨j₁, _, hj₁⟩ := exists_findFinIdx?_of_mem (hS.or_left hmem)
    obtain ⟨j₂, _, hj₂⟩ := exists_findFinIdx?_of_mem (hS.or_right hmem)
    rw [ModalFormula.nbhdTruthSet_or, ihα j₁ hj₁, ihβ j₂ hj₂]
    ext u
    simp only [Set.mem_union, Set.mem_ofPred_eq, w.or_ok u i j₁ j₂ α β hi hj₁ hj₂,
      Bool.or_eq_true]
  | neg α ih =>
    have hmem : α.neg ∈ subformulaExtList φ := hi ▸ List.getElem_mem i.2
    obtain ⟨j, _, hj⟩ := exists_findFinIdx?_of_mem (hS.of_neg hmem)
    rw [ModalFormula.nbhdTruthSet_neg, ih j hj]
    ext u
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, w.neg_ok u i j α hi hj,
      Bool.not_eq_true', Bool.eq_false_iff]
  | box α ih =>
    have hmem : α.box ∈ subformulaExtList φ := hi ▸ List.getElem_mem i.2
    obtain ⟨j, _, hj⟩ := exists_findFinIdx?_of_mem (hS.of_box hmem)
    have hbp : boxPair φ w.val i = some ({u | w.val u j = true}, {u | w.val u i = true}) :=
      boxPair_eq_some_iff.mpr (Or.inl ⟨α, j, hi, hj, rfl, rfl⟩)
    rw [ModalFormula.nbhdTruthSet_box, ih j hj,
      witnessFrame_box_eq_of_boxPair spec φ w hbp]
  | dia α ih =>
    have hmem : α.dia ∈ subformulaExtList φ := hi ▸ List.getElem_mem i.2
    obtain ⟨j, _, hj⟩ := exists_findFinIdx?_of_mem (hS.of_dia hmem)
    have hbp : boxPair φ w.val i = some ({u | w.val u j = true}ᶜ, {u | w.val u i = true}ᶜ) :=
      boxPair_eq_some_iff.mpr (Or.inr ⟨α, j, hi, hj, rfl, rfl⟩)
    rw [ModalFormula.nbhdTruthSet_dia, ih j hj,
      witnessFrame_box_eq_of_boxPair spec φ w hbp, compl_compl]

/-- Every `ValidWitness spec φ` gives an explicit finite neighborhood model on `Fin w.m`
satisfying `SatisfiesFrameSpec spec` and falsifying `φ` at world `0`. -/
theorem exists_model_of_validWitness {spec : LogicSpec} {φ : ModalFormula ℕ}
    (w : ValidWitness spec φ) :
    ∃ (V : ℕ → Set (Fin w.m)),
      SatisfiesFrameSpec spec (witnessFrame spec φ w) ∧
      ¬ φ.NbhdSatisfies (witnessFrame spec φ w) V ⟨0, w.hm_pos⟩ := by
  refine ⟨witnessVal φ w, satisfiesFrameSpec_witnessFrame spec φ w, ?_⟩
  rw [ModalFormula.nbhdSatisfies_iff,
    witness_truthSet_eq spec φ w φ ⟨0, length_subformulaExtList_pos φ⟩ (head_subformulaExtList φ)]
  simp [w.root_false]

/-- Soundness of witness tables: existence of a `ValidWitness spec φ` implies
$\varphi \notin \mathrm{nonNormalLogic}\; \mathrm{spec}$. -/
theorem witness_implies_not_mem {spec : LogicSpec} {φ : ModalFormula ℕ}
    (w : ValidWitness spec φ) : φ ∉ nonNormalLogic spec := by
  obtain ⟨V, hF, hnsat⟩ := exists_model_of_validWitness w
  intro hmem
  exact hnsat (nbhdValidOnFrame_of_mem_nonNormalLogic hF hmem V ⟨0, w.hm_pos⟩)

/-! ### Completeness of Witness Tables and Polynomial-Size Model Theorem -/

/-- Completeness of witness tables: every non-theorem
$\varphi \notin \mathrm{nonNormalLogic}\; \mathrm{spec}$ admits a `ValidWitness spec φ` on at most
`|(subformulaExtList φ)|^2 + 1` worlds. -/
theorem not_mem_implies_small_witness {spec : LogicSpec} {φ : ModalFormula ℕ}
    (hnot : φ ∉ nonNormalLogic spec) :
    ∃ w : ValidWitness spec φ, w.m ≤ (subformulaExtList φ).length ^ 2 + 1 := by
  classical
  obtain ⟨w₀, hw₀⟩ := exists_canonical_countermodel hnot
  let L := nonNormalLogic spec
  let Fcan := canonicalFrame spec
  let Vcan := ModalLogic.canonicalVal L
  have hFcan : SatisfiesFrameSpec spec Fcan := satisfiesFrameSpec_canonicalFrame spec
  let S := subformulaExtList φ
  let k := S.length
  have hkpos : 0 < k := length_subformulaExtList_pos φ
  let T : Fin k → Set (ModalLogic.MCS L) := fun i ↦ S[i.1].nbhdTruthSet Fcan Vcan
  let pickWorld : Fin k × Fin k → ModalLogic.MCS L := fun p ↦
    if h : ∃ w : ModalLogic.MCS L, w ∈ T p.1 ∧ w ∉ T p.2 then h.choose else w₀
  let wList : List (ModalLogic.MCS L) :=
    w₀ :: (List.finRange k).flatMap fun i ↦ (List.finRange k).map fun j ↦ pickWorld (i, j)
  have hwList_len : wList.length = k ^ 2 + 1 := by
    simp only [wList, List.length_cons, List.length_flatMap, List.length_map, List.length_finRange]
    rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul, sq]
  let m := wList.length
  have hm_pos : 1 ≤ m := by omega
  have hm_le : m ≤ k ^ 2 + 1 := hwList_len.le
  let world : Fin m → ModalLogic.MCS L := fun u ↦ wList[u.1]
  let val : Fin m → Fin k → Bool := fun u i ↦ decide (world u ∈ T i)
  have hsub_iff : ∀ (a b : Fin k),
      ({u : Fin m | val u a = true} ⊆ {u : Fin m | val u b = true}) ↔ T a ⊆ T b := by
    intro a b
    constructor
    · intro hsub
      by_contra hnot_sub
      rw [Set.not_subset] at hnot_sub
      rcases hnot_sub with ⟨w, hwa, hwb⟩
      have hex : ∃ w : ModalLogic.MCS L, w ∈ T a ∧ w ∉ T b := ⟨w, hwa, hwb⟩
      have hpick : pickWorld (a, b) ∈ T a ∧ pickWorld (a, b) ∉ T b := by
        simp only [pickWorld, hex, ↓reduceDIte]
        exact hex.choose_spec
      have hmem_list : pickWorld (a, b) ∈ wList := by
        refine List.mem_cons_of_mem w₀ (List.mem_flatMap.mpr ⟨a, List.mem_finRange a, ?_⟩)
        exact List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_list
      let u : Fin m := ⟨idx, hidx_lt⟩
      have hua : val u a = true :=
        decide_eq_true (by dsimp only [world]; rw [hidx_eq]; exact hpick.1)
      have hub : val u b = true := hsub hua
      have hub' : world u ∈ T b := of_decide_eq_true hub
      have hu_eq : world u = pickWorld (a, b) := hidx_eq
      exact hpick.2 (hu_eq ▸ hub')
    · intro hsub u hu
      exact decide_eq_true (hsub (of_decide_eq_true hu))
  have hboxPair_rep : ∀ (i : Fin k) (Xi Bi : Set (Fin m)),
      boxPair φ val i = some (Xi, Bi) →
      ∃ inIdx outIdx : Fin k,
        Xi = {u | val u inIdx = true} ∧
        Bi = {u | val u outIdx = true} ∧
        Fcan.box (T inIdx) = T outIdx := by
    intro i Xi Bi hbp
    rcases boxPair_eq_some_iff.mp hbp with
      ⟨ψ, j, hi, hj, rfl, rfl⟩ | ⟨ψ, j, hi, hj, rfl, rfl⟩
    · refine ⟨j, i, rfl, rfl, ?_⟩
      dsimp only [T]
      rw [hi, hj, ModalFormula.nbhdTruthSet_box]
    · have hdia_mem : ψ.dia ∈ S := hi ▸ List.getElem_mem i.2
      obtain ⟨hneg1, hneg2⟩ := dia_negs_mem_subformulaExtList hdia_mem
      obtain ⟨j', _, hj'⟩ := exists_findFinIdx?_of_mem hneg1
      obtain ⟨i', _, hi'⟩ := exists_findFinIdx?_of_mem hneg2
      refine ⟨j', i', ?_, ?_, ?_⟩
      · ext u
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Bool.not_eq_true]
        dsimp only [val, T]
        rw [decide_eq_false_iff_not, decide_eq_true_eq, hj', hj, ModalFormula.nbhdTruthSet_neg,
          Set.mem_compl_iff]
      · ext u
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Bool.not_eq_true]
        dsimp only [val, T]
        rw [decide_eq_false_iff_not, decide_eq_true_eq, hi', hi, ModalFormula.nbhdTruthSet_neg,
          Set.mem_compl_iff]
      · dsimp only [T]
        rw [hj', hi', ModalFormula.nbhdTruthSet_neg, ModalFormula.nbhdTruthSet_neg,
          ModalFormula.nbhdTruthSet_dia, compl_compl]
  obtain ⟨topIdx, _, htopIdx⟩ := exists_findFinIdx?_of_mem (top_mem_subformulaExtList φ)
  obtain ⟨botIdx, _, hbotIdx⟩ := exists_findFinIdx?_of_mem (bot_mem_subformulaExtList φ)
  have htop_set : {u : Fin m | val u topIdx = true} = Set.univ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, val, decide_eq_true_eq]
    dsimp only [T]
    rw [htopIdx, ModalFormula.nbhdTruthSet_top]
    trivial
  have hbot_set : {u : Fin m | val u botIdx = true} = ∅ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, val, decide_eq_true_eq]
    dsimp only [T]
    rw [hbotIdx, ModalFormula.nbhdTruthSet_bot]
    exact id
  have hT_top : T topIdx = Set.univ := by
    dsimp only [T]; rw [htopIdx, ModalFormula.nbhdTruthSet_top]
  have hT_bot : T botIdx = ∅ := by
    dsimp only [T]; rw [hbotIdx, ModalFormula.nbhdTruthSet_bot]
  refine ⟨{
    m := m
    hm_pos := hm_pos
    hm_bound := by dsimp only [k, S] at hm_le; exact hm_le.trans (Nat.le_succ _)
    val := val
    root_false := by
      have hw0_eq : world ⟨0, hm_pos⟩ = w₀ := rfl
      have hS0 : S[0] = φ := head_subformulaExtList φ
      have hnot_mem : world ⟨0, hm_pos⟩ ∉ T ⟨0, hkpos⟩ := by
        dsimp only [T]
        rw [hw0_eq, hS0]
        exact hw₀
      exact decide_eq_false hnot_mem
    top_ok := fun u i hi ↦ by
      have hmem : world u ∈ T i := by
        dsimp only [T]; rw [hi, ModalFormula.nbhdTruthSet_top]; trivial
      exact decide_eq_true hmem
    bot_ok := fun u i hi ↦ by
      have hnot : world u ∉ T i := by
        dsimp only [T]; rw [hi, ModalFormula.nbhdTruthSet_bot]; exact id
      exact decide_eq_false hnot
    and_ok := fun u i j₁ j₂ α β hi hj₁ hj₂ ↦ by
      have hiff : world u ∈ T i ↔ world u ∈ T j₁ ∧ world u ∈ T j₂ := by
        dsimp only [T]; rw [hi, hj₁, hj₂, ModalFormula.nbhdTruthSet_and, Set.mem_inter_iff]
      cases h1 : val u j₁ <;> cases h2 : val u j₂
      · simp only [val, decide_eq_false_iff_not] at h1 h2
        exact decide_eq_false (fun h ↦ h1 (hiff.mp h).1)
      · simp only [val, decide_eq_false_iff_not] at h1
        exact decide_eq_false (fun h ↦ h1 (hiff.mp h).1)
      · simp only [val, decide_eq_false_iff_not] at h2
        exact decide_eq_false (fun h ↦ h2 (hiff.mp h).2)
      · exact decide_eq_true (hiff.mpr ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩)
    or_ok := fun u i j₁ j₂ α β hi hj₁ hj₂ ↦ by
      have hiff : world u ∈ T i ↔ world u ∈ T j₁ ∨ world u ∈ T j₂ := by
        dsimp only [T]; rw [hi, hj₁, hj₂, ModalFormula.nbhdTruthSet_or, Set.mem_union]
      cases h1 : val u j₁ <;> cases h2 : val u j₂
      · simp only [val, decide_eq_false_iff_not] at h1 h2
        exact decide_eq_false (fun h ↦ (hiff.mp h).elim h1 h2)
      · exact decide_eq_true (hiff.mpr (Or.inr (of_decide_eq_true h2)))
      · exact decide_eq_true (hiff.mpr (Or.inl (of_decide_eq_true h1)))
      · exact decide_eq_true (hiff.mpr (Or.inl (of_decide_eq_true h1)))
    neg_ok := fun u i j α hi hj ↦ by
      have hiff : world u ∈ T i ↔ world u ∉ T j := by
        dsimp only [T]; rw [hi, hj, ModalFormula.nbhdTruthSet_neg, Set.mem_compl_iff]
      cases h1 : val u j
      · simp only [val, decide_eq_false_iff_not] at h1
        exact decide_eq_true (hiff.mpr h1)
      · exact decide_eq_false (fun h ↦ hiff.mp h (of_decide_eq_true h1))
    cong_ok := fun i j Xi Bi Xj Bj hbpi hbpj hXeq ↦ by
      rcases hboxPair_rep i Xi Bi hbpi with ⟨in_i, out_i, rfl, rfl, hbox_i⟩
      rcases hboxPair_rep j Xj Bj hbpj with ⟨in_j, out_j, rfl, rfl, hbox_j⟩
      have hT_eq : T in_i = T in_j := Set.Subset.antisymm
        ((hsub_iff in_i in_j).mp (le_of_eq hXeq))
        ((hsub_iff in_j in_i).mp (le_of_eq hXeq.symm))
      have hTout_eq : T out_i = T out_j := by rw [← hbox_i, ← hbox_j, hT_eq]
      exact Set.Subset.antisymm
        ((hsub_iff out_i out_j).mpr (le_of_eq hTout_eq))
        ((hsub_iff out_j out_i).mpr (le_of_eq hTout_eq.symm))
    mono_ok := fun hM i j Xi Bi Xj Bj hbpi hbpj hXsub ↦ by
      rcases hboxPair_rep i Xi Bi hbpi with ⟨in_i, out_i, rfl, rfl, hbox_i⟩
      rcases hboxPair_rep j Xj Bj hbpj with ⟨in_j, out_j, rfl, rfl, hbox_j⟩
      have hT_sub : T in_i ⊆ T in_j := (hsub_iff in_i in_j).mp hXsub
      have hTout_sub : T out_i ⊆ T out_j := by
        rw [← hbox_i, ← hbox_j]
        exact (hFcan.isMonotonic hM) hT_sub
      exact (hsub_iff out_i out_j).mpr hTout_sub
    nec_ok := fun hN i Xi Bi hbpi hXuniv ↦ by
      rcases hboxPair_rep i Xi Bi hbpi with ⟨in_i, out_i, rfl, rfl, hbox_i⟩
      have hsub_m : {u : Fin m | val u topIdx = true} ⊆ {u : Fin m | val u in_i = true} := by
        rw [htop_set, hXuniv]
      have hT_univ : T in_i = Set.univ := by
        apply Set.eq_univ_of_univ_subset
        rw [← hT_top]
        exact (hsub_iff topIdx in_i).mp hsub_m
      have hTout_univ : T out_i = Set.univ := by
        rw [← hbox_i, hT_univ, hFcan.box_univ hN]
      rw [← htop_set]
      exact Set.Subset.antisymm (fun _ _ ↦ by rw [htop_set]; trivial)
        ((hsub_iff topIdx out_i).mpr (by rw [hT_top, hTout_univ]))
    serial_ok := fun hD i Xi Bi hbpi hXemp ↦ by
      rcases hboxPair_rep i Xi Bi hbpi with ⟨in_i, out_i, rfl, rfl, hbox_i⟩
      have hsub_m : {u : Fin m | val u in_i = true} ⊆ {u : Fin m | val u botIdx = true} := by
        rw [hXemp, hbot_set]
      have hT_emp : T in_i = ∅ := by
        apply Set.Subset.antisymm _ (Set.empty_subset _)
        rw [← hT_bot]
        exact (hsub_iff in_i botIdx).mp hsub_m
      have hTout_emp : T out_i = ∅ := by
        rw [← hbox_i, hT_emp, hFcan.box_empty hD]
      rw [← hbot_set]
      exact Set.Subset.antisymm ((hsub_iff out_i botIdx).mpr (by rw [hT_bot, hTout_emp]))
        (fun _ h ↦ by rw [hbot_set] at h; exact False.elim h)
    trans_nonMono_ok := fun h4 _ i j Xi Bi Xj Bj hbpi hbpj hBeq ↦ by
      rcases hboxPair_rep i Xi Bi hbpi with ⟨in_i, out_i, rfl, rfl, hbox_i⟩
      rcases hboxPair_rep j Xj Bj hbpj with ⟨in_j, out_j, rfl, rfl, hbox_j⟩
      have hT_eq : T out_i = T in_j := Set.Subset.antisymm
        ((hsub_iff out_i in_j).mp (le_of_eq hBeq))
        ((hsub_iff in_j out_i).mp (le_of_eq hBeq.symm))
      have hTout_sub : T out_i ⊆ T out_j := by
        rw [← hbox_j, ← hT_eq, ← hbox_i]
        exact (hFcan.isTransitive h4) (T in_i)
      exact (hsub_iff out_i out_j).mpr hTout_sub
    trans_mono_ok := fun h4 hM i j Xi Bi Xj Bj hbpi hbpj hBsub ↦ by
      rcases hboxPair_rep i Xi Bi hbpi with ⟨in_i, out_i, rfl, rfl, hbox_i⟩
      rcases hboxPair_rep j Xj Bj hbpj with ⟨in_j, out_j, rfl, rfl, hbox_j⟩
      have hT_sub : T out_i ⊆ T in_j := (hsub_iff out_i in_j).mp hBsub
      have hTout_sub : T out_i ⊆ T out_j := by
        rw [← hbox_j, ← hbox_i]
        exact ((hFcan.isTransitive h4) (T in_i)).trans
          ((hFcan.isMonotonic hM) (hbox_i.symm ▸ hT_sub))
      exact (hsub_iff out_i out_j).mpr hTout_sub
  }, hm_le⟩

/-- Witness-table equivalence for all 16 non-normal modal logics:
$\varphi \notin \mathrm{nonNormalLogic}\; \mathrm{spec}$ iff `ValidWitness spec φ` is inhabited.
-/
theorem not_mem_nonNormalLogic_iff_validWitness (spec : LogicSpec) (φ : ModalFormula ℕ) :
    φ ∉ nonNormalLogic spec ↔ Nonempty (ValidWitness spec φ) :=
  ⟨fun hnot ↦ let ⟨w, _⟩ := not_mem_implies_small_witness hnot; ⟨w⟩,
   fun ⟨w⟩ ↦ witness_implies_not_mem w⟩

/-- Polynomial-size finite neighborhood model theorem (`Fin m` form):
$\varphi \notin \mathrm{nonNormalLogic}\; \mathrm{spec}$ iff $\varphi$ is falsified on a
neighborhood frame on `Fin m` satisfying `SatisfiesFrameSpec spec` with
$1 \le m \le |\mathrm{subformulaExtList}\; \varphi|^2 + 1$. -/
theorem not_mem_nonNormalLogic_iff_exists_small_fin_frame (spec : LogicSpec)
    (φ : ModalFormula ℕ) :
    φ ∉ nonNormalLogic spec ↔
      ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ (subformulaExtList φ).length ^ 2 + 1)
        (F : NeighborhoodFrame (Fin m)) (V : ℕ → Set (Fin m)) (u : Fin m),
        SatisfiesFrameSpec spec F ∧ ¬ φ.NbhdSatisfies F V u := by
  constructor
  · intro hnot
    obtain ⟨w, hw_le⟩ := not_mem_implies_small_witness hnot
    obtain ⟨V, hF, hnsat⟩ := exists_model_of_validWitness w
    exact ⟨w.m, w.hm_pos, hw_le, witnessFrame spec φ w, V, ⟨0, w.hm_pos⟩, hF, hnsat⟩
  · rintro ⟨m, _, _, F, V, u, hF, hnsat⟩ hmem
    exact hnsat (nbhdValidOnFrame_of_mem_nonNormalLogic hF hmem V u)

/-- Vardi's (1989) polynomial-size neighborhood model theorem (general finite-frame form):
$\varphi \notin \mathrm{nonNormalLogic}\; \mathrm{spec}$ iff $\varphi$ fails on some finite
nonempty neighborhood frame `(W, F)` satisfying `SatisfiesFrameSpec spec F` of cardinality
`Fintype.card W ≤ (subformulaExtList φ).length ^ 2 + 1` (hence at most
`(3 * φ.subformulaList.length + 2) ^ 2 + 1`). -/
theorem not_mem_nonNormalLogic_iff_exists_small_frame (spec : LogicSpec) (φ : ModalFormula ℕ) :
    φ ∉ nonNormalLogic spec ↔
      ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (F : NeighborhoodFrame W),
        Fintype.card W ≤ (subformulaExtList φ).length ^ 2 + 1 ∧
        SatisfiesFrameSpec spec F ∧ ¬ φ.NbhdValidOnFrame F := by
  constructor
  · intro hnot
    obtain ⟨m, hm_pos, hm_le, F, V, u, hF, hnsat⟩ :=
      (not_mem_nonNormalLogic_iff_exists_small_fin_frame spec φ).mp hnot
    have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    exact ⟨Fin m, inferInstance, inferInstance, F, by simpa using hm_le, hF,
      fun hval ↦ hnsat (hval V u)⟩
  · rintro ⟨W, _, _, F, _, hF, hnval⟩ hmem
    exact hnval (nbhdValidOnFrame_of_mem_nonNormalLogic hF hmem)

/-- Non-vacuity check on `EMN4D`: the formula $\Box p_0 \to p_0$ does not belong to `logicEMN4D`,
witnessed by a two-world frame `Fin 2` satisfying `SatisfiesFrameSpec`. -/
theorem exists_nontrivial_not_mem_logicEMN4D :
    ((ModalFormula.var 0).box.nbhdImp (ModalFormula.var 0)) ∉ logicEMN4D := by
  classical
  let F : NeighborhoodFrame (Fin 2) := ⟨fun X ↦ if X = ∅ then ∅ else Set.univ⟩
  have hM : F.IsMonotonic := by
    intro X Y hXY w hw
    by_cases hX : X = ∅
    · simp [F, hX] at hw
    · have hY : Y ≠ ∅ := fun h ↦ hX (Set.Subset.antisymm (h ▸ hXY) (Set.empty_subset _))
      simp [F, hY]
  have hN : F.box Set.univ = Set.univ := by
    have huniv : (Set.univ : Set (Fin 2)) ≠ ∅ := by
      intro h; have : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := h ▸ Set.mem_univ 0; exact this
    simp [F, huniv]
  have h4 : F.IsTransitive := by
    intro X w hw
    by_cases hX : X = ∅
    · simp [F, hX] at hw
    · have hbox : F.box X = Set.univ := by simp [F, hX]
      rw [hbox, hN]; trivial
  have hD : F.box ∅ = ∅ := by simp [F]
  have hF : SatisfiesFrameSpec ⟨true, true, true, true⟩ F := ⟨fun _ ↦ hM, fun _ ↦ hN,
    fun _ ↦ h4, fun _ ↦ hD⟩
  intro hmem
  rw [logicEMN4D_eq_ofAxioms] at hmem
  have hax : ∀ ψ ∈ ({ModalLogic.axM 0 1, axN, ModalLogic.axFour 0, axD} : Set (ModalFormula ℕ)),
      ψ.NbhdValidOnFrame F := by
    refine fun ψ hψ ↦ (satisfiesFrameSpec_iff_valid_axioms F).mp hF ψ ?_
    rw [LogicSpec.axioms_def, Set.mem_ofPred_eq]
    rcases hψ with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hval := ModalLogic.nbhdValidOnFrame_of_mem_ofAxioms hax hmem (fun _ ↦ {0}) 1
  rw [ModalFormula.nbhdSatisfies_nbhdImp, ModalFormula.nbhdSatisfies_box,
    ModalFormula.nbhdSatisfies_var, ModalFormula.nbhdTruthSet_var] at hval
  have hne : ({(0 : Fin 2)} : Set (Fin 2)) ≠ ∅ := Set.singleton_ne_empty 0
  have h1 : (1 : Fin 2) ∈ ({(0 : Fin 2)} : Set (Fin 2)) :=
    hval (by simp [F, hne])
  simp only [Set.mem_singleton_iff] at h1
  exact absurd h1 (by decide)

end Papers.arxiv_2507_09136
