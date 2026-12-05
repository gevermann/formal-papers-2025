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

public import Papers.arxiv_2507_09136.PolyTimeEncodings
public import Papers.arxiv_2507_09136.VardiComplexity
public import PaperLib.Computability.Complexity.CookLevin.Reduction

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic

/-!
# Main Complexity Theorems and Corollaries for Variable-Restricted Fragments

Main $\mathrm{NP}$-hardness, $\mathrm{NP}$-completeness, and $\mathrm{coNP}$ upper-bound results
of Kudinov and Rybakov (`arXiv:2507.09136`,
`main-3-eng-ds-3-arXiv.tex`):

- **Theorem 1** (`isNPHard_fragSatSet_of_subset_logicGrz3`,
  `isNPHard_fragmentSat_of_subset_logicGrz3`): for every substitution-closed logic
  $\mathrm{Cl} \subseteq L \subseteq \mathrm{Grz.3}$, the $L$-satisfiability problem is
  $\mathrm{NP}$-hard on the two-variable fragment.
- **Theorem 2** (`isNPHard_fragSatSet_of_subset_logicGL3`,
  `isNPHard_fragmentSat_of_subset_logicGL3`): for every substitution-closed logic
  $\mathrm{Cl} \subseteq L \subseteq \mathrm{GL.3}$, the $L$-satisfiability problem is
  $\mathrm{NP}$-hard on the one-variable fragment.
- **Theorem 3** (`isNPHard_varFreeSatSet_of_subset_logicWGrz`,
  `isNPHard_fragmentSat_zero_of_subset_logicWGrz`): for every substitution-closed logic
  $\mathrm{Cl} \subseteq L \subseteq \mathrm{wGrz}$, the $L$-satisfiability problem is
  $\mathrm{NP}$-hard on the variable-free fragment.
- **One-variable $\mathrm{Grz}$ reduction** (`isNPHard_fragSatSet_of_subset_logicGrz`,
  `isNPHard_fragmentSat_of_subset_logicGrz`): for every substitution-closed logic
  $\mathrm{Cl} \subseteq L \subseteq \mathrm{Grz}$, the $L$-satisfiability problem is
  $\mathrm{NP}$-hard on the one-variable fragment.
- **Corollaries for the 16 non-normal modal logics**:
  - For $\mathrm{E}, \mathrm{EM}, \mathrm{EN}, \mathrm{EMN}, \mathrm{E4}, \mathrm{EM4},
    \mathrm{EN4}, \mathrm{EMN4}$ (`spec.hasD = false`), satisfiability of the variable-free
    fragment is $\mathrm{NP}$-complete (`isNPComplete_varFreeSatSet_nonNormalLogic`), and validity
    is in $\mathrm{coNP}$ with $\mathrm{NP}$-complete complement
    (`varFreeLogicSet_nonNormalLogic_inCoNP_and_compl_isNPComplete`).
  - For all 16 non-normal modal logics (in particular $\mathrm{ED}, \mathrm{EMD}, \mathrm{END},
    \mathrm{EMND}, \mathrm{E4D}, \mathrm{EM4D}, \mathrm{EN4D}, \mathrm{EMN4D}$), satisfiability is
    $\mathrm{NP}$-complete already on the one-variable fragment
    (`isNPComplete_fragSatSet_one_nonNormalLogic`), as well as on the two-variable fragment
    (`isNPComplete_fragSatSet_two_nonNormalLogic`).

## Source correspondence

- `main-3-eng-ds-3-arXiv.tex`:
  - Theorem 1 (lines 142–196): `isNPHard_fragSatSet_of_subset_logicGrz3`,
    `isNPHard_fragmentSat_of_subset_logicGrz3`.
  - Theorem 2 (lines 199–252): `isNPHard_fragSatSet_of_subset_logicGL3`,
    `isNPHard_fragmentSat_of_subset_logicGL3`.
  - Theorem 3 (lines 254–305): `isNPHard_varFreeSatSet_of_subset_logicWGrz`,
    `isNPHard_fragmentSat_zero_of_subset_logicWGrz`.
  - Consequences for $\mathrm{E}, \mathrm{EM}, \mathrm{EN}, \mathrm{EMN}$ (lines 307–309) and
    $\mathrm{E4}, \mathrm{EM4}, \mathrm{EN4}, \mathrm{EMN4}, \mathrm{ED}, \dots, \mathrm{EMN4D}$
    (lines 313–322): `isNPComplete_varFreeSatSet_nonNormalLogic`,
    `isNPComplete_fragSatSet_two_nonNormalLogic`, `isNPComplete_fragSatSet_one_nonNormalLogic`,
    and named corollaries `isNPComplete_varFreeSatSet_logicE`, ...,
    `isNPComplete_fragSatSet_one_logicEMN4D`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_09136

open Computability

/-! ### Section 1: Polynomial-Time Many-One Reductions from 3-SAT into Fragments -/

/-- For any substitution-closed logic `L ⊆ logicGrz3`, `threeSATLanguage` reduces in polynomial time
to the two-variable satisfiability problem `fragSatSet L 2`. -/
theorem polyTimeManyOneReducible_threeSAT_fragSat_of_subset_logicGrz3
    {L : Set (ModalFormula ℕ)} (hL : IsSubstClosedLogic L) (hsub : L ⊆ logicGrz3) :
    PolyTimeManyOneReducible encodeThreeSAT (encodeFragFormula 2)
      threeSATLanguage (fragSatSet L 2) := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨fun Φ ↦ retractModalToFrag 2 ((threeSATToFormula Φ).subst subst1),
      computableInPolyTime_threeSATToFormula.comp
        (computableInPolyTime_subst1.comp (computableInPolyTime_retractModalToFrag 2)),
      fun Φ ↦ ?_⟩
  have hvars : usesVarsLt 2 ((threeSATToFormula Φ).subst subst1) :=
    usesVarsLt_subst1 (threeSATToFormula Φ)
  have hret : retractModalToFrag 2 ((threeSATToFormula Φ).subst subst1) =
      ⟨(threeSATToFormula Φ).subst subst1, hvars⟩ :=
    retractModalToFrag_val ⟨(threeSATToFormula Φ).subst subst1, hvars⟩
  rw [← threeSATToFormula_isSatisfiableIn_logicCl_iff Φ, fragSatSet_def, Set.mem_ofPred_eq]
  dsimp only
  rw [hret, isSatisfiableIn_iff, isSatisfiableIn_iff]
  change (threeSATToFormula Φ).neg ∉ logicCl ↔ ((threeSATToFormula Φ).subst subst1).neg ∉ L
  have hneg : ((threeSATToFormula Φ).subst subst1).neg = (threeSATToFormula Φ).neg.subst subst1 :=
    rfl
  rw [hneg]
  exact not_iff_not.mpr
    (thm1_subst_equiv hL hsub
      (isPropositional_threeSATToFormula Φ : IsPropositional (threeSATToFormula Φ).neg))

/-- For any substitution-closed logic `L ⊆ logicGL3`, `threeSATLanguage` reduces in polynomial time
to the one-variable satisfiability problem `fragSatSet L 1`. -/
theorem polyTimeManyOneReducible_threeSAT_fragSat_of_subset_logicGL3
    {L : Set (ModalFormula ℕ)} (hL : IsSubstClosedLogic L) (hsub : L ⊆ logicGL3) :
    PolyTimeManyOneReducible encodeThreeSAT (encodeFragFormula 1)
      threeSATLanguage (fragSatSet L 1) := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨fun Φ ↦ retractModalToFrag 1 ((threeSATToFormula Φ).subst subst2),
      computableInPolyTime_threeSATToFormula.comp
        (computableInPolyTime_subst2.comp (computableInPolyTime_retractModalToFrag 1)),
      fun Φ ↦ ?_⟩
  have hvars : usesVarsLt 1 ((threeSATToFormula Φ).subst subst2) :=
    usesVarsLt_subst2 (threeSATToFormula Φ)
  have hret : retractModalToFrag 1 ((threeSATToFormula Φ).subst subst2) =
      ⟨(threeSATToFormula Φ).subst subst2, hvars⟩ :=
    retractModalToFrag_val ⟨(threeSATToFormula Φ).subst subst2, hvars⟩
  rw [← threeSATToFormula_isSatisfiableIn_logicCl_iff Φ, fragSatSet_def, Set.mem_ofPred_eq]
  dsimp only
  rw [hret, isSatisfiableIn_iff, isSatisfiableIn_iff]
  change (threeSATToFormula Φ).neg ∉ logicCl ↔ ((threeSATToFormula Φ).subst subst2).neg ∉ L
  have hneg : ((threeSATToFormula Φ).subst subst2).neg = (threeSATToFormula Φ).neg.subst subst2 :=
    rfl
  rw [hneg]
  exact not_iff_not.mpr
    (thm2_subst_equiv hL hsub
      (isPropositional_threeSATToFormula Φ : IsPropositional (threeSATToFormula Φ).neg))

/-- For any substitution-closed logic `L ⊆ logicWGrz`, `threeSATLanguage` reduces in polynomial time
to the variable-free satisfiability problem `varFreeSatSet L`. -/
theorem polyTimeManyOneReducible_threeSAT_varFreeSat_of_subset_logicWGrz
    {L : Set (ModalFormula ℕ)} (hL : IsSubstClosedLogic L) (hsub : L ⊆ logicWGrz) :
    PolyTimeManyOneReducible encodeThreeSAT encodeVarFreeFormula
      threeSATLanguage (varFreeSatSet L) := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨fun Φ ↦ retractModalToVarFree ((threeSATToFormula Φ).subst subst3),
      computableInPolyTime_threeSATToFormula.comp
        (computableInPolyTime_subst3.comp computableInPolyTime_retractModalToVarFree),
      fun Φ ↦ ?_⟩
  have hvf : ((threeSATToFormula Φ).subst subst3).IsVarFree :=
    isVarFree_subst3 (threeSATToFormula Φ)
  have hret : retractModalToVarFree ((threeSATToFormula Φ).subst subst3) =
      ⟨(threeSATToFormula Φ).subst subst3, hvf⟩ :=
    retractModalToVarFree_val ⟨(threeSATToFormula Φ).subst subst3, hvf⟩
  rw [← threeSATToFormula_isSatisfiableIn_logicCl_iff Φ, varFreeSatSet_def, Set.mem_ofPred_eq]
  dsimp only
  rw [hret, isSatisfiableIn_iff, isSatisfiableIn_iff]
  change (threeSATToFormula Φ).neg ∉ logicCl ↔ ((threeSATToFormula Φ).subst subst3).neg ∉ L
  have hneg : ((threeSATToFormula Φ).subst subst3).neg = (threeSATToFormula Φ).neg.subst subst3 :=
    rfl
  rw [hneg]
  exact not_iff_not.mpr
    (thm3_subst_equiv hL hsub
      (isPropositional_threeSATToFormula Φ : IsPropositional (threeSATToFormula Φ).neg))

/-- For any substitution-closed logic `L ⊆ logicGrz`, `threeSATLanguage` reduces in polynomial time
to the one-variable satisfiability problem `fragSatSet L 1`. -/
theorem polyTimeManyOneReducible_threeSAT_fragSat_of_subset_logicGrz
    {L : Set (ModalFormula ℕ)} (hL : IsSubstClosedLogic L) (hsub : L ⊆ logicGrz) :
    PolyTimeManyOneReducible encodeThreeSAT (encodeFragFormula 1)
      threeSATLanguage (fragSatSet L 1) := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨fun Φ ↦ retractModalToFrag 1 ((threeSATToFormula Φ).subst substGrz1),
      computableInPolyTime_threeSATToFormula.comp
        (computableInPolyTime_substGrz1.comp (computableInPolyTime_retractModalToFrag 1)),
      fun Φ ↦ ?_⟩
  have hvars : usesVarsLt 1 ((threeSATToFormula Φ).subst substGrz1) :=
    usesVarsLt_substGrz1 (threeSATToFormula Φ)
  have hret : retractModalToFrag 1 ((threeSATToFormula Φ).subst substGrz1) =
      ⟨(threeSATToFormula Φ).subst substGrz1, hvars⟩ :=
    retractModalToFrag_val ⟨(threeSATToFormula Φ).subst substGrz1, hvars⟩
  rw [← threeSATToFormula_isSatisfiableIn_logicCl_iff Φ, fragSatSet_def, Set.mem_ofPred_eq]
  dsimp only
  rw [hret, isSatisfiableIn_iff, isSatisfiableIn_iff]
  change (threeSATToFormula Φ).neg ∉ logicCl ↔ ((threeSATToFormula Φ).subst substGrz1).neg ∉ L
  have hneg : ((threeSATToFormula Φ).subst substGrz1).neg =
      (threeSATToFormula Φ).neg.subst substGrz1 := rfl
  rw [hneg]
  exact not_iff_not.mpr
    (thmGrz1Var_subst_equiv hL hsub
      (isPropositional_threeSATToFormula Φ : IsPropositional (threeSATToFormula Φ).neg))

/-! ### Section 2: Main NP-Hardness Theorems (Theorems 1–3 and One-Variable Grz) -/

private lemma polyTimeManyOneReducible_fragSatSet_fragmentSat
    (L : Set (ModalFormula ℕ)) (k : ℕ) :
    PolyTimeManyOneReducible (encodeFragFormula k) encodeModalFormula
      (fragSatSet L k) (fragmentSat L k) :=
  polyTimeManyOneReducible_iff.mpr
    ⟨Subtype.val,
      (computableInPolyTime_id (id : List Bool → List Bool)).reencode (fun _ ↦ rfl),
      fun φ ↦ ⟨fun h ↦ ⟨φ.2, h⟩, fun h ↦ h.2⟩⟩

/-- **Theorem 1** (`arXiv:2507.09136`): Let $L$ be a modal logic containing $\mathrm{Cl}$ (closed
under uniform substitution) and contained in $\mathrm{Grz.3}$. Then the $L$-satisfiability problem
is $\mathrm{NP}$-hard for the two-variable fragment of $L$. -/
theorem isNPHard_fragSatSet_of_subset_logicGrz3 {L : Set (ModalFormula ℕ)}
    (hL : IsSubstClosedLogic L) (hsub : L ⊆ logicGrz3) :
    IsNPHard (encodeFragFormula 2) (fragSatSet L 2) :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_fragSat_of_subset_logicGrz3 hL hsub)

/-- Formulation of **Theorem 1** on `ModalFormula ℕ`: `fragmentSat L 2` is $\mathrm{NP}$-hard
under `encodeModalFormula` for every substitution-closed logic `L ⊆ logicGrz3`. -/
theorem isNPHard_fragmentSat_of_subset_logicGrz3 {L : Set (ModalFormula ℕ)}
    (hL : IsSubstClosedLogic L) (hsub : L ⊆ logicGrz3) :
    IsNPHard encodeModalFormula (fragmentSat L 2) :=
  IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_fragSat_of_subset_logicGrz3 hL hsub).trans
      (polyTimeManyOneReducible_fragSatSet_fragmentSat L 2))

/-- **Theorem 2** (`arXiv:2507.09136`): Let $L$ be a modal logic containing $\mathrm{Cl}$ (closed
under uniform substitution) and contained in $\mathrm{GL.3}$. Then the $L$-satisfiability problem
is $\mathrm{NP}$-hard for the one-variable fragment of $L$. -/
theorem isNPHard_fragSatSet_of_subset_logicGL3 {L : Set (ModalFormula ℕ)}
    (hL : IsSubstClosedLogic L) (hsub : L ⊆ logicGL3) :
    IsNPHard (encodeFragFormula 1) (fragSatSet L 1) :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_fragSat_of_subset_logicGL3 hL hsub)

/-- Formulation of **Theorem 2** on `ModalFormula ℕ`: `fragmentSat L 1` is $\mathrm{NP}$-hard
under `encodeModalFormula` for every substitution-closed logic `L ⊆ logicGL3`. -/
theorem isNPHard_fragmentSat_of_subset_logicGL3 {L : Set (ModalFormula ℕ)}
    (hL : IsSubstClosedLogic L) (hsub : L ⊆ logicGL3) :
    IsNPHard encodeModalFormula (fragmentSat L 1) :=
  IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_fragSat_of_subset_logicGL3 hL hsub).trans
      (polyTimeManyOneReducible_fragSatSet_fragmentSat L 1))

/-- **Theorem 3** (`arXiv:2507.09136`): Let $L$ be a modal logic containing $\mathrm{Cl}$ (closed
under uniform substitution) and contained in $\mathrm{wGrz}$. Then the $L$-satisfiability problem
is $\mathrm{NP}$-hard for the variable-free fragment of $L$. -/
theorem isNPHard_varFreeSatSet_of_subset_logicWGrz {L : Set (ModalFormula ℕ)}
    (hL : IsSubstClosedLogic L) (hsub : L ⊆ logicWGrz) :
    IsNPHard encodeVarFreeFormula (varFreeSatSet L) :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_varFreeSat_of_subset_logicWGrz hL hsub)

/-- Formulation of **Theorem 3** on `ModalFormula ℕ`: `fragmentSat L 0` is $\mathrm{NP}$-hard
under `encodeModalFormula` for every substitution-closed logic `L ⊆ logicWGrz`. -/
theorem isNPHard_fragmentSat_zero_of_subset_logicWGrz {L : Set (ModalFormula ℕ)}
    (hL : IsSubstClosedLogic L) (hsub : L ⊆ logicWGrz) :
    IsNPHard encodeModalFormula (fragmentSat L 0) := by
  have hred : PolyTimeManyOneReducible encodeVarFreeFormula encodeModalFormula
      (varFreeSatSet L) (fragmentSat L 0) :=
    polyTimeManyOneReducible_iff.mpr
      ⟨Subtype.val,
        (computableInPolyTime_id (id : List Bool → List Bool)).reencode (fun _ ↦ rfl),
        fun φ ↦ ⟨fun h ↦ ⟨(usesVarsLt_zero_iff_isVarFree φ.1).mpr φ.2, h⟩, fun h ↦ h.2⟩⟩
  exact IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_varFreeSat_of_subset_logicWGrz hL hsub).trans hred)

/-- **One-variable $\mathrm{Grz}$ reduction** (`arXiv:2507.09136`, following Chagrov–Rybakov):
for every substitution-closed logic `L` with $\mathrm{Cl} \subseteq L \subseteq \mathrm{Grz}$, the
$L$-satisfiability problem is $\mathrm{NP}$-hard for the one-variable fragment of $L$. -/
theorem isNPHard_fragSatSet_of_subset_logicGrz {L : Set (ModalFormula ℕ)}
    (hL : IsSubstClosedLogic L) (hsub : L ⊆ logicGrz) :
    IsNPHard (encodeFragFormula 1) (fragSatSet L 1) :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_fragSat_of_subset_logicGrz hL hsub)

/-- Formulation of the one-variable $\mathrm{Grz}$ hardness theorem on `ModalFormula ℕ`. -/
theorem isNPHard_fragmentSat_of_subset_logicGrz {L : Set (ModalFormula ℕ)}
    (hL : IsSubstClosedLogic L) (hsub : L ⊆ logicGrz) :
    IsNPHard encodeModalFormula (fragmentSat L 1) :=
  IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_fragSat_of_subset_logicGrz hL hsub).trans
      (polyTimeManyOneReducible_fragSatSet_fragmentSat L 1))

/-! ### Section 3: Complexity Upper Bounds and Completeness for Non-Normal Modal Logics -/

/-- Every one of the 16 non-normal modal logics `nonNormalLogic spec` is closed under uniform
substitution and contains classical propositional logic. -/
theorem isSubstClosedLogic_nonNormalLogic (spec : LogicSpec) :
    IsSubstClosedLogic (nonNormalLogic spec) :=
  (ModalLogic.IsClosed.isModalLogic (ModalLogic.isClosed_ofAxioms spec.axioms)).isSubstClosedLogic

/-- For every `spec : LogicSpec` and `k : ℕ`, the `k`-variable satisfiability problem
`fragSatSet (nonNormalLogic spec) k` belongs to `InNP (encodeFragFormula k)`. -/
theorem fragSatSet_nonNormalLogic_inNP (spec : LogicSpec) (k : ℕ) :
    InNP (encodeFragFormula k) (fragSatSet (nonNormalLogic spec) k) := by
  have hred : PolyTimeManyOneReducible (encodeFragFormula k) encodeModalFormula
      (fragSatSet (nonNormalLogic spec) k) (modalSatSet (nonNormalLogic spec)) :=
    polyTimeManyOneReducible_iff.mpr
      ⟨Subtype.val,
        (computableInPolyTime_id (id : List Bool → List Bool)).reencode (fun _ ↦ rfl),
        fun _ ↦ Iff.rfl⟩
  exact InNP.of_manyOneReducible hred (modalSatSet_nonNormalLogic_inNP spec)

/-- For every `spec : LogicSpec` and `k : ℕ`, the `k`-variable validity problem
`fragLogicSet (nonNormalLogic spec) k` belongs to `InCoNP (encodeFragFormula k)`. -/
theorem fragLogicSet_nonNormalLogic_inCoNP (spec : LogicSpec) (k : ℕ) :
    InCoNP (encodeFragFormula k) (fragLogicSet (nonNormalLogic spec) k) := by
  have hred : PolyTimeManyOneReducible (encodeFragFormula k) encodeModalFormula
      (fragLogicSet (nonNormalLogic spec) k) (nonNormalLogic spec) :=
    polyTimeManyOneReducible_iff.mpr
      ⟨Subtype.val,
        (computableInPolyTime_id (id : List Bool → List Bool)).reencode (fun _ ↦ rfl),
        fun _ ↦ Iff.rfl⟩
  exact InCoNP.of_manyOneReducible hred (nonNormalLogic_inCoNP spec)

/-- For every `spec : LogicSpec`, the variable-free satisfiability problem
`varFreeSatSet (nonNormalLogic spec)` belongs to `InNP encodeVarFreeFormula`. -/
theorem varFreeSatSet_nonNormalLogic_inNP (spec : LogicSpec) :
    InNP encodeVarFreeFormula (varFreeSatSet (nonNormalLogic spec)) := by
  have hred : PolyTimeManyOneReducible encodeVarFreeFormula encodeModalFormula
      (varFreeSatSet (nonNormalLogic spec)) (modalSatSet (nonNormalLogic spec)) :=
    polyTimeManyOneReducible_iff.mpr
      ⟨Subtype.val,
        (computableInPolyTime_id (id : List Bool → List Bool)).reencode (fun _ ↦ rfl),
        fun _ ↦ Iff.rfl⟩
  exact InNP.of_manyOneReducible hred (modalSatSet_nonNormalLogic_inNP spec)

/-- For every `spec : LogicSpec`, the variable-free validity problem
`varFreeLogicSet (nonNormalLogic spec)` belongs to `InCoNP encodeVarFreeFormula`. -/
theorem varFreeLogicSet_nonNormalLogic_inCoNP (spec : LogicSpec) :
    InCoNP encodeVarFreeFormula (varFreeLogicSet (nonNormalLogic spec)) := by
  have hred : PolyTimeManyOneReducible encodeVarFreeFormula encodeModalFormula
      (varFreeLogicSet (nonNormalLogic spec)) (nonNormalLogic spec) :=
    polyTimeManyOneReducible_iff.mpr
      ⟨Subtype.val,
        (computableInPolyTime_id (id : List Bool → List Bool)).reencode (fun _ ↦ rfl),
        fun _ ↦ Iff.rfl⟩
  exact InCoNP.of_manyOneReducible hred (nonNormalLogic_inCoNP spec)

/-- **Corollary (Variable-free $\mathrm{NP}$-completeness for $\mathrm{E}, \mathrm{EM},
\mathrm{EN}, \mathrm{EMN}, \mathrm{E4}, \mathrm{EM4}, \mathrm{EN4}, \mathrm{EMN4}$)**:
for every `spec : LogicSpec` with `spec.hasD = false`, satisfiability of the variable-free fragment
`varFreeSatSet (nonNormalLogic spec)` is $\mathrm{NP}$-complete. -/
theorem isNPComplete_varFreeSatSet_nonNormalLogic (spec : LogicSpec) (hD : spec.hasD = false) :
    IsNPComplete encodeVarFreeFormula (varFreeSatSet (nonNormalLogic spec)) :=
  isNPComplete_iff.mpr ⟨varFreeSatSet_nonNormalLogic_inNP spec,
    isNPHard_varFreeSatSet_of_subset_logicWGrz
      (isSubstClosedLogic_nonNormalLogic spec) (nonNormalLogic_subset_logicWGrz spec hD)⟩

/-- **Corollary (Variable-free $\mathrm{coNP}$-completeness of theoremhood for $\mathrm{E},
\mathrm{EM}, \mathrm{EN}, \mathrm{EMN}, \mathrm{E4}, \mathrm{EM4}, \mathrm{EN4},
\mathrm{EMN4}$)**: for every `spec : LogicSpec` with `spec.hasD = false`, the variable-free
theorem fragment `varFreeLogicSet (nonNormalLogic spec)` lies in `InCoNP` and its complement is
`IsNPComplete`. -/
theorem varFreeLogicSet_nonNormalLogic_inCoNP_and_compl_isNPComplete (spec : LogicSpec)
    (hD : spec.hasD = false) :
    InCoNP encodeVarFreeFormula (varFreeLogicSet (nonNormalLogic spec)) ∧
      IsNPComplete encodeVarFreeFormula (varFreeLogicSet (nonNormalLogic spec))ᶜ := by
  refine ⟨varFreeLogicSet_nonNormalLogic_inCoNP spec, isNPComplete_iff.mpr
    ⟨inCoNP_iff_compl_inNP.mp (varFreeLogicSet_nonNormalLogic_inCoNP spec), ?_⟩⟩
  have hred : PolyTimeManyOneReducible encodeVarFreeFormula encodeVarFreeFormula
      (varFreeSatSet (nonNormalLogic spec)) (varFreeLogicSet (nonNormalLogic spec))ᶜ :=
    polyTimeManyOneReducible_iff.mpr
      ⟨fun φ ↦ retractModalToVarFree φ.1.neg,
        (((computableInPolyTime_id (id : List Bool → List Bool)).reencode (fun _ ↦ rfl) :
          ComputableInPolyTime encodeVarFreeFormula encodeModalFormula Subtype.val).comp
          (computableInPolyTime_neg.comp computableInPolyTime_retractModalToVarFree)),
        fun φ ↦ by
          have hret : retractModalToVarFree φ.1.neg = ⟨φ.1.neg, φ.2⟩ :=
            retractModalToVarFree_val ⟨φ.1.neg, φ.2⟩
          simp only [varFreeSatSet_def, varFreeLogicSet_def, hret, Set.mem_compl_iff,
            Set.mem_ofPred_eq, isSatisfiableIn_iff]⟩
  exact IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_varFreeSat_of_subset_logicWGrz
      (isSubstClosedLogic_nonNormalLogic spec) (nonNormalLogic_subset_logicWGrz spec hD)).trans
      hred)

/-- **Corollary (Two-variable $\mathrm{NP}$-completeness for all 16 non-normal modal logics)**:
for every `spec : LogicSpec`, satisfiability of the two-variable fragment
`fragSatSet (nonNormalLogic spec) 2` is $\mathrm{NP}$-complete. -/
theorem isNPComplete_fragSatSet_two_nonNormalLogic (spec : LogicSpec) :
    IsNPComplete (encodeFragFormula 2) (fragSatSet (nonNormalLogic spec) 2) :=
  isNPComplete_iff.mpr ⟨fragSatSet_nonNormalLogic_inNP spec 2,
    isNPHard_fragSatSet_of_subset_logicGrz3
      (isSubstClosedLogic_nonNormalLogic spec) (nonNormalLogic_subset_logicGrz3 spec)⟩

/-- **Corollary (One-variable $\mathrm{NP}$-completeness for all 16 non-normal modal logics, in
particular $\mathrm{ED}, \mathrm{EMD}, \mathrm{END}, \mathrm{EMND}, \mathrm{E4D}, \mathrm{EM4D},
\mathrm{EN4D}, \mathrm{EMN4D}$)**: for every `spec : LogicSpec`, satisfiability of the
one-variable fragment `fragSatSet (nonNormalLogic spec) 1` is $\mathrm{NP}$-complete. -/
theorem isNPComplete_fragSatSet_one_nonNormalLogic (spec : LogicSpec) :
    IsNPComplete (encodeFragFormula 1) (fragSatSet (nonNormalLogic spec) 1) :=
  isNPComplete_iff.mpr ⟨fragSatSet_nonNormalLogic_inNP spec 1,
    isNPHard_fragSatSet_of_subset_logicGrz
      (isSubstClosedLogic_nonNormalLogic spec) (nonNormalLogic_subset_logicGrz spec)⟩

/-- **Corollary (One-variable $\mathrm{coNP}$-completeness of theoremhood for all 16 non-normal
modal logics)**: for every `spec : LogicSpec`, the one-variable theorem fragment
`fragLogicSet (nonNormalLogic spec) 1` lies in `InCoNP` and its complement is `IsNPComplete`. -/
theorem fragLogicSet_one_nonNormalLogic_inCoNP_and_compl_isNPComplete (spec : LogicSpec) :
    InCoNP (encodeFragFormula 1) (fragLogicSet (nonNormalLogic spec) 1) ∧
      IsNPComplete (encodeFragFormula 1) (fragLogicSet (nonNormalLogic spec) 1)ᶜ := by
  refine ⟨fragLogicSet_nonNormalLogic_inCoNP spec 1, isNPComplete_iff.mpr
    ⟨inCoNP_iff_compl_inNP.mp (fragLogicSet_nonNormalLogic_inCoNP spec 1), ?_⟩⟩
  have hred : PolyTimeManyOneReducible (encodeFragFormula 1) (encodeFragFormula 1)
      (fragSatSet (nonNormalLogic spec) 1) (fragLogicSet (nonNormalLogic spec) 1)ᶜ :=
    polyTimeManyOneReducible_iff.mpr
      ⟨fun φ ↦ retractModalToFrag 1 φ.1.neg,
        (((computableInPolyTime_id (id : List Bool → List Bool)).reencode (fun _ ↦ rfl) :
          ComputableInPolyTime (encodeFragFormula 1) encodeModalFormula Subtype.val).comp
          (computableInPolyTime_neg.comp (computableInPolyTime_retractModalToFrag 1))),
        fun φ ↦ by
          have hret : retractModalToFrag 1 φ.1.neg = ⟨φ.1.neg, φ.2⟩ :=
            retractModalToFrag_val ⟨φ.1.neg, φ.2⟩
          simp only [fragSatSet_def, fragLogicSet_def, hret, Set.mem_compl_iff,
            Set.mem_ofPred_eq, isSatisfiableIn_iff]⟩
  exact IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_fragSat_of_subset_logicGrz
      (isSubstClosedLogic_nonNormalLogic spec) (nonNormalLogic_subset_logicGrz spec)).trans hred)

/-! ### Section 4: Named Logic Instantiations Mentioned in the Paper -/

/-- Variable-free satisfiability of $\mathrm{E}$ (`ModalLogic.logicE ℕ`) is $\mathrm{NP}$-complete.
-/
theorem isNPComplete_varFreeSatSet_logicE :
    IsNPComplete encodeVarFreeFormula (varFreeSatSet (ModalLogic.logicE ℕ)) :=
  nonNormalLogic_eq_logicE ▸
    isNPComplete_varFreeSatSet_nonNormalLogic ⟨false, false, false, false⟩ rfl

/-- Variable-free satisfiability of $\mathrm{EM}$ (`ModalLogic.logicEM`) is $\mathrm{NP}$-complete.
-/
theorem isNPComplete_varFreeSatSet_logicEM :
    IsNPComplete encodeVarFreeFormula (varFreeSatSet ModalLogic.logicEM) :=
  nonNormalLogic_eq_logicEM ▸
    isNPComplete_varFreeSatSet_nonNormalLogic ⟨true, false, false, false⟩ rfl

/-- Variable-free satisfiability of $\mathrm{EN}$ (`logicEN`) is $\mathrm{NP}$-complete. -/
theorem isNPComplete_varFreeSatSet_logicEN :
    IsNPComplete encodeVarFreeFormula (varFreeSatSet logicEN) :=
  isNPComplete_varFreeSatSet_nonNormalLogic ⟨false, true, false, false⟩ rfl

/-- Variable-free satisfiability of $\mathrm{EMN}$ (`logicEMN`) is $\mathrm{NP}$-complete. -/
theorem isNPComplete_varFreeSatSet_logicEMN :
    IsNPComplete encodeVarFreeFormula (varFreeSatSet logicEMN) :=
  isNPComplete_varFreeSatSet_nonNormalLogic ⟨true, true, false, false⟩ rfl

/-- Variable-free satisfiability of $\mathrm{E4}$ (`ModalLogic.logicE4`) is $\mathrm{NP}$-complete.
-/
theorem isNPComplete_varFreeSatSet_logicE4 :
    IsNPComplete encodeVarFreeFormula (varFreeSatSet ModalLogic.logicE4) :=
  nonNormalLogic_eq_logicE4 ▸
    isNPComplete_varFreeSatSet_nonNormalLogic ⟨false, false, true, false⟩ rfl

/-- Variable-free satisfiability of $\mathrm{EM4}$ (`logicEM4`) is $\mathrm{NP}$-complete. -/
theorem isNPComplete_varFreeSatSet_logicEM4 :
    IsNPComplete encodeVarFreeFormula (varFreeSatSet logicEM4) :=
  isNPComplete_varFreeSatSet_nonNormalLogic ⟨true, false, true, false⟩ rfl

/-- Variable-free satisfiability of $\mathrm{EN4}$ (`logicEN4`) is $\mathrm{NP}$-complete. -/
theorem isNPComplete_varFreeSatSet_logicEN4 :
    IsNPComplete encodeVarFreeFormula (varFreeSatSet logicEN4) :=
  isNPComplete_varFreeSatSet_nonNormalLogic ⟨false, true, true, false⟩ rfl

/-- Variable-free satisfiability of $\mathrm{EMN4}$ (`logicEMN4`) is $\mathrm{NP}$-complete. -/
theorem isNPComplete_varFreeSatSet_logicEMN4 :
    IsNPComplete encodeVarFreeFormula (varFreeSatSet logicEMN4) :=
  isNPComplete_varFreeSatSet_nonNormalLogic ⟨true, true, true, false⟩ rfl

/-- One-variable satisfiability of $\mathrm{ED}$ (`logicED`) is $\mathrm{NP}$-complete. -/
theorem isNPComplete_fragSatSet_one_logicED :
    IsNPComplete (encodeFragFormula 1) (fragSatSet logicED 1) :=
  isNPComplete_fragSatSet_one_nonNormalLogic ⟨false, false, false, true⟩

/-- One-variable satisfiability of $\mathrm{EMD}$ (`logicEMD`) is $\mathrm{NP}$-complete. -/
theorem isNPComplete_fragSatSet_one_logicEMD :
    IsNPComplete (encodeFragFormula 1) (fragSatSet logicEMD 1) :=
  isNPComplete_fragSatSet_one_nonNormalLogic ⟨true, false, false, true⟩

/-- One-variable satisfiability of $\mathrm{END}$ (`logicEND`) is $\mathrm{NP}$-complete. -/
theorem isNPComplete_fragSatSet_one_logicEND :
    IsNPComplete (encodeFragFormula 1) (fragSatSet logicEND 1) :=
  isNPComplete_fragSatSet_one_nonNormalLogic ⟨false, true, false, true⟩

/-- One-variable satisfiability of $\mathrm{EMND}$ (`logicEMND`) is $\mathrm{NP}$-complete. -/
theorem isNPComplete_fragSatSet_one_logicEMND :
    IsNPComplete (encodeFragFormula 1) (fragSatSet logicEMND 1) :=
  isNPComplete_fragSatSet_one_nonNormalLogic ⟨true, true, false, true⟩

/-- One-variable satisfiability of $\mathrm{E4D}$ (`logicE4D`) is $\mathrm{NP}$-complete. -/
theorem isNPComplete_fragSatSet_one_logicE4D :
    IsNPComplete (encodeFragFormula 1) (fragSatSet logicE4D 1) :=
  isNPComplete_fragSatSet_one_nonNormalLogic ⟨false, false, true, true⟩

/-- One-variable satisfiability of $\mathrm{EM4D}$ (`logicEM4D`) is $\mathrm{NP}$-complete. -/
theorem isNPComplete_fragSatSet_one_logicEM4D :
    IsNPComplete (encodeFragFormula 1) (fragSatSet logicEM4D 1) :=
  isNPComplete_fragSatSet_one_nonNormalLogic ⟨true, false, true, true⟩

/-- One-variable satisfiability of $\mathrm{EN4D}$ (`logicEN4D`) is $\mathrm{NP}$-complete. -/
theorem isNPComplete_fragSatSet_one_logicEN4D :
    IsNPComplete (encodeFragFormula 1) (fragSatSet logicEN4D 1) :=
  isNPComplete_fragSatSet_one_nonNormalLogic ⟨false, true, true, true⟩

/-- One-variable satisfiability of $\mathrm{EMN4D}$ (`logicEMN4D`) is $\mathrm{NP}$-complete. -/
theorem isNPComplete_fragSatSet_one_logicEMN4D :
    IsNPComplete (encodeFragFormula 1) (fragSatSet logicEMN4D 1) :=
  isNPComplete_fragSatSet_one_nonNormalLogic ⟨true, true, true, true⟩

end Papers.arxiv_2507_09136
