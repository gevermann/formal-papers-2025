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

public import PaperLib.Logic.NeighborhoodModal.Canonical
public import PaperLib.Logic.Modal.Correspondence

/-!
# Modal Logics, Inclusions, and Variable-Restricted Fragments

Foundational syntax, axiom systems, normal and non-normal modal logics, syntactic containment
relations, and variable-restricted fragments for Kudinov–Rybakov (`arXiv:2507.09136`):

- **Classical and modal logics**: `logicCl`, `IsSubstClosedLogic`, `IsModalLogic`, and modal
  axioms `axN`, `axD`, `axAm`, `axThree`, `axLob`, `axGrz`, `axWGrz` (with `axAm_iff_axM`
  identifying $\Box(p \land q) \to \Box p$ with $\Box(p \land q) \to \Box p \land \Box q$ in
  classical modal logics).
- **Normal modal logics**: `NormalGenerated`, `normalOfAxioms`, `logicK`, `logicK4`, `logicGL`,
  `logicGL3`, `logicGrz`, `logicGrz3`, `logicWGrz`, syntactic derivations of $(4)$, $(\mathrm{T})$,
  $(\mathrm{D})$, and $\mathrm{wGrz}$ inside $\mathrm{Grz}$, $\mathrm{GL}$, and
  $\mathrm{wGrz}$, and the identity $\mathrm{EMCN} = \mathrm{K}$.
- **The 16 non-normal modal logics**: `LogicSpec`, `nonNormalLogic`, the named logics
  $\mathrm{E}, \mathrm{EM}, \mathrm{EN}, \mathrm{EMN}, \dots, \mathrm{EMN4D}$, and inclusions into
  $\mathrm{wGrz}$, $\mathrm{GL}$, $\mathrm{GL.3}$ (when $\mathrm{D}$ is absent) and into
  $\mathrm{Grz}$, $\mathrm{Grz.3}$ (for all 16 systems).
- **Fragments and non-local-tabularity**: `usesVarsLt`, `IsSatisfiableIn`, `fragmentLogic`,
  `fragmentSat`, and `pairwise_not_equiv_box_iter_bot` showing $\{\Box^k \bot : k \in \mathbb{N}\}$
  are pairwise non-equivalent in every logic $L \subseteq \mathrm{K}$.

## Main declarations

- `logicCl`, `IsSubstClosedLogic`, `IsModalLogic`, `axN`, `axD`, `axAm`, `boxPlus`, `axThree`,
  `axLob`, `axGrz`, `axWGrz`, `axAm_iff_axM`.
- `NormalGenerated`, `normalOfAxioms`, `isClosed_normalOfAxioms`, `logicK`, `logicK4`, `logicGL`,
  `logicGL3`, `logicGrz`, `logicGrz3`, `logicWGrz`, `logicEMCN_eq_logicK`.
- `LogicSpec`, `LogicSpec.axioms`, `nonNormalLogic`, `nonNormalLogic_subset_logicGrz`,
  `nonNormalLogic_subset_logicWGrz`, `nonNormalLogic_subset_logicGL`.
- `usesVarsLt`, `IsSatisfiableIn`, `fragmentLogic`, `fragmentSat`,
  `pairwise_not_equiv_box_iter_bot`.

## Source correspondence

- `main-3-eng-ds-3-arXiv.tex`:
  - Introduction & axiom nomenclature (`\bm{am}`, `\bm{ac}`, `\bm{an}`, `\bm{a4}`, `\bm{ad}`,
    $\mathrm{EMCN} = \mathrm{K}$): `axAm`, `axN`, `axD`, `axAm_iff_axM`, `logicEMCN_eq_logicK`,
    `LogicSpec`, `nonNormalLogic`, and named systems `logicEN` through `logicEMN4D`.
  - Non-local-tabularity of $\mathrm{E}, \mathrm{EM}, \mathrm{EN}, \mathrm{EMN}$:
    `pairwise_not_equiv_box_iter_bot`.
  - Containment hypotheses of the three hardness theorems and consequences for all 16 non-normal
    logics: `nonNormalLogic_subset_logicWGrz`, `nonNormalLogic_subset_logicGL`,
    `nonNormalLogic_subset_logicGL3`, `nonNormalLogic_subset_logicGrz`,
    `nonNormalLogic_subset_logicGrz3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_09136

/-! ### Classical and Modal Logics and Paper Axioms -/

/-- Classical propositional logic $\mathrm{Cl}$ over `ModalFormula ℕ`, defined as the set of
classical propositional tautologies. -/
def logicCl : Set (ModalFormula ℕ) := {φ | φ.IsTautology}

/-- Definitional expansion of `logicCl`. -/
lemma logicCl_def : logicCl = {φ | φ.IsTautology} := rfl

/-- Characterization of membership in `logicCl`. -/
@[simp, grind =] theorem mem_logicCl_iff {φ : ModalFormula ℕ} :
    φ ∈ logicCl ↔ φ.IsTautology := Iff.rfl

/-- A set of formulas `L` is a *substitution-closed logic* if it contains classical propositional
logic `logicCl` and is closed under uniform substitution. -/
structure IsSubstClosedLogic (L : Set (ModalFormula ℕ)) : Prop where
  /-- Contains all classical propositional tautologies. -/
  cl_subset : logicCl ⊆ L
  /-- Closed under uniform substitution. -/
  subst : ∀ {φ : ModalFormula ℕ} (σ : ℕ → ModalFormula ℕ), φ ∈ L → φ.subst σ ∈ L

/-- Definitional expansion of `IsSubstClosedLogic`. -/
lemma isSubstClosedLogic_iff {L : Set (ModalFormula ℕ)} :
    IsSubstClosedLogic L ↔
      logicCl ⊆ L ∧ ∀ {φ : ModalFormula ℕ} (σ : ℕ → ModalFormula ℕ), φ ∈ L → φ.subst σ ∈ L :=
  ⟨fun h ↦ ⟨h.cl_subset, h.subst⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Every classical tautology belongs to any substitution-closed logic. -/
theorem IsSubstClosedLogic.taut {L : Set (ModalFormula ℕ)} (hL : IsSubstClosedLogic L)
    {φ : ModalFormula ℕ} (hφ : φ.IsTautology) : φ ∈ L := hL.cl_subset hφ

/-- A set of formulas `L` is a *modal logic* (in the sense used for fragment hardness) if it
contains classical propositional logic `logicCl` and is closed under modus ponens and uniform
substitution. -/
structure IsModalLogic (L : Set (ModalFormula ℕ)) : Prop where
  /-- Contains all classical propositional tautologies. -/
  cl_subset : logicCl ⊆ L
  /-- Closed under modus ponens for `nbhdImp`. -/
  mp : ∀ {φ ψ : ModalFormula ℕ}, φ.nbhdImp ψ ∈ L → φ ∈ L → ψ ∈ L
  /-- Closed under uniform substitution. -/
  subst : ∀ {φ : ModalFormula ℕ} (σ : ℕ → ModalFormula ℕ), φ ∈ L → φ.subst σ ∈ L

/-- Characterization of `IsModalLogic`. -/
lemma isModalLogic_iff {L : Set (ModalFormula ℕ)} :
    IsModalLogic L ↔
      logicCl ⊆ L ∧
        (∀ {φ ψ : ModalFormula ℕ}, φ.nbhdImp ψ ∈ L → φ ∈ L → ψ ∈ L) ∧
        (∀ {φ : ModalFormula ℕ} (σ : ℕ → ModalFormula ℕ), φ ∈ L → φ.subst σ ∈ L) :=
  ⟨fun h ↦ ⟨h.cl_subset, h.mp, h.subst⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every classical tautology belongs to any modal logic. -/
theorem IsModalLogic.taut {L : Set (ModalFormula ℕ)} (hL : IsModalLogic L)
    {φ : ModalFormula ℕ} (hφ : φ.IsTautology) : φ ∈ L := hL.cl_subset hφ

/-- Every modal logic is substitution-closed. -/
theorem IsModalLogic.isSubstClosedLogic {L : Set (ModalFormula ℕ)} (hL : IsModalLogic L) :
    IsSubstClosedLogic L := ⟨hL.cl_subset, hL.subst⟩

/-- Every classical modal logic (`ModalLogic.IsClosed`) satisfies `IsModalLogic`. -/
theorem ModalLogic.IsClosed.isModalLogic {L : Set (ModalFormula ℕ)}
    (hL : ModalLogic.IsClosed L) : IsModalLogic L :=
  ⟨fun _ h ↦ hL.taut h, hL.mp, hL.subst⟩

/-- Classical propositional logic `logicCl` is a modal logic. -/
theorem isModalLogic_logicCl : IsModalLogic logicCl where
  cl_subset := Set.Subset.rfl
  mp h1 h2 := h1.mp h2
  subst σ h := h.subst σ

/-- Axiom $(\mathbf{an}) := \Box \top$. -/
def axN : ModalFormula ℕ := (ModalFormula.top : ModalFormula ℕ).box

/-- Definitional expansion of `axN`. -/
lemma axN_def : axN = (ModalFormula.top : ModalFormula ℕ).box := rfl

/-- Axiom $(\mathbf{ad}) := \Diamond \top$. -/
def axD : ModalFormula ℕ := (ModalFormula.top : ModalFormula ℕ).dia

/-- Definitional expansion of `axD`. -/
lemma axD_def : axD = (ModalFormula.top : ModalFormula ℕ).dia := rfl

/-- Axiom $(\mathbf{am}) := \Box(p \land q) \to \Box p$. -/
def axAm : ModalFormula ℕ :=
  ((ModalFormula.var 0).and (ModalFormula.var 1)).box.nbhdImp (ModalFormula.var 0).box

/-- Definitional expansion of `axAm`. -/
lemma axAm_def :
    axAm = ((ModalFormula.var 0).and (ModalFormula.var 1)).box.nbhdImp
      (ModalFormula.var 0).box := rfl

/-- Strong necessity operator $\Box^+ \varphi := \varphi \land \Box \varphi$. -/
def boxPlus (φ : ModalFormula ℕ) : ModalFormula ℕ := φ.and φ.box

/-- Definitional expansion of `boxPlus`. -/
lemma boxPlus_def (φ : ModalFormula ℕ) : boxPlus φ = φ.and φ.box := rfl

/-- Linearity axiom $(.3) := \Box(\Box^+ p \to q) \lor \Box(\Box^+ q \to p)$. -/
def axThree : ModalFormula ℕ :=
  ((boxPlus (.var 0)).nbhdImp (.var 1)).box.or ((boxPlus (.var 1)).nbhdImp (.var 0)).box

/-- Definitional expansion of `axThree`. -/
lemma axThree_def :
    axThree = ((boxPlus (.var 0)).nbhdImp (.var 1)).box.or
      ((boxPlus (.var 1)).nbhdImp (.var 0)).box := rfl

/-- Löb's axiom $\mathrm{GL} := \Box(\Box p \to p) \to \Box p$. -/
def axLob : ModalFormula ℕ :=
  ((ModalFormula.var 0).box.nbhdImp (.var 0)).box.nbhdImp (ModalFormula.var 0).box

/-- Definitional expansion of `axLob`. -/
lemma axLob_def :
    axLob = ((ModalFormula.var 0).box.nbhdImp (.var 0)).box.nbhdImp
      (ModalFormula.var 0).box := rfl

/-- Grzegorczyk's axiom $\mathrm{Grz} := \Box(\Box(p \to \Box p) \to p) \to p$. -/
def axGrz : ModalFormula ℕ :=
  ((((ModalFormula.var 0).nbhdImp (ModalFormula.var 0).box).box.nbhdImp
    (.var 0)).box).nbhdImp (.var 0)

/-- Definitional expansion of `axGrz`. -/
lemma axGrz_def :
    axGrz = ((((ModalFormula.var 0).nbhdImp (ModalFormula.var 0).box).box.nbhdImp
      (.var 0)).box).nbhdImp (.var 0) := rfl

/-- Weak Grzegorczyk axiom $\mathrm{wGrz} := \Box^+(\Box(p \to \Box p) \to p) \to p$. -/
def axWGrz : ModalFormula ℕ :=
  (boxPlus (((ModalFormula.var 0).nbhdImp (ModalFormula.var 0).box).box.nbhdImp
    (.var 0))).nbhdImp (.var 0)

/-- Definitional expansion of `axWGrz`. -/
lemma axWGrz_def :
    axWGrz = (boxPlus (((ModalFormula.var 0).nbhdImp (ModalFormula.var 0).box).box.nbhdImp
      (.var 0))).nbhdImp (.var 0) := rfl

/-- In any classical modal logic `L`, the paper's monotonicity axiom $\Box(p \land q) \to \Box p$
(`axAm`) is equivalent to `ModalLogic.axM 0 1` ($\Box(p \land q) \to \Box p \land \Box q$). -/
theorem axAm_iff_axM {L : Set (ModalFormula ℕ)} (hL : ModalLogic.IsClosed L) :
    axAm ∈ L ↔ ModalLogic.axM 0 1 ∈ L := by
  let p : ModalFormula ℕ := .var 0
  let q : ModalFormula ℕ := .var 1
  constructor
  · intro ham
    have hsw : ((q.and p).box.nbhdImp q.box) ∈ L := by
      simpa [axAm, p, q] using hL.subst (fun n ↦ if n = 0 then q else p) ham
    have heq : (p.and q).iff (q.and p) ∈ L := hL.taut fun v b ↦ by
      simp only [ModalFormula.propEval_iff, ModalFormula.propEval_and]
      cases p.propEval v b <;> cases q.propEval v b <;> rfl
    have h2 : (p.and q).box.nbhdImp q.box ∈ L :=
      hL.imp_trans (hL.iff_mp (hL.re heq)) hsw
    have hcomb : (((p.and q).box.nbhdImp p.box).nbhdImp
        (((p.and q).box.nbhdImp q.box).nbhdImp (ModalLogic.axM 0 1))).IsTautology := by
      change (((p.and q).box.nbhdImp p.box).nbhdImp
        (((p.and q).box.nbhdImp q.box).nbhdImp
          ((p.and q).box.nbhdImp (p.box.and q.box)))).IsTautology
      intro v b
      simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
      cases (p.and q).box.propEval v b <;> cases p.box.propEval v b <;>
        cases q.box.propEval v b <;> rfl
    exact hL.mp (hL.mp (hL.taut hcomb) ham) h2
  · intro hm
    have ht : ((ModalLogic.axM 0 1).nbhdImp axAm).IsTautology := by
      change (((p.and q).box.nbhdImp (p.box.and q.box)).nbhdImp axAm).IsTautology
      intro v b
      simp only [axAm, ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
      cases (p.and q).box.propEval v b <;> cases p.box.propEval v b <;>
        cases q.box.propEval v b <;> rfl
    exact hL.mp (hL.taut ht) hm

/-- Replacing `axAm` by `ModalLogic.axM 0 1` in `ModalLogic.ofAxioms` yields the same logic. -/
theorem ofAxioms_insert_axAm_eq (A : Set (ModalFormula ℕ)) :
    ModalLogic.ofAxioms (insert axAm A) = ModalLogic.ofAxioms (insert (ModalLogic.axM 0 1) A) := by
  apply Set.Subset.antisymm
  · refine ModalLogic.ofAxioms_subset (ModalLogic.isClosed_ofAxioms _) ?_
    rintro φ (rfl | hA)
    · exact (axAm_iff_axM (ModalLogic.isClosed_ofAxioms _)).mpr
        (ModalLogic.subset_ofAxioms _ (Or.inl rfl))
    · exact ModalLogic.subset_ofAxioms _ (Or.inr hA)
  · refine ModalLogic.ofAxioms_subset (ModalLogic.isClosed_ofAxioms _) ?_
    rintro φ (rfl | hA)
    · exact (axAm_iff_axM (ModalLogic.isClosed_ofAxioms _)).mp
        (ModalLogic.subset_ofAxioms _ (Or.inl rfl))
    · exact ModalLogic.subset_ofAxioms _ (Or.inr hA)

/-- `ModalLogic.ofAxioms {axAm} = ModalLogic.logicEM`. -/
theorem ofAxioms_axAm_eq_logicEM : ModalLogic.ofAxioms {axAm} = ModalLogic.logicEM := by
  apply Set.Subset.antisymm
  · refine ModalLogic.ofAxioms_subset ModalLogic.isClosed_logicEM ?_
    rintro _ rfl
    exact (axAm_iff_axM ModalLogic.isClosed_logicEM).mpr
      (ModalLogic.axM_instance_mem ModalLogic.isClosed_logicEM Set.Subset.rfl (.var 0) (.var 1))
  · refine ModalLogic.ofAxioms_subset (ModalLogic.isClosed_ofAxioms _) ?_
    rintro _ rfl
    exact (axAm_iff_axM (ModalLogic.isClosed_ofAxioms _)).mp
      (ModalLogic.subset_ofAxioms _ rfl)

/-! ### Normal Modal Logics and Syntactic Inclusions -/

/-- Syntactic derivability in the smallest normal modal logic containing an axiom set
`A : Set (ModalFormula ℕ)`. -/
inductive NormalGenerated (A : Set (ModalFormula ℕ)) : ModalFormula ℕ → Prop
  /-- Axiom inclusion. -/
  | ax {φ : ModalFormula ℕ} (h : φ ∈ A) : NormalGenerated A φ
  /-- Classical propositional tautology. -/
  | taut {φ : ModalFormula ℕ} (h : φ.IsTautology) : NormalGenerated A φ
  /-- Normality axiom $(\mathrm{K})$. -/
  | axK : NormalGenerated A (ModalLogic.axK 0 1)
  /-- Modus ponens `(MP)`. -/
  | mp {φ ψ : ModalFormula ℕ} :
      NormalGenerated A (φ.nbhdImp ψ) → NormalGenerated A φ → NormalGenerated A ψ
  /-- Uniform substitution `(Sub)`. -/
  | subst {φ : ModalFormula ℕ} (σ : ℕ → ModalFormula ℕ) :
      NormalGenerated A φ → NormalGenerated A (φ.subst σ)
  /-- Necessitation rule `(RN)`. -/
  | rn {φ : ModalFormula ℕ} : NormalGenerated A φ → NormalGenerated A φ.box

/-- The smallest normal modal logic `{φ | NormalGenerated A φ}` generated by `A`. -/
def normalOfAxioms (A : Set (ModalFormula ℕ)) : Set (ModalFormula ℕ) :=
  {φ | NormalGenerated A φ}

/-- Definitional expansion of `normalOfAxioms`. -/
lemma normalOfAxioms_def (A : Set (ModalFormula ℕ)) :
    normalOfAxioms A = {φ | NormalGenerated A φ} := rfl

/-- Membership characterization for `normalOfAxioms`. -/
@[simp, grind =] theorem mem_normalOfAxioms_iff {A : Set (ModalFormula ℕ)}
    {φ : ModalFormula ℕ} : φ ∈ normalOfAxioms A ↔ NormalGenerated A φ := Iff.rfl

/-- `A ⊆ normalOfAxioms A`. -/
theorem subset_normalOfAxioms (A : Set (ModalFormula ℕ)) : A ⊆ normalOfAxioms A :=
  fun _ h ↦ .ax h

/-- Necessitation inside `normalOfAxioms A`. -/
theorem rn_normalOfAxioms {A : Set (ModalFormula ℕ)} {φ : ModalFormula ℕ}
    (h : φ ∈ normalOfAxioms A) : φ.box ∈ normalOfAxioms A := .rn h

/-- Every instance of axiom $(\mathrm{K})$ belongs to `normalOfAxioms A`. -/
theorem axK_instance_mem_normalOfAxioms (A : Set (ModalFormula ℕ)) (φ ψ : ModalFormula ℕ) :
    (φ.nbhdImp ψ).box.nbhdImp (φ.box.nbhdImp ψ.box) ∈ normalOfAxioms A := by
  have h0 : ModalLogic.axK 0 1 ∈ normalOfAxioms A := .axK
  exact NormalGenerated.subst (fun n ↦ if n = 0 then φ else ψ) h0

/-- Rule `(RM)` inside `normalOfAxioms A`: `(φ → ψ) ∈ normalOfAxioms A` implies
`(□φ → □ψ) ∈ normalOfAxioms A`. -/
theorem rm_normalOfAxioms {A : Set (ModalFormula ℕ)} {φ ψ : ModalFormula ℕ}
    (h : φ.nbhdImp ψ ∈ normalOfAxioms A) : φ.box.nbhdImp ψ.box ∈ normalOfAxioms A :=
  .mp (axK_instance_mem_normalOfAxioms A φ ψ) (.rn h)

/-- Every normal modal logic `normalOfAxioms A` is a classical modal logic (`ModalLogic.IsClosed`).
-/
theorem isClosed_normalOfAxioms (A : Set (ModalFormula ℕ)) :
    ModalLogic.IsClosed (normalOfAxioms A) where
  taut h := .taut h
  mp h1 h2 := .mp h1 h2
  subst σ h := .subst σ h
  re {φ ψ} hiff := by
    have ht1 : ((φ.iff ψ).nbhdImp (φ.nbhdImp ψ)).IsTautology := by
      intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_iff]
      cases φ.propEval v b <;> cases ψ.propEval v b <;> rfl
    have ht2 : ((φ.iff ψ).nbhdImp (ψ.nbhdImp φ)).IsTautology := by
      intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_iff]
      cases φ.propEval v b <;> cases ψ.propEval v b <;> rfl
    have h1 : φ.box.nbhdImp ψ.box ∈ normalOfAxioms A :=
      rm_normalOfAxioms (.mp (.taut ht1) hiff)
    have h2 : ψ.box.nbhdImp φ.box ∈ normalOfAxioms A :=
      rm_normalOfAxioms (.mp (.taut ht2) hiff)
    have h3 : ((φ.box.nbhdImp ψ.box).nbhdImp
        ((ψ.box.nbhdImp φ.box).nbhdImp (φ.box.iff ψ.box))).IsTautology := by
      intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_iff]
      cases φ.box.propEval v b <;> cases ψ.box.propEval v b <;> rfl
    exact .mp (.mp (.taut h3) h1) h2

/-- Minimality of `normalOfAxioms A` among closed logics containing `K` and closed under `(RN)`. -/
theorem normalOfAxioms_subset {A L : Set (ModalFormula ℕ)} (hL : ModalLogic.IsClosed L)
    (hK : ModalLogic.axK 0 1 ∈ L) (hRN : ∀ {φ : ModalFormula ℕ}, φ ∈ L → φ.box ∈ L)
    (hA : A ⊆ L) : normalOfAxioms A ⊆ L := by
  intro φ hφ
  induction hφ with
  | ax h => exact hA h
  | taut h => exact hL.taut h
  | axK => exact hK
  | mp _ _ ih1 ih2 => exact hL.mp ih1 ih2
  | subst σ _ ih => exact hL.subst σ ih
  | rn _ ih => exact hRN ih

/-- Monotonicity of `normalOfAxioms`. -/
theorem normalOfAxioms_mono {A B : Set (ModalFormula ℕ)} (h : A ⊆ B) :
    normalOfAxioms A ⊆ normalOfAxioms B :=
  normalOfAxioms_subset (isClosed_normalOfAxioms B) .axK (fun hφ ↦ .rn hφ)
    (h.trans (subset_normalOfAxioms B))

/-- Minimal normal modal logic $\mathrm{K}$. -/
def logicK : Set (ModalFormula ℕ) := normalOfAxioms ∅
/-- Normal modal logic $\mathrm{K4} = \mathrm{K} + 4$. -/
def logicK4 : Set (ModalFormula ℕ) := normalOfAxioms {ModalLogic.axFour 0}
/-- Gödel–Löb provability logic $\mathrm{GL} = \mathrm{K} + \mathrm{GL}$. -/
def logicGL : Set (ModalFormula ℕ) := normalOfAxioms {axLob}
/-- Linear provability logic $\mathrm{GL.3} = \mathrm{K} + \mathrm{GL} + (.3)$. -/
def logicGL3 : Set (ModalFormula ℕ) := normalOfAxioms {axLob, axThree}
/-- Grzegorczyk logic $\mathrm{Grz} = \mathrm{K} + \mathrm{Grz}$. -/
def logicGrz : Set (ModalFormula ℕ) := normalOfAxioms {axGrz}
/-- Linear Grzegorczyk logic $\mathrm{Grz.3} = \mathrm{K} + \mathrm{Grz} + (.3)$. -/
def logicGrz3 : Set (ModalFormula ℕ) := normalOfAxioms {axGrz, axThree}
/-- Weak Grzegorczyk logic $\mathrm{wGrz} = \mathrm{K} + \mathrm{wGrz}$. -/
def logicWGrz : Set (ModalFormula ℕ) := normalOfAxioms {axWGrz}

/-- Definitional expansion of `logicK`. -/
lemma logicK_def : logicK = normalOfAxioms ∅ := rfl
/-- Definitional expansion of `logicK4`. -/
lemma logicK4_def : logicK4 = normalOfAxioms {ModalLogic.axFour 0} := rfl
/-- Definitional expansion of `logicGL`. -/
lemma logicGL_def : logicGL = normalOfAxioms {axLob} := rfl
/-- Definitional expansion of `logicGL3`. -/
lemma logicGL3_def : logicGL3 = normalOfAxioms {axLob, axThree} := rfl
/-- Definitional expansion of `logicGrz`. -/
lemma logicGrz_def : logicGrz = normalOfAxioms {axGrz} := rfl
/-- Definitional expansion of `logicGrz3`. -/
lemma logicGrz3_def : logicGrz3 = normalOfAxioms {axGrz, axThree} := rfl
/-- Definitional expansion of `logicWGrz`. -/
lemma logicWGrz_def : logicWGrz = normalOfAxioms {axWGrz} := rfl

/-- `logicK` is closed. -/
theorem isClosed_logicK : ModalLogic.IsClosed logicK := isClosed_normalOfAxioms _
/-- `logicK4` is closed. -/
theorem isClosed_logicK4 : ModalLogic.IsClosed logicK4 := isClosed_normalOfAxioms _
/-- `logicGL` is closed. -/
theorem isClosed_logicGL : ModalLogic.IsClosed logicGL := isClosed_normalOfAxioms _
/-- `logicGL3` is closed. -/
theorem isClosed_logicGL3 : ModalLogic.IsClosed logicGL3 := isClosed_normalOfAxioms _
/-- `logicGrz` is closed. -/
theorem isClosed_logicGrz : ModalLogic.IsClosed logicGrz := isClosed_normalOfAxioms _
/-- `logicGrz3` is closed. -/
theorem isClosed_logicGrz3 : ModalLogic.IsClosed logicGrz3 := isClosed_normalOfAxioms _
/-- `logicWGrz` is closed. -/
theorem isClosed_logicWGrz : ModalLogic.IsClosed logicWGrz := isClosed_normalOfAxioms _

/-- Every normal modal logic `normalOfAxioms A` contains `logicK`. -/
theorem logicK_subset_normalOfAxioms (A : Set (ModalFormula ℕ)) :
    logicK ⊆ normalOfAxioms A := normalOfAxioms_mono (Set.empty_subset A)

/-- Every instance of axiom $(\mathrm{C})$ belongs to `normalOfAxioms A`. -/
theorem axC_instance_mem_normalOfAxioms (A : Set (ModalFormula ℕ)) (φ ψ : ModalFormula ℕ) :
    (φ.box.and ψ.box).nbhdImp (φ.and ψ).box ∈ normalOfAxioms A := by
  have ht1 : (φ.nbhdImp (ψ.nbhdImp (φ.and ψ))).IsTautology := by
    intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
    cases φ.propEval v b <;> cases ψ.propEval v b <;> rfl
  have h1 : φ.box.nbhdImp (ψ.nbhdImp (φ.and ψ)).box ∈ normalOfAxioms A :=
    rm_normalOfAxioms (.taut ht1)
  have h2 := axK_instance_mem_normalOfAxioms A ψ (φ.and ψ)
  have h3 := (isClosed_normalOfAxioms A).imp_trans h1 h2
  have ht2 : ((φ.box.nbhdImp (ψ.box.nbhdImp (φ.and ψ).box)).nbhdImp
      ((φ.box.and ψ.box).nbhdImp (φ.and ψ).box)).IsTautology := by
    intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
    cases φ.box.propEval v b <;> cases ψ.box.propEval v b <;>
      cases (φ.and ψ).box.propEval v b <;> rfl
  exact .mp (.taut ht2) h3

/-- Axiom $(\mathrm{T})$ ($\Box p \to p$) is derivable in $\mathrm{Grz}$. -/
theorem axT_mem_logicGrz : ModalLogic.axT 0 ∈ logicGrz := by
  let p : ModalFormula ℕ := .var 0
  let ψ : ModalFormula ℕ := (p.nbhdImp p.box).box.nbhdImp p
  have ht : (p.nbhdImp ψ).IsTautology := by
    intro v b; simp only [ψ, ModalFormula.propEval_nbhdImp]
    cases p.propEval v b <;> cases (p.nbhdImp p.box).box.propEval v b <;> rfl
  have h1 : p.box.nbhdImp ψ.box ∈ logicGrz := rm_normalOfAxioms (.taut ht)
  have h2 : ψ.box.nbhdImp p ∈ logicGrz := subset_normalOfAxioms _ rfl
  exact isClosed_logicGrz.imp_trans h1 h2

/-- Axiom $(4)$ ($\Box p \to \Box\Box p$) is derivable in $\mathrm{Grz}$. -/
theorem axFour_mem_logicGrz : ModalLogic.axFour 0 ∈ logicGrz := by
  let p : ModalFormula ℕ := .var 0
  let φ : ModalFormula ℕ := p.and (p.box.nbhdImp p.box.box)
  have hφp : (φ.nbhdImp p).IsTautology := by
    intro v b; simp only [φ, ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
    cases p.propEval v b <;> cases p.box.propEval v b <;>
      cases p.box.box.propEval v b <;> rfl
  have hBφp : φ.box.nbhdImp p.box ∈ logicGrz := rm_normalOfAxioms (.taut hφp)
  have ht1 : ((φ.box.nbhdImp p.box).nbhdImp
      ((φ.nbhdImp φ.box).nbhdImp (p.nbhdImp p.box))).IsTautology := by
    intro v b; simp only [φ, ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
    cases p.propEval v b <;> cases p.box.propEval v b <;>
      cases p.box.box.propEval v b <;> cases φ.box.propEval v b <;> rfl
  have hstep : (φ.nbhdImp φ.box).nbhdImp (p.nbhdImp p.box) ∈ logicGrz :=
    .mp (.taut ht1) hBφp
  have hBstep : (φ.nbhdImp φ.box).box.nbhdImp (p.box.nbhdImp p.box.box) ∈ logicGrz :=
    isClosed_logicGrz.imp_trans (rm_normalOfAxioms hstep)
      (axK_instance_mem_normalOfAxioms _ p p.box)
  have ht2 : (((φ.nbhdImp φ.box).box.nbhdImp (p.box.nbhdImp p.box.box)).nbhdImp
      (p.nbhdImp ((φ.nbhdImp φ.box).box.nbhdImp φ))).IsTautology := by
    intro v b; simp only [φ, ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
    cases p.propEval v b <;> cases p.box.propEval v b <;>
      cases p.box.box.propEval v b <;> cases (φ.nbhdImp φ.box).box.propEval v b <;> rfl
  have hpψ : p.box.nbhdImp ((φ.nbhdImp φ.box).box.nbhdImp φ).box ∈ logicGrz :=
    rm_normalOfAxioms (.mp (.taut ht2) hBstep)
  have hgrzφ : (((φ.nbhdImp φ.box).box.nbhdImp φ).box.nbhdImp φ) ∈ logicGrz := by
    have h0 : axGrz ∈ logicGrz := subset_normalOfAxioms _ rfl
    simpa [axGrz] using isClosed_logicGrz.subst (fun _ ↦ φ) h0
  have hpφ : p.box.nbhdImp φ ∈ logicGrz := isClosed_logicGrz.imp_trans hpψ hgrzφ
  have ht3 : ((p.box.nbhdImp φ).nbhdImp (ModalLogic.axFour 0)).IsTautology := by
    change ((p.box.nbhdImp φ).nbhdImp (p.box.nbhdImp p.box.box)).IsTautology
    intro v b
    simp only [φ, ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
    cases p.propEval v b <;> cases p.box.propEval v b <;>
      cases p.box.box.propEval v b <;> rfl
  exact .mp (.taut ht3) hpφ

/-- Axiom $(\mathbf{ad})$ ($\Diamond \top$) is derivable in $\mathrm{Grz}$. -/
theorem axD_mem_logicGrz : axD ∈ logicGrz := by
  have hTbot : (ModalFormula.bot : ModalFormula ℕ).box.nbhdImp .bot ∈ logicGrz :=
    isClosed_logicGrz.subst (fun _ ↦ .bot) axT_mem_logicGrz
  have hntop : (ModalFormula.top : ModalFormula ℕ).neg.iff .bot ∈ logicGrz :=
    isClosed_logicGrz.taut fun _ _ ↦ rfl
  have hboxeq : (ModalFormula.top : ModalFormula ℕ).neg.box.iff
      (ModalFormula.bot : ModalFormula ℕ).box ∈ logicGrz := isClosed_logicGrz.re hntop
  have hnbot : (ModalFormula.top : ModalFormula ℕ).neg.box.nbhdImp .bot ∈ logicGrz :=
    isClosed_logicGrz.imp_trans (isClosed_logicGrz.iff_mp hboxeq) hTbot
  have htdia : (((ModalFormula.top : ModalFormula ℕ).neg.box.nbhdImp .bot).nbhdImp
      axD).IsTautology := by
    intro v b
    simp only [axD, ModalFormula.propEval_nbhdImp, ModalFormula.propEval_box,
      ModalFormula.propEval_dia, ModalFormula.propEval_bot]
    cases b (ModalFormula.top : ModalFormula ℕ).neg <;> rfl
  exact .mp (.taut htdia) hnbot

/-- Weak Grzegorczyk axiom `axWGrz` is derivable in $\mathrm{Grz}$. -/
theorem axWGrz_mem_logicGrz : axWGrz ∈ logicGrz := by
  let p : ModalFormula ℕ := .var 0
  let ψ : ModalFormula ℕ := (p.nbhdImp p.box).box.nbhdImp p
  have ht : ((boxPlus ψ).nbhdImp ψ.box).IsTautology := by
    intro v b; simp only [boxPlus, ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
    cases ψ.propEval v b <;> cases ψ.box.propEval v b <;> rfl
  exact isClosed_logicGrz.imp_trans (.taut ht) (subset_normalOfAxioms _ rfl)

/-- $\mathrm{wGrz} \subseteq \mathrm{Grz}$. -/
theorem logicWGrz_subset_logicGrz : logicWGrz ⊆ logicGrz :=
  normalOfAxioms_subset isClosed_logicGrz .axK (fun h ↦ .rn h)
    (by rintro _ rfl; exact axWGrz_mem_logicGrz)

/-- $\mathrm{Grz} \subseteq \mathrm{Grz.3}$. -/
theorem logicGrz_subset_logicGrz3 : logicGrz ⊆ logicGrz3 :=
  normalOfAxioms_mono (Set.singleton_subset_iff.mpr (Or.inl rfl))

/-- $\mathrm{wGrz} \subseteq \mathrm{Grz.3}$. -/
theorem logicWGrz_subset_logicGrz3 : logicWGrz ⊆ logicGrz3 :=
  logicWGrz_subset_logicGrz.trans logicGrz_subset_logicGrz3

/-- Axiom $(4)$ ($\Box p \to \Box\Box p$) is derivable in $\mathrm{GL}$. -/
theorem axFour_mem_logicGL : ModalLogic.axFour 0 ∈ logicGL := by
  let p : ModalFormula ℕ := .var 0
  let φ : ModalFormula ℕ := boxPlus p
  have h1 : φ.box.nbhdImp p.box.box ∈ logicGL := by
    have ht : (φ.nbhdImp p.box).IsTautology := by
      intro v b; simp only [φ, boxPlus, ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
      cases p.propEval v b <;> cases p.box.propEval v b <;> rfl
    exact rm_normalOfAxioms (.taut ht)
  have h2 : φ.box.nbhdImp p.box ∈ logicGL := by
    have ht : (φ.nbhdImp p).IsTautology := by
      intro v b; simp only [φ, boxPlus, ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
      cases p.propEval v b <;> cases p.box.propEval v b <;> rfl
    exact rm_normalOfAxioms (.taut ht)
  have ht3 : ((φ.box.nbhdImp p.box).nbhdImp (p.nbhdImp (φ.box.nbhdImp φ))).IsTautology := by
    intro v b
    simp only [ModalFormula.propEval_nbhdImp]
    cases hφ : φ.box.propEval v b <;> cases hpb : p.box.propEval v b <;>
      cases hp : p.propEval v b <;> simp_all [φ, boxPlus]
  have h4 : p.box.nbhdImp (φ.box.nbhdImp φ).box ∈ logicGL :=
    rm_normalOfAxioms (.mp (.taut ht3) h2)
  have hlob : (φ.box.nbhdImp φ).box.nbhdImp φ.box ∈ logicGL := by
    have h0 : axLob ∈ logicGL := subset_normalOfAxioms _ rfl
    simpa [axLob] using isClosed_logicGL.subst (fun _ ↦ φ) h0
  exact isClosed_logicGL.imp_trans (isClosed_logicGL.imp_trans h4 hlob) h1

/-- Weak Grzegorczyk axiom `axWGrz` is derivable in $\mathrm{GL}$. -/
theorem axWGrz_mem_logicGL : axWGrz ∈ logicGL := by
  let p : ModalFormula ℕ := .var 0
  let ψ : ModalFormula ℕ := (p.nbhdImp p.box).box.nbhdImp p
  let θ : ModalFormula ℕ := ψ.box.nbhdImp p
  have h4ψ : ψ.box.nbhdImp ψ.box.box ∈ logicGL :=
    isClosed_logicGL.subst (fun _ ↦ ψ) axFour_mem_logicGL
  have hKθ := axK_instance_mem_normalOfAxioms ({axLob} : Set (ModalFormula ℕ)) ψ.box p
  have h4p : p.box.nbhdImp p.box.box ∈ logicGL := axFour_mem_logicGL
  have hRMp : p.box.box.nbhdImp (p.nbhdImp p.box).box ∈ logicGL := by
    have ht : (p.box.nbhdImp (p.nbhdImp p.box)).IsTautology := by
      intro v b; simp only [ModalFormula.propEval_nbhdImp]
      cases p.propEval v b <;> cases p.box.propEval v b <;> rfl
    exact rm_normalOfAxioms (.taut ht)
  have hstep : (ψ.and ψ.box).nbhdImp (θ.box.nbhdImp θ) ∈ logicGL := by
    have hA : θ.box.nbhdImp (ψ.box.box.nbhdImp p.box) ∈ logicGL := hKθ
    have hB : p.box.nbhdImp (p.nbhdImp p.box).box ∈ logicGL :=
      isClosed_logicGL.imp_trans h4p hRMp
    have ht : ((ψ.box.nbhdImp ψ.box.box).nbhdImp
        ((θ.box.nbhdImp (ψ.box.box.nbhdImp p.box)).nbhdImp
          ((p.box.nbhdImp (p.nbhdImp p.box).box).nbhdImp
            ((ψ.and ψ.box).nbhdImp (θ.box.nbhdImp θ))))).IsTautology := by
      intro v b
      simp only [θ, ψ, ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
      cases p.propEval v b <;> cases (p.nbhdImp p.box).box.propEval v b <;>
        cases ψ.box.propEval v b <;> cases ψ.box.box.propEval v b <;>
        cases p.box.propEval v b <;> cases θ.box.propEval v b <;> simp
    exact .mp (.mp (.mp (.taut ht) h4ψ) hA) hB
  have hbox : ψ.box.nbhdImp (ψ.and ψ.box).box ∈ logicGL := by
    have ht : ((ψ.box.nbhdImp ψ.box.box).nbhdImp
        (ψ.box.nbhdImp (ψ.box.and ψ.box.box))).IsTautology := by
      intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
      cases ψ.box.propEval v b <;> cases ψ.box.box.propEval v b <;> rfl
    exact isClosed_logicGL.imp_trans (.mp (.taut ht) h4ψ)
      (axC_instance_mem_normalOfAxioms _ ψ ψ.box)
  have hlob : (θ.box.nbhdImp θ).box.nbhdImp θ.box ∈ logicGL := by
    have h0 : axLob ∈ logicGL := subset_normalOfAxioms _ rfl
    simpa [axLob] using isClosed_logicGL.subst (fun _ ↦ θ) h0
  have hψθ : ψ.box.nbhdImp θ.box ∈ logicGL :=
    isClosed_logicGL.imp_trans (isClosed_logicGL.imp_trans hbox (rm_normalOfAxioms hstep)) hlob
  have hfin : ((ψ.box.nbhdImp θ.box).nbhdImp
      (((ψ.and ψ.box).nbhdImp (θ.box.nbhdImp θ)).nbhdImp axWGrz)).IsTautology := by
    intro v b
    simp only [axWGrz, boxPlus, θ, ψ, ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
    cases p.propEval v b <;> cases (p.nbhdImp p.box).box.propEval v b <;>
      cases ψ.box.propEval v b <;> cases θ.box.propEval v b <;> simp
  exact .mp (.mp (.taut hfin) hψθ) hstep

/-- $\mathrm{wGrz} \subseteq \mathrm{GL}$. -/
theorem logicWGrz_subset_logicGL : logicWGrz ⊆ logicGL :=
  normalOfAxioms_subset isClosed_logicGL .axK (fun h ↦ .rn h)
    (by rintro _ rfl; exact axWGrz_mem_logicGL)

/-- $\mathrm{GL} \subseteq \mathrm{GL.3}$. -/
theorem logicGL_subset_logicGL3 : logicGL ⊆ logicGL3 :=
  normalOfAxioms_mono (Set.singleton_subset_iff.mpr (Or.inl rfl))

/-- $\mathrm{wGrz} \subseteq \mathrm{GL.3}$. -/
theorem logicWGrz_subset_logicGL3 : logicWGrz ⊆ logicGL3 :=
  logicWGrz_subset_logicGL.trans logicGL_subset_logicGL3

/-- Axiom $(4)$ ($\Box p \to \Box\Box p$) is derivable in $\mathrm{wGrz}$. -/
theorem axFour_mem_logicWGrz : ModalLogic.axFour 0 ∈ logicWGrz := by
  let p : ModalFormula ℕ := .var 0
  let φ : ModalFormula ℕ := p.and (p.box.nbhdImp p.box.box)
  let ψ : ModalFormula ℕ := (φ.nbhdImp φ.box).box.nbhdImp φ
  have hφp : (φ.nbhdImp p).IsTautology := by
    intro v b; simp only [φ, ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
    cases p.propEval v b <;> cases p.box.propEval v b <;>
      cases p.box.box.propEval v b <;> rfl
  have hBφp : φ.box.nbhdImp p.box ∈ logicWGrz := rm_normalOfAxioms (.taut hφp)
  have ht1 : ((φ.box.nbhdImp p.box).nbhdImp
      ((φ.nbhdImp φ.box).nbhdImp (p.nbhdImp p.box))).IsTautology := by
    intro v b; simp only [φ, ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
    cases p.propEval v b <;> cases p.box.propEval v b <;>
      cases p.box.box.propEval v b <;> cases φ.box.propEval v b <;> rfl
  have hBstep : (φ.nbhdImp φ.box).box.nbhdImp (p.box.nbhdImp p.box.box) ∈ logicWGrz :=
    isClosed_logicWGrz.imp_trans (rm_normalOfAxioms (.mp (.taut ht1) hBφp))
      (axK_instance_mem_normalOfAxioms _ p p.box)
  have ht2 : (((φ.nbhdImp φ.box).box.nbhdImp (p.box.nbhdImp p.box.box)).nbhdImp
      (p.nbhdImp ψ)).IsTautology := by
    intro v b; simp only [ψ, φ, ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
    cases p.propEval v b <;> cases p.box.propEval v b <;>
      cases p.box.box.propEval v b <;> cases (φ.nbhdImp φ.box).box.propEval v b <;> rfl
  have hpψ : p.box.nbhdImp ψ.box ∈ logicWGrz :=
    rm_normalOfAxioms (.mp (.taut ht2) hBstep)
  have hwgrzφ : (boxPlus ψ).nbhdImp φ ∈ logicWGrz := by
    have h0 : axWGrz ∈ logicWGrz := subset_normalOfAxioms _ rfl
    simpa [axWGrz, boxPlus, ψ] using isClosed_logicWGrz.subst (fun _ ↦ φ) h0
  have ht3 : (((boxPlus ψ).nbhdImp φ).nbhdImp
      (ψ.box.nbhdImp ((φ.nbhdImp φ.box).box.or φ))).IsTautology := by
    intro v b
    simp only [boxPlus, ψ, ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and,
      ModalFormula.propEval_or]
    cases φ.propEval v b <;> cases (φ.nbhdImp φ.box).box.propEval v b <;>
      cases ψ.box.propEval v b <;> rfl
  have hdisj : p.box.nbhdImp ((φ.nbhdImp φ.box).box.or φ) ∈ logicWGrz :=
    isClosed_logicWGrz.imp_trans hpψ (.mp (.taut ht3) hwgrzφ)
  have ht4 : (((φ.nbhdImp φ.box).box.nbhdImp (p.box.nbhdImp p.box.box)).nbhdImp
      ((p.box.nbhdImp ((φ.nbhdImp φ.box).box.or φ)).nbhdImp
        (ModalLogic.axFour 0))).IsTautology := by
    change (((φ.nbhdImp φ.box).box.nbhdImp (p.box.nbhdImp p.box.box)).nbhdImp
      ((p.box.nbhdImp ((φ.nbhdImp φ.box).box.or φ)).nbhdImp
        (p.box.nbhdImp p.box.box))).IsTautology
    intro v b
    simp only [φ, ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and,
      ModalFormula.propEval_or]
    cases p.propEval v b <;> cases p.box.propEval v b <;>
      cases p.box.box.propEval v b <;> cases (φ.nbhdImp φ.box).box.propEval v b <;> rfl
  exact .mp (.mp (.taut ht4) hBstep) hdisj

/-- The non-normal logic $\mathrm{EMCN} = \mathrm{E} + \mathrm{M} + \mathrm{C} + \mathrm{N}$. -/
def logicEMCN : Set (ModalFormula ℕ) :=
  ModalLogic.ofAxioms {ModalLogic.axM 0 1, ModalLogic.axC 0 1, axN}

/-- Definitional expansion of `logicEMCN`. -/
lemma logicEMCN_def :
    logicEMCN = ModalLogic.ofAxioms {ModalLogic.axM 0 1, ModalLogic.axC 0 1, axN} := rfl

/-- `logicEMCN` is a closed classical modal logic. -/
theorem isClosed_logicEMCN : ModalLogic.IsClosed logicEMCN :=
  ModalLogic.isClosed_ofAxioms _

/-- $\mathrm{EMCN}$ coincides with the minimal normal modal logic $\mathrm{K}$. -/
theorem logicEMCN_eq_logicK : logicEMCN = logicK := by
  apply Set.Subset.antisymm
  · refine ModalLogic.ofAxioms_subset isClosed_logicK ?_
    rintro _ (rfl | rfl | rfl)
    · have ht1 : (((ModalFormula.var 0).and (.var 1)).nbhdImp (.var 0)).IsTautology := by
        intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
        cases (ModalFormula.var 0).propEval v b <;>
          cases (ModalFormula.var 1).propEval v b <;> rfl
      have ht2 : (((ModalFormula.var 0).and (.var 1)).nbhdImp (.var 1)).IsTautology := by
        intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
        cases (ModalFormula.var 0).propEval v b <;>
          cases (ModalFormula.var 1).propEval v b <;> rfl
      have hm1 := rm_normalOfAxioms (A := ∅) (.taut ht1)
      have hm2 := rm_normalOfAxioms (A := ∅) (.taut ht2)
      have ht3 : (((((ModalFormula.var 0).and (.var 1)).box.nbhdImp
          (ModalFormula.var 0).box)).nbhdImp
          (((((ModalFormula.var 0).and (.var 1)).box.nbhdImp
            (ModalFormula.var 1).box)).nbhdImp (ModalLogic.axM 0 1))).IsTautology := by
        change (((((ModalFormula.var 0).and (.var 1)).box.nbhdImp
          (ModalFormula.var 0).box)).nbhdImp
          (((((ModalFormula.var 0).and (.var 1)).box.nbhdImp
            (ModalFormula.var 1).box)).nbhdImp
            (((ModalFormula.var 0).and (.var 1)).box.nbhdImp
              ((ModalFormula.var 0).box.and (ModalFormula.var 1).box)))).IsTautology
        intro v b
        simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
        cases ((ModalFormula.var 0).and (.var 1)).box.propEval v b <;>
          cases (ModalFormula.var 0).box.propEval v b <;>
          cases (ModalFormula.var 1).box.propEval v b <;> rfl
      exact .mp (.mp (.taut ht3) hm1) hm2
    · let p : ModalFormula ℕ := .var 0
      let q : ModalFormula ℕ := .var 1
      have ht1 : (p.nbhdImp (q.nbhdImp (p.and q))).IsTautology := by
        intro v b; simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
        cases p.propEval v b <;> cases q.propEval v b <;> rfl
      have h1 : p.box.nbhdImp (q.nbhdImp (p.and q)).box ∈ logicK :=
        rm_normalOfAxioms (.taut ht1)
      have h2 := axK_instance_mem_normalOfAxioms (∅ : Set (ModalFormula ℕ)) q (p.and q)
      have h3 := isClosed_logicK.imp_trans h1 h2
      have ht2 : ((p.box.nbhdImp (q.box.nbhdImp (p.and q).box)).nbhdImp
          (ModalLogic.axC 0 1)).IsTautology := by
        change ((p.box.nbhdImp (q.box.nbhdImp (p.and q).box)).nbhdImp
          ((p.box.and q.box).nbhdImp (p.and q).box)).IsTautology
        intro v b
        simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
        cases p.box.propEval v b <;> cases q.box.propEval v b <;>
          cases (p.and q).box.propEval v b <;> rfl
      exact .mp (.taut ht2) h3
    · exact .rn (.taut fun _ _ ↦ rfl)
  · have hEM : ModalLogic.logicEM ⊆ logicEMCN := ModalLogic.ofAxioms_subset isClosed_logicEMCN
      (by rintro _ rfl; exact ModalLogic.subset_ofAxioms _ (Or.inl rfl))
    have hEC : ModalLogic.logicEC ⊆ logicEMCN := ModalLogic.ofAxioms_subset isClosed_logicEMCN
      (by rintro _ rfl; exact ModalLogic.subset_ofAxioms _ (Or.inr (Or.inl rfl)))
    have hK : ModalLogic.axK 0 1 ∈ logicEMCN := by
      let p : ModalFormula ℕ := .var 0
      let q : ModalFormula ℕ := .var 1
      have hC := ModalLogic.axC_instance_mem isClosed_logicEMCN hEC (p.nbhdImp q) p
      have hMP_taut : ((p.nbhdImp q).and p).nbhdImp q ∈ logicEMCN :=
        isClosed_logicEMCN.taut fun v b ↦ by
          simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
          cases p.propEval v b <;> cases q.propEval v b <;> rfl
      have hM := isClosed_logicEMCN.rm_of_logicEM_subset hEM hMP_taut
      have hcomb := isClosed_logicEMCN.imp_trans hC hM
      have hcurry : ((((p.nbhdImp q).box.and p.box).nbhdImp q.box).nbhdImp
          (ModalLogic.axK 0 1)).IsTautology := by
        change ((((p.nbhdImp q).box.and p.box).nbhdImp q.box).nbhdImp
          ((p.nbhdImp q).box.nbhdImp (p.box.nbhdImp q.box))).IsTautology
        intro v b
        simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_and]
        cases (p.nbhdImp q).box.propEval v b <;> cases p.box.propEval v b <;>
          cases q.box.propEval v b <;> rfl
      exact isClosed_logicEMCN.mp (isClosed_logicEMCN.taut hcurry) hcomb
    have hRN : ∀ {φ : ModalFormula ℕ}, φ ∈ logicEMCN → φ.box ∈ logicEMCN := by
      intro φ hφ
      have htop : (ModalFormula.top : ModalFormula ℕ).nbhdImp φ ∈ logicEMCN :=
        isClosed_logicEMCN.mp (isClosed_logicEMCN.taut fun v b ↦ by
          simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_top]
          cases φ.propEval v b <;> rfl) hφ
      have hbox := isClosed_logicEMCN.rm_of_logicEM_subset hEM htop
      exact isClosed_logicEMCN.mp hbox (ModalLogic.subset_ofAxioms _ (Or.inr (Or.inr rfl)))
    exact normalOfAxioms_subset isClosed_logicEMCN hK hRN (Set.empty_subset _)

/-- Soundness of `logicK` with respect to every relational Kripke frame `(W, R)`. -/
theorem validOnFrame_of_mem_logicK {W : Type*} (R : SetRel W W) {φ : ModalFormula ℕ}
    (hφ : φ ∈ logicK) : φ.ValidOnFrame R := by
  induction hφ with
  | ax h => exact False.elim h
  | taut h =>
    intro V w
    have hv := (h.nbhdValidOnFrame (NeighborhoodFrame.ofSetRel R)) V w
    rwa [ModalFormula.nbhdSatisfies_iff, ModalFormula.nbhdTruthSet_ofSetRel] at hv
  | axK => exact ModalFormula.validOnFrame_box_imp_dist R (.var 0) (.var 1)
  | mp _ _ ih1 ih2 => exact ModalFormula.ValidOnFrame.mp ih1 ih2
  | subst σ _ ih =>
    intro V w
    rw [ModalFormula.satisfies_iff, ← ModalFormula.nbhdTruthSet_ofSetRel,
      ModalFormula.nbhdTruthSet_subst]
    have := ih (fun k ↦ (σ k).nbhdTruthSet (NeighborhoodFrame.ofSetRel R) V) w
    rwa [ModalFormula.satisfies_iff, ← ModalFormula.nbhdTruthSet_ofSetRel] at this
  | rn _ ih => exact ih.box

/-! ### The 16 Non-Normal Modal Logics -/

/-- Specification of a non-normal modal logic determined by choosing any subset of
$\{\mathbf{am}, \mathbf{an}, \mathbf{a4}, \mathbf{ad}\}$ over $\mathrm{E}$. -/
@[ext]
structure LogicSpec where
  /-- Inclusion of monotonicity $(\mathbf{am})$ / $(\mathrm{M})$. -/
  hasM : Bool
  /-- Inclusion of verum necessitation $(\mathbf{an}) = \Box \top$. -/
  hasN : Bool
  /-- Inclusion of transitivity $(\mathbf{a4}) = \Box p \to \Box\Box p$. -/
  has4 : Bool
  /-- Inclusion of seriality $(\mathbf{ad}) = \Diamond \top$. -/
  hasD : Bool
  deriving DecidableEq

/-- The set of modal axioms selected by a `LogicSpec`. -/
def LogicSpec.axioms (spec : LogicSpec) : Set (ModalFormula ℕ) :=
  {φ | (spec.hasM = true ∧ φ = ModalLogic.axM 0 1) ∨
       (spec.hasN = true ∧ φ = axN) ∨
       (spec.has4 = true ∧ φ = ModalLogic.axFour 0) ∨
       (spec.hasD = true ∧ φ = axD)}

/-- Definitional expansion of `LogicSpec.axioms`. -/
lemma LogicSpec.axioms_def (spec : LogicSpec) :
    spec.axioms = {φ | (spec.hasM = true ∧ φ = ModalLogic.axM 0 1) ∨
      (spec.hasN = true ∧ φ = axN) ∨ (spec.has4 = true ∧ φ = ModalLogic.axFour 0) ∨
      (spec.hasD = true ∧ φ = axD)} := rfl

/-- The classical non-normal modal logic generated by `spec.axioms`. -/
def nonNormalLogic (spec : LogicSpec) : Set (ModalFormula ℕ) :=
  ModalLogic.ofAxioms spec.axioms

/-- Definitional expansion of `nonNormalLogic`. -/
lemma nonNormalLogic_def (spec : LogicSpec) :
    nonNormalLogic spec = ModalLogic.ofAxioms spec.axioms := rfl

/-- Named non-normal logic $\mathrm{EN} = \mathrm{E} + \mathbf{an}$. -/
def logicEN : Set (ModalFormula ℕ) := nonNormalLogic ⟨false, true, false, false⟩
/-- Named non-normal logic $\mathrm{EMN} = \mathrm{E} + \mathbf{am} + \mathbf{an}$. -/
def logicEMN : Set (ModalFormula ℕ) := nonNormalLogic ⟨true, true, false, false⟩
/-- Named non-normal logic $\mathrm{EM4} = \mathrm{E} + \mathbf{am} + \mathbf{a4}$. -/
def logicEM4 : Set (ModalFormula ℕ) := nonNormalLogic ⟨true, false, true, false⟩
/-- Named non-normal logic $\mathrm{EN4} = \mathrm{E} + \mathbf{an} + \mathbf{a4}$. -/
def logicEN4 : Set (ModalFormula ℕ) := nonNormalLogic ⟨false, true, true, false⟩
/-- Named non-normal logic $\mathrm{EMN4} = \mathrm{E} + \mathbf{am} + \mathbf{an} + \mathbf{a4}$.
-/
def logicEMN4 : Set (ModalFormula ℕ) := nonNormalLogic ⟨true, true, true, false⟩
/-- Named non-normal logic $\mathrm{ED} = \mathrm{E} + \mathbf{ad}$. -/
def logicED : Set (ModalFormula ℕ) := nonNormalLogic ⟨false, false, false, true⟩
/-- Named non-normal logic $\mathrm{EMD} = \mathrm{E} + \mathbf{am} + \mathbf{ad}$. -/
def logicEMD : Set (ModalFormula ℕ) := nonNormalLogic ⟨true, false, false, true⟩
/-- Named non-normal logic $\mathrm{END} = \mathrm{E} + \mathbf{an} + \mathbf{ad}$. -/
def logicEND : Set (ModalFormula ℕ) := nonNormalLogic ⟨false, true, false, true⟩
/-- Named non-normal logic $\mathrm{EMND} = \mathrm{E} + \mathbf{am} + \mathbf{an} + \mathbf{ad}$.
-/
def logicEMND : Set (ModalFormula ℕ) := nonNormalLogic ⟨true, true, false, true⟩
/-- Named non-normal logic $\mathrm{E4D} = \mathrm{E} + \mathbf{a4} + \mathbf{ad}$. -/
def logicE4D : Set (ModalFormula ℕ) := nonNormalLogic ⟨false, false, true, true⟩
/-- Named non-normal logic $\mathrm{EM4D} = \mathrm{E} + \mathbf{am} + \mathbf{a4} + \mathbf{ad}$.
-/
def logicEM4D : Set (ModalFormula ℕ) := nonNormalLogic ⟨true, false, true, true⟩
/-- Named non-normal logic $\mathrm{EN4D} = \mathrm{E} + \mathbf{an} + \mathbf{a4} + \mathbf{ad}$.
-/
def logicEN4D : Set (ModalFormula ℕ) := nonNormalLogic ⟨false, true, true, true⟩
/-- Named non-normal logic $\mathrm{EMN4D} = \mathrm{E} + \mathbf{am} + \mathbf{an} + \mathbf{a4} +
\mathbf{ad}$. -/
def logicEMN4D : Set (ModalFormula ℕ) := nonNormalLogic ⟨true, true, true, true⟩

/-- `nonNormalLogic ⟨false, false, false, false⟩` equals `ModalLogic.logicE ℕ`. -/
theorem nonNormalLogic_eq_logicE :
    nonNormalLogic ⟨false, false, false, false⟩ = ModalLogic.logicE ℕ := by
  apply Set.Subset.antisymm
  · refine ModalLogic.ofAxioms_subset (ModalLogic.isClosed_logicE ℕ) ?_
    rintro _ (⟨hM, _⟩ | ⟨hN, _⟩ | ⟨h4, _⟩ | ⟨hD, _⟩) <;> simp at *
  · exact ModalLogic.ofAxioms_subset (ModalLogic.isClosed_ofAxioms _) (Set.empty_subset _)

/-- `nonNormalLogic ⟨true, false, false, false⟩` equals `ModalLogic.logicEM`. -/
theorem nonNormalLogic_eq_logicEM :
    nonNormalLogic ⟨true, false, false, false⟩ = ModalLogic.logicEM := by
  apply Set.Subset.antisymm
  · refine ModalLogic.ofAxioms_subset ModalLogic.isClosed_logicEM ?_
    rintro _ (⟨-, rfl⟩ | ⟨hN, _⟩ | ⟨h4, _⟩ | ⟨hD, _⟩)
    · exact ModalLogic.axM_instance_mem ModalLogic.isClosed_logicEM Set.Subset.rfl
        (.var 0) (.var 1)
    · simp at hN
    · simp at h4
    · simp at hD
  · refine ModalLogic.ofAxioms_subset (ModalLogic.isClosed_ofAxioms _) ?_
    rintro _ rfl
    exact ModalLogic.subset_ofAxioms _ (Or.inl ⟨rfl, rfl⟩)

/-- `nonNormalLogic ⟨false, false, true, false⟩` equals `ModalLogic.logicE4`. -/
theorem nonNormalLogic_eq_logicE4 :
    nonNormalLogic ⟨false, false, true, false⟩ = ModalLogic.logicE4 := by
  have h : (⟨false, false, true, false⟩ : LogicSpec).axioms = {ModalLogic.axFour 0} := by
    ext φ; simp [LogicSpec.axioms]
  rw [nonNormalLogic_def, h, ModalLogic.logicE4_def]

/-- `logicEN` equals `ModalLogic.ofAxioms {axN}`. -/
theorem logicEN_eq_ofAxioms : logicEN = ModalLogic.ofAxioms {axN} := by
  have h : (⟨false, true, false, false⟩ : LogicSpec).axioms = {axN} := by
    ext φ; simp [LogicSpec.axioms]
  rw [logicEN, nonNormalLogic_def, h]

/-- `logicEMN` equals `ModalLogic.ofAxioms {ModalLogic.axM 0 1, axN}`. -/
theorem logicEMN_eq_ofAxioms : logicEMN = ModalLogic.ofAxioms {ModalLogic.axM 0 1, axN} := by
  have h : (⟨true, true, false, false⟩ : LogicSpec).axioms = {ModalLogic.axM 0 1, axN} := by
    ext φ; simp [LogicSpec.axioms]
  rw [logicEMN, nonNormalLogic_def, h]

/-- `logicEM4` equals `ModalLogic.ofAxioms {ModalLogic.axM 0 1, ModalLogic.axFour 0}`. -/
theorem logicEM4_eq_ofAxioms :
    logicEM4 = ModalLogic.ofAxioms {ModalLogic.axM 0 1, ModalLogic.axFour 0} := by
  have h : (⟨true, false, true, false⟩ : LogicSpec).axioms =
      {ModalLogic.axM 0 1, ModalLogic.axFour 0} := by
    ext φ; simp [LogicSpec.axioms]
  rw [logicEM4, nonNormalLogic_def, h]

/-- `logicEN4` equals `ModalLogic.ofAxioms {axN, ModalLogic.axFour 0}`. -/
theorem logicEN4_eq_ofAxioms : logicEN4 = ModalLogic.ofAxioms {axN, ModalLogic.axFour 0} := by
  have h : (⟨false, true, true, false⟩ : LogicSpec).axioms = {axN, ModalLogic.axFour 0} := by
    ext φ; simp [LogicSpec.axioms]
  rw [logicEN4, nonNormalLogic_def, h]

/-- `logicEMN4` equals `ModalLogic.ofAxioms {ModalLogic.axM 0 1, axN, ModalLogic.axFour 0}`. -/
theorem logicEMN4_eq_ofAxioms :
    logicEMN4 = ModalLogic.ofAxioms {ModalLogic.axM 0 1, axN, ModalLogic.axFour 0} := by
  have h : (⟨true, true, true, false⟩ : LogicSpec).axioms =
      {ModalLogic.axM 0 1, axN, ModalLogic.axFour 0} := by
    ext φ; simp [LogicSpec.axioms]
  rw [logicEMN4, nonNormalLogic_def, h]

/-- `logicED` equals `ModalLogic.ofAxioms {axD}`. -/
theorem logicED_eq_ofAxioms : logicED = ModalLogic.ofAxioms {axD} := by
  have h : (⟨false, false, false, true⟩ : LogicSpec).axioms = {axD} := by
    ext φ; simp [LogicSpec.axioms]
  rw [logicED, nonNormalLogic_def, h]

/-- `logicEMD` equals `ModalLogic.ofAxioms {ModalLogic.axM 0 1, axD}`. -/
theorem logicEMD_eq_ofAxioms : logicEMD = ModalLogic.ofAxioms {ModalLogic.axM 0 1, axD} := by
  have h : (⟨true, false, false, true⟩ : LogicSpec).axioms = {ModalLogic.axM 0 1, axD} := by
    ext φ; simp [LogicSpec.axioms]
  rw [logicEMD, nonNormalLogic_def, h]

/-- `logicEND` equals `ModalLogic.ofAxioms {axN, axD}`. -/
theorem logicEND_eq_ofAxioms : logicEND = ModalLogic.ofAxioms {axN, axD} := by
  have h : (⟨false, true, false, true⟩ : LogicSpec).axioms = {axN, axD} := by
    ext φ; simp [LogicSpec.axioms]
  rw [logicEND, nonNormalLogic_def, h]

/-- `logicEMND` equals `ModalLogic.ofAxioms {ModalLogic.axM 0 1, axN, axD}`. -/
theorem logicEMND_eq_ofAxioms :
    logicEMND = ModalLogic.ofAxioms {ModalLogic.axM 0 1, axN, axD} := by
  have h : (⟨true, true, false, true⟩ : LogicSpec).axioms = {ModalLogic.axM 0 1, axN, axD} := by
    ext φ; simp [LogicSpec.axioms]
  rw [logicEMND, nonNormalLogic_def, h]

/-- `logicE4D` equals `ModalLogic.ofAxioms {ModalLogic.axFour 0, axD}`. -/
theorem logicE4D_eq_ofAxioms :
    logicE4D = ModalLogic.ofAxioms {ModalLogic.axFour 0, axD} := by
  have h : (⟨false, false, true, true⟩ : LogicSpec).axioms = {ModalLogic.axFour 0, axD} := by
    ext φ; simp [LogicSpec.axioms]
  rw [logicE4D, nonNormalLogic_def, h]

/-- `logicEM4D` equals `ModalLogic.ofAxioms {ModalLogic.axM 0 1, ModalLogic.axFour 0, axD}`. -/
theorem logicEM4D_eq_ofAxioms :
    logicEM4D = ModalLogic.ofAxioms {ModalLogic.axM 0 1, ModalLogic.axFour 0, axD} := by
  have h : (⟨true, false, true, true⟩ : LogicSpec).axioms =
      {ModalLogic.axM 0 1, ModalLogic.axFour 0, axD} := by
    ext φ; simp [LogicSpec.axioms]
  rw [logicEM4D, nonNormalLogic_def, h]

/-- `logicEN4D` equals `ModalLogic.ofAxioms {axN, ModalLogic.axFour 0, axD}`. -/
theorem logicEN4D_eq_ofAxioms :
    logicEN4D = ModalLogic.ofAxioms {axN, ModalLogic.axFour 0, axD} := by
  have h : (⟨false, true, true, true⟩ : LogicSpec).axioms =
      {axN, ModalLogic.axFour 0, axD} := by
    ext φ; simp [LogicSpec.axioms]
  rw [logicEN4D, nonNormalLogic_def, h]

/-- `logicEMN4D` equals
`ModalLogic.ofAxioms {ModalLogic.axM 0 1, axN, ModalLogic.axFour 0, axD}`. -/
theorem logicEMN4D_eq_ofAxioms :
    logicEMN4D = ModalLogic.ofAxioms {ModalLogic.axM 0 1, axN, ModalLogic.axFour 0, axD} := by
  have h : (⟨true, true, true, true⟩ : LogicSpec).axioms =
      {ModalLogic.axM 0 1, axN, ModalLogic.axFour 0, axD} := by
    ext φ; simp [LogicSpec.axioms]
  rw [logicEMN4D, nonNormalLogic_def, h]

/-- Every `nonNormalLogic spec` is a classical modal logic (`ModalLogic.IsClosed`). -/
theorem isClosed_nonNormalLogic (spec : LogicSpec) :
    ModalLogic.IsClosed (nonNormalLogic spec) := ModalLogic.isClosed_ofAxioms _

/-- Every `nonNormalLogic spec` satisfies `IsModalLogic`. -/
theorem isModalLogic_nonNormalLogic (spec : LogicSpec) : IsModalLogic (nonNormalLogic spec) :=
  ModalLogic.IsClosed.isModalLogic (isClosed_nonNormalLogic spec)

/-- Every `nonNormalLogic spec` contains classical propositional logic `logicCl`. -/
theorem logicCl_subset_nonNormalLogic (spec : LogicSpec) : logicCl ⊆ nonNormalLogic spec :=
  fun _ h ↦ (isClosed_nonNormalLogic spec).taut h

/-- Every one of the 16 non-normal modal logics is contained in $\mathrm{Grz}$. -/
theorem nonNormalLogic_subset_logicGrz (spec : LogicSpec) : nonNormalLogic spec ⊆ logicGrz := by
  refine ModalLogic.ofAxioms_subset isClosed_logicGrz ?_
  rintro φ (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩)
  · exact logicK_subset_normalOfAxioms _
      (logicEMCN_eq_logicK ▸ ModalLogic.subset_ofAxioms _ (Or.inl rfl))
  · exact logicK_subset_normalOfAxioms _
      (logicEMCN_eq_logicK ▸ ModalLogic.subset_ofAxioms _ (Or.inr (Or.inr rfl)))
  · exact axFour_mem_logicGrz
  · exact axD_mem_logicGrz

/-- Every one of the 16 non-normal modal logics is contained in $\mathrm{Grz.3}$. -/
theorem nonNormalLogic_subset_logicGrz3 (spec : LogicSpec) : nonNormalLogic spec ⊆ logicGrz3 :=
  (nonNormalLogic_subset_logicGrz spec).trans logicGrz_subset_logicGrz3

/-- Any of the 8 non-normal modal logics without $(\mathbf{ad})$ is contained in $\mathrm{wGrz}$. -/
theorem nonNormalLogic_subset_logicWGrz (spec : LogicSpec) (hD : spec.hasD = false) :
    nonNormalLogic spec ⊆ logicWGrz := by
  refine ModalLogic.ofAxioms_subset isClosed_logicWGrz ?_
  rintro φ (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hD', rfl⟩)
  · exact logicK_subset_normalOfAxioms _
      (logicEMCN_eq_logicK ▸ ModalLogic.subset_ofAxioms _ (Or.inl rfl))
  · exact logicK_subset_normalOfAxioms _
      (logicEMCN_eq_logicK ▸ ModalLogic.subset_ofAxioms _ (Or.inr (Or.inr rfl)))
  · exact axFour_mem_logicWGrz
  · exact False.elim (by simp [hD] at hD')

/-- Any of the 8 non-normal modal logics without $(\mathbf{ad})$ is contained in $\mathrm{GL}$. -/
theorem nonNormalLogic_subset_logicGL (spec : LogicSpec) (hD : spec.hasD = false) :
    nonNormalLogic spec ⊆ logicGL :=
  (nonNormalLogic_subset_logicWGrz spec hD).trans logicWGrz_subset_logicGL

/-- Any of the 8 non-normal modal logics without $(\mathbf{ad})$ is contained in $\mathrm{GL.3}$.
-/
theorem nonNormalLogic_subset_logicGL3 (spec : LogicSpec) (hD : spec.hasD = false) :
    nonNormalLogic spec ⊆ logicGL3 :=
  (nonNormalLogic_subset_logicWGrz spec hD).trans logicWGrz_subset_logicGL3

/-- Any non-normal logic without $(\mathbf{a4})$ and $(\mathbf{ad})$ (namely $\mathrm{E},
\mathrm{EM}, \mathrm{EN}, \mathrm{EMN}$) is contained in $\mathrm{K}$. -/
theorem nonNormalLogic_subset_logicK (spec : LogicSpec) (h4 : spec.has4 = false)
    (hD : spec.hasD = false) : nonNormalLogic spec ⊆ logicK := by
  refine ModalLogic.ofAxioms_subset isClosed_logicK ?_
  rintro φ (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h4', rfl⟩ | ⟨hD', rfl⟩)
  · exact logicEMCN_eq_logicK ▸ ModalLogic.subset_ofAxioms _ (Or.inl rfl)
  · exact logicEMCN_eq_logicK ▸ ModalLogic.subset_ofAxioms _ (Or.inr (Or.inr rfl))
  · exact False.elim (by simp [h4] at h4')
  · exact False.elim (by simp [hD] at hD')

/-! ### Variable-Restricted Fragments, Satisfiability, and Non-Local-Tabularity -/

/-- Predicate asserting that every propositional variable occurring in `φ : ModalFormula ℕ` has
index strictly less than `k`. -/
def usesVarsLt (k : ℕ) : ModalFormula ℕ → Prop
  | .var n => n < k
  | .top => True
  | .bot => True
  | .and φ ψ => usesVarsLt k φ ∧ usesVarsLt k ψ
  | .or φ ψ => usesVarsLt k φ ∧ usesVarsLt k ψ
  | .neg φ => usesVarsLt k φ
  | .box φ => usesVarsLt k φ
  | .dia φ => usesVarsLt k φ

/-- Definitional match expansion of `usesVarsLt`. -/
lemma usesVarsLt_def (k : ℕ) (φ : ModalFormula ℕ) :
    usesVarsLt k φ = match φ with
      | .var n => n < k | .top => True | .bot => True
      | .and ψ χ => usesVarsLt k ψ ∧ usesVarsLt k χ
      | .or ψ χ => usesVarsLt k ψ ∧ usesVarsLt k χ
      | .neg ψ => usesVarsLt k ψ | .box ψ => usesVarsLt k ψ | .dia ψ => usesVarsLt k ψ := by
  cases φ <;> rfl

/-- Variable clause for `usesVarsLt`. -/
@[simp] theorem usesVarsLt_var (k n : ℕ) : usesVarsLt k (.var n) ↔ n < k := Iff.rfl
/-- Verum clause for `usesVarsLt`. -/
@[simp] theorem usesVarsLt_top (k : ℕ) : usesVarsLt k .top := trivial
/-- Falsum clause for `usesVarsLt`. -/
@[simp] theorem usesVarsLt_bot (k : ℕ) : usesVarsLt k .bot := trivial
/-- Conjunction clause for `usesVarsLt`. -/
@[simp] theorem usesVarsLt_and (k : ℕ) (φ ψ : ModalFormula ℕ) :
    usesVarsLt k (φ.and ψ) ↔ usesVarsLt k φ ∧ usesVarsLt k ψ := Iff.rfl
/-- Disjunction clause for `usesVarsLt`. -/
@[simp] theorem usesVarsLt_or (k : ℕ) (φ ψ : ModalFormula ℕ) :
    usesVarsLt k (φ.or ψ) ↔ usesVarsLt k φ ∧ usesVarsLt k ψ := Iff.rfl
/-- Negation clause for `usesVarsLt`. -/
@[simp] theorem usesVarsLt_neg (k : ℕ) (φ : ModalFormula ℕ) :
    usesVarsLt k φ.neg ↔ usesVarsLt k φ := Iff.rfl
/-- Box clause for `usesVarsLt`. -/
@[simp] theorem usesVarsLt_box (k : ℕ) (φ : ModalFormula ℕ) :
    usesVarsLt k φ.box ↔ usesVarsLt k φ := Iff.rfl
/-- Diamond clause for `usesVarsLt`. -/
@[simp] theorem usesVarsLt_dia (k : ℕ) (φ : ModalFormula ℕ) :
    usesVarsLt k φ.dia ↔ usesVarsLt k φ := Iff.rfl
/-- Implication clause for `usesVarsLt`. -/
@[simp] theorem usesVarsLt_nbhdImp (k : ℕ) (φ ψ : ModalFormula ℕ) :
    usesVarsLt k (φ.nbhdImp ψ) ↔ usesVarsLt k φ ∧ usesVarsLt k ψ := Iff.rfl
/-- Biconditional clause for `usesVarsLt`. -/
@[simp] theorem usesVarsLt_iff (k : ℕ) (φ ψ : ModalFormula ℕ) :
    usesVarsLt k (φ.iff ψ) ↔
      (usesVarsLt k φ ∧ usesVarsLt k ψ) ∧ (usesVarsLt k ψ ∧ usesVarsLt k φ) := Iff.rfl

/-- Using no variables strictly below `0` coincides with being variable-free. -/
theorem usesVarsLt_zero_iff_isVarFree (φ : ModalFormula ℕ) :
    usesVarsLt 0 φ ↔ φ.IsVarFree := by
  induction φ <;> simp [*]

/-- Monotonicity of `usesVarsLt` in the variable bound `k`. -/
theorem usesVarsLt_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {φ : ModalFormula ℕ}
    (h : usesVarsLt k₁ φ) : usesVarsLt k₂ φ := by
  induction φ with
  | var n => exact Nat.lt_of_lt_of_le h hk
  | top | bot => trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | neg _ ih | box _ ih | dia _ ih => exact ih h

/-- A formula `φ` is *$L$-satisfiable* (`IsSatisfiableIn L φ`) if `¬ φ ∉ L`. -/
def IsSatisfiableIn (L : Set (ModalFormula ℕ)) (φ : ModalFormula ℕ) : Prop := φ.neg ∉ L

/-- Definitional expansion of `IsSatisfiableIn`. -/
lemma isSatisfiableIn_def (L : Set (ModalFormula ℕ)) (φ : ModalFormula ℕ) :
    IsSatisfiableIn L φ = (φ.neg ∉ L) := rfl

/-- Unfolding characterization of `IsSatisfiableIn`. -/
@[simp, grind =] theorem isSatisfiableIn_iff {L : Set (ModalFormula ℕ)} {φ : ModalFormula ℕ} :
    IsSatisfiableIn L φ ↔ φ.neg ∉ L := Iff.rfl

/-- The `k`-variable theorem fragment of `L`: formulas using only variables `< k` that lie in
`L`. -/
def fragmentLogic (L : Set (ModalFormula ℕ)) (k : ℕ) : Set (ModalFormula ℕ) :=
  {φ | usesVarsLt k φ ∧ φ ∈ L}

/-- Definitional expansion of `fragmentLogic`. -/
lemma fragmentLogic_def (L : Set (ModalFormula ℕ)) (k : ℕ) :
    fragmentLogic L k = {φ | usesVarsLt k φ ∧ φ ∈ L} := rfl

/-- Membership characterization for `fragmentLogic`. -/
@[simp, grind =] theorem mem_fragmentLogic_iff {L : Set (ModalFormula ℕ)} {k : ℕ}
    {φ : ModalFormula ℕ} : φ ∈ fragmentLogic L k ↔ usesVarsLt k φ ∧ φ ∈ L := Iff.rfl

/-- The `k`-variable satisfiability fragment of `L`: formulas using only variables `< k` that
are $L$-satisfiable. -/
def fragmentSat (L : Set (ModalFormula ℕ)) (k : ℕ) : Set (ModalFormula ℕ) :=
  {φ | usesVarsLt k φ ∧ IsSatisfiableIn L φ}

/-- Definitional expansion of `fragmentSat`. -/
lemma fragmentSat_def (L : Set (ModalFormula ℕ)) (k : ℕ) :
    fragmentSat L k = {φ | usesVarsLt k φ ∧ IsSatisfiableIn L φ} := rfl

/-- Membership characterization for `fragmentSat`. -/
@[simp, grind =] theorem mem_fragmentSat_iff {L : Set (ModalFormula ℕ)} {k : ℕ}
    {φ : ModalFormula ℕ} :
    φ ∈ fragmentSat L k ↔ usesVarsLt k φ ∧ IsSatisfiableIn L φ := Iff.rfl

/-- Non-local-tabularity of every logic `L ⊆ logicK` (in particular $\mathrm{E}, \mathrm{EM},
\mathrm{EN}, \mathrm{EMN}$): the variable-free formulas $\Box^k \bot$ ($k \in \mathbb{N}$) are
pairwise non-equivalent in `L`, witnessed on the Kripke frame $(\mathbb{N}, >)$. -/
theorem pairwise_not_equiv_box_iter_bot {L : Set (ModalFormula ℕ)} (hLK : L ⊆ logicK)
    {j k : ℕ} (hjk : j < k) :
    ((ModalFormula.box^[j] .bot).iff (ModalFormula.box^[k] .bot)) ∉ L := by
  let R : SetRel ℕ ℕ := {p : ℕ × ℕ | p.2 < p.1}
  have hsat : ∀ (m : ℕ) (n : ℕ),
      (ModalFormula.box^[m] (.bot : ModalFormula ℕ)).Satisfies R (fun _ ↦ ∅) n ↔ n < m := by
    intro m
    induction m with
    | zero => intro n; simp
    | succ m ih =>
      intro n
      rw [Function.iterate_succ_apply', ModalFormula.satisfies_box]
      simp only [R, Set.mem_ofPred_eq, ih]
      constructor
      · intro h
        by_contra hnot
        have hm_lt : m < n := Nat.lt_of_not_ge (fun hle ↦ hnot (Nat.lt_succ_of_le hle))
        exact Nat.lt_irrefl m (h m hm_lt)
      · intro hn m' hm'
        exact Nat.lt_of_lt_of_le hm' (Nat.lt_succ_iff.mp hn)
  intro hmem
  have hval := validOnFrame_of_mem_logicK R (hLK hmem) (fun _ ↦ ∅) j
  rw [ModalFormula.iff_def, ModalFormula.satisfies_and] at hval
  have h1 : (ModalFormula.box^[j] (.bot : ModalFormula ℕ)).Satisfies R (fun _ ↦ ∅) j := by
    have hnb : ((ModalFormula.box^[k] (.bot : ModalFormula ℕ)).nbhdImp
        (ModalFormula.box^[j] .bot)).Satisfies R (fun _ ↦ ∅) j := hval.2
    rw [ModalFormula.nbhdImp_def, ModalFormula.satisfies_or, ModalFormula.satisfies_neg] at hnb
    exact hnb.elim (fun hn ↦ False.elim (hn ((hsat k j).mpr hjk))) id
  exact Nat.lt_irrefl j ((hsat j j).mp h1)

end Papers.arxiv_2507_09136
