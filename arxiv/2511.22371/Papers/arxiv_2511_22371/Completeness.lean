module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Khaitovich and Aybüke Özgün,
   "Hyperintensional Intention", arXiv:2511.22371 (v1), https://arxiv.org/abs/2511.22371
   (EPTCS 437, 2025, pp. 48–64, doi:10.4204/EPTCS.437.8). Original paper copyright (c) 2025
   Khaitovich & Özgün, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_22371.ClosurePrinciples
public import Papers.arxiv_2511_22371.Lindenbaum

/-!
# Hyperintensional Intention: Canonical Model, Truth Lemma, and Strong Completeness

Formalizes Section 4.2 Theorem 2 (`\label{thm:comp}`) and Appendix B (`\label{app:1}`,
Lemmas 6–13 and `\label{thm:soundness_and_completeness}`) of Daniil Khaitovich and Aybüke Özgün,
*"Hyperintensional Intention"* (`arXiv:2511.22371v1`, EPTCS 437, 2025, pp. 48–64), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
box-projection sets `necBoxSet` and `intendBoxSet`, canonical relations `canonicalNecRel` and
`canonicalIntRel`, Lemmas 6–8 (`canonicalIntRel_subset_canonicalNecRel`,
`conjList_mem_intendBoxSet_of_forall`, `isLogConsistent_intendBoxSet`), the canonical model on
`CanonicalWorld` and `CanonicalProblem` (Lemma 9, Corollary 1, Lemma 10), Existence and Truth
Lemmas (Lemmas 11–13), strong and weak soundness and completeness, and a 2-world non-vacuity
witness on `Atom = ℕ`.
-/

public section

namespace Papers.arxiv_2511_22371

universe u

section BoxSets

variable {Atom : Type u}

/-- The $\boxplus$-projection set $\Gamma[\boxplus] := \{\varphi \in \mathcal{L} \mid
\boxplus \varphi \in \Gamma\}$. -/
@[expose] def necBoxSet (Γ : Set (IntFormula Atom)) : Set (IntFormula Atom) :=
  {φ : IntFormula Atom | φ.nec ∈ Γ}

/-- Definitional unfolding of `necBoxSet`. -/
theorem necBoxSet_def (Γ : Set (IntFormula Atom)) :
    necBoxSet Γ = {φ : IntFormula Atom | φ.nec ∈ Γ} := rfl

/-- Membership characterization for `necBoxSet`. -/
@[simp, grind =] theorem mem_necBoxSet_iff {Γ : Set (IntFormula Atom)} {φ : IntFormula Atom} :
    φ ∈ necBoxSet Γ ↔ φ.nec ∈ Γ := Iff.rfl

/-- The intention-projection set $\Gamma[I] := \{\varphi \in \mathcal{L} \mid \exists \psi \in
\mathcal{L}_{CPL},\; I\psi \land \boxplus(\psi \to \varphi) \in \Gamma\}$. -/
@[expose] def intendBoxSet (Γ : Set (IntFormula Atom)) : Set (IntFormula Atom) :=
  {φ : IntFormula Atom |
    ∃ ψ : CPLFormula Atom, ((IntFormula.intend ψ).and ((ψ.toInt.imp φ).nec)) ∈ Γ}

/-- Definitional unfolding of `intendBoxSet`. -/
theorem intendBoxSet_def (Γ : Set (IntFormula Atom)) :
    intendBoxSet Γ =
      {φ : IntFormula Atom |
        ∃ ψ : CPLFormula Atom, ((IntFormula.intend ψ).and ((ψ.toInt.imp φ).nec)) ∈ Γ} := rfl

/-- Membership characterization for `intendBoxSet`. -/
@[simp, grind =] theorem mem_intendBoxSet_iff {Γ : Set (IntFormula Atom)} {φ : IntFormula Atom} :
    φ ∈ intendBoxSet Γ ↔
      ∃ ψ : CPLFormula Atom, ((IntFormula.intend ψ).and ((ψ.toInt.imp φ).nec)) ∈ Γ := Iff.rfl

end BoxSets

section CanonicalSetsAndRelations

/-- The type $W^c$ of all maximally $\mathsf{Log}$-consistent sets over `Atom`. -/
abbrev MaxConsistentSet (Atom : Type u) [LinearOrder Atom] :=
  {Δ : Set (IntFormula Atom) // IsLogMaxConsistent Δ}

variable {Atom : Type u} [LinearOrder Atom]

/-- Canonical $\boxplus$-equivalence relation $\Gamma \sim_\boxplus \Delta \iff
\Gamma[\boxplus] \subseteq \Delta$. -/
@[expose] def canonicalNecRel : SetRel (MaxConsistentSet Atom) (MaxConsistentSet Atom) :=
  {p | necBoxSet p.1.1 ⊆ p.2.1}

/-- Definitional unfolding of `canonicalNecRel`. -/
theorem canonicalNecRel_def :
    (canonicalNecRel : SetRel (MaxConsistentSet Atom) (MaxConsistentSet Atom)) =
      {p | necBoxSet p.1.1 ⊆ p.2.1} := rfl

/-- Membership characterization for `canonicalNecRel`. -/
@[simp, grind =] theorem mem_canonicalNecRel_iff {Γ Δ : MaxConsistentSet Atom} :
    (Γ, Δ) ∈ canonicalNecRel ↔ necBoxSet Γ.1 ⊆ Δ.1 := Iff.rfl

/-- Reflexivity of $\sim_\boxplus$, via $\mathrm{T}_\boxplus$. -/
theorem canonicalNecRel_refl (Γ : MaxConsistentSet Atom) : (Γ, Γ) ∈ canonicalNecRel := by
  intro φ hφ
  exact Γ.2.mem_of_imp_mem hφ (Γ.2.mem_of_thm (.tNec φ))

/-- Transitivity of $\sim_\boxplus$, via $4_\boxplus$. -/
theorem canonicalNecRel_trans {Γ Δ Θ : MaxConsistentSet Atom}
    (h₁ : (Γ, Δ) ∈ canonicalNecRel) (h₂ : (Δ, Θ) ∈ canonicalNecRel) :
    (Γ, Θ) ∈ canonicalNecRel := by
  intro φ hφ
  exact h₂ (h₁ (Γ.2.mem_of_imp_mem hφ (Γ.2.mem_of_thm (.fourNec φ))))

/-- Symmetry of $\sim_\boxplus$, via $\mathrm{B}_\boxplus$ (derived from $\mathrm{T}_\boxplus$
and $5_\boxplus$). -/
theorem canonicalNecRel_symm {Γ Δ : MaxConsistentSet Atom}
    (h : (Γ, Δ) ∈ canonicalNecRel) : (Δ, Γ) ∈ canonicalNecRel := by
  intro φ hφ
  by_contra hnot
  have hneg : φ.neg ∈ Γ.1 := Γ.2.neg_mem_iff_notMem.mpr hnot
  have hΔ : φ.neg.dia ∈ Δ.1 :=
    h (Γ.2.mem_of_imp_mem hneg (Γ.2.mem_of_thm (.s5_symm_nec φ.neg)))
  rw [IntFormula.dia_def] at hΔ
  have hdne : LogTheorem (φ.imp φ.neg.neg) := .cpl fun v ↦ by
    simp only [IntFormula.evalBool_imp, IntFormula.evalBool_neg]
    cases φ.evalBool v <;> rfl
  have hnec_nn : φ.neg.neg.nec ∈ Δ.1 :=
    Δ.2.mem_of_imp_mem hφ (Δ.2.mem_of_thm (LogTheorem.nec_mono hdne))
  exact Δ.2.mem_iff_neg_notMem.mp hnec_nn hΔ

/-- The canonical relation $\sim_\boxplus$ is an equivalence relation on $W^c$. -/
theorem equivalence_canonicalNecRel :
    Equivalence (fun Γ Δ : MaxConsistentSet Atom ↦ (Γ, Δ) ∈ canonicalNecRel) :=
  ⟨canonicalNecRel_refl, fun h ↦ canonicalNecRel_symm h,
    fun h₁ h₂ ↦ canonicalNecRel_trans h₁ h₂⟩

/-- Canonical intention relation $\Gamma \to^c \Delta \iff \Gamma[I] \subseteq \Delta$. -/
@[expose] def canonicalIntRel : SetRel (MaxConsistentSet Atom) (MaxConsistentSet Atom) :=
  {p | intendBoxSet p.1.1 ⊆ p.2.1}

/-- Definitional unfolding of `canonicalIntRel`. -/
theorem canonicalIntRel_def :
    (canonicalIntRel : SetRel (MaxConsistentSet Atom) (MaxConsistentSet Atom)) =
      {p | intendBoxSet p.1.1 ⊆ p.2.1} := rfl

/-- Membership characterization for `canonicalIntRel`. -/
@[simp, grind =] theorem mem_canonicalIntRel_iff {Γ Δ : MaxConsistentSet Atom} :
    (Γ, Δ) ∈ canonicalIntRel ↔ intendBoxSet Γ.1 ⊆ Δ.1 := Iff.rfl

/-- The $\sim_\boxplus$-equivalence class $[\Gamma_0]_\boxplus := \{\Delta \in W^c \mid
\Gamma_0 \sim_\boxplus \Delta\}$. -/
abbrev CanonicalWorld (Γ₀ : MaxConsistentSet Atom) :=
  {Δ : MaxConsistentSet Atom // (Γ₀, Δ) ∈ canonicalNecRel}

/-- Inclusion of canonical accessibility relations (`Appendix B Lemma 6`, `\label{lem:subset}`):
if $\Gamma \to^c \Delta$, then $\Gamma \sim_\boxplus \Delta$. -/
theorem canonicalIntRel_subset_canonicalNecRel {Γ Δ : MaxConsistentSet Atom}
    (h : (Γ, Δ) ∈ canonicalIntRel) : (Γ, Δ) ∈ canonicalNecRel := by
  intro φ hφ
  have htop_imp : ((IntFormula.top : IntFormula Atom).imp φ).nec ∈ Γ.1 :=
    Γ.2.mem_of_imp_mem hφ (Γ.2.mem_of_thm (LogTheorem.biimp_mp (LogTheorem.nec_imp_top_iff φ)))
  have hmem : φ ∈ intendBoxSet Γ.1 :=
    ⟨.top, Γ.2.and_mem_iff.mpr ⟨Γ.2.mem_of_thm .ax1, htop_imp⟩⟩
  exact h hmem

end CanonicalSetsAndRelations

section IntendBoxSetProperties

variable {Atom : Type u} [LinearOrder Atom]

/-- Finite conjunction closure of $\Gamma[I]$ (`Appendix B Lemma 7`, `\label{lem:conjunction}`):
for every maximally $\mathsf{Log}$-consistent set $\Gamma$ and finite list `L` in $\Gamma[I]$,
$\bigwedge L \in \Gamma[I]$. -/
theorem conjList_mem_intendBoxSet_of_forall {Γ : MaxConsistentSet Atom}
    {L : List (IntFormula Atom)} (hL : ∀ φ ∈ L, φ ∈ intendBoxSet Γ.1) :
    IntFormula.conjList L ∈ intendBoxSet Γ.1 := by
  classical
  have hex : ∃ P : List (CPLFormula Atom × IntFormula Atom),
      P.map Prod.snd = L ∧
      ∀ p ∈ P, ((IntFormula.intend p.1).and ((p.1.toInt.imp p.2).nec)) ∈ Γ.1 := by
    induction L with
    | nil => exact ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    | cons φ L' ih =>
      rcases hL φ List.mem_cons_self with ⟨ψ, hψ⟩
      rcases ih (fun χ hχ ↦ hL χ (List.mem_cons_of_mem φ hχ)) with ⟨P', hmap, hP'⟩
      refine ⟨(ψ, φ) :: P', by simp [hmap], fun p hp ↦ ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hψ
      · exact hP' p hp'
  rcases hex with ⟨P, hmap, hP⟩
  let ψ : CPLFormula Atom := CPLFormula.conjList (P.map Prod.fst)
  have hint_all : ∀ θ ∈ (P.map Prod.fst).map IntFormula.intend, θ ∈ Γ.1 := by
    intro θ hθ
    rcases List.mem_map.mp hθ with ⟨α, hα, rfl⟩
    rcases List.mem_map.mp hα with ⟨p, hp, rfl⟩
    exact (Γ.2.and_mem_iff.mp (hP p hp)).1
  have hint_ψ : IntFormula.intend ψ ∈ Γ.1 :=
    Γ.2.mem_of_imp_mem ((Γ.2.conjList_mem_iff _).mpr hint_all)
      (Γ.2.mem_of_thm (LogTheorem.biimp_mpr (LogTheorem.intend_conjList_biimp (P.map Prod.fst))))
  let Q : List (IntFormula Atom × IntFormula Atom) := P.map fun p ↦ (p.1.toInt, p.2)
  have hnec_all : ∀ θ ∈ Q.map fun q ↦ (q.1.imp q.2).nec, θ ∈ Γ.1 := by
    intro θ hθ
    rcases List.mem_map.mp hθ with ⟨q, hq, rfl⟩
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    exact (Γ.2.and_mem_iff.mp (hP p hp)).2
  have hnec_imp :
      ((IntFormula.conjList (Q.map Prod.fst)).imp (IntFormula.conjList (Q.map Prod.snd))).nec ∈
        Γ.1 :=
    Γ.2.mem_of_imp_mem ((Γ.2.conjList_mem_iff _).mpr hnec_all)
      (Γ.2.mem_of_thm (LogTheorem.conjList_nec_imp_imp_nec_conjList_imp Q))
  have hfst : Q.map Prod.fst = (P.map Prod.fst).map CPLFormula.toInt := by
    simp [Q, List.map_map, Function.comp_def]
  have hsnd : Q.map Prod.snd = L := by
    simp [Q, List.map_map, Function.comp_def, hmap]
  rw [hfst, hsnd, ← CPLFormula.toInt_conjList] at hnec_imp
  exact ⟨ψ, Γ.2.and_mem_iff.mpr ⟨hint_ψ, hnec_imp⟩⟩

/-- Consistency of $\Gamma[I]$ (`Appendix B Lemma 8`, `\label{lem:consistent}`):
for every maximally $\mathsf{Log}$-consistent set $\Gamma$,
  $\Gamma[I]$ is $\mathsf{Log}$-consistent. -/
theorem isLogConsistent_intendBoxSet (Γ : MaxConsistentSet Atom) :
    IsLogConsistent (intendBoxSet Γ.1) := by
  intro hbot
  rcases logProves_iff_exists_list.mp hbot with ⟨L, hL, hLbot⟩
  rcases conjList_mem_intendBoxSet_of_forall hL with ⟨ψ, hψ⟩
  obtain ⟨hintψ, hnecL⟩ := Γ.2.and_mem_iff.mp hψ
  have hbot_neg : LogTheorem ((IntFormula.conjList L).imp ψ.neg.toInt) :=
    LogTheorem.imp_trans hLbot (.cpl fun v ↦ by
      simp only [IntFormula.evalBool_imp, IntFormula.evalBool_bot]
      rfl)
  have hnec_neg : (ψ.toInt.imp ψ.neg.toInt).nec ∈ Γ.1 :=
    Γ.2.mem_of_imp_mem (Γ.2.mem_of_thm (.nec hbot_neg))
      (Γ.2.mem_of_imp_mem hnecL
        (Γ.2.mem_of_thm (LogTheorem.nec_imp_trans ψ.toInt (IntFormula.conjList L) ψ.neg.toInt)))
  have hbar_neg : IntFormula.intend ψ.neg.bar ∈ Γ.1 := by
    simpa only [CPLFormula.bar_neg] using Γ.2.mem_of_imp_mem hintψ (Γ.2.mem_of_thm (.ax2 ψ))
  have hint_neg : IntFormula.intend ψ.neg ∈ Γ.1 :=
    Γ.2.mem_of_imp_mem (Γ.2.and_mem_iff.mpr ⟨hintψ, hbar_neg⟩)
      (Γ.2.mem_of_imp_mem hnec_neg (Γ.2.mem_of_thm (.ax5 ψ ψ.neg)))
  exact Γ.2.mem_iff_neg_notMem.mp hint_neg
    (Γ.2.mem_of_imp_mem hintψ (Γ.2.mem_of_thm (.ax3 ψ)))

end IntendBoxSetProperties

section CanonicalProblems

/-- Canonical decision-problem space $P^c := \mathcal{P}(\mathsf{Prop})$ ordered by inclusion
with union as fusion. -/
abbrev CanonicalProblem (Atom : Type u) := Set Atom

/-- Canonical upward-closed atomic solution assignment
$s^c(p) := \{A \subseteq \mathsf{Prop} \mid p \in A\}$. -/
@[expose] def canonicalSolAtom {Atom : Type u} : Atom → UpperSet (CanonicalProblem Atom) :=
  mkSolAtom (fun p ↦ {A : Set Atom | p ∈ A}) (fun _ _ _ hsub hp ↦ hsub hp)

/-- Definitional unfolding of `canonicalSolAtom`. -/
theorem canonicalSolAtom_def {Atom : Type u} (p : Atom) :
    (canonicalSolAtom p : Set (CanonicalProblem Atom)) = {A : Set Atom | p ∈ A} := rfl

/-- Membership characterization for `canonicalSolAtom`. -/
@[simp, grind =] theorem mem_canonicalSolAtom_iff {Atom : Type u} {p : Atom}
    {A : Set Atom} : A ∈ canonicalSolAtom p ↔ p ∈ A := Iff.rfl

/-- Variable-inclusion characterization of $s^c$ (`Appendix B Lemma 9`, `\label{lem:var}`):
$s^c(\varphi) = \{A \subseteq \mathsf{Prop} \mid \mathrm{Var}(\varphi) \subseteq A\}$. -/
theorem cplFormula_sol_canonicalSolAtom {Atom : Type u} [DecidableEq Atom] (φ : CPLFormula Atom) :
    φ.sol canonicalSolAtom = {A : Set Atom | (↑φ.vars : Set Atom) ⊆ A} := by
  ext A
  rw [CPLFormula.mem_sol_iff_forall_vars]
  simp only [mem_canonicalSolAtom_iff, Set.mem_ofPred_eq, Set.subset_def, Finset.mem_coe]

/-- Upward-monotonicity of $s^c$ (`Appendix B Corollary 1`, `\label{cor:mon:canonical}`). -/
theorem cplFormula_sol_canonicalSolAtom_mono {Atom : Type u} (φ : CPLFormula Atom)
    {A B : CanonicalProblem Atom} (hAB : A ⊆ B) (hA : A ∈ φ.sol canonicalSolAtom) :
    B ∈ φ.sol canonicalSolAtom :=
  CPLFormula.sol_mono canonicalSolAtom φ hAB hA

/-- The canonical decision-problem space satisfies unrestricted nonempty fusion. -/
theorem hasUnrestrictedFusion_canonicalProblem {Atom : Type u} :
    HasUnrestrictedFusion (CanonicalProblem Atom) :=
  HasUnrestrictedFusion.of_completeLattice (Set Atom)

/-- The canonical decision-problem space satisfies all-subset fusion. -/
theorem hasAllFusions_canonicalProblem {Atom : Type u} :
    HasAllFusions (CanonicalProblem Atom) :=
  HasAllFusions.of_completeLattice (Set Atom)

end CanonicalProblems

section CanonicalModel

variable {Atom : Type u} [LinearOrder Atom]

/-- Canonical accessibility relation $R^c := \to^c \cap ([\Gamma_0]_\boxplus \times
[\Gamma_0]_\boxplus)$. -/
@[expose] def canonicalRel (Γ₀ : MaxConsistentSet Atom) :
    SetRel (CanonicalWorld Γ₀) (CanonicalWorld Γ₀) :=
  {p | (p.1.1, p.2.1) ∈ canonicalIntRel}

/-- Definitional unfolding of `canonicalRel`. -/
theorem canonicalRel_def (Γ₀ : MaxConsistentSet Atom) :
    canonicalRel Γ₀ =
      {p : CanonicalWorld Γ₀ × CanonicalWorld Γ₀ | (p.1.1, p.2.1) ∈ canonicalIntRel} := rfl

/-- Membership characterization for `canonicalRel`. -/
@[simp, grind =] theorem mem_canonicalRel_iff {Γ₀ : MaxConsistentSet Atom}
    {Δ Γ : CanonicalWorld Γ₀} :
    (Δ, Γ) ∈ canonicalRel Γ₀ ↔ intendBoxSet Δ.1.1 ⊆ Γ.1.1 := Iff.rfl

/-- Canonical world-problem map
$f^c(\Delta) := \{p \in \mathsf{Prop} \mid I\overline{p} \in \Delta\}$. -/
@[expose] def canonicalProbOfWorld (Γ₀ : MaxConsistentSet Atom) (Δ : CanonicalWorld Γ₀) :
    CanonicalProblem Atom :=
  {p : Atom | IntFormula.intend (CPLFormula.var p).bar ∈ Δ.1.1}

/-- Definitional unfolding of `canonicalProbOfWorld`. -/
theorem canonicalProbOfWorld_def (Γ₀ : MaxConsistentSet Atom) (Δ : CanonicalWorld Γ₀) :
    canonicalProbOfWorld Γ₀ Δ =
      {p : Atom | IntFormula.intend (CPLFormula.var p).bar ∈ Δ.1.1} := rfl

/-- Membership characterization for `canonicalProbOfWorld`. -/
@[simp, grind =] theorem mem_canonicalProbOfWorld_iff {Γ₀ : MaxConsistentSet Atom}
    {Δ : CanonicalWorld Γ₀} {p : Atom} :
    p ∈ canonicalProbOfWorld Γ₀ Δ ↔ IntFormula.intend (CPLFormula.var p).bar ∈ Δ.1.1 := Iff.rfl

/-- Canonical valuation $V^c(p) := \{\Delta \in [\Gamma_0]_\boxplus \mid p \in \Delta\}$. -/
@[expose] def canonicalVal (Γ₀ : MaxConsistentSet Atom) (p : Atom) : Set (CanonicalWorld Γ₀) :=
  {Δ : CanonicalWorld Γ₀ | IntFormula.var p ∈ Δ.1.1}

/-- Definitional unfolding of `canonicalVal`. -/
theorem canonicalVal_def (Γ₀ : MaxConsistentSet Atom) (p : Atom) :
    canonicalVal Γ₀ p = {Δ : CanonicalWorld Γ₀ | IntFormula.var p ∈ Δ.1.1} := rfl

/-- Membership characterization for `canonicalVal`. -/
@[simp, grind =] theorem mem_canonicalVal_iff {Γ₀ : MaxConsistentSet Atom} {p : Atom}
    {Δ : CanonicalWorld Γ₀} : Δ ∈ canonicalVal Γ₀ p ↔ IntFormula.var p ∈ Δ.1.1 := Iff.rfl

/-- Nonemptiness of $[\Gamma_0]_\boxplus$, witnessed by $\Gamma_0$ via reflexivity of
$\sim_\boxplus$. -/
theorem nonempty_canonicalWorld (Γ₀ : MaxConsistentSet Atom) : Nonempty (CanonicalWorld Γ₀) :=
  ⟨⟨Γ₀, canonicalNecRel_refl Γ₀⟩⟩

/-- Seriality of the canonical accessibility relation $R^c$ on $[\Gamma_0]_\boxplus$. -/
theorem isSerial_canonicalRel (Γ₀ : MaxConsistentSet Atom) : (canonicalRel Γ₀).IsSerial := by
  intro Δ
  obtain ⟨M, hsub, hM⟩ := exists_isLogMaxConsistent_superset (isLogConsistent_intendBoxSet Δ.1)
  let Γ : MaxConsistentSet Atom := ⟨M, hM⟩
  have hnec : (Δ.1, Γ) ∈ canonicalNecRel := canonicalIntRel_subset_canonicalNecRel hsub
  exact ⟨⟨Γ, canonicalNecRel_trans Δ.2 hnec⟩, hsub⟩

/-- Canonical model validity (`Appendix B Lemma 10`, `\label{lem:canonicalmodel}`):
$([\Gamma_0]_\boxplus, R^c, \mathcal{P}^c, f^c, V^c)$ satisfies every requirement of a
problem-sensitive model. -/
theorem canonicalModel_isProblemSensitiveModel (Γ₀ : MaxConsistentSet Atom) :
    Nonempty (CanonicalWorld Γ₀) ∧ Nonempty (CanonicalProblem Atom) ∧
      HasUnrestrictedFusion (CanonicalProblem Atom) ∧
      HasAllFusions (CanonicalProblem Atom) ∧
      (canonicalRel Γ₀).IsSerial :=
  ⟨nonempty_canonicalWorld Γ₀, inferInstance, hasUnrestrictedFusion_canonicalProblem,
    hasAllFusions_canonicalProblem, isSerial_canonicalRel Γ₀⟩

end CanonicalModel

section ExistenceAndTruthLemma

variable {Atom : Type u} [LinearOrder Atom]

/-- Existence Lemma for the intention modality $I$ (`Appendix B Lemma 11`,
`\label{lemm:exists_lemma}`): if $\neg I\varphi \in \Delta$, then either $I\overline{\varphi}
\notin \Delta$ or there exists $\Gamma \in [\Gamma_0]_\boxplus$ with $\Delta R^c \Gamma$ and
$\neg \varphi \in \Gamma$. -/
theorem exists_of_intend_neg_mem {Γ₀ : MaxConsistentSet Atom} (Δ : CanonicalWorld Γ₀)
    (φ : CPLFormula Atom) (hneg : (IntFormula.intend φ).neg ∈ Δ.1.1) :
    IntFormula.intend φ.bar ∉ Δ.1.1 ∨
      ∃ Γ : CanonicalWorld Γ₀, (Δ, Γ) ∈ canonicalRel Γ₀ ∧ φ.neg.toInt ∈ Γ.1.1 := by
  by_cases hbar : IntFormula.intend φ.bar ∈ Δ.1.1
  · right
    have hcons : IsLogConsistent (insert φ.neg.toInt (intendBoxSet Δ.1.1)) := by
      rw [CPLFormula.toInt_neg, isLogConsistent_insert_neg_iff]
      intro hprov
      rcases logProves_iff_exists_list.mp hprov with ⟨L, hL, hLimp⟩
      rcases conjList_mem_intendBoxSet_of_forall hL with ⟨χ, hχ⟩
      obtain ⟨hintχ, hnecL⟩ := Δ.1.2.and_mem_iff.mp hχ
      have hnec_χφ : (χ.toInt.imp φ.toInt).nec ∈ Δ.1.1 :=
        Δ.1.2.mem_of_imp_mem (Δ.1.2.mem_of_thm (.nec hLimp))
          (Δ.1.2.mem_of_imp_mem hnecL
            (Δ.1.2.mem_of_thm (LogTheorem.nec_imp_trans χ.toInt (IntFormula.conjList L) φ.toInt)))
      have hintφ : IntFormula.intend φ ∈ Δ.1.1 :=
        Δ.1.2.mem_of_imp_mem (Δ.1.2.and_mem_iff.mpr ⟨hintχ, hbar⟩)
          (Δ.1.2.mem_of_imp_mem hnec_χφ (Δ.1.2.mem_of_thm (.ax5 χ φ)))
      exact Δ.1.2.mem_iff_neg_notMem.mp hintφ hneg
    obtain ⟨M, hsub, hM⟩ := exists_isLogMaxConsistent_superset hcons
    let Γ : MaxConsistentSet Atom := ⟨M, hM⟩
    have hint : (Δ.1, Γ) ∈ canonicalIntRel :=
      (Set.subset_insert φ.neg.toInt (intendBoxSet Δ.1.1)).trans hsub
    have hnec : (Δ.1, Γ) ∈ canonicalNecRel := canonicalIntRel_subset_canonicalNecRel hint
    exact ⟨⟨Γ, canonicalNecRel_trans Δ.2 hnec⟩, hint,
      hsub (Set.mem_insert φ.neg.toInt (intendBoxSet Δ.1.1))⟩
  · exact Or.inl hbar

/-- Existence Lemma for global necessity $\boxplus$: if $\boxplus \psi \notin \Delta$, then there
exists $\Gamma \in [\Gamma_0]_\boxplus$ such that $\psi \notin \Gamma$. -/
theorem exists_of_nec_notMem {Γ₀ : MaxConsistentSet Atom} (Δ : CanonicalWorld Γ₀)
    (ψ : IntFormula Atom) (hnot : ψ.nec ∉ Δ.1.1) :
    ∃ Γ : CanonicalWorld Γ₀, ψ ∉ Γ.1.1 := by
  have hcons : IsLogConsistent (insert ψ.neg (necBoxSet Δ.1.1)) := by
    rw [isLogConsistent_insert_neg_iff]
    intro hprov
    rcases logProves_iff_exists_list.mp hprov with ⟨L, hL, hLimp⟩
    have hnec_all : ∀ θ ∈ L.map .nec, θ ∈ Δ.1.1 := by
      intro θ hθ
      rcases List.mem_map.mp hθ with ⟨χ, hχ, rfl⟩
      exact hL χ hχ
    have hconj_nec : (IntFormula.conjList L).nec ∈ Δ.1.1 :=
      Δ.1.2.mem_of_imp_mem ((Δ.1.2.conjList_mem_iff _).mpr hnec_all)
        (Δ.1.2.mem_of_thm (LogTheorem.biimp_mpr (LogTheorem.nec_conjList_iff L)))
    have hψnec : ψ.nec ∈ Δ.1.1 :=
      Δ.1.2.mem_of_imp_mem hconj_nec (Δ.1.2.mem_of_thm (LogTheorem.nec_mono hLimp))
    exact hnot hψnec
  obtain ⟨M, hsub, hM⟩ := exists_isLogMaxConsistent_superset hcons
  let Γ : MaxConsistentSet Atom := ⟨M, hM⟩
  have hnec : (Δ.1, Γ) ∈ canonicalNecRel :=
    (Set.subset_insert ψ.neg (necBoxSet Δ.1.1)).trans hsub
  have hψneg : ψ.neg ∈ Γ.1 := hsub (Set.mem_insert ψ.neg (necBoxSet Δ.1.1))
  exact ⟨⟨Γ, canonicalNecRel_trans Δ.2 hnec⟩, Γ.2.neg_mem_iff_notMem.mp hψneg⟩

/-- Canonical characterization of $f^c$ (`Appendix B Lemma 12`, `\label{lem:func}`):
$I\overline{\varphi} \in \Delta$ iff $\mathrm{Var}(\varphi) \subseteq f^c(\Delta)$. -/
theorem intend_bar_mem_iff_vars_subset_canonicalProbOfWorld {Γ₀ : MaxConsistentSet Atom}
    (Δ : CanonicalWorld Γ₀) (φ : CPLFormula Atom) :
    IntFormula.intend φ.bar ∈ Δ.1.1 ↔ (↑φ.vars : Set Atom) ⊆ canonicalProbOfWorld Γ₀ Δ := by
  have hbiimp :=
    Δ.1.2.biimp_mem_iff.mp
      (Δ.1.2.mem_of_thm (LogTheorem.intend_bar_biimp_conjList_intend_atomTaut φ))
  rw [hbiimp, Δ.1.2.conjList_mem_iff]
  constructor
  · intro hall p hp
    rw [Finset.mem_coe] at hp
    rw [mem_canonicalProbOfWorld_iff, CPLFormula.bar_var]
    exact hall (IntFormula.intend (CPLFormula.atomTaut p))
      (List.mem_map.mpr ⟨p, (Finset.mem_sort (r := (· ≤ ·))).mpr hp, rfl⟩)
  · intro hsub θ hθ
    rcases List.mem_map.mp hθ with ⟨p, hp, rfl⟩
    have hpv : p ∈ φ.vars := (Finset.mem_sort (r := (· ≤ ·))).mp hp
    simpa only [mem_canonicalProbOfWorld_iff, CPLFormula.bar_var] using hsub hpv

private theorem canonical_cpl_satisfies_iff_mem {Γ₀ : MaxConsistentSet Atom} (α : CPLFormula Atom)
    (Δ : CanonicalWorld Γ₀) :
    Δ ∈ α.truthSet (canonicalVal Γ₀) ↔ α.toInt ∈ Δ.1.1 := by
  induction α with
  | top =>
    simp only [CPLFormula.truthSet_top, Set.mem_univ, CPLFormula.toInt_top, true_iff]
    exact Δ.1.2.top_mem
  | var p => simp only [CPLFormula.truthSet_var, mem_canonicalVal_iff, CPLFormula.toInt_var]
  | neg α ih =>
    simp only [CPLFormula.truthSet_neg, Set.mem_compl_iff, ih, CPLFormula.toInt_neg]
    exact Δ.1.2.neg_mem_iff_notMem.symm
  | or α β ihα ihβ =>
    simp only [CPLFormula.truthSet_or, Set.mem_union, ihα, ihβ, CPLFormula.toInt_or]
    exact Δ.1.2.or_mem_iff.symm
  | and α β ihα ihβ =>
    simp only [CPLFormula.truthSet_and, Set.mem_inter_iff, ihα, ihβ, CPLFormula.toInt_and]
    exact Δ.1.2.and_mem_iff.symm

/-- Truth Lemma (`Appendix B Lemma 13`, `\label{lemm:truth_lemma_for_problem_sensitive_logic}`):
$\mathcal{M}^c, \Delta \models \varphi \iff \varphi \in \Delta$. -/
theorem canonical_satisfies_iff_mem (Γ₀ : MaxConsistentSet Atom) (φ : IntFormula Atom)
    (Δ : CanonicalWorld Γ₀) :
    φ.Satisfies (canonicalRel Γ₀) canonicalSolAtom (canonicalProbOfWorld Γ₀) (canonicalVal Γ₀) Δ ↔
      φ ∈ Δ.1.1 := by
  induction φ generalizing Δ with
  | top =>
    simp only [IntFormula.satisfies_top, true_iff]
    exact Δ.1.2.top_mem
  | var p => simp only [IntFormula.satisfies_var, mem_canonicalVal_iff]
  | neg ψ ih =>
    simp only [IntFormula.satisfies_neg, ih Δ]
    exact Δ.1.2.neg_mem_iff_notMem.symm
  | or ψ χ ihψ ihχ =>
    simp only [IntFormula.satisfies_or, ihψ Δ, ihχ Δ]
    exact Δ.1.2.or_mem_iff.symm
  | and ψ χ ihψ ihχ =>
    simp only [IntFormula.satisfies_and, ihψ Δ, ihχ Δ]
    exact Δ.1.2.and_mem_iff.symm
  | nec ψ ih =>
    rw [IntFormula.satisfies_nec]
    constructor
    · intro hall
      by_contra hnot
      obtain ⟨Γ, hψnot⟩ := exists_of_nec_notMem Δ ψ hnot
      exact hψnot ((ih Γ).mp (hall Γ))
    · intro hnec Γ
      have hΔΓ : (Δ.1, Γ.1) ∈ canonicalNecRel :=
        canonicalNecRel_trans (canonicalNecRel_symm Δ.2) Γ.2
      exact (ih Γ).mpr (hΔΓ hnec)
  | intend α =>
    rw [IntFormula.satisfies_intend, cplFormula_sol_canonicalSolAtom]
    constructor
    · rintro ⟨hsucc, hsol⟩
      have hbar : IntFormula.intend α.bar ∈ Δ.1.1 :=
        (intend_bar_mem_iff_vars_subset_canonicalProbOfWorld Δ α).mpr hsol
      by_contra hnot
      have hneg : (IntFormula.intend α).neg ∈ Δ.1.1 := Δ.1.2.neg_mem_iff_notMem.mpr hnot
      rcases exists_of_intend_neg_mem Δ α hneg with hnotbar | ⟨Γ, hrel, hαneg⟩
      · exact hnotbar hbar
      · have hα_mem : α.toInt ∈ Γ.1.1 :=
          (canonical_cpl_satisfies_iff_mem α Γ).mp (hsucc hrel)
        rw [CPLFormula.toInt_neg] at hαneg
        exact Γ.1.2.mem_iff_neg_notMem.mp hα_mem hαneg
    · intro hint
      have hbar : IntFormula.intend α.bar ∈ Δ.1.1 :=
        Δ.1.2.mem_of_imp_mem hint (Δ.1.2.mem_of_thm (.ax2 α))
      have hsol : (↑α.vars : Set Atom) ⊆ canonicalProbOfWorld Γ₀ Δ :=
        (intend_bar_mem_iff_vars_subset_canonicalProbOfWorld Δ α).mp hbar
      refine ⟨fun Γ hrel ↦ ?_, hsol⟩
      have hnec_refl : (α.toInt.imp α.toInt).nec ∈ Δ.1.1 :=
        Δ.1.2.mem_of_thm (.nec (LogTheorem.imp_self α.toInt))
      have hα_box : α.toInt ∈ intendBoxSet Δ.1.1 :=
        ⟨α, Δ.1.2.and_mem_iff.mpr ⟨hint, hnec_refl⟩⟩
      exact (canonical_cpl_satisfies_iff_mem α Γ).mpr (hrel hα_box)

end ExistenceAndTruthLemma

section SoundnessAndCompleteness

variable {Atom : Type u} [LinearOrder Atom]

private theorem exists_canonical_countermodel {Γ : Set (IntFormula Atom)} {φ : IntFormula Atom}
    (hnot : ¬ LogProves Γ φ) :
    ∃ (Γ₀ : MaxConsistentSet Atom) (w₀ : CanonicalWorld Γ₀),
      (∀ ψ ∈ Γ, ψ.Satisfies (canonicalRel Γ₀) canonicalSolAtom
        (canonicalProbOfWorld Γ₀) (canonicalVal Γ₀) w₀) ∧
      ¬ φ.Satisfies (canonicalRel Γ₀) canonicalSolAtom
        (canonicalProbOfWorld Γ₀) (canonicalVal Γ₀) w₀ := by
  obtain ⟨M, hsub, hM⟩ :=
    exists_isLogMaxConsistent_superset (isLogConsistent_insert_neg_iff.mpr hnot)
  let Γ₀ : MaxConsistentSet Atom := ⟨M, hM⟩
  let w₀ : CanonicalWorld Γ₀ := ⟨Γ₀, canonicalNecRel_refl Γ₀⟩
  refine ⟨Γ₀, w₀, fun ψ hψ ↦ ?_, fun hφsat ↦ ?_⟩
  · exact (canonical_satisfies_iff_mem Γ₀ ψ w₀).mpr (hsub (Set.mem_insert_of_mem φ.neg hψ))
  · have hφmem : φ ∈ Γ₀.1 := (canonical_satisfies_iff_mem Γ₀ φ w₀).mp hφsat
    have hφneg : φ.neg ∈ Γ₀.1 := hsub (Set.mem_insert φ.neg Γ)
    exact Γ₀.2.mem_iff_neg_notMem.mp hφmem hφneg

/-- Strong soundness and completeness of $\mathsf{Log}$ (`Section 4.2 Theorem 2`,
`\label{thm:comp}`, and `Appendix B Theorem 3`, `\label{thm:soundness_and_completeness}`):
$\Gamma \vdash \varphi \iff \Gamma \models \varphi$. -/
theorem logProves_iff_semanticEntails (Γ : Set (IntFormula Atom)) (φ : IntFormula Atom) :
    LogProves Γ φ ↔ IntFormula.SemanticEntails Γ φ := by
  refine ⟨LogProves.semanticEntails, fun hent ↦ ?_⟩
  by_contra hnot
  obtain ⟨Γ₀, w₀, hΓsat, hφnot⟩ := exists_canonical_countermodel hnot
  have : Nonempty (CanonicalWorld Γ₀) := nonempty_canonicalWorld Γ₀
  exact hφnot (hent (CanonicalWorld Γ₀) (CanonicalProblem Atom)
    hasUnrestrictedFusion_canonicalProblem (canonicalRel Γ₀) (isSerial_canonicalRel Γ₀)
    canonicalSolAtom (canonicalProbOfWorld Γ₀) (canonicalVal Γ₀) w₀ hΓsat)

/-- Weak soundness and completeness of $\mathsf{Log}$ (`Section 4.2 Theorem 2`, `\label{thm:comp}`):
$\vdash \varphi \iff \models \varphi$. -/
theorem logTheorem_iff_valid (φ : IntFormula Atom) : LogTheorem φ ↔ φ.Valid := by
  rw [← logProves_empty_iff, logProves_iff_semanticEntails,
    IntFormula.valid_iff_semanticEntails_empty]

/-- Strong soundness and completeness of $\mathsf{Log}$ over complete-lattice problem-sensitive
models: $\Gamma \vdash \varphi \iff \Gamma \models_{\mathrm{CL}} \varphi$. -/
theorem logProves_iff_semanticEntails_completeLattice (Γ : Set (IntFormula Atom))
    (φ : IntFormula Atom) :
    LogProves Γ φ ↔ IntFormula.SemanticEntailsCompleteLattice Γ φ := by
  refine ⟨LogProves.semanticEntailsCompleteLattice, fun hent ↦ ?_⟩
  by_contra hnot
  obtain ⟨Γ₀, w₀, hΓsat, hφnot⟩ := exists_canonical_countermodel hnot
  have : Nonempty (CanonicalWorld Γ₀) := nonempty_canonicalWorld Γ₀
  exact hφnot (hent (CanonicalWorld Γ₀) (CanonicalProblem Atom) (canonicalRel Γ₀)
    (isSerial_canonicalRel Γ₀) canonicalSolAtom (canonicalProbOfWorld Γ₀) (canonicalVal Γ₀)
    w₀ hΓsat)

/-- Weak soundness and completeness of $\mathsf{Log}$ over complete-lattice problem-sensitive
models: $\vdash \varphi \iff \models_{\mathrm{CL}} \varphi$. -/
theorem logTheorem_iff_validCompleteLattice (φ : IntFormula Atom) :
    LogTheorem φ ↔ φ.ValidCompleteLattice := by
  rw [← logProves_empty_iff, logProves_iff_semanticEntails_completeLattice,
    IntFormula.validCompleteLattice_iff_semanticEntails_empty]

/-- Strong soundness and completeness specialized to countable atomic propositions
$\mathsf{Prop} = \mathbb{N}$ (`Section 3`). -/
theorem logProves_iff_semanticEntails_nat (Γ : Set (IntFormula ℕ)) (φ : IntFormula ℕ) :
    LogProves Γ φ ↔ IntFormula.SemanticEntails Γ φ :=
  logProves_iff_semanticEntails Γ φ

/-- Weak soundness and completeness specialized to countable atomic propositions
$\mathsf{Prop} = \mathbb{N}$ (`Section 3`). -/
theorem logTheorem_iff_valid_nat (φ : IntFormula ℕ) :
    LogTheorem φ ↔ φ.Valid :=
  logTheorem_iff_valid φ

end SoundnessAndCompleteness

section NonVacuityWitness

/-- Joint intended-domain non-vacuity witness on `Atom = ℕ`: concrete 2-world model over
`P = CanonicalProblem ℕ` validating all $\mathsf{Log}$-theorems while separating $I p_0$ vs
$I p_1$ under $\boxplus(p_0 \leftrightarrow p_1)$ and $I(p_0 \lor \neg p_0)$ vs
$I(p_1 \lor \neg p_1)$. -/
theorem intended_domain_nonvacuity_witness :
    ∃ (W : Type) (_ : Nonempty W) (_ : Nontrivial W) (P : Type) (_ : CompleteLattice P),
      HasUnrestrictedFusion P ∧ ∃ (R : SetRel W W), R.IsSerial ∧
        ∃ (s : ℕ → UpperSet P) (f : W → P) (V : ℕ → Set W) (w : W),
          (∀ φ : IntFormula ℕ, LogTheorem φ → φ.ValidInModel R s f V) ∧
          (((CPLFormula.var 0).toInt.biimp (CPLFormula.var 1).toInt).nec).Satisfies R s f V w ∧
          (IntFormula.intend (.var 0)).Satisfies R s f V w ∧
          ¬ (IntFormula.intend (.var 1)).Satisfies R s f V w ∧
          (IntFormula.intend (CPLFormula.atomTaut 0)).Satisfies R s f V w ∧
          ¬ (IntFormula.intend (CPLFormula.atomTaut 1)).Satisfies R s f V w := by
  let W := Bool
  let P := CanonicalProblem ℕ
  let R : SetRel W W := {(true, true), (false, true)}
  have hR : R.IsSerial := fun w ↦ by
    cases w
    · exact ⟨true, Or.inr rfl⟩
    · exact ⟨true, Or.inl rfl⟩
  let s : ℕ → UpperSet P := canonicalSolAtom
  let f : W → P := fun w ↦ if w then {0} else {0, 1}
  let V : ℕ → Set W := fun n ↦ if n = 0 ∨ n = 1 then {true} else ∅
  refine ⟨W, inferInstance, inferInstance, P, inferInstance,
    hasUnrestrictedFusion_canonicalProblem, R, hR, s, f, V, true, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ hφ
    exact hφ.sound_model hR s f V
  · intro v
    simp [V]
  · refine ⟨fun v hv ↦ ?_, ?_⟩
    · rcases hv with h1 | h2
      · simp only [Prod.mk.injEq, true_and] at h1
        subst h1
        simp [V]
      · exact False.elim (Bool.noConfusion (Prod.mk.inj h2).1)
    · exact mem_canonicalSolAtom_iff.mpr (Set.mem_singleton 0)
  · intro h1
    exact Nat.one_ne_zero (mem_canonicalSolAtom_iff.mp h1.2)
  · refine ⟨fun v _ ↦ by simp, ?_⟩
    simp only [CPLFormula.sol_atomTaut, s, f, ite_true]
    exact mem_canonicalSolAtom_iff.mpr (Set.mem_singleton 0)
  · intro h1
    have hsol := h1.2
    simp only [CPLFormula.sol_atomTaut, s, f, ite_true] at hsol
    exact Nat.one_ne_zero (mem_canonicalSolAtom_iff.mp hsol)

end NonVacuityWitness

end Papers.arxiv_2511_22371
