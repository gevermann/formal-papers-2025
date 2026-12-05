module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhao Zhou, Stavros Tripakis, "Towards
   Language Model Guided TLA+ Proof Automation", arXiv:2512.09758,
   https://arxiv.org/abs/2512.09758. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Cslib.Foundations.Logic.Operators
public import Cslib.Logics.Propositional.Defs
public import Cslib.Logics.Propositional.NaturalDeduction.Basic
public import Papers.arxiv_2512_09758.Defs

/-! # Soundness of TLA+ Hierarchical Proof Trees, Context Pruning, and Sub-Claim Falsification

Formalizes the logical foundations of Section 2 (`sec:prelim_problem_statement`,
`main.tex:440-472`), Appendix A.1 (`appendix:proof_context_optimization`, `main.tex:865-882`),
and Appendix A.6 (`main.tex:1119-1124`) of Yuhao Zhou and Stavros Tripakis,
*Towards Language Model Guided TLA+ Proof Automation* (`arXiv:2512.09758`).

## Main results

- `subclaim_decomp_equiv_two`, `subclaim_decomp_equiv_two_right`, `subclaim_decomp_equiv_list`:
  logical equivalence `(A ∧ B) → (F → G) ≡ ((A ∧ B) ∧ F) → G` and its `n`-ary generalization
  (`main.tex:448`).
- `derivableIn_finiteAnd_imp_iff`, `derivableIn_assumeProve_subclaims_iff`: deduction-theorem
  correspondence between `BY subClaims` implications and sequent contexts.
- `derivableIn_cpl_sound`: Boolean semantic soundness of `Cslib.Logic.PL.NaturalDeduction` over
  classical propositional logic `CPL Atom`.
- `IsProved.derivableIn`, `IsCompleteProof.derivableIn`, `IsCompleteProof.validInCtx`:
  syntactic and semantic soundness of complete hierarchical proof trees (`main.tex:456-472`).
- `IsCompleteProof.derivableIn_of_prunedContext`, `IsProved.weaken_ctx`: soundness of proof
  context pruning (Appendix A.1, `main.tex:865-882`).
- `not_isProved_bySubclaims_of_refutable_subclaim` and
  `derivableIn_vacuous_decomp_of_refutable`: soundness of falsification rejection and why
  `VerifyDecomp` alone accepts vacuously valid decompositions containing a refutable sub-claim
  (Appendix A.6, `main.tex:1119-1124`).
-/

public section

namespace Papers.arxiv_2512_09758

open Cslib.Logic Cslib.Logic.InferenceSystem Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction

universe u v

section NaturalDeductionEquivalences

variable {Atom : Type u} [DecidableEq Atom] {T : Set (Proposition Atom)}

/-- Deduction theorem for `Cslib.Logic.PL.NaturalDeduction`: `Γ ⊢ A → B` iff `insert A Γ ⊢ B`. -/
theorem derivableIn_imp_iff_insert {Γ : Ctx Atom} {A B : Proposition Atom} :
    DerivableIn (ND T) (Γ ⊢ (A → B)) ↔ DerivableIn (ND T) (insert A Γ ⊢ B) := by
  constructor
  · rintro ⟨D⟩
    refine ⟨Derivation.impE (D.weakenCtx (Finset.subset_insert A Γ)) ?_⟩
    exact Derivation.ass (Finset.mem_insert_self A Γ)
  · rintro ⟨D⟩
    exact ⟨Derivation.impI Γ D⟩

/-- Currying equivalence `((P → (Q → R)) ≡[T] ((P ∧ Q) → R))` in `Cslib.Logic.PL.NaturalDeduction`.
-/
theorem imp_imp_equiv_and_imp (P Q R : Proposition Atom) :
    (P → (Q → R)) ≡[T] ((P ∧ Q) → R) := by
  rw [equiv_iff]
  constructor
  · refine ⟨Derivation.impI {P → (Q → R)} ?_⟩
    have hPQ : Derivation T (insert (P ∧ Q) {P → (Q → R)}) (P ∧ Q) :=
      Derivation.ass (Finset.mem_insert_self _ _)
    have hImp : Derivation T (insert (P ∧ Q) {P → (Q → R)}) (P → (Q → R)) :=
      Derivation.ass (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact Derivation.impE (Derivation.impE hImp (Derivation.andE₁ hPQ)) (Derivation.andE₂ hPQ)
  · refine ⟨Derivation.impI {(P ∧ Q) → R} (Derivation.impI (insert P {(P ∧ Q) → R}) ?_)⟩
    have hQ : Derivation T (insert Q (insert P {(P ∧ Q) → R})) Q :=
      Derivation.ass (Finset.mem_insert_self _ _)
    have hP : Derivation T (insert Q (insert P {(P ∧ Q) → R})) P :=
      Derivation.ass (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hImp : Derivation T (insert Q (insert P {(P ∧ Q) → R})) ((P ∧ Q) → R) :=
      Derivation.ass (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact Derivation.impE hImp (Derivation.andI hP hQ)

/-- Binary sub-claim decomposition equivalence (Section 2, `main.tex:448`): for parent claim
`ASSUME F PROVE G` supported by sub-claims `A` and `B`, the obligation `(A ∧ B) → (F → G)` is
logically equivalent to `((A ∧ B) ∧ F) → G`. -/
theorem subclaim_decomp_equiv_two (A B F G : Proposition Atom) :
    ((A ∧ B) → (F → G)) ≡[T] (((A ∧ B) ∧ F) → G) :=
  imp_imp_equiv_and_imp (A ∧ B) F G

/-- Right-associated binary sub-claim decomposition equivalence (Section 2, `main.tex:448`):
`(A ∧ B) → (F → G)` is logically equivalent to `(A ∧ (B ∧ F)) → G`. -/
theorem subclaim_decomp_equiv_two_right (A B F G : Proposition Atom) :
    ((A ∧ B) → (F → G)) ≡[T] ((A ∧ (B ∧ F)) → G) := by
  rw [equiv_iff]
  constructor
  · refine ⟨Derivation.impI {(A ∧ B) → (F → G)} ?_⟩
    have hABF : Derivation T (insert (A ∧ (B ∧ F)) {(A ∧ B) → (F → G)}) (A ∧ (B ∧ F)) :=
      Derivation.ass (Finset.mem_insert_self _ _)
    have hImp :
        Derivation T (insert (A ∧ (B ∧ F)) {(A ∧ B) → (F → G)}) ((A ∧ B) → (F → G)) :=
      Derivation.ass (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hA := Derivation.andE₁ hABF
    have hBF := Derivation.andE₂ hABF
    have hB := Derivation.andE₁ hBF
    have hF := Derivation.andE₂ hBF
    exact Derivation.impE (Derivation.impE hImp (Derivation.andI hA hB)) hF
  · refine ⟨Derivation.impI {(A ∧ (B ∧ F)) → G}
      (Derivation.impI (insert (A ∧ B) {(A ∧ (B ∧ F)) → G}) ?_)⟩
    have hF : Derivation T (insert F (insert (A ∧ B) {(A ∧ (B ∧ F)) → G})) F :=
      Derivation.ass (Finset.mem_insert_self _ _)
    have hAB : Derivation T (insert F (insert (A ∧ B) {(A ∧ (B ∧ F)) → G})) (A ∧ B) :=
      Derivation.ass (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hImp :
        Derivation T (insert F (insert (A ∧ B) {(A ∧ (B ∧ F)) → G})) ((A ∧ (B ∧ F)) → G) :=
      Derivation.ass (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hA := Derivation.andE₁ hAB
    have hB := Derivation.andE₂ hAB
    exact Derivation.impE hImp (Derivation.andI hA (Derivation.andI hB hF))

/-- General `n`-ary sub-claim decomposition equivalence for `ASSUME F PROVE G` supported by a list
`subClaims` of sub-claims (generalizing Section 2, `main.tex:448`). -/
theorem subclaim_decomp_equiv_list (subClaims : List (Proposition Atom))
    (c : AssumeProveClaim Atom) :
    ((⋀subClaims) → c.toProposition) ≡[T] (((⋀subClaims) ∧ c.premise) → c.conclusion) :=
  imp_imp_equiv_and_imp (⋀subClaims) c.premise c.conclusion

/-- A finite conjunction `⋀subClaims` is derivable from `Γ` iff every element of `subClaims` is
derivable from `Γ`. -/
theorem derivableIn_finiteAnd_iff {Γ : Ctx Atom} {subClaims : List (Proposition Atom)} :
    DerivableIn (ND T) (Γ ⊢ (⋀subClaims)) ↔
      ∀ c ∈ subClaims, DerivableIn (ND T) (Γ ⊢ c) := by
  induction subClaims with
  | nil =>
    rw [finiteAnd_nil]
    constructor
    · intro _ c hc
      cases hc
    · intro _
      exact ⟨(derivationTop (T := T)).weakenCtx (Finset.empty_subset Γ)⟩
  | cons a as ih =>
    rw [finiteAnd_cons]
    constructor
    · rintro ⟨D⟩ c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact ⟨Derivation.andE₁ D⟩
      · exact ih.mp ⟨Derivation.andE₂ D⟩ c hmem
    · intro h
      rcases h a List.mem_cons_self with ⟨Da⟩
      rcases ih.mpr (fun c hc ↦ h c (List.mem_cons_of_mem a hc)) with ⟨Das⟩
      exact ⟨Derivation.andI Da Das⟩

/-- Deduction-theorem equivalence between a sub-claim implication `Γ ⊢ (⋀subClaims → G)` and
extending the context by `subClaims.toFinset`. -/
theorem derivableIn_finiteAnd_imp_iff {Γ : Ctx Atom} {subClaims : List (Proposition Atom)}
    {G : Proposition Atom} :
    DerivableIn (ND T) (Γ ⊢ ((⋀subClaims) → G)) ↔
      DerivableIn (ND T) ((Γ ∪ subClaims.toFinset) ⊢ G) := by
  constructor
  · rintro ⟨D⟩
    have hAll : ∀ c ∈ subClaims, DerivableIn (ND T) ((Γ ∪ subClaims.toFinset) ⊢ c) := by
      intro c hc
      exact ⟨Derivation.ass (Finset.mem_union_right Γ (List.mem_toFinset.mpr hc))⟩
    rcases (derivableIn_finiteAnd_iff (T := T)).mpr hAll with ⟨Dand⟩
    exact ⟨Derivation.impE (D.weakenCtx Finset.subset_union_left) Dand⟩
  · intro hDer
    induction subClaims generalizing Γ with
    | nil =>
      rw [finiteAnd_nil]
      have hΓ : Γ ∪ ([] : List (Proposition Atom)).toFinset = Γ := by simp
      rw [hΓ] at hDer
      exact derivableIn_imp_iff_insert.mpr
        (derivableIn_weaken_ctx hDer (Finset.subset_insert _ _))
    | cons a as ih =>
      rw [finiteAnd_cons]
      rw [derivableIn_imp_iff_insert]
      have hUnion : Γ ∪ (a :: as).toFinset = insert a Γ ∪ as.toFinset := by
        ext x
        simp
      rw [hUnion] at hDer
      rcases ih hDer with ⟨Das⟩
      have hConj : Derivation T (insert (a ∧ ⋀as) Γ) (a ∧ ⋀as) :=
        Derivation.ass (Finset.mem_insert_self _ _)
      have hA : DerivableIn (ND T) (insert (a ∧ ⋀as) Γ ⊢ a) := ⟨Derivation.andE₁ hConj⟩
      have hAs : DerivableIn (ND T) (insert (a ∧ ⋀as) Γ ⊢ ⋀as) := ⟨Derivation.andE₂ hConj⟩
      have hImp : DerivableIn (ND T) (insert (a ∧ ⋀as) Γ ⊢ (⋀as → G)) := by
        have hCut := derivableIn_cut hA (derivableIn_imp_iff_insert.mp ⟨Das⟩ |> fun _ ↦ ⟨Das⟩)
        have hEq : insert (a ∧ ⋀as) Γ ∪ Γ = insert (a ∧ ⋀as) Γ := by
          ext x
          simp
        rw [hEq] at hCut
        exact hCut
      rcases hImp with ⟨Dimp⟩
      rcases hAs with ⟨Dtail⟩
      exact ⟨Derivation.impE Dimp Dtail⟩

/-- Combined equivalence for an `ASSUME F PROVE G` parent claim supported by `subClaims`. -/
theorem derivableIn_assumeProve_subclaims_iff {Γ : Ctx Atom}
    {subClaims : List (Proposition Atom)} {c : AssumeProveClaim Atom} :
    DerivableIn (ND T) (Γ ⊢ ((⋀subClaims) → c.toProposition)) ↔
      DerivableIn (ND T) (insert c.premise (Γ ∪ subClaims.toFinset) ⊢ c.conclusion) := by
  rcases c with ⟨F, G⟩
  rw [AssumeProveClaim.toProposition_mk, derivableIn_finiteAnd_imp_iff, derivableIn_imp_iff_insert]

end NaturalDeductionEquivalences

section BooleanSoundness

variable {Atom : Type u} [DecidableEq Atom]

/-- Classical Boolean semantic soundness for `Cslib.Logic.PL.NaturalDeduction` over `CPL Atom`. -/
theorem derivation_cpl_sound {Γ : Ctx Atom} {A : Proposition Atom}
    (D : Derivation (CPL Atom) Γ A) : ValidInCtx Γ A := by
  rw [validInCtx_iff]
  induction D with
  | ax hA =>
    intro v _
    rcases hA with ⟨B, rfl⟩
    simp
  | ass hA =>
    intro v hv
    exact (modelsCtx_iff v _).mp hv _ hA
  | efq _ _ ih =>
    intro v hv
    have hbot := ih v hv
    simp at hbot
  | andI _ _ ih₁ ih₂ =>
    intro v hv
    simp [ih₁ v hv, ih₂ v hv]
  | andE₁ _ ih =>
    intro v hv
    have h := ih v hv
    simp only [evalProp_and, Bool.and_eq_true] at h
    exact h.1
  | andE₂ _ ih =>
    intro v hv
    have h := ih v hv
    simp only [evalProp_and, Bool.and_eq_true] at h
    exact h.2
  | orI₁ _ ih =>
    intro v hv
    simp [ih v hv]
  | orI₂ _ ih =>
    intro v hv
    simp [ih v hv]
  | orE _ _ _ ih₁ ih₂ ih₃ =>
    intro v hv
    have hor := ih₁ v hv
    simp only [evalProp_or, Bool.or_eq_true] at hor
    rcases hor with hA | hB
    · exact ih₂ v (hv.insert hA)
    · exact ih₃ v (hv.insert hB)
  | impI _ _ ih =>
    intro v hv
    rw [evalProp_imp]
    cases hA : evalProp v _
    · simp
    · simp only [Bool.not_true, Bool.false_or]
      exact ih v (hv.insert hA)
  | impE _ _ ih₁ ih₂ =>
    intro v hv
    have hImp := ih₁ v hv
    have hA := ih₂ v hv
    rw [evalProp_imp, hA] at hImp
    simpa using hImp

/-- Proof-irrelevant Boolean semantic soundness for `DerivableIn (ND (CPL Atom))`. -/
theorem derivableIn_cpl_sound {Γ : Ctx Atom} {A : Proposition Atom}
    (h : DerivableIn (ND (CPL Atom)) (Γ ⊢ A)) : ValidInCtx Γ A :=
  derivation_cpl_sound h.some

end BooleanSoundness

section HierarchicalProofSoundness

variable {Atom : Type u} [DecidableEq Atom] {DefId : Type v} {T : Set (Proposition Atom)}

/-- Soundness of recursive TLA+ proof trees (Section 2, `main.tex:456-472`): if the backend auto
checker and decomposition checker are sound with respect to `ND T`, then every proved proof tree
establishes its root claim in `ND T`. -/
theorem IsProved.derivableIn
    {verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool}
    {verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool}
    {Γ : Ctx Atom} {t : ProofTree Atom DefId}
    (hAutoSound : ∀ c d, verifyAuto Γ c d = true → DerivableIn (ND T) (Γ ⊢ c))
    (hDecompSound : ∀ c sub, verifyDecomp Γ c sub = true →
      DerivableIn (ND T) (Γ ⊢ ((⋀sub) → c)))
    (hProved : IsProved verifyAuto verifyDecomp Γ t) :
    DerivableIn (ND T) (Γ ⊢ t.rootClaim) := by
  induction hProved with
  | auto hAuto =>
    exact hAutoSound _ _ hAuto
  | @bySubclaims claim children _ hDecomp ih =>
    have hStep : DerivableIn (ND T) (Γ ⊢ ((⋀(children.map ProofTree.rootClaim)) → claim)) :=
      hDecompSound claim (children.map ProofTree.rootClaim) hDecomp
    have hSub : DerivableIn (ND T) (Γ ⊢ (⋀(children.map ProofTree.rootClaim))) := by
      rw [derivableIn_finiteAnd_iff]
      intro c hc
      rcases List.mem_map.mp hc with ⟨child, hmem, rfl⟩
      exact ih child hmem
    rcases hStep with ⟨Dstep⟩
    rcases hSub with ⟨Dsub⟩
    exact ⟨Derivation.impE Dstep Dsub⟩

/-- Every complete proof tree of obligation `obl` establishes `obl.goal` from `obl.context` in
`ND T` (Section 2, `main.tex:472`). -/
theorem IsCompleteProof.derivableIn
    {verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool}
    {verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool}
    {obl : ProofObligation Atom} {t : ProofTree Atom DefId}
    (hAutoSound : ∀ c d, verifyAuto obl.context c d = true →
      DerivableIn (ND T) (obl.context ⊢ c))
    (hDecompSound : ∀ c sub, verifyDecomp obl.context c sub = true →
      DerivableIn (ND T) (obl.context ⊢ ((⋀sub) → c)))
    (hComp : IsCompleteProof verifyAuto verifyDecomp obl t) :
    DerivableIn (ND T) (obl.context ⊢ obl.goal) := by
  rw [← hComp.rootClaim_eq]
  exact hComp.isProved.derivableIn hAutoSound hDecompSound

/-- Boolean semantic soundness corollary for complete hierarchical proofs under `CPL Atom`. -/
theorem IsCompleteProof.validInCtx
    {verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool}
    {verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool}
    {obl : ProofObligation Atom} {t : ProofTree Atom DefId}
    (hAutoSound : ∀ c d, verifyAuto obl.context c d = true →
      DerivableIn (ND (CPL Atom)) (obl.context ⊢ c))
    (hDecompSound : ∀ c sub, verifyDecomp obl.context c sub = true →
      DerivableIn (ND (CPL Atom)) (obl.context ⊢ ((⋀sub) → c)))
    (hComp : IsCompleteProof verifyAuto verifyDecomp obl t) :
    ValidInCtx obl.context obl.goal :=
  derivableIn_cpl_sound (hComp.derivableIn hAutoSound hDecompSound)

/-! ### Appendix A.1: Proof Context Management Optimization (`main.tex:865-882`) -/

/-- Soundness of context pruning (Appendix A.1, `main.tex:865-882`): a complete proof verified
against a pruned context `pContext ⊆ fullContext` yields a valid derivation under `fullContext`. -/
theorem IsCompleteProof.derivableIn_of_prunedContext
    {verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool}
    {verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool}
    {pContext fullContext : Ctx Atom} {goal : Proposition Atom} {t : ProofTree Atom DefId}
    (hSub : pContext ⊆ fullContext)
    (hAutoSound : ∀ c d, verifyAuto pContext c d = true → DerivableIn (ND T) (pContext ⊢ c))
    (hDecompSound : ∀ c sub, verifyDecomp pContext c sub = true →
      DerivableIn (ND T) (pContext ⊢ ((⋀sub) → c)))
    (hComp : IsCompleteProof verifyAuto verifyDecomp ⟨pContext, goal⟩ t) :
    DerivableIn (ND T) (fullContext ⊢ goal) :=
  derivableIn_weaken_ctx (hComp.derivableIn hAutoSound hDecompSound) hSub

omit [DecidableEq Atom] in
/-- If the backend checkers are monotone in the proof context, then `IsProved` transfers directly
from a pruned context `pContext` to any larger context `fullContext` (Appendix A.1). -/
theorem IsProved.weaken_ctx
    {verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool}
    {verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool}
    {pContext fullContext : Ctx Atom} {t : ProofTree Atom DefId}
    (hSub : pContext ⊆ fullContext)
    (hAutoMono : ∀ Γ₁ Γ₂ c d, Γ₁ ⊆ Γ₂ → verifyAuto Γ₁ c d = true → verifyAuto Γ₂ c d = true)
    (hDecompMono : ∀ Γ₁ Γ₂ c sub, Γ₁ ⊆ Γ₂ →
      verifyDecomp Γ₁ c sub = true → verifyDecomp Γ₂ c sub = true)
    (hProved : IsProved verifyAuto verifyDecomp pContext t) :
    IsProved verifyAuto verifyDecomp fullContext t := by
  induction hProved with
  | auto h => exact .auto (hAutoMono pContext fullContext _ _ hSub h)
  | bySubclaims _ hD ih => exact .bySubclaims ih (hDecompMono pContext fullContext _ _ hSub hD)

/-! ### Appendix A.6: Falsification for Sub-Claim Validation (`main.tex:1119-1124`) -/

/-- Soundness of falsification rejection (Appendix A.6, `main.tex:1119-1124`): if the context `Γ`
is `T`-consistent and a sub-claim `c` is falsified (`Γ ⊢ ¬c`), then no sound backend prover can
verify any hierarchical proof tree whose immediate children include a node for `c`. -/
theorem not_isProved_bySubclaims_of_refutable_subclaim
    {verifyAuto : Ctx Atom → Proposition Atom → ProofDirective Atom DefId → Bool}
    {verifyDecomp : Ctx Atom → Proposition Atom → List (Proposition Atom) → Bool}
    {Γ : Ctx Atom} {goal : Proposition Atom} {children : List (ProofTree Atom DefId)}
    {badChild : ProofTree Atom DefId}
    (hConsistent : ¬ DerivableIn (ND T) (Γ ⊢ ⊥))
    (hAutoSound : ∀ c d, verifyAuto Γ c d = true → DerivableIn (ND T) (Γ ⊢ c))
    (hDecompSound : ∀ c sub, verifyDecomp Γ c sub = true →
      DerivableIn (ND T) (Γ ⊢ ((⋀sub) → c)))
    (hMem : badChild ∈ children)
    (hFalsified : DerivableIn (ND T) (Γ ⊢ (¬badChild.rootClaim))) :
    ¬ IsProved verifyAuto verifyDecomp Γ (.bySubclaims goal children) := by
  intro hProved
  cases hProved with
  | bySubclaims hChildren _ =>
    have hBadProved : DerivableIn (ND T) (Γ ⊢ badChild.rootClaim) :=
      (hChildren badChild hMem).derivableIn hAutoSound hDecompSound
    rcases hBadProved with ⟨Dgood⟩
    rcases hFalsified with ⟨Dneg⟩
    exact hConsistent ⟨Derivation.impE Dneg Dgood⟩

/-- Vacuous decomposition phenomenon (analyzing Appendix A.6, `main.tex:1119-1124`): if a
sub-claim `c ∈ subClaims` is falsifiable (`Γ ⊢ ¬c`), then `Γ ⊢ (⋀subClaims → G)` is derivable
for *every* goal `G` (even `G = ⊥`), so decomposition validity `VerifyDecomp` alone cannot detect
falsifiable sub-claims. -/
theorem derivableIn_vacuous_decomp_of_refutable
    {Γ : Ctx Atom} {subClaims : List (Proposition Atom)} {c G : Proposition Atom}
    (hMem : c ∈ subClaims)
    (hFalsified : DerivableIn (ND T) (Γ ⊢ (¬c))) :
    DerivableIn (ND T) (Γ ⊢ ((⋀subClaims) → G)) := by
  rw [derivableIn_finiteAnd_imp_iff]
  rcases hFalsified with ⟨Dneg⟩
  have hC : Derivation T (Γ ∪ subClaims.toFinset) c :=
    Derivation.ass (Finset.mem_union_right Γ (List.mem_toFinset.mpr hMem))
  have hBot : Derivation T (Γ ∪ subClaims.toFinset) ⊥ :=
    Derivation.impE (Dneg.weakenCtx Finset.subset_union_left) hC
  exact ⟨Derivation.efq G hBot⟩

end HierarchicalProofSoundness

end Papers.arxiv_2512_09758

end
