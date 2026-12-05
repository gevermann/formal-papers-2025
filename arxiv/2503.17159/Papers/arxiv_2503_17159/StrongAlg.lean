module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonte Deakin and Ian Shillito,
   "Bi-intuitionistic logics through the abstract algebraic logic lens", arXiv:2503.17159v1
   (DeakinShillito.tex), https://arxiv.org/abs/2503.17159.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Logic.AlgebraicLogic.Algebraizability
public import Papers.arxiv_2503_17159.Syntax

/-!
# Algebraizability of Strong Bi-Intuitionistic Logic `sBIL`

This module situates strong bi-intuitionistic logic `sBIL` (the sentential logic wrapping
`sBIHPrv`) in the Leibniz hierarchy and establishes that the variety `biHeytingClass` of
bi-Heyting algebras is its equivalent algebraic semantics.

## Main declarations

- `Papers.arxiv_2503_17159.sBIL`, `Papers.arxiv_2503_17159.sBIL_def`,
  `Papers.arxiv_2503_17159.sBIL_entails_iff`,
  `Papers.arxiv_2503_17159.isFinitary_sBIL`: `sBIHPrv` packaged as a finitary
  `SententialLogic biIntLang`.
- `Papers.arxiv_2503_17159.isImplicative_sBIL`,
  `Papers.arxiv_2503_17159.isFinitelyAlgebraizable_sBIL_implicative`,
  `Papers.arxiv_2503_17159.sBIL_interderivable_biimp_pair`: Rasiowa–Sikorski implicativity
  of `sBIL`, finite algebraizability via `τ(x) = {(x, x → x)}` and `Δ(x, y) = {x → y, y → x}`,
  and interderivability of `{φ ↔ ψ}` with `{φ → ψ, ψ → φ}`.
- `Papers.arxiv_2503_17159.BiIntFormula.realize_biIntAxiom_eq_top`,
  `Papers.arxiv_2503_17159.sBIHPrv.eqConseq_biHeytingClass`: algebraic soundness of
  `BiIntAxiom` and `sBIHPrv` over `biHeytingClass`.
- `Papers.arxiv_2503_17159.sEquiv`, `Papers.arxiv_2503_17159.sLindenbaumCongruence`,
  `Papers.arxiv_2503_17159.SLindenbaum`,
  `Papers.arxiv_2503_17159.SLindenbaum.instBiheytingAlgebra`,
  `Papers.arxiv_2503_17159.SLindenbaum.biIntStructure_eq`,
  `Papers.arxiv_2503_17159.SLindenbaum.eval_eq_quotMk`,
  `Papers.arxiv_2503_17159.SLindenbaum.mem_biHeytingClass`,
  `Papers.arxiv_2503_17159.SLindenbaum.ulift_mem_biHeytingClass`: Lindenbaum–Tarski bi-Heyting
  algebra `LT_s Γ`, quotient truth lemma, and membership in `biHeytingClass`.
- `Papers.arxiv_2503_17159.sBIHPrv.complete_biHeytingClass`,
  `Papers.arxiv_2503_17159.biIntTau`, `Papers.arxiv_2503_17159.biIntDelta`,
  `Papers.arxiv_2503_17159.sBIHPrv.alg3`, `Papers.arxiv_2503_17159.sBIL_alg3`,
  `Papers.arxiv_2503_17159.biHeytingClass.alg4`,
  `Papers.arxiv_2503_17159.biHeytingClass_alg4`, `Papers.arxiv_2503_17159.sBIL_alg1`,
  `Papers.arxiv_2503_17159.sBIL_alg2`, `Papers.arxiv_2503_17159.hasAlgebraizingPair_sBIL`,
  `Papers.arxiv_2503_17159.isFinitelyAlgebraizableWrt_sBIL_biHeytingClass`,
  `Papers.arxiv_2503_17159.isEquivAlgSemantics_sBIL_biHeytingClass`: algebraic completeness,
  `(ALG1)`–`(ALG4)`, finite algebraizability of `sBIL` with respect to `biHeytingClass`, and
  identification of `biHeytingClass` as the equivalent algebraic semantics of `sBIL`.

## Source correspondence

- `DeakinShillito.tex` (`arXiv:2503.17159v1`, Subsec. 4.2):
  - `\label{prop:strongimp}`: `Papers.arxiv_2503_17159.isImplicative_sBIL`,
    `Papers.arxiv_2503_17159.isFinitelyAlgebraizable_sBIL_implicative`.
  - `\label{prop:alg3}` (first): `Papers.arxiv_2503_17159.sBIHPrv.alg3`,
    `Papers.arxiv_2503_17159.sBIL_alg3`.
  - `\label{prop:alg4}`: `Papers.arxiv_2503_17159.biHeytingClass.alg4`,
    `Papers.arxiv_2503_17159.biHeytingClass_alg4`.
  - `\label{prop:sound}`: `Papers.arxiv_2503_17159.BiIntFormula.realize_biIntAxiom_eq_top`,
    `Papers.arxiv_2503_17159.sBIHPrv.eqConseq_biHeytingClass`.
  - `\label{def:LTalg}`: `Papers.arxiv_2503_17159.sEquiv`,
    `Papers.arxiv_2503_17159.sLindenbaumCongruence`,
    `Papers.arxiv_2503_17159.SLindenbaum`,
    `Papers.arxiv_2503_17159.SLindenbaum.instBiheytingAlgebra`,
    `Papers.arxiv_2503_17159.SLindenbaum.biIntStructure_eq`.
  - `\label{lem:algtrulem}`: `Papers.arxiv_2503_17159.SLindenbaum.eval_eq_quotMk`.
  - `\label{prop:compl}`: `Papers.arxiv_2503_17159.sBIHPrv.complete_biHeytingClass`.
  - `\label{prop:alg3}` (second, `(ALG1)`): `Papers.arxiv_2503_17159.sBIL_alg1`.
  - `\label{prop:alg3}` (third, `(ALG2)`): `Papers.arxiv_2503_17159.sBIL_alg2`.
  - `\label{thm:algbiha}`: `Papers.arxiv_2503_17159.hasAlgebraizingPair_sBIL`,
    `Papers.arxiv_2503_17159.isFinitelyAlgebraizableWrt_sBIL_biHeytingClass`.
  - `\label{cor:biheytingequivalg}`:
    `Papers.arxiv_2503_17159.isEquivAlgSemantics_sBIL_biHeytingClass`.

## Formalization Notes

- In `DeakinShillito.tex` (`arXiv:2503.17159v1`, Definition 4.9,
  line 1520), the equivalence relation modulo `Γ` is written using the common-derivation symbol
  `⊢_i`; for arbitrary `Γ`, congruence of exclusion `≺` holds only in `sBIL` (`sBIHPrv`), so we
  formalize `sEquiv Γ φ ψ := sBIHPrv Γ (φ.biimp ψ)`.
- In the same TeX source (lines 1361, 1613, 1622), `\label{prop:alg3}` is reused three times
  for `(ALG3)`, `(ALG1)`, and `(ALG2)`.
-/

@[expose] public section

universe w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

namespace Papers.arxiv_2503_17159

/-! ### 1. Strong Bi-Intuitionistic Sentential Logic `sBIL` -/

section SententialLogic

/-- Strong bi-intuitionistic logic `sBIL` as a `SententialLogic biIntLang` wrapping `sBIHPrv`. -/
def sBIL : SententialLogic biIntLang :=
  SententialLogic.mkOfEntails sBIHPrv
    (fun h ↦ sBIHPrv.el h)
    (fun h hsub ↦ sBIHPrv.mono hsub h)
    (fun h hΔ ↦ sBIHPrv.cut h hΔ)
    (fun σ h ↦ sBIHPrv.subst h σ)

/-- Definitional equality for `sBIL`. -/
theorem sBIL_def :
    sBIL = SententialLogic.mkOfEntails sBIHPrv
      (fun h ↦ sBIHPrv.el h)
      (fun h hsub ↦ sBIHPrv.mono hsub h)
      (fun h hΔ ↦ sBIHPrv.cut h hΔ)
      (fun σ h ↦ sBIHPrv.subst h σ) := rfl

@[simp, grind =] theorem sBIL_entails_iff (Γ : Set BiIntFormula) (φ : BiIntFormula) :
    sBIL.entails Γ φ ↔ sBIHPrv Γ φ := Iff.rfl

/-- `sBIL` is finitary. -/
theorem isFinitary_sBIL : sBIL.IsFinitary := fun _ _ h ↦ sBIHPrv.isFinitary h

end SententialLogic

/-! ### 2. Implicativity and Finite Algebraizability of `sBIL` -/

section Implicative

private lemma impTerm_impOp_eq (φ ψ : BiIntFormula) : impTerm impOp φ ψ = φ.imp ψ := by
  rw [impTerm_def, BiIntFormula.imp_def, Functions.apply₂]
  congr 1
  funext i
  fin_cases i <;> rfl

private lemma sBIHPrv_and_mono {Γ : Set BiIntFormula} {φ₁ φ₂ ψ₁ ψ₂ : BiIntFormula}
    (hφ : sBIHPrv Γ (φ₁.imp φ₂)) (hψ : sBIHPrv Γ (ψ₁.imp ψ₂)) :
    sBIHPrv Γ ((φ₁.and ψ₁).imp (φ₂.and ψ₂)) :=
  sBIHPrv.mp
    (sBIHPrv.imp_trans (sBIHPrv.ax (.a7 φ₁ ψ₁)) hψ)
    (sBIHPrv.mp
      (sBIHPrv.imp_trans (sBIHPrv.ax (.a6 φ₁ ψ₁)) hφ)
      (sBIHPrv.ax (.a8 φ₂ ψ₂ (φ₁.and ψ₁))))

/-- Congruence of conjunction with respect to bi-implication in `sBIHPrv`. -/
theorem sBIHPrv.and_congr {Γ : Set BiIntFormula} {φ₁ φ₂ ψ₁ ψ₂ : BiIntFormula}
    (hφ : sBIHPrv Γ (φ₁.biimp φ₂)) (hψ : sBIHPrv Γ (ψ₁.biimp ψ₂)) :
    sBIHPrv Γ ((φ₁.and ψ₁).biimp (φ₂.and ψ₂)) :=
  sBIHPrv.and_intro
    (sBIHPrv_and_mono (sBIHPrv.and_elim_left hφ) (sBIHPrv.and_elim_left hψ))
    (sBIHPrv_and_mono (sBIHPrv.and_elim_right hφ) (sBIHPrv.and_elim_right hψ))

private lemma sBIHPrv_or_mono {Γ : Set BiIntFormula} {φ₁ φ₂ ψ₁ ψ₂ : BiIntFormula}
    (hφ : sBIHPrv Γ (φ₁.imp φ₂)) (hψ : sBIHPrv Γ (ψ₁.imp ψ₂)) :
    sBIHPrv Γ ((φ₁.or ψ₁).imp (φ₂.or ψ₂)) :=
  sBIHPrv.mp
    (sBIHPrv.imp_trans hψ (sBIHPrv.ax (.a4 φ₂ ψ₂)))
    (sBIHPrv.mp
      (sBIHPrv.imp_trans hφ (sBIHPrv.ax (.a3 φ₂ ψ₂)))
      (sBIHPrv.ax (.a5 φ₁ ψ₁ (φ₂.or ψ₂))))

/-- Congruence of disjunction with respect to bi-implication in `sBIHPrv`. -/
theorem sBIHPrv.or_congr {Γ : Set BiIntFormula} {φ₁ φ₂ ψ₁ ψ₂ : BiIntFormula}
    (hφ : sBIHPrv Γ (φ₁.biimp φ₂)) (hψ : sBIHPrv Γ (ψ₁.biimp ψ₂)) :
    sBIHPrv Γ ((φ₁.or ψ₁).biimp (φ₂.or ψ₂)) :=
  sBIHPrv.and_intro
    (sBIHPrv_or_mono (sBIHPrv.and_elim_left hφ) (sBIHPrv.and_elim_left hψ))
    (sBIHPrv_or_mono (sBIHPrv.and_elim_right hφ) (sBIHPrv.and_elim_right hψ))

private lemma func_top_eq (xs : Fin 0 → BiIntFormula) :
    Term.func topOp xs = BiIntFormula.top := by
  rw [BiIntFormula.top_def]
  exact congrArg (Term.func topOp) (funext finZeroElim)

private lemma func_bot_eq (xs : Fin 0 → BiIntFormula) :
    Term.func botOp xs = BiIntFormula.bot := by
  rw [BiIntFormula.bot_def]
  exact congrArg (Term.func botOp) (funext finZeroElim)

private lemma func_and_eq (xs : Fin 2 → BiIntFormula) :
    Term.func andOp xs = (xs 0).and (xs 1) := by
  rw [BiIntFormula.and_def, Functions.apply₂]
  exact congrArg (Term.func andOp) (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)))

private lemma func_or_eq (xs : Fin 2 → BiIntFormula) :
    Term.func orOp xs = (xs 0).or (xs 1) := by
  rw [BiIntFormula.or_def, Functions.apply₂]
  exact congrArg (Term.func orOp) (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)))

private lemma func_imp_eq (xs : Fin 2 → BiIntFormula) :
    Term.func impOp xs = (xs 0).imp (xs 1) := by
  rw [BiIntFormula.imp_def, Functions.apply₂]
  exact congrArg (Term.func impOp) (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)))

private lemma func_excl_eq (xs : Fin 2 → BiIntFormula) :
    Term.func exclOp xs = (xs 0).excl (xs 1) := by
  rw [BiIntFormula.excl_def, Functions.apply₂]
  exact congrArg (Term.func exclOp) (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)))

/-- Strong bi-intuitionistic logic `sBIL` is an implicative logic with respect to `impOp`. -/
theorem isImplicative_sBIL : IsImplicative sBIL impOp where
  il1 φ := by
    rw [sBIL_entails_iff, impTerm_impOp_eq]
    exact sBIHPrv.imp_refl ∅ φ
  il2 φ ψ χ := by
    rw [sBIL_entails_iff, impTerm_impOp_eq, impTerm_impOp_eq, impTerm_impOp_eq]
    exact sBIHPrv.imp_trans
      (sBIHPrv.el (Set.mem_insert _ _))
      (sBIHPrv.el (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  il3 {n} f xs ys := by
    rw [sBIL_entails_iff, impTerm_impOp_eq]
    cases f with
    | top =>
      rw [func_top_eq, func_top_eq]
      exact sBIHPrv.imp_refl _ _
    | bot =>
      rw [func_bot_eq, func_bot_eq]
      exact sBIHPrv.imp_refl _ _
    | and =>
      rw [func_and_eq, func_and_eq]
      let Γ₀ : Set BiIntFormula :=
        (⋃ i : Fin 2, {impTerm impOp (xs i) (ys i)}) ∪
          (⋃ i : Fin 2, {impTerm impOp (ys i) (xs i)})
      have h0 : sBIHPrv Γ₀ (BiIntFormula.imp (xs 0) (ys 0)) := by
        rw [← impTerm_impOp_eq]
        exact sBIHPrv.el (Or.inl (Set.mem_iUnion.mpr ⟨0, Set.mem_singleton _⟩))
      have h1 : sBIHPrv Γ₀ (BiIntFormula.imp (xs 1) (ys 1)) := by
        rw [← impTerm_impOp_eq]
        exact sBIHPrv.el (Or.inl (Set.mem_iUnion.mpr ⟨1, Set.mem_singleton _⟩))
      exact sBIHPrv_and_mono h0 h1
    | or =>
      rw [func_or_eq, func_or_eq]
      let Γ₀ : Set BiIntFormula :=
        (⋃ i : Fin 2, {impTerm impOp (xs i) (ys i)}) ∪
          (⋃ i : Fin 2, {impTerm impOp (ys i) (xs i)})
      have h0 : sBIHPrv Γ₀ (BiIntFormula.imp (xs 0) (ys 0)) := by
        rw [← impTerm_impOp_eq]
        exact sBIHPrv.el (Or.inl (Set.mem_iUnion.mpr ⟨0, Set.mem_singleton _⟩))
      have h1 : sBIHPrv Γ₀ (BiIntFormula.imp (xs 1) (ys 1)) := by
        rw [← impTerm_impOp_eq]
        exact sBIHPrv.el (Or.inl (Set.mem_iUnion.mpr ⟨1, Set.mem_singleton _⟩))
      exact sBIHPrv_or_mono h0 h1
    | imp =>
      rw [func_imp_eq, func_imp_eq]
      let Γ₀ : Set BiIntFormula :=
        (⋃ i : Fin 2, {impTerm impOp (xs i) (ys i)}) ∪
          (⋃ i : Fin 2, {impTerm impOp (ys i) (xs i)})
      have h0 : sBIHPrv Γ₀ (BiIntFormula.biimp (xs 0) (ys 0)) := by
        refine sBIHPrv.and_intro ?_ ?_ <;> rw [← impTerm_impOp_eq]
        · exact sBIHPrv.el (Or.inl (Set.mem_iUnion.mpr ⟨0, Set.mem_singleton _⟩))
        · exact sBIHPrv.el (Or.inr (Set.mem_iUnion.mpr ⟨0, Set.mem_singleton _⟩))
      have h1 : sBIHPrv Γ₀ (BiIntFormula.biimp (xs 1) (ys 1)) := by
        refine sBIHPrv.and_intro ?_ ?_ <;> rw [← impTerm_impOp_eq]
        · exact sBIHPrv.el (Or.inl (Set.mem_iUnion.mpr ⟨1, Set.mem_singleton _⟩))
        · exact sBIHPrv.el (Or.inr (Set.mem_iUnion.mpr ⟨1, Set.mem_singleton _⟩))
      exact sBIHPrv.and_elim_left (sBIHPrv.imp_congr h0 h1)
    | excl =>
      rw [func_excl_eq, func_excl_eq]
      let Γ₀ : Set BiIntFormula :=
        (⋃ i : Fin 2, {impTerm impOp (xs i) (ys i)}) ∪
          (⋃ i : Fin 2, {impTerm impOp (ys i) (xs i)})
      have h0 : sBIHPrv Γ₀ (BiIntFormula.imp (xs 0) (ys 0)) := by
        rw [← impTerm_impOp_eq]
        exact sBIHPrv.el (Or.inl (Set.mem_iUnion.mpr ⟨0, Set.mem_singleton _⟩))
      have h1 : sBIHPrv Γ₀ (BiIntFormula.imp (ys 1) (xs 1)) := by
        rw [← impTerm_impOp_eq]
        exact sBIHPrv.el (Or.inr (Set.mem_iUnion.mpr ⟨1, Set.mem_singleton _⟩))
      exact sBIHPrv.imp_trans (sBIHPrv.excl_mono_left h0) (sBIHPrv.excl_mono_right h1)
  il4 φ ψ := by
    rw [sBIL_entails_iff, impTerm_impOp_eq]
    exact sBIHPrv.mp
      (sBIHPrv.el (Set.mem_insert _ _))
      (sBIHPrv.el (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  il5 φ ψ := by
    rw [sBIL_entails_iff, impTerm_impOp_eq]
    exact sBIHPrv.mp (sBIHPrv.el (Set.mem_singleton _)) (sBIHPrv.ax (.a1 φ ψ))

/-- `sBIL` is finitely algebraizable (in every universe `w`) via its implicative structure
with `τ(x) = {(x, x → x)}` and `Δ(x, y) = {x → y, y → x}`. -/
theorem isFinitelyAlgebraizable_sBIL_implicative : IsFinitelyAlgebraizable.{0, 0, w} sBIL :=
  isImplicative_sBIL.isFinitelyAlgebraizable_zero

/-- Interderivability `{φ ↔ ψ} ⊣⊢_{sBIL} {φ → ψ, ψ → φ}` justifying `{x ↔ y}` as a singleton
equivalence formula in place of `{x → y, y → x}`. -/
theorem sBIL_interderivable_biimp_pair (φ ψ : BiIntFormula) :
    sBIL.Interderivable {φ.biimp ψ} {φ.imp ψ, ψ.imp φ} := by
  refine ⟨?_, ?_⟩
  · intro χ hχ
    rw [sBIL_entails_iff]
    rcases Set.mem_insert_iff.mp hχ with rfl | hχ'
    · exact sBIHPrv.and_elim_left (sBIHPrv.el (Set.mem_singleton _))
    · rw [Set.mem_singleton_iff.mp hχ']
      exact sBIHPrv.and_elim_right (sBIHPrv.el (Set.mem_singleton _))
  · intro χ hχ
    rw [Set.mem_singleton_iff.mp hχ, sBIL_entails_iff]
    exact sBIHPrv.and_intro
      (sBIHPrv.el (Set.mem_insert _ _))
      (sBIHPrv.el (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

end Implicative

/-! ### 3. Algebraic Soundness over `biHeytingClass` -/

section Soundness

/-- Every axiom instance `BiIntAxiom φ` evaluates to `⊤` in any bi-Heyting algebra under
`biIntStructureOfBiheyting α`. -/
theorem BiIntFormula.realize_biIntAxiom_eq_top {α : Type w} [BiheytingAlgebra α]
    {φ : BiIntFormula} (h : BiIntAxiom φ) (v : ℕ → α) :
    @Term.realize biIntLang α (biIntStructureOfBiheyting α) ℕ v φ = ⊤ := by
  let _ : biIntLang.Structure α := biIntStructureOfBiheyting α
  rw [← @top_le_iff α _]
  cases h with
  | a1 φ ψ =>
    rw [BiIntFormula.realize_imp, BiIntFormula.realize_imp, le_himp_iff, top_inf_eq]
    exact le_himp
  | a2 φ ψ χ =>
    simp only [BiIntFormula.realize_imp, le_himp_iff, top_inf_eq]
    have h1 : (φ.realize v ⇨ ψ.realize v ⇨ χ.realize v) ⊓ (φ.realize v ⇨ ψ.realize v) ⊓
        φ.realize v ≤ (ψ.realize v ⇨ χ.realize v) ⊓ ψ.realize v := by
      refine le_inf ?_ ?_
      · have ha := inf_le_inf_right (φ.realize v)
          (inf_le_left : (φ.realize v ⇨ ψ.realize v ⇨ χ.realize v) ⊓
            (φ.realize v ⇨ ψ.realize v) ≤ φ.realize v ⇨ ψ.realize v ⇨ χ.realize v)
        exact ha.trans himp_inf_le
      · have hb := inf_le_inf_right (φ.realize v)
          (inf_le_right : (φ.realize v ⇨ ψ.realize v ⇨ χ.realize v) ⊓
            (φ.realize v ⇨ ψ.realize v) ≤ φ.realize v ⇨ ψ.realize v)
        exact hb.trans himp_inf_le
    exact h1.trans himp_inf_le
  | a3 φ ψ =>
    rw [BiIntFormula.realize_imp, BiIntFormula.realize_or, le_himp_iff, top_inf_eq]
    exact le_sup_left
  | a4 φ ψ =>
    rw [BiIntFormula.realize_imp, BiIntFormula.realize_or, le_himp_iff, top_inf_eq]
    exact le_sup_right
  | a5 φ ψ χ =>
    simp only [BiIntFormula.realize_imp, BiIntFormula.realize_or, le_himp_iff, top_inf_eq]
    rw [inf_sup_left]
    refine sup_le ?_ ?_
    · have h1 : (φ.realize v ⇨ χ.realize v) ⊓ (ψ.realize v ⇨ χ.realize v) ⊓ φ.realize v ≤
          (φ.realize v ⇨ χ.realize v) ⊓ φ.realize v := inf_le_inf_right _ inf_le_left
      exact h1.trans himp_inf_le
    · have h1 : (φ.realize v ⇨ χ.realize v) ⊓ (ψ.realize v ⇨ χ.realize v) ⊓ ψ.realize v ≤
          (ψ.realize v ⇨ χ.realize v) ⊓ ψ.realize v := inf_le_inf_right _ inf_le_right
      exact h1.trans himp_inf_le
  | a6 φ ψ =>
    rw [BiIntFormula.realize_imp, BiIntFormula.realize_and, le_himp_iff, top_inf_eq]
    exact inf_le_left
  | a7 φ ψ =>
    rw [BiIntFormula.realize_imp, BiIntFormula.realize_and, le_himp_iff, top_inf_eq]
    exact inf_le_right
  | a8 φ ψ χ =>
    simp only [BiIntFormula.realize_imp, BiIntFormula.realize_and, le_himp_iff, top_inf_eq]
    refine le_inf ?_ ?_
    · have h1 : (χ.realize v ⇨ φ.realize v) ⊓ (χ.realize v ⇨ ψ.realize v) ⊓ χ.realize v ≤
          (χ.realize v ⇨ φ.realize v) ⊓ χ.realize v := inf_le_inf_right _ inf_le_left
      exact h1.trans himp_inf_le
    · have h1 : (χ.realize v ⇨ φ.realize v) ⊓ (χ.realize v ⇨ ψ.realize v) ⊓ χ.realize v ≤
          (χ.realize v ⇨ ψ.realize v) ⊓ χ.realize v := inf_le_inf_right _ inf_le_right
      exact h1.trans himp_inf_le
  | a9 φ =>
    rw [BiIntFormula.realize_imp, BiIntFormula.realize_bot, le_himp_iff, top_inf_eq]
    exact bot_le
  | a10 φ =>
    rw [BiIntFormula.realize_imp, BiIntFormula.realize_top, le_himp_iff, top_inf_eq]
    exact le_top
  | a11 φ ψ =>
    rw [BiIntFormula.realize_imp, BiIntFormula.realize_or, BiIntFormula.realize_excl,
      le_himp_iff, top_inf_eq]
    exact le_sup_sdiff
  | a12 φ ψ =>
    rw [BiIntFormula.realize_imp, BiIntFormula.realize_excl, BiIntFormula.realize_wneg,
      BiIntFormula.realize_imp, le_himp_iff, top_inf_eq, sdiff_le_iff]
    have h2 : φ.realize v \ (￢(φ.realize v ⇨ ψ.realize v)) ≤
        φ.realize v ⊓ ￢(￢(φ.realize v ⇨ ψ.realize v)) := sdiff_le_inf_hnot
    have h3 : φ.realize v ⊓ ￢(￢(φ.realize v ⇨ ψ.realize v)) ≤
        φ.realize v ⊓ (φ.realize v ⇨ ψ.realize v) := inf_le_inf_left _ hnot_hnot_le
    rw [sup_comm, ← sdiff_le_iff]
    exact h2.trans (h3.trans inf_himp_le)
  | a13 φ ψ χ =>
    simp only [BiIntFormula.realize_imp, BiIntFormula.realize_excl, BiIntFormula.realize_or,
      le_himp_iff, top_inf_eq, sdiff_le_iff]
    calc φ.realize v
      _ ≤ (ψ.realize v ⊔ χ.realize v) ⊔ (φ.realize v \ (ψ.realize v ⊔ χ.realize v)) :=
        le_sup_sdiff
      _ = ψ.realize v ⊔ (χ.realize v ⊔ (φ.realize v \ (ψ.realize v ⊔ χ.realize v))) :=
        sup_assoc _ _ _
  | a14 φ ψ =>
    simp only [BiIntFormula.realize_imp, BiIntFormula.realize_neg, BiIntFormula.realize_excl,
      le_himp_iff, top_inf_eq]
    have hle : φ.realize v ≤ (φ.realize v \ ψ.realize v)ᶜᶜ ⊔ ψ.realize v :=
      le_sup_sdiff.trans (sup_le le_sup_right (le_compl_compl.trans le_sup_left))
    have h1 := inf_le_inf_left (φ.realize v \ ψ.realize v)ᶜ hle
    rw [inf_sup_left, inf_compl_eq_bot, bot_sup_eq] at h1
    exact h1.trans inf_le_right

/-- Algebraic soundness of `sBIHPrv` over `biHeytingClass`:
`sBIHPrv Γ φ` implies `{γ = ⊤ | γ ∈ Γ} ⊨_{biHeytingClass} φ = ⊤`. -/
theorem sBIHPrv.eqConseq_biHeytingClass {Γ : Set BiIntFormula} {φ : BiIntFormula}
    (h : sBIHPrv Γ φ) :
    EqConseq biHeytingClass.{w} ((fun γ ↦ (γ, BiIntFormula.top)) '' Γ) (φ, BiIntFormula.top) := by
  intro A hA v hv
  rcases mem_biHeytingClass_iff.mp hA with ⟨inst, hstr⟩
  let _ : BiheytingAlgebra A := inst
  have hreal : ∀ t : BiIntFormula,
      @Term.realize biIntLang A A.str ℕ v t =
        @Term.realize biIntLang A (biIntStructureOfBiheyting A) ℕ v t := fun t ↦ by
    rw [← hstr]
  rw [hreal φ, hreal BiIntFormula.top, BiIntFormula.realize_top]
  induction h with
  | ax hax => exact BiIntFormula.realize_biIntAxiom_eq_top hax v
  | el hel =>
    have hγ := hv (_, BiIntFormula.top) ⟨_, hel, rfl⟩
    dsimp only at hγ
    rw [hreal _, hreal BiIntFormula.top, BiIntFormula.realize_top] at hγ
    exact hγ
  | mp _ _ ih₁ ih₂ =>
    have h1 := ih₁
    have h2 := ih₂
    rw [BiIntFormula.realize_imp, h1, top_himp] at h2
    exact h2
  | sDN _ ih =>
    have h1 := ih
    rw [BiIntFormula.realize_dn, h1, hnot_top, compl_bot]

end Soundness

/-! ### 4. Lindenbaum–Tarski Algebra `LT_s Γ` -/

section LindenbaumTarski

/-- Strong bi-intuitionistic equivalence modulo `Γ`: `sBIHPrv Γ (φ ↔ ψ)`. -/
def sEquiv (Γ : Set BiIntFormula) (φ ψ : BiIntFormula) : Prop :=
  sBIHPrv Γ (φ.biimp ψ)

/-- Definitional equality for `sEquiv`. -/
theorem sEquiv_def (Γ : Set BiIntFormula) (φ ψ : BiIntFormula) :
    sEquiv Γ φ ψ = sBIHPrv Γ (φ.biimp ψ) := rfl

@[simp, grind =] theorem sEquiv_iff (Γ : Set BiIntFormula) (φ ψ : BiIntFormula) :
    sEquiv Γ φ ψ ↔ sBIHPrv Γ (φ.biimp ψ) := Iff.rfl

private lemma sEquiv_equivalence (Γ : Set BiIntFormula) : Equivalence (sEquiv Γ) :=
  ⟨fun φ ↦ sBIHPrv.biimp_refl Γ φ,
   fun h ↦ sBIHPrv.biimp_symm h,
   fun h₁ h₂ ↦ sBIHPrv.biimp_trans h₁ h₂⟩

private lemma funMap_term_top (x : Fin 0 → BiIntFormula) :
    @Structure.funMap biIntLang BiIntFormula _ 0 topOp x = BiIntFormula.top :=
  func_top_eq x

private lemma funMap_term_bot (x : Fin 0 → BiIntFormula) :
    @Structure.funMap biIntLang BiIntFormula _ 0 botOp x = BiIntFormula.bot :=
  func_bot_eq x

private lemma funMap_term_and (x : Fin 2 → BiIntFormula) :
    @Structure.funMap biIntLang BiIntFormula _ 2 andOp x = (x 0).and (x 1) :=
  func_and_eq x

private lemma funMap_term_or (x : Fin 2 → BiIntFormula) :
    @Structure.funMap biIntLang BiIntFormula _ 2 orOp x = (x 0).or (x 1) :=
  func_or_eq x

private lemma funMap_term_imp (x : Fin 2 → BiIntFormula) :
    @Structure.funMap biIntLang BiIntFormula _ 2 impOp x = (x 0).imp (x 1) :=
  func_imp_eq x

private lemma funMap_term_excl (x : Fin 2 → BiIntFormula) :
    @Structure.funMap biIntLang BiIntFormula _ 2 exclOp x = (x 0).excl (x 1) :=
  func_excl_eq x

/-- The `biIntLang`-congruence on `BiIntFormula` determined by `sEquiv Γ`. -/
def sLindenbaumCongruence (Γ : Set BiIntFormula) : biIntLang.Congruence BiIntFormula where
  toSetoid := ⟨sEquiv Γ,
    ⟨fun φ ↦ sBIHPrv.biimp_refl Γ φ,
     fun h ↦ sBIHPrv.biimp_symm h,
     fun h₁ h₂ ↦ sBIHPrv.biimp_trans h₁ h₂⟩⟩
  fun_equiv' {n} f {x y} h := by
    cases f with
    | top =>
      rw [funMap_term_top, funMap_term_top]
      exact sBIHPrv.biimp_refl Γ _
    | bot =>
      rw [funMap_term_bot, funMap_term_bot]
      exact sBIHPrv.biimp_refl Γ _
    | and =>
      rw [funMap_term_and, funMap_term_and]
      exact sBIHPrv.and_congr (h 0) (h 1)
    | or =>
      rw [funMap_term_or, funMap_term_or]
      exact sBIHPrv.or_congr (h 0) (h 1)
    | imp =>
      rw [funMap_term_imp, funMap_term_imp]
      exact sBIHPrv.imp_congr (h 0) (h 1)
    | excl =>
      rw [funMap_term_excl, funMap_term_excl]
      exact sBIHPrv.excl_congr (h 0) (h 1)

/-- Definitional equality for `sLindenbaumCongruence`. -/
theorem sLindenbaumCongruence_def (Γ : Set BiIntFormula) :
    (sLindenbaumCongruence Γ : BiIntFormula → BiIntFormula → Prop) = sEquiv Γ := rfl

@[simp, grind =] theorem sLindenbaumCongruence_rel (Γ : Set BiIntFormula) (φ ψ : BiIntFormula) :
    sLindenbaumCongruence Γ φ ψ ↔ sBIHPrv Γ (φ.biimp ψ) := Iff.rfl

/-- Carrier of the Lindenbaum–Tarski algebra `LT_s Γ` for strong bi-intuitionistic logic. -/
abbrev SLindenbaum (Γ : Set BiIntFormula) : Type := (sLindenbaumCongruence Γ).Quotient

namespace SLindenbaum

private lemma quotMk_eq_quotMk_iff {Γ : Set BiIntFormula} {φ ψ : BiIntFormula} :
    (sLindenbaumCongruence Γ).toQuotient φ = (sLindenbaumCongruence Γ).toQuotient ψ ↔
      sBIHPrv Γ (φ.biimp ψ) :=
  Congruence.toQuotient_eq_iff

/-- Canonical `BiheytingAlgebra` structure on the Lindenbaum–Tarski quotient `SLindenbaum Γ`. -/
instance instBiheytingAlgebra (Γ : Set BiIntFormula) : BiheytingAlgebra (SLindenbaum Γ) :=
  let leRel : SLindenbaum Γ → SLindenbaum Γ → Prop :=
    Quotient.lift₂ (fun φ ψ ↦ sBIHPrv Γ (φ.imp ψ)) fun _ _ _ _ hφ hψ ↦ propext
      ⟨fun h ↦ sBIHPrv.imp_trans (sBIHPrv.and_elim_right ((sLindenbaumCongruence_rel Γ _ _).mp hφ))
          (sBIHPrv.imp_trans h (sBIHPrv.and_elim_left ((sLindenbaumCongruence_rel Γ _ _).mp hψ))),
       fun h ↦ sBIHPrv.imp_trans (sBIHPrv.and_elim_left ((sLindenbaumCongruence_rel Γ _ _).mp hφ))
          (sBIHPrv.imp_trans h (sBIHPrv.and_elim_right ((sLindenbaumCongruence_rel Γ _ _).mp hψ)))⟩
  let topOp' : SLindenbaum Γ := (sLindenbaumCongruence Γ).toQuotient BiIntFormula.top
  let botOp' : SLindenbaum Γ := (sLindenbaumCongruence Γ).toQuotient BiIntFormula.bot
  let infOp' : SLindenbaum Γ → SLindenbaum Γ → SLindenbaum Γ :=
    Quotient.lift₂ (fun φ ψ ↦ (sLindenbaumCongruence Γ).toQuotient (φ.and ψ))
      fun _ _ _ _ h₁ h₂ ↦ Congruence.toQuotient_eq_iff.mpr
        (sBIHPrv.and_congr ((sLindenbaumCongruence_rel Γ _ _).mp h₁)
          ((sLindenbaumCongruence_rel Γ _ _).mp h₂))
  let supOp' : SLindenbaum Γ → SLindenbaum Γ → SLindenbaum Γ :=
    Quotient.lift₂ (fun φ ψ ↦ (sLindenbaumCongruence Γ).toQuotient (φ.or ψ))
      fun _ _ _ _ h₁ h₂ ↦ Congruence.toQuotient_eq_iff.mpr
        (sBIHPrv.or_congr ((sLindenbaumCongruence_rel Γ _ _).mp h₁)
          ((sLindenbaumCongruence_rel Γ _ _).mp h₂))
  let himpOp' : SLindenbaum Γ → SLindenbaum Γ → SLindenbaum Γ :=
    Quotient.lift₂ (fun φ ψ ↦ (sLindenbaumCongruence Γ).toQuotient (φ.imp ψ))
      fun _ _ _ _ h₁ h₂ ↦ Congruence.toQuotient_eq_iff.mpr
        (sBIHPrv.imp_congr ((sLindenbaumCongruence_rel Γ _ _).mp h₁)
          ((sLindenbaumCongruence_rel Γ _ _).mp h₂))
  let sdiffOp' : SLindenbaum Γ → SLindenbaum Γ → SLindenbaum Γ :=
    Quotient.lift₂ (fun φ ψ ↦ (sLindenbaumCongruence Γ).toQuotient (φ.excl ψ))
      fun _ _ _ _ h₁ h₂ ↦ Congruence.toQuotient_eq_iff.mpr
        (sBIHPrv.excl_congr ((sLindenbaumCongruence_rel Γ _ _).mp h₁)
          ((sLindenbaumCongruence_rel Γ _ _).mp h₂))
  { le := leRel
    lt := fun a b ↦ leRel a b ∧ ¬ leRel b a
    lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
    le_refl := fun a ↦ by
      induction a using Congruence.induction_on with | h φ
      exact sBIHPrv.imp_refl Γ φ
    le_trans := fun a b c hab hbc ↦ by
      induction a using Congruence.induction_on with | h φ
      induction b using Congruence.induction_on with | h ψ
      induction c using Congruence.induction_on with | h χ
      exact sBIHPrv.imp_trans hab hbc
    le_antisymm := fun a b hab hba ↦ by
      induction a using Congruence.induction_on with | h φ
      induction b using Congruence.induction_on with | h ψ
      exact Congruence.toQuotient_eq_iff.mpr (sBIHPrv.and_intro hab hba)
    sup := supOp'
    le_sup_left := fun a b ↦ by
      induction a using Congruence.induction_on with | h φ
      induction b using Congruence.induction_on with | h ψ
      exact sBIHPrv.ax (.a3 φ ψ)
    le_sup_right := fun a b ↦ by
      induction a using Congruence.induction_on with | h φ
      induction b using Congruence.induction_on with | h ψ
      exact sBIHPrv.ax (.a4 φ ψ)
    sup_le := fun a b c hac hbc ↦ by
      induction a using Congruence.induction_on with | h φ
      induction b using Congruence.induction_on with | h ψ
      induction c using Congruence.induction_on with | h χ
      exact sBIHPrv.mp hbc (sBIHPrv.mp hac (sBIHPrv.ax (.a5 φ ψ χ)))
    inf := infOp'
    inf_le_left := fun a b ↦ by
      induction a using Congruence.induction_on with | h φ
      induction b using Congruence.induction_on with | h ψ
      exact sBIHPrv.ax (.a6 φ ψ)
    inf_le_right := fun a b ↦ by
      induction a using Congruence.induction_on with | h φ
      induction b using Congruence.induction_on with | h ψ
      exact sBIHPrv.ax (.a7 φ ψ)
    le_inf := fun a b c hab hac ↦ by
      induction a using Congruence.induction_on with | h φ
      induction b using Congruence.induction_on with | h ψ
      induction c using Congruence.induction_on with | h χ
      exact sBIHPrv.mp hac (sBIHPrv.mp hab (sBIHPrv.ax (.a8 ψ χ φ)))
    top := topOp'
    le_top := fun a ↦ by
      induction a using Congruence.induction_on with | h φ
      exact sBIHPrv.ax (.a10 φ)
    bot := botOp'
    bot_le := fun a ↦ by
      induction a using Congruence.induction_on with | h φ
      exact sBIHPrv.ax (.a9 φ)
    himp := himpOp'
    compl := fun a ↦ himpOp' a botOp'
    le_himp_iff := fun a b c ↦ by
      induction a using Congruence.induction_on with | h φ
      induction b using Congruence.induction_on with | h ψ
      induction c using Congruence.induction_on with | h χ
      change sBIHPrv Γ (φ.imp (ψ.imp χ)) ↔ sBIHPrv Γ ((φ.and ψ).imp χ)
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h1 := sBIHPrv.imp_trans (sBIHPrv.ax (.a6 φ ψ)) h
        have h2 := sBIHPrv.mp h1 (sBIHPrv.ax (.a2 (φ.and ψ) ψ χ))
        exact sBIHPrv.mp (sBIHPrv.ax (.a7 φ ψ)) h2
      · have hcurry : wBIHPrv ∅ (((φ.and ψ).imp χ).imp (φ.imp (ψ.imp χ))) :=
          wBIHPrv.deduction <| wBIHPrv.deduction <| wBIHPrv.deduction <| wBIHPrv.mp
            (wBIHPrv.and_intro
              (wBIHPrv.el (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
              (wBIHPrv.el (Set.mem_insert _ _)))
            (wBIHPrv.el (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
        exact sBIHPrv.mp h (hcurry.to_sBIHPrv.mono (Set.empty_subset Γ))
    himp_bot := fun _ ↦ rfl
    sdiff := sdiffOp'
    hnot := fun a ↦ sdiffOp' topOp' a
    sdiff_le_iff := fun a b c ↦ by
      induction a using Congruence.induction_on with | h φ
      induction b using Congruence.induction_on with | h ψ
      induction c using Congruence.induction_on with | h χ
      exact sBIHPrv_excl_imp_iff Γ φ ψ χ
    top_sdiff := fun _ ↦ rfl }

@[simp, grind =] theorem le_quotMk_iff {Γ : Set BiIntFormula} {φ ψ : BiIntFormula} :
    (sLindenbaumCongruence Γ).toQuotient φ ≤ (sLindenbaumCongruence Γ).toQuotient ψ ↔
      sBIHPrv Γ (φ.imp ψ) := Iff.rfl

@[simp] theorem top_eq (Γ : Set BiIntFormula) :
    (⊤ : SLindenbaum Γ) = (sLindenbaumCongruence Γ).toQuotient BiIntFormula.top := rfl

@[simp] theorem bot_eq (Γ : Set BiIntFormula) :
    (⊥ : SLindenbaum Γ) = (sLindenbaumCongruence Γ).toQuotient BiIntFormula.bot := rfl

@[simp] theorem inf_quotMk (Γ : Set BiIntFormula) (φ ψ : BiIntFormula) :
    (sLindenbaumCongruence Γ).toQuotient φ ⊓ (sLindenbaumCongruence Γ).toQuotient ψ =
      (sLindenbaumCongruence Γ).toQuotient (φ.and ψ) := rfl

@[simp] theorem sup_quotMk (Γ : Set BiIntFormula) (φ ψ : BiIntFormula) :
    (sLindenbaumCongruence Γ).toQuotient φ ⊔ (sLindenbaumCongruence Γ).toQuotient ψ =
      (sLindenbaumCongruence Γ).toQuotient (φ.or ψ) := rfl

@[simp] theorem himp_quotMk (Γ : Set BiIntFormula) (φ ψ : BiIntFormula) :
    (sLindenbaumCongruence Γ).toQuotient φ ⇨ (sLindenbaumCongruence Γ).toQuotient ψ =
      (sLindenbaumCongruence Γ).toQuotient (φ.imp ψ) := rfl

@[simp] theorem sdiff_quotMk (Γ : Set BiIntFormula) (φ ψ : BiIntFormula) :
    (sLindenbaumCongruence Γ).toQuotient φ \ (sLindenbaumCongruence Γ).toQuotient ψ =
      (sLindenbaumCongruence Γ).toQuotient (φ.excl ψ) := rfl

/-- The `biIntLang.Structure` induced by `SLindenbaum.instBiheytingAlgebra` coincides with the
quotient `biIntLang.Structure` on `(sLindenbaumCongruence Γ).Quotient`. -/
theorem biIntStructure_eq (Γ : Set BiIntFormula) :
    @biIntStructureOfBiheyting (SLindenbaum Γ) (instBiheytingAlgebra Γ) =
      (sLindenbaumCongruence Γ).instStructureQuotient := by
  apply Language.Structure.ext
  · funext n f q
    induction q using Congruence.induction_on_fin with | h xs
    cases f with
    | top =>
      change (⊤ : SLindenbaum Γ) = _
      rw [top_eq, ← func_top_eq xs]
      exact (Congruence.funMap_toQuotient (sLindenbaumCongruence Γ) topOp xs).symm
    | bot =>
      change (⊥ : SLindenbaum Γ) = _
      rw [bot_eq, ← func_bot_eq xs]
      exact (Congruence.funMap_toQuotient (sLindenbaumCongruence Γ) botOp xs).symm
    | and =>
      change (sLindenbaumCongruence Γ).toQuotient (xs 0) ⊓
          (sLindenbaumCongruence Γ).toQuotient (xs 1) = _
      rw [inf_quotMk, ← func_and_eq xs]
      exact (Congruence.funMap_toQuotient (sLindenbaumCongruence Γ) andOp xs).symm
    | or =>
      change (sLindenbaumCongruence Γ).toQuotient (xs 0) ⊔
          (sLindenbaumCongruence Γ).toQuotient (xs 1) = _
      rw [sup_quotMk, ← func_or_eq xs]
      exact (Congruence.funMap_toQuotient (sLindenbaumCongruence Γ) orOp xs).symm
    | imp =>
      change (sLindenbaumCongruence Γ).toQuotient (xs 0) ⇨
          (sLindenbaumCongruence Γ).toQuotient (xs 1) = _
      rw [himp_quotMk, ← func_imp_eq xs]
      exact (Congruence.funMap_toQuotient (sLindenbaumCongruence Γ) impOp xs).symm
    | excl =>
      change (sLindenbaumCongruence Γ).toQuotient (xs 0) \
          (sLindenbaumCongruence Γ).toQuotient (xs 1) = _
      rw [sdiff_quotMk, ← func_excl_eq xs]
      exact (Congruence.funMap_toQuotient (sLindenbaumCongruence Γ) exclOp xs).symm
  · funext _ r
    exact PEmpty.elim r

/-- Truth lemma for `SLindenbaum Γ`: realizing `φ` under `p ↦ [p]` produces `[φ]`. -/
theorem eval_eq_quotMk (Γ : Set BiIntFormula) (φ : BiIntFormula) :
    @Term.realize biIntLang (SLindenbaum Γ) (biIntStructureOfBiheyting (SLindenbaum Γ))
      ℕ (fun p ↦ (sLindenbaumCongruence Γ).toQuotient (BiIntFormula.var p)) φ =
      (sLindenbaumCongruence Γ).toQuotient φ := by
  let _ : biIntLang.Structure (SLindenbaum Γ) := biIntStructureOfBiheyting (SLindenbaum Γ)
  induction φ using BiIntFormula.induction with
  | var p => rfl
  | top =>
    change @Term.realize biIntLang (SLindenbaum Γ) (biIntStructureOfBiheyting (SLindenbaum Γ))
      ℕ _ BiIntFormula.top = _
    rw [BiIntFormula.realize_top, top_eq]
  | bot =>
    change @Term.realize biIntLang (SLindenbaum Γ) (biIntStructureOfBiheyting (SLindenbaum Γ))
      ℕ _ BiIntFormula.bot = _
    rw [BiIntFormula.realize_bot, bot_eq]
  | and φ ψ ih₁ ih₂ =>
    rw [BiIntFormula.realize_and, ih₁, ih₂, inf_quotMk]
  | or φ ψ ih₁ ih₂ =>
    rw [BiIntFormula.realize_or, ih₁, ih₂, sup_quotMk]
  | imp φ ψ ih₁ ih₂ =>
    rw [BiIntFormula.realize_imp, ih₁, ih₂, himp_quotMk]
  | excl φ ψ ih₁ ih₂ =>
    rw [BiIntFormula.realize_excl, ih₁, ih₂, sdiff_quotMk]

/-- The bundled quotient structure `SLindenbaum Γ` belongs to `biHeytingClass.{0}`. -/
theorem mem_biHeytingClass (Γ : Set BiIntFormula) :
    Bundled.of (c := biIntLang.Structure) (SLindenbaum Γ) ∈ biHeytingClass.{0} :=
  mem_biHeytingClass_iff.mpr ⟨instBiheytingAlgebra Γ, biIntStructure_eq Γ⟩

/-- The universe-lifted Lindenbaum–Tarski algebra `ULift.{w} (SLindenbaum Γ)` belongs to
`biHeytingClass.{w}`. -/
theorem ulift_mem_biHeytingClass (Γ : Set BiIntFormula) :
    Bundled.of (c := biIntLang.Structure) (ULift.{w} (SLindenbaum Γ)) ∈ biHeytingClass.{w} := by
  let e := FirstOrder.Language.Equiv.ulift biIntLang (SLindenbaum Γ)
  let inst : BiheytingAlgebra (ULift.{w} (SLindenbaum Γ)) := e.toEquiv.biheytingAlgebra
  refine mem_biHeytingClass_iff.mpr ⟨inst, ?_⟩
  apply Language.Structure.ext
  · funext n f x
    cases f with
    | top =>
      rw [← (funext finZeroElim : default = x)]
      apply ULift.ext
      have h1 : @Structure.funMap biIntLang (SLindenbaum Γ)
          (sLindenbaumCongruence Γ).instStructureQuotient 0 topOp
          (ULift.down ∘ (default : Fin 0 → ULift.{w} (SLindenbaum Γ))) = (⊤ : SLindenbaum Γ) := by
        rw [← biIntStructure_eq Γ]
        rfl
      change (⊤ : SLindenbaum Γ) = _
      exact h1.symm
    | bot =>
      rw [← (funext finZeroElim : default = x)]
      apply ULift.ext
      have h1 : @Structure.funMap biIntLang (SLindenbaum Γ)
          (sLindenbaumCongruence Γ).instStructureQuotient 0 botOp
          (ULift.down ∘ (default : Fin 0 → ULift.{w} (SLindenbaum Γ))) = (⊥ : SLindenbaum Γ) := by
        rw [← biIntStructure_eq Γ]
        rfl
      change (⊥ : SLindenbaum Γ) = _
      exact h1.symm
    | and =>
      rw [← (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)) : ![x 0, x 1] = x)]
      apply ULift.ext
      have h1 : @Structure.funMap biIntLang (SLindenbaum Γ)
          (sLindenbaumCongruence Γ).instStructureQuotient 2 andOp (ULift.down ∘ ![x 0, x 1]) =
          (x 0).down ⊓ (x 1).down := by
        rw [← biIntStructure_eq Γ]
        rfl
      change (x 0).down ⊓ (x 1).down = _
      exact h1.symm
    | or =>
      rw [← (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)) : ![x 0, x 1] = x)]
      apply ULift.ext
      have h1 : @Structure.funMap biIntLang (SLindenbaum Γ)
          (sLindenbaumCongruence Γ).instStructureQuotient 2 orOp (ULift.down ∘ ![x 0, x 1]) =
          (x 0).down ⊔ (x 1).down := by
        rw [← biIntStructure_eq Γ]
        rfl
      change (x 0).down ⊔ (x 1).down = _
      exact h1.symm
    | imp =>
      rw [← (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)) : ![x 0, x 1] = x)]
      apply ULift.ext
      have h1 : @Structure.funMap biIntLang (SLindenbaum Γ)
          (sLindenbaumCongruence Γ).instStructureQuotient 2 impOp (ULift.down ∘ ![x 0, x 1]) =
          (x 0).down ⇨ (x 1).down := by
        rw [← biIntStructure_eq Γ]
        rfl
      change (x 0).down ⇨ (x 1).down = _
      exact h1.symm
    | excl =>
      rw [← (funext (Fin.cases rfl (Fin.cases rfl finZeroElim)) : ![x 0, x 1] = x)]
      apply ULift.ext
      have h1 : @Structure.funMap biIntLang (SLindenbaum Γ)
          (sLindenbaumCongruence Γ).instStructureQuotient 2 exclOp (ULift.down ∘ ![x 0, x 1]) =
          (x 0).down \ (x 1).down := by
        rw [← biIntStructure_eq Γ]
        rfl
      change (x 0).down \ (x 1).down = _
      exact h1.symm
  · funext _ r
    exact PEmpty.elim r

end SLindenbaum

end LindenbaumTarski

/-! ### 5. Algebraic Completeness, `(ALG1)`–`(ALG4)`, and Equivalent Algebraic Semantics -/

section Algebraizability

/-- Algebraic completeness of `sBIHPrv` with respect to `biHeytingClass.{w}`:
if `{γ = ⊤ | γ ∈ Γ} ⊨_{biHeytingClass} φ = ⊤`, then `sBIHPrv Γ φ`. -/
theorem sBIHPrv.complete_biHeytingClass {Γ : Set BiIntFormula} {φ : BiIntFormula}
    (h : EqConseq biHeytingClass.{w} ((fun γ ↦ (γ, BiIntFormula.top)) '' Γ)
      (φ, BiIntFormula.top)) :
    sBIHPrv Γ φ := by
  let LU : Bundled.{w} biIntLang.Structure :=
    Bundled.of (c := biIntLang.Structure) (ULift.{w} (SLindenbaum Γ))
  let v₀ : ℕ → LU := fun p ↦ ULift.up ((sLindenbaumCongruence Γ).toQuotient (BiIntFormula.var p))
  let iso : ULift.{w} (SLindenbaum Γ) ≃[biIntLang] SLindenbaum Γ :=
    FirstOrder.Language.Equiv.ulift biIntLang (SLindenbaum Γ)
  have hv₀ : ∀ ψ : BiIntFormula,
      iso (ψ.realize v₀) = (sLindenbaumCongruence Γ).toQuotient ψ := fun ψ ↦ by
    rw [← HomClass.realize_term iso]
    have hcomp : iso ∘ v₀ = fun p ↦ (sLindenbaumCongruence Γ).toQuotient (BiIntFormula.var p) :=
      rfl
    rw [hcomp]
    have hreal : @Term.realize biIntLang (SLindenbaum Γ)
          (sLindenbaumCongruence Γ).instStructureQuotient ℕ
          (fun p ↦ (sLindenbaumCongruence Γ).toQuotient (BiIntFormula.var p)) ψ =
        (sLindenbaumCongruence Γ).toQuotient ψ := by
      rw [← SLindenbaum.biIntStructure_eq Γ]
      exact SLindenbaum.eval_eq_quotMk Γ ψ
    exact hreal
  have heq := h LU (SLindenbaum.ulift_mem_biHeytingClass.{w} Γ) v₀ fun p hp ↦ by
    rcases hp with ⟨γ, hγ, rfl⟩
    apply iso.injective
    rw [hv₀ γ, hv₀ BiIntFormula.top, SLindenbaum.quotMk_eq_quotMk_iff]
    exact sBIHPrv.and_intro
      (sBIHPrv.ax (.a10 γ))
      (sBIHPrv.mp (sBIHPrv.el hγ) (sBIHPrv.ax (.a1 γ BiIntFormula.top)))
  have heqc := congrArg iso heq
  rw [hv₀ φ, hv₀ BiIntFormula.top, SLindenbaum.quotMk_eq_quotMk_iff] at heqc
  exact sBIHPrv.mp (sBIHPrv.top Γ) (sBIHPrv.and_elim_right heqc)

/-- Defining equation set `τ(x) = {x ≈ ⊤}` for `sBIL` over `biHeytingClass`. -/
def biIntTau : Set (biIntLang.Term (Fin 1) × biIntLang.Term (Fin 1)) :=
  {(.var 0, .func topOp default)}

/-- Definitional equality for `biIntTau`. -/
theorem biIntTau_def :
    biIntTau = {(.var 0, .func topOp default)} := rfl

/-- Equivalence formula set `Δ(x, y) = {x ↔ y}` for `sBIL` over `biHeytingClass`. -/
def biIntDelta : Set (biIntLang.Term (Fin 2)) :=
  {Functions.apply₂ andOp (Functions.apply₂ impOp (.var 0) (.var 1))
    (Functions.apply₂ impOp (.var 1) (.var 0))}

/-- Definitional equality for `biIntDelta`. -/
theorem biIntDelta_def :
    biIntDelta =
      {Functions.apply₂ andOp (Functions.apply₂ impOp (.var 0) (.var 1))
        (Functions.apply₂ impOp (.var 1) (.var 0))} := rfl

@[simp, grind =] theorem applyEqTrans_biIntTau (φ : BiIntFormula) :
    applyEqTrans biIntTau φ = {(φ, BiIntFormula.top)} := by
  ext p
  simp only [biIntTau_def, applyEqTrans_singleton, Set.mem_singleton_iff, substEq1_def]
  have hvar : (Term.var (L := biIntLang) 0).subst (fun _ : Fin 1 ↦ φ) = φ := rfl
  have htop : (Term.func topOp default : biIntLang.Term (Fin 1)).subst (fun _ ↦ φ) =
      BiIntFormula.top := by
    rw [BiIntFormula.top_def, Term.subst]
    exact congrArg (Term.func topOp) (funext finZeroElim)
  rw [hvar, htop]

@[simp, grind =] theorem applyEqTransSet_biIntTau (Γ : Set BiIntFormula) :
    applyEqTransSet biIntTau Γ = (fun γ ↦ (γ, BiIntFormula.top)) '' Γ := by
  ext p
  simp only [mem_applyEqTransSet_iff, applyEqTrans_biIntTau, Set.mem_singleton_iff, Set.mem_image]
  exact ⟨fun ⟨γ, hγ, hp⟩ ↦ ⟨γ, hγ, hp.symm⟩, fun ⟨γ, hγ, hp⟩ ↦ ⟨γ, hγ, hp.symm⟩⟩

@[simp, grind =] theorem applyFormTrans_biIntDelta (φ ψ : BiIntFormula) :
    applyFormTrans biIntDelta φ ψ = {φ.biimp ψ} := by
  ext χ
  simp only [biIntDelta_def, applyFormTrans_singleton, Set.mem_singleton_iff]
  have hsub : (Functions.apply₂ andOp (Functions.apply₂ impOp (.var 0) (.var 1))
      (Functions.apply₂ impOp (.var 1) (.var 0))).subst (pairSubst φ ψ) = φ.biimp ψ := by
    simp only [BiIntFormula.biimp_def, BiIntFormula.and_def, BiIntFormula.imp_def,
      Functions.apply₂, Term.subst]
    refine congrArg (Term.func andOp) (funext fun i ↦ ?_)
    fin_cases i
    · refine congrArg (Term.func impOp) (funext fun j ↦ ?_); fin_cases j <;> rfl
    · refine congrArg (Term.func impOp) (funext fun j ↦ ?_); fin_cases j <;> rfl
  rw [hsub]

@[simp, grind =] theorem applyFormTransSet_biIntDelta (Θ : Set (BiIntFormula × BiIntFormula)) :
    applyFormTransSet biIntDelta Θ =
      (fun e : BiIntFormula × BiIntFormula ↦ e.1.biimp e.2) '' Θ := by
  ext χ
  simp only [mem_applyFormTransSet_iff, applyFormTrans_biIntDelta, Set.mem_singleton_iff,
    Set.mem_image]
  exact ⟨fun ⟨e, he, hχ⟩ ↦ ⟨e, he, hχ.symm⟩, fun ⟨e, he, hχ⟩ ↦ ⟨e, he, hχ.symm⟩⟩

/-- `(ALG3)` for `sBIHPrv`: `{φ}` and `{φ ↔ ⊤}` are interderivable in `sBIL`. -/
theorem sBIHPrv.alg3 (φ : BiIntFormula) :
    sBIL.Interderivable {φ} {φ.biimp BiIntFormula.top} := by
  refine ⟨?_, ?_⟩
  · intro χ hχ
    rw [Set.mem_singleton_iff.mp hχ, sBIL_entails_iff]
    exact sBIHPrv.and_intro
      (sBIHPrv.mp (sBIHPrv.top {φ}) (sBIHPrv.ax (.a1 BiIntFormula.top φ)))
      (sBIHPrv.mp (sBIHPrv.el (Set.mem_singleton φ)) (sBIHPrv.ax (.a1 φ BiIntFormula.top)))
  · intro χ hχ
    rw [Set.mem_singleton_iff.mp hχ, sBIL_entails_iff]
    exact sBIHPrv.mp (sBIHPrv.top {φ.biimp BiIntFormula.top})
      (sBIHPrv.and_elim_right (sBIHPrv.el (Set.mem_singleton (φ.biimp BiIntFormula.top))))

/-- `(ALG3)` in translator form: `{φ} ⊣⊢_{sBIL} Δ(τ(φ))`. -/
theorem sBIL_alg3 (φ : BiIntFormula) :
    sBIL.Interderivable {φ} (applyFormTransSet biIntDelta (applyEqTrans biIntTau φ)) := by
  rw [applyEqTrans_biIntTau, applyFormTransSet_singleton, applyFormTrans_biIntDelta]
  exact sBIHPrv.alg3 φ

/-- `(ALG4)` for `biHeytingClass`: `{e}` and `{(e.1 ↔ e.2, ⊤)}` are equationally
interderivable over `biHeytingClass.{w}`. -/
theorem biHeytingClass.alg4 (e : BiIntFormula × BiIntFormula) :
    EqInterderivable biHeytingClass.{w} {e} {(e.1.biimp e.2, BiIntFormula.top)} := by
  refine ⟨?_, ?_⟩
  · intro p hp A hA v hv
    rw [Set.mem_singleton_iff.mp hp]
    rcases mem_biHeytingClass_iff.mp hA with ⟨inst, hstr⟩
    let _ : BiheytingAlgebra A := inst
    have hev := hv e (Set.mem_singleton e)
    have hreal : ∀ t : BiIntFormula,
        @Term.realize biIntLang A A.str ℕ v t =
          @Term.realize biIntLang A (biIntStructureOfBiheyting A) ℕ v t := fun t ↦ by
      rw [← hstr]
    rw [hreal, hreal] at hev ⊢
    dsimp only at hev ⊢
    rw [BiIntFormula.realize_biimp, BiIntFormula.realize_top, hev, himp_self, inf_idem]
  · intro p hp A hA v hv
    rw [Set.mem_singleton_iff.mp hp]
    rcases mem_biHeytingClass_iff.mp hA with ⟨inst, hstr⟩
    let _ : BiheytingAlgebra A := inst
    have hev := hv (e.1.biimp e.2, BiIntFormula.top) (Set.mem_singleton _)
    have hreal : ∀ t : BiIntFormula,
        @Term.realize biIntLang A A.str ℕ v t =
          @Term.realize biIntLang A (biIntStructureOfBiheyting A) ℕ v t := fun t ↦ by
      rw [← hstr]
    rw [hreal, hreal] at hev ⊢
    dsimp only at hev ⊢
    rw [BiIntFormula.realize_biimp, BiIntFormula.realize_top, inf_eq_top_iff, himp_eq_top_iff,
      himp_eq_top_iff] at hev
    exact le_antisymm hev.1 hev.2

/-- `(ALG4)` in translator form: `{e} =|=_{biHeytingClass} τ(Δ(e.1, e.2))`. -/
theorem biHeytingClass_alg4 (e : BiIntFormula × BiIntFormula) :
    EqInterderivable biHeytingClass.{w} {e}
      (applyEqTransSet biIntTau (applyFormTrans biIntDelta e.1 e.2)) := by
  rw [applyFormTrans_biIntDelta, applyEqTransSet_singleton, applyEqTrans_biIntTau]
  exact biHeytingClass.alg4 e

/-- `(ALG1)` for `sBIL` and `biHeytingClass`:
`Γ ⊢_{sBIL} φ ↔ τ(Γ) ⊨_{biHeytingClass} τ(φ)`. -/
theorem sBIL_alg1 (Γ : Set BiIntFormula) (φ : BiIntFormula) :
    sBIL.entails Γ φ ↔
      EqConseqSet biHeytingClass.{w} (applyEqTransSet biIntTau Γ) (applyEqTrans biIntTau φ) := by
  rw [sBIL_entails_iff, applyEqTransSet_biIntTau, applyEqTrans_biIntTau,
    eqConseqSet_singleton_right]
  exact ⟨sBIHPrv.eqConseq_biHeytingClass, sBIHPrv.complete_biHeytingClass⟩

/-- `(ALG2)` for `sBIL` and `biHeytingClass`:
`Θ ⊨_{biHeytingClass} e ↔ Δ(Θ) ⊢_{sBIL} Δ(e.1, e.2)`. -/
theorem sBIL_alg2 (Θ : Set (BiIntFormula × BiIntFormula)) (e : BiIntFormula × BiIntFormula) :
    EqConseq biHeytingClass.{w} Θ e ↔
      sBIL.EntailsSet (applyFormTransSet biIntDelta Θ) (applyFormTrans biIntDelta e.1 e.2) :=
  (HasAlgebraizingPair.of_alg1_alg4 sBIL_alg1 biHeytingClass_alg4).alg2 Θ e

/-- `(biIntTau, biIntDelta)` is an algebraizing pair for `sBIL` over `biHeytingClass.{w}`. -/
theorem hasAlgebraizingPair_sBIL :
    HasAlgebraizingPair sBIL biHeytingClass.{w} biIntTau biIntDelta :=
  HasAlgebraizingPair.of_alg1_alg4 sBIL_alg1 biHeytingClass_alg4

/-- `sBIL` is finitely algebraizable with respect to `biHeytingClass.{w}`. -/
theorem isFinitelyAlgebraizableWrt_sBIL_biHeytingClass :
    IsFinitelyAlgebraizableWrt sBIL biHeytingClass.{w} :=
  ⟨biIntTau, biIntDelta, Set.finite_singleton _, Set.finite_singleton _, hasAlgebraizingPair_sBIL⟩

/-- `biHeytingClass.{w}` is the equivalent algebraic semantics of `sBIL`. -/
theorem isEquivAlgSemantics_sBIL_biHeytingClass :
    IsEquivAlgSemantics sBIL biHeytingClass.{w} :=
  isEquationalVariety_biHeytingClass.isEquivAlgSemantics_of_hasAlgebraizingPair
    hasAlgebraizingPair_sBIL

end Algebraizability

end Papers.arxiv_2503_17159
