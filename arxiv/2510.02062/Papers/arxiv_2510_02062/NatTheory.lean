module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Kamiński, "Definable sets in
   Skolem arithmetic", arXiv:2510.02062 (v1), https://arxiv.org/abs/2510.02062v1. Original paper
   copyright (c) 2025 Łukasz Kamiński, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02062.Main

import PaperLib.Computability.EffectiveAlgebra.Basic
import PaperLib.ModelTheory.Decidability.EffectiveProof
import Mathlib.Algebra.BigOperators.Fin

/-!
# Full `ℕ` Skolem Arithmetic (`⟨ℕ; ·, =⟩`) via Zero-Coordinate Elimination

Extends the `ℕ+` characterization and decision procedure (`Main.lean`) to the full nonnegative
integers `ℕ` (`⟨ℕ; ·, =⟩`, `skolem.tex`, lines 26–29, 190–196, 437–460) by splitting on
zero-coordinate masks $Z : \mathrm{Fin}\, d \to \mathrm{Bool}$.

For each zero-coordinate mask $Z$, `elimZeroFormula Z φ` translates a `mulLanguage` formula over
`ℕ` into an equivalent `mulLanguage` formula over `ℕ+` on the positive coordinates. This yields:
- **Decidability of `Th(⟨ℕ; ·, =⟩)`**: `skolemTheoryNat := mulLanguage.completeTheory ℕ` satisfies
  `skolemTheoryNat.IsDecidable` (`skolemTheoryNat_isDecidable`), proving Theorem 4 directly over
  `ℕ` as well as `ℕ+`.
- **Exact `ℕ`-Definability Characterization**: a subset $S \subseteq \mathbb{N}^d$ is
  parameter-free definable in `⟨ℕ; ·, =⟩` if and only if every zero-mask slice
  $\{\mathbf{w} \in (\mathbb{N}_+)^d \mid \mathrm{applyZeroMask}\, Z\, \mathbf{w} \in S\}$ is
  semiskolemian (`definable_nat_iff_semiskolemian_slices`), with computable Gödel-code compilation
  (`nat_compile_correct`).

## Main declarations

- `skolemTheoryNat`, `mem_skolemTheoryNat_iff`, `isSatisfiable_skolemTheoryNat`,
  `isComplete_skolemTheoryNat`: `mulLanguage.completeTheory ℕ` (`Th(⟨ℕ; ·, =⟩)`).
- `zeroMask`, `pnatLift`, `applyZeroMask`, `isZeroTerm`, `elimZeroFormula`,
  `realize_elimZeroFormula`, `realize_applyZeroMask_iff`, `realize_sentence_nat_iff`: exact
  zero-coordinate reduction from `ℕ` to `ℕ+`.
- `maskCode`, `isZeroTermCode`, `elimZeroFormulaCode`, `computable_elimZeroFormulaCode`,
  `elimZeroFormulaCode_encodeBoundedFormula`: computable Gödel-code zero-elimination compiler.
- `decideSentenceNat`, `decideSentenceNatCode`, `computable_decideSentenceNatCode`,
  `decideSentenceNat_eq_true_iff_mem_skolemTheoryNat`, `skolemTheoryNat_isDecidable`,
  `skolemTheoryNat_isRE`, `not_isUndecidable_skolemTheoryNat`: decidability of `skolemTheoryNat`.
- `definable_nat_iff_semiskolemian_slices`, `nat_compile_correct`: exact slice-semiskolemian
  characterization and effective compilation over `ℕ`.
- `existsZeroNatSentence`, `decideSentenceNat_existsZeroNatSentence_true`,
  `forallExistsSquareNatSentence`, `decideSentenceNat_forallExistsSquareNatSentence_false`:
  concrete non-vacuity witnesses on `ℕ`.

## Source correspondence

Corresponds to `skolem.tex` (`arXiv:2510.02062v1`):
- Introduction (`\langle \N; \cdot, = \rangle`, lines 26–29): `skolemTheoryNat`.
- Main Theorem (Theorem 2, lines 190–196) extended to `ℕ`:
  `definable_nat_iff_semiskolemian_slices`, `nat_compile_correct`.
- Conclusion (Theorem 4, lines 437–460) over `ℕ`: `decideSentenceNat`,
  `skolemTheoryNat_isDecidable`, `skolemTheoryNat_isRE`, `not_isUndecidable_skolemTheoryNat`.

## Formalization Notes

- `skolem.tex` writes $\langle \mathbb{N}; \cdot, = \rangle$ for Skolem arithmetic while using
  prime-power factorizations $\prod_{p \in \mathbb{P}} p^{V_p(\mathbf{v})} = \mathbf{v}$
  valid on $\mathbb{N}_+$. This module bridges both conventions without modifying `ℕ+`
  declarations: Theorem 4 (`skolemTheoryNat_isDecidable`) holds verbatim over `ℕ`, and
  definability over `ℕ` reduces computably to semiskolemian slices over `ℕ+`.
-/

public section

namespace Papers.arxiv_2510_02062

open FirstOrder FirstOrder.Language
open scoped Papers.arxiv_2510_02062

/-! ## Section 1: `skolemTheoryNat` and Zero-Elimination Reduction -/

section NatTheoryDef

/-- **Skolem arithmetic over `ℕ`** ($\mathrm{Th}(\langle \mathbb{N}; \cdot, = \rangle)$):
the complete first-order theory of the nonnegative integers with multiplication in `mulLanguage`. -/
def skolemTheoryNat : FirstOrder.Language.Theory mulLanguage := mulLanguage.completeTheory ℕ

lemma skolemTheoryNat_def : skolemTheoryNat = mulLanguage.completeTheory ℕ := by rfl

/-- A `mulLanguage`-sentence belongs to `skolemTheoryNat` if and only if it holds in `ℕ`. -/
@[simp, grind =] lemma mem_skolemTheoryNat_iff (σ : mulLanguage.Sentence) :
    σ ∈ skolemTheoryNat ↔ ℕ ⊨ σ := by
  rw [skolemTheoryNat_def]; exact FirstOrder.Language.mem_completeTheory

/-- `skolemTheoryNat` is satisfiable. -/
theorem isSatisfiable_skolemTheoryNat : skolemTheoryNat.IsSatisfiable := by
  rw [skolemTheoryNat_def]; exact FirstOrder.Language.completeTheory.isSatisfiable mulLanguage ℕ

/-- `skolemTheoryNat` is complete. -/
theorem isComplete_skolemTheoryNat : skolemTheoryNat.IsComplete := by
  rw [skolemTheoryNat_def]; exact FirstOrder.Language.completeTheory.isComplete mulLanguage ℕ

end NatTheoryDef

section ZeroElimination

/-- Boolean indicator of coordinates equal to `0` in `w : Fin d → ℕ`. -/
def zeroMask {d : ℕ} (w : Fin d → ℕ) : Fin d → Bool := fun i ↦ decide (w i = 0)

lemma zeroMask_def {d : ℕ} (w : Fin d → ℕ) :
    zeroMask w = fun i ↦ decide (w i = 0) := by rfl

@[simp, grind =] lemma zeroMask_apply {d : ℕ} (w : Fin d → ℕ) (i : Fin d) :
    zeroMask w i = decide (w i = 0) := by rfl

@[simp, grind =] lemma zeroMask_snoc {d : ℕ} (w : Fin d → ℕ) (a : ℕ) :
    zeroMask (Fin.snoc w a) = Fin.snoc (zeroMask w) (decide (a = 0)) := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- Lifts `w : Fin d → ℕ` to `Fin d → ℕ+` by replacing `0` entries with `1`. -/
def pnatLift {d : ℕ} (w : Fin d → ℕ) : Fin d → ℕ+ :=
  fun i ↦ if h : w i = 0 then 1 else ⟨w i, Nat.pos_of_ne_zero h⟩

lemma pnatLift_def {d : ℕ} (w : Fin d → ℕ) :
    pnatLift w = fun i ↦ if h : w i = 0 then 1 else ⟨w i, Nat.pos_of_ne_zero h⟩ := by rfl

@[simp, grind =] lemma coe_pnatLift_of_ne_zero {d : ℕ} (w : Fin d → ℕ) {i : Fin d}
    (hi : w i ≠ 0) : (pnatLift w i : ℕ) = w i := by
  simp [pnatLift_def, hi]

@[simp, grind =] lemma pnatLift_snoc_zero {d : ℕ} (w : Fin d → ℕ) :
    pnatLift (Fin.snoc w 0) = Fin.snoc (pnatLift w) 1 := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [pnatLift_def]
  · by_cases hj : w j = 0 <;> simp [pnatLift_def, hj]; rfl

@[simp, grind =] lemma pnatLift_snoc_pnat {d : ℕ} (w : Fin d → ℕ) (a : ℕ+) :
    pnatLift (Fin.snoc w (a : ℕ)) = Fin.snoc (pnatLift w) a := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [pnatLift_def, a.ne_zero]; rfl
  · by_cases hj : w j = 0 <;> simp [pnatLift_def, hj]; rfl

/-- Replaces coordinates selected by `Z` in `w : Fin d → ℕ+` with `0 : ℕ`. -/
def applyZeroMask {d : ℕ} (Z : Fin d → Bool) (w : Fin d → ℕ+) : Fin d → ℕ :=
  fun i ↦ if Z i then 0 else (w i : ℕ)

lemma applyZeroMask_def {d : ℕ} (Z : Fin d → Bool) (w : Fin d → ℕ+) :
    applyZeroMask Z w = fun i ↦ if Z i then 0 else (w i : ℕ) := by rfl

@[simp, grind =] lemma applyZeroMask_apply {d : ℕ} (Z : Fin d → Bool) (w : Fin d → ℕ+)
    (i : Fin d) : applyZeroMask Z w i = if Z i then 0 else (w i : ℕ) := by rfl

@[simp, grind =] lemma zeroMask_applyZeroMask {d : ℕ} (Z : Fin d → Bool) (w : Fin d → ℕ+) :
    zeroMask (applyZeroMask Z w) = Z := by
  ext i; cases h : Z i <;> simp [applyZeroMask_apply, h, (w i).ne_zero]

private lemma mulLanguage_func_eq :
    ∀ {l : ℕ} (ω : mulLanguage.Functions l), ∃ (hl : l = 2), hl ▸ ω = mulLanguageOp
  | 2, .mul => ⟨rfl, rfl⟩

/-- Tests whether a `mulLanguage` term evaluates to `0` under zero-mask `Z`. -/
def isZeroTerm {d : ℕ} (Z : Fin d → Bool) : mulLanguage.Term (Empty ⊕ Fin d) → Bool
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => Z i
  | @Language.Term.func _ _ l ω ts =>
      match l, ω with | 2, .mul => isZeroTerm Z (ts 0) || isZeroTerm Z (ts 1)

@[simp, grind =] lemma isZeroTerm_var {d : ℕ} (Z : Fin d → Bool) (i : Fin d) :
    isZeroTerm Z (.var (Sum.inr i)) = Z i := by rfl

@[simp, grind =] lemma isZeroTerm_func_two {d : ℕ} (Z : Fin d → Bool)
    (ω : mulLanguage.Functions 2) (ts : Fin 2 → mulLanguage.Term (Empty ⊕ Fin d)) :
    isZeroTerm Z (.func ω ts) = (isZeroTerm Z (ts 0) || isZeroTerm Z (ts 1)) := by
  cases ω; rfl

/-- In `ℕ`, a `mulLanguage` term evaluates to `0` iff `isZeroTerm (zeroMask w) t = true`. -/
lemma realize_term_eq_zero_iff {d : ℕ} (w : Fin d → ℕ)
    (t : mulLanguage.Term (Empty ⊕ Fin d)) :
    t.realize (M := ℕ) (Sum.elim Empty.elim w) = 0 ↔ isZeroTerm (zeroMask w) t = true := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact Empty.elim e
    · simp
  | func ω ts ih =>
    obtain ⟨rfl, hω⟩ := mulLanguage_func_eq ω
    dsimp only at hω
    subst hω
    simp [mulLanguage_funMap_two, ih 0, ih 1]

/-- When `isZeroTerm (zeroMask w) t = false`, `t` evaluates in `ℕ` to the coercion of its
evaluation in `ℕ+` on `pnatLift w`. -/
lemma realize_term_eq_pnatLift {d : ℕ} (w : Fin d → ℕ)
    {t : mulLanguage.Term (Empty ⊕ Fin d)} (ht : isZeroTerm (zeroMask w) t = false) :
    t.realize (M := ℕ) (Sum.elim Empty.elim w) =
      (t.realize (M := ℕ+) (Sum.elim Empty.elim (pnatLift w)) : ℕ) := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact Empty.elim e
    · simp only [isZeroTerm_var, zeroMask_apply, decide_eq_false_iff_not] at ht
      simp [coe_pnatLift_of_ne_zero w ht]
  | func ω ts ih =>
    obtain ⟨rfl, hω⟩ := mulLanguage_func_eq ω
    dsimp only at hω
    subst hω
    simp only [isZeroTerm_func_two, Bool.or_eq_false_iff] at ht
    simp [mulLanguage_funMap_two, ih 0 ht.1, ih 1 ht.2]

/-- If two `ℕ+` valuations agree on all coordinates where `Z i = false`, then `t` evaluates
identically when `isZeroTerm Z t = false`. -/
private lemma realize_term_pnat_congr {d : ℕ} {Z : Fin d → Bool} {u₁ u₂ : Fin d → ℕ+}
    (hu : ∀ i, Z i = false → u₁ i = u₂ i) {t : mulLanguage.Term (Empty ⊕ Fin d)}
    (ht : isZeroTerm Z t = false) :
    t.realize (M := ℕ+) (Sum.elim Empty.elim u₁) =
      t.realize (M := ℕ+) (Sum.elim Empty.elim u₂) := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact Empty.elim e
    · exact hu i ht
  | func ω ts ih =>
    obtain ⟨rfl, hω⟩ := mulLanguage_func_eq ω
    dsimp only at hω
    subst hω
    simp only [isZeroTerm_func_two, Bool.or_eq_false_iff] at ht
    simp [mulLanguage_funMap_two, ih 0 ht.1, ih 1 ht.2]

/-- Eliminates `0` values from a bounded `mulLanguage` formula under zero-mask `Z`, producing an
equivalent bounded formula over `ℕ+`. -/
def elimZeroFormula :
    ∀ {d : ℕ}, (Fin d → Bool) → mulLanguage.BoundedFormula Empty d →
      mulLanguage.BoundedFormula Empty d
  | _, _, .falsum => .falsum
  | _, Z, .equal t₁ t₂ =>
      if isZeroTerm Z t₁ && isZeroTerm Z t₂ then ⊤
      else if isZeroTerm Z t₁ || isZeroTerm Z t₂ then ⊥
      else t₁.bdEqual t₂
  | _, _, .rel R _ => Empty.elim R
  | _, Z, .imp φ₁ φ₂ => (elimZeroFormula Z φ₁).imp (elimZeroFormula Z φ₂)
  | _, Z, .all ψ =>
      (elimZeroFormula (Fin.snoc Z true) ψ).all ⊓ (elimZeroFormula (Fin.snoc Z false) ψ).all

@[simp, grind =] lemma elimZeroFormula_falsum {d : ℕ} (Z : Fin d → Bool) :
    elimZeroFormula Z (.falsum : mulLanguage.BoundedFormula Empty d) = .falsum := by rfl

@[simp, grind =] lemma elimZeroFormula_equal {d : ℕ} (Z : Fin d → Bool)
    (t₁ t₂ : mulLanguage.Term (Empty ⊕ Fin d)) :
    elimZeroFormula Z (t₁.bdEqual t₂) =
      (if isZeroTerm Z t₁ && isZeroTerm Z t₂ then ⊤
      else if isZeroTerm Z t₁ || isZeroTerm Z t₂ then ⊥
      else t₁.bdEqual t₂) := by rfl

@[simp, grind =] lemma elimZeroFormula_imp {d : ℕ} (Z : Fin d → Bool)
    (φ₁ φ₂ : mulLanguage.BoundedFormula Empty d) :
    elimZeroFormula Z (φ₁.imp φ₂) =
      (elimZeroFormula Z φ₁).imp (elimZeroFormula Z φ₂) := by rfl

@[simp, grind =] lemma elimZeroFormula_all {d : ℕ} (Z : Fin d → Bool)
    (ψ : mulLanguage.BoundedFormula Empty (d + 1)) :
    elimZeroFormula Z ψ.all =
      (elimZeroFormula (Fin.snoc Z true) ψ).all ⊓
        (elimZeroFormula (Fin.snoc Z false) ψ).all := by rfl

private lemma elimZeroFormula_realize_congr :
    ∀ {d : ℕ} (Z : Fin d → Bool) (φ : mulLanguage.BoundedFormula Empty d)
      {u₁ u₂ : Fin d → ℕ+}, (∀ i, Z i = false → u₁ i = u₂ i) →
      ((elimZeroFormula Z φ).Realize (M := ℕ+) Empty.elim u₁ ↔
        (elimZeroFormula Z φ).Realize (M := ℕ+) Empty.elim u₂)
  | _, _, .falsum, _, _, _ => by simp [elimZeroFormula_falsum, BoundedFormula.Realize]
  | _, Z, .equal t₁ t₂, u₁, u₂, hu => by
    change (elimZeroFormula Z (t₁.bdEqual t₂)).Realize (M := ℕ+) Empty.elim u₁ ↔
      (elimZeroFormula Z (t₁.bdEqual t₂)).Realize (M := ℕ+) Empty.elim u₂
    rw [elimZeroFormula_equal]
    by_cases h1 : isZeroTerm Z t₁ = true <;> by_cases h2 : isZeroTerm Z t₂ = true
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · have ht₁ : isZeroTerm Z t₁ = false := Bool.eq_false_iff.mpr h1
      have ht₂ : isZeroTerm Z t₂ = false := Bool.eq_false_iff.mpr h2
      simp only [h1, h2, Bool.and_self, ↓reduceIte, Bool.or_self, Bool.false_eq_true,
        BoundedFormula.realize_bdEqual]
      rw [realize_term_pnat_congr hu ht₁, realize_term_pnat_congr hu ht₂]
  | _, _, .rel R _, _, _, _ => Empty.elim R
  | _, Z, .imp φ₁ φ₂, u₁, u₂, hu => by
    simp only [elimZeroFormula_imp, BoundedFormula.realize_imp]
    rw [elimZeroFormula_realize_congr Z φ₁ hu, elimZeroFormula_realize_congr Z φ₂ hu]
  | _, Z, .all ψ, u₁, u₂, hu => by
    simp only [elimZeroFormula_all, BoundedFormula.realize_inf, BoundedFormula.realize_all]
    constructor
    · rintro ⟨hT, hF⟩
      refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
      · refine (elimZeroFormula_realize_congr (Fin.snoc Z true) ψ (fun i hi ↦ ?_)).mp (hT a)
        refine Fin.lastCases ?_ (fun j hj ↦ ?_) i hi
        · simp
        · simp only [Fin.snoc_castSucc] at hj
          simp [hu j hj]
      · refine (elimZeroFormula_realize_congr (Fin.snoc Z false) ψ (fun i hi ↦ ?_)).mp (hF a)
        refine Fin.lastCases ?_ (fun j hj ↦ ?_) i hi
        · simp
        · simp only [Fin.snoc_castSucc] at hj
          simp [hu j hj]
    · rintro ⟨hT, hF⟩
      refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
      · refine (elimZeroFormula_realize_congr (Fin.snoc Z true) ψ (fun i hi ↦ ?_)).mpr (hT a)
        refine Fin.lastCases ?_ (fun j hj ↦ ?_) i hi
        · simp
        · simp only [Fin.snoc_castSucc] at hj
          simp [hu j hj]
      · refine (elimZeroFormula_realize_congr (Fin.snoc Z false) ψ (fun i hi ↦ ?_)).mpr (hF a)
        refine Fin.lastCases ?_ (fun j hj ↦ ?_) i hi
        · simp
        · simp only [Fin.snoc_castSucc] at hj
          simp [hu j hj]

/-- **Exact Zero-Elimination Theorem**: realizing `φ` at `w : Fin d → ℕ` in `ℕ` is equivalent to
realizing `elimZeroFormula (zeroMask w) φ` at `pnatLift w` in `ℕ+`. -/
theorem realize_elimZeroFormula :
    ∀ {d : ℕ} (φ : mulLanguage.BoundedFormula Empty d) (w : Fin d → ℕ),
      φ.Realize (M := ℕ) Empty.elim w ↔
        (elimZeroFormula (zeroMask w) φ).Realize (M := ℕ+) Empty.elim (pnatLift w)
  | _, .falsum, w => by simp [elimZeroFormula_falsum, BoundedFormula.Realize]
  | _, .equal t₁ t₂, w => by
    change (t₁.bdEqual t₂).Realize (M := ℕ) Empty.elim w ↔
      (elimZeroFormula (zeroMask w) (t₁.bdEqual t₂)).Realize (M := ℕ+) Empty.elim (pnatLift w)
    rw [elimZeroFormula_equal, BoundedFormula.realize_bdEqual]
    by_cases h1 : isZeroTerm (zeroMask w) t₁ = true <;>
      by_cases h2 : isZeroTerm (zeroMask w) t₂ = true
    · simp [h1, h2, (realize_term_eq_zero_iff w t₁).mpr h1,
        (realize_term_eq_zero_iff w t₂).mpr h2]
    · have ht₂ : isZeroTerm (zeroMask w) t₂ = false := Bool.eq_false_iff.mpr h2
      have hne : t₂.realize (M := ℕ) (Sum.elim Empty.elim w) ≠ 0 := by
        intro h0; exact h2 ((realize_term_eq_zero_iff w t₂).mp h0)
      simp [h1, h2, (realize_term_eq_zero_iff w t₁).mpr h1, hne.symm]
    · have ht₁ : isZeroTerm (zeroMask w) t₁ = false := Bool.eq_false_iff.mpr h1
      have hne : t₁.realize (M := ℕ) (Sum.elim Empty.elim w) ≠ 0 := by
        intro h0; exact h1 ((realize_term_eq_zero_iff w t₁).mp h0)
      simp [h1, h2, (realize_term_eq_zero_iff w t₂).mpr h2, hne]
    · have ht₁ : isZeroTerm (zeroMask w) t₁ = false := Bool.eq_false_iff.mpr h1
      have ht₂ : isZeroTerm (zeroMask w) t₂ = false := Bool.eq_false_iff.mpr h2
      simp only [h1, h2, Bool.and_false, ↓reduceIte, Bool.or_self, Bool.false_eq_true,
        BoundedFormula.realize_bdEqual]
      rw [realize_term_eq_pnatLift w ht₁, realize_term_eq_pnatLift w ht₂, PNat.coe_inj]
  | _, .rel R _, _ => Empty.elim R
  | _, .imp φ₁ φ₂, w => by
    simp only [elimZeroFormula_imp, BoundedFormula.realize_imp]
    rw [realize_elimZeroFormula φ₁ w, realize_elimZeroFormula φ₂ w]
  | _, .all ψ, w => by
    simp only [elimZeroFormula_all, BoundedFormula.realize_inf, BoundedFormula.realize_all]
    constructor
    · intro h
      refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
      · have h0 := (realize_elimZeroFormula ψ (Fin.snoc w 0)).mp (h 0)
        rw [zeroMask_snoc, decide_eq_true rfl, pnatLift_snoc_zero] at h0
        refine (elimZeroFormula_realize_congr (Fin.snoc (zeroMask w) true) ψ
          (fun i hi ↦ ?_)).mp h0
        refine Fin.lastCases (by simp) (fun j _ ↦ by simp) i hi
      · have ha := (realize_elimZeroFormula ψ (Fin.snoc w (a : ℕ))).mp (h (a : ℕ))
        simpa [zeroMask_snoc, a.ne_zero, pnatLift_snoc_pnat] using ha
    · rintro ⟨hT, hF⟩ x
      by_cases hx : x = 0
      · subst hx
        refine (realize_elimZeroFormula ψ (Fin.snoc w 0)).mpr ?_
        rw [zeroMask_snoc, decide_eq_true rfl, pnatLift_snoc_zero]
        exact (elimZeroFormula_realize_congr (Fin.snoc (zeroMask w) true) ψ
          (fun i hi ↦ Fin.lastCases (by simp) (fun j _ ↦ by simp) i hi)).mp (hT 1)
      · let a : ℕ+ := ⟨x, Nat.pos_of_ne_zero hx⟩
        have ha : (a : ℕ) = x := rfl
        rw [← ha]
        refine (realize_elimZeroFormula ψ (Fin.snoc w (a : ℕ))).mpr ?_
        simpa [zeroMask_snoc, a.ne_zero, pnatLift_snoc_pnat] using hF a

/-- Realizing `φ` on `applyZeroMask Z w` in `ℕ` is equivalent to realizing `elimZeroFormula Z φ`
on `w` in `ℕ+`. -/
theorem realize_applyZeroMask_iff {d : ℕ} (φ : mulLanguage.BoundedFormula Empty d)
    (Z : Fin d → Bool) (w : Fin d → ℕ+) :
    φ.Realize (M := ℕ) Empty.elim (applyZeroMask Z w) ↔
      (elimZeroFormula Z φ).Realize (M := ℕ+) Empty.elim w := by
  have h := realize_elimZeroFormula φ (applyZeroMask Z w)
  rw [zeroMask_applyZeroMask] at h
  refine h.trans (elimZeroFormula_realize_congr Z φ fun i hi ↦ ?_)
  simp [pnatLift_def, applyZeroMask_apply, hi, (w i).ne_zero]
  rfl

/-- On any `mulLanguage` sentence `σ`, `ℕ ⊨ σ ↔ ℕ+ ⊨ elimZeroFormula Fin.elim0 σ`. -/
theorem realize_sentence_nat_iff (σ : mulLanguage.Sentence) :
    ℕ ⊨ σ ↔ ℕ+ ⊨ elimZeroFormula Fin.elim0 σ := by
  have h := realize_elimZeroFormula σ Fin.elim0
  have hz : zeroMask (Fin.elim0 : Fin 0 → ℕ) = Fin.elim0 := funext fun i ↦ Fin.elim0 i
  have hp : pnatLift (Fin.elim0 : Fin 0 → ℕ) = Fin.elim0 := funext fun i ↦ Fin.elim0 i
  rw [hz, hp] at h
  rw [Sentence.Realize, Sentence.Realize, Formula.Realize, Formula.Realize]
  convert h using 2

end ZeroElimination

/-! ## Section 2: Computability of Zero Elimination and Decidability of `skolemTheoryNat` -/

section ComputableZeroElimination

private lemma lt_allCode_sub_one_nat (c : ℕ) : c + 1 < allCode c := by
  rw [allCode_def]
  have h := Nat.unpair_add_le (Nat.pair 4 c)
  rw [Nat.unpair_pair] at h
  omega

/-- Binary bitmask encoding `Z : Fin d → Bool` as `∑ i, if Z i then 2 ^ i.1 else 0`. -/
def maskCode {d : ℕ} (Z : Fin d → Bool) : ℕ :=
  ∑ i : Fin d, if Z i then 2 ^ i.1 else 0

lemma maskCode_def {d : ℕ} (Z : Fin d → Bool) :
    maskCode Z = ∑ i : Fin d, if Z i then 2 ^ i.1 else 0 := by rfl

lemma maskCode_lt {d : ℕ} (Z : Fin d → Bool) : maskCode Z < 2 ^ d := by
  induction d with
  | zero => simp [maskCode_def]
  | succ d ih =>
    rw [maskCode_def, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 : (∑ i : Fin d, if Z i.castSucc then 2 ^ i.1 else 0) < 2 ^ d :=
      ih (fun i ↦ Z i.castSucc)
    have h2 : (if Z (Fin.last d) then 2 ^ d else 0) ≤ 2 ^ d := by
      split_ifs <;> simp
    rw [Nat.pow_succ]; omega

@[simp] lemma maskCode_elim0 (Z : Fin 0 → Bool) : maskCode Z = 0 := by
  simp [maskCode_def]

@[simp] lemma maskCode_snoc_false {d : ℕ} (Z : Fin d → Bool) :
    maskCode (Fin.snoc Z false) = maskCode Z := by
  rw [maskCode_def, Fin.sum_univ_castSucc]
  simp [maskCode_def]

@[simp] lemma maskCode_snoc_true {d : ℕ} (Z : Fin d → Bool) :
    maskCode (Fin.snoc Z true) = maskCode Z + 2 ^ d := by
  rw [maskCode_def, Fin.sum_univ_castSucc]
  simp [maskCode_def]

lemma testBit_maskCode {d : ℕ} (Z : Fin d → Bool) (j : Fin d) :
    Nat.testBit (maskCode Z) j.1 = Z j := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · cases h : Z (Fin.last d)
      · rw [show Z = Fin.snoc (fun i ↦ Z i.castSucc) false from by
            ext k; refine Fin.lastCases (by simp [h]) (fun _ ↦ by simp) k,
          maskCode_snoc_false]
        exact Nat.testBit_lt_two_pow (maskCode_lt _)
      · rw [show Z = Fin.snoc (fun i ↦ Z i.castSucc) true from by
            ext k; refine Fin.lastCases (by simp [h]) (fun _ ↦ by simp) k,
          maskCode_snoc_true]
        have hlt := maskCode_lt (fun i ↦ Z i.castSucc)
        rw [Fin.val_last, Nat.testBit_eq_decide_div_mod_eq,
          Nat.add_div_right _ (Nat.two_pow_pos d), Nat.div_eq_of_lt hlt]
        simp
    · rw [maskCode_def, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hmask : (∑ k : Fin d, if Z k.castSucc then 2 ^ k.1 else 0) =
          maskCode (fun k ↦ Z k.castSucc) := rfl
      rw [hmask]
      cases hlast : Z (Fin.last d)
      · simpa using ih (fun k ↦ Z k.castSucc) i
      · simp only [↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt i.isLt, ih (fun k ↦ Z k.castSucc) i]

private lemma primrec_two_pow : Primrec (fun n : ℕ ↦ 2 ^ n) :=
  (Primrec.nat_iterate Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂).of_eq fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih =>
      change (fun b ↦ 2 * b)^[k + 1] 1 = 2 ^ (k + 1)
      change (fun b ↦ 2 * b)^[k] 1 = 2 ^ k at ih
      rw [Function.iterate_succ_apply', ih, Nat.pow_succ, Nat.mul_comm]

/-- Gödel-code version of `isZeroTerm` under bitmask `m`. -/
def isZeroTermCode (m c : ℕ) : Bool :=
  match c.unpair.1 with
  | 0 => Nat.testBit m (c.unpair.2 / 2)
  | 1 => (Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2).any fun x ↦
      if _ : x < c then isZeroTermCode m x else false
  | _ => false
termination_by c

private lemma primrec₂_isZeroTermCode : Primrec₂ isZeroTermCode := by
  have hm : Primrec fun p : ℕ × List Bool ↦ p.1 := Primrec.fst
  have hlen : Primrec fun p : ℕ × List Bool ↦ p.2.length := Primrec.list_length.comp Primrec.snd
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have htestBit : Primrec₂ Nat.testBit :=
    (Primrec.eq.decide.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_div.comp Primrec.fst (primrec_two_pow.comp Primrec.snd))
        (Primrec.const 2))
      (Primrec.const 1)).of_eq fun ⟨m, i⟩ ↦ by
      simp [Nat.testBit_eq_decide_div_mod_eq]
  have hvar : Primrec fun p : ℕ × List Bool ↦ Nat.testBit p.1 (p.2.length.unpair.2 / 2) :=
    htestBit.comp hm (Primrec.nat_div.comp hbody (Primrec.const 2))
  have hl := (Primrec.ofNat (List ℕ)).comp
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hbody))))
  have hgetD : Primrec₂ fun (hist : List Bool) (x : ℕ) ↦ hist.getD x false :=
    Primrec.list_getD false
  have hfunc : Primrec fun p : ℕ × List Bool ↦
      (Denumerable.ofNat (List ℕ)
        p.2.length.unpair.2.unpair.2.unpair.2).any fun x ↦ p.2.getD x false := by
    have h1 := Primrec.list_map hl (hgetD.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
    refine (Primrec.list_foldr h1 (Primrec.const false)
      (Primrec.or.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun p ↦ ?_
    dsimp only
    induction (Denumerable.ofNat (List ℕ) p.2.length.unpair.2.unpair.2.unpair.2) with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons, List.foldr_cons, List.any_cons, ih]
  have hstep : Primrec₂ fun (m : ℕ) (hist : List Bool) ↦
      some (if hist.length.unpair.1 = 0 then Nat.testBit m (hist.length.unpair.2 / 2)
        else if hist.length.unpair.1 = 1 then
          (Denumerable.ofNat (List ℕ) hist.length.unpair.2.unpair.2.unpair.2).any fun x ↦
            hist.getD x false
        else false) :=
    (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hvar
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hfunc (Primrec.const false)))).to₂
  refine Primrec.nat_strong_rec isZeroTermCode hstep fun m c ↦ ?_
  conv_rhs => rw [isZeroTermCode]
  simp only [Option.some.injEq, List.length_map, List.length_range]
  rcases h : c.unpair.1 with _ | _ | _
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 1; ext x
    by_cases hx : x < c <;> simp [hx, List.getD_eq_getElem?_getD]
  · simp

private lemma isZeroTermCode_encodeTerm {d : ℕ} (Z : Fin d → Bool)
    (t : mulLanguage.Term (Empty ⊕ Fin d)) :
    isZeroTermCode (maskCode Z) (encodeTerm t) = isZeroTerm Z t := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact Empty.elim e
    · have henc : encodeTerm (L := mulLanguage) (α := Empty ⊕ Fin d) (Term.var (Sum.inr i)) =
          Nat.pair 0 (2 * i.val + 1) := by rw [encodeTerm_var, varCode_def]; rfl
      rw [isZeroTermCode, henc, Nat.unpair_pair]
      simp [Nat.add_div, testBit_maskCode]
  | func ω ts ih =>
    obtain ⟨rfl, hω⟩ := mulLanguage_func_eq ω
    dsimp only at hω
    subst hω
    have henc : encodeTerm (Term.func mulLanguageOp ts) =
        funcCode 2 (ComputableLanguage.encodeFunc (L := mulLanguage) mulLanguageOp)
          (Encodable.encode [encodeTerm (ts 0), encodeTerm (ts 1)]) := by
      rw [encodeTerm_func, funcCode_def]; congr 1
    have hlt0 : encodeTerm (ts 0) < encodeTerm (Term.func mulLanguageOp ts) := by
      rw [encodeTerm_func]; exact lt_funcCode_of_mem (List.mem_ofFn.2 ⟨0, rfl⟩)
    have hlt1 : encodeTerm (ts 1) < encodeTerm (Term.func mulLanguageOp ts) := by
      rw [encodeTerm_func]; exact lt_funcCode_of_mem (List.mem_ofFn.2 ⟨1, rfl⟩)
    rw [henc, funcCode_def] at hlt0 hlt1
    conv_lhs => rw [isZeroTermCode, henc, funcCode_def, Nat.unpair_pair]
    dsimp only
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, List.any_cons, List.any_nil,
      Bool.or_false, hlt0, hlt1, ↓reduceDIte, ih 0, ih 1, isZeroTerm_func_two]

/-- Gödel-code version of `elimZeroFormula` taking scope `d`, bitmask `mask`, and bounded formula
code `c`. -/
def elimZeroFormulaCode (d mask c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => falsumCode
  | 1 =>
      let z₁ := isZeroTermCode mask body.unpair.1
      let z₂ := isZeroTermCode mask body.unpair.2
      if z₁ && z₂ then topCode else if z₁ || z₂ then falsumCode else c
  | 3 =>
      let r₁ := if _ : body.unpair.1 < c then elimZeroFormulaCode d mask body.unpair.1 else 0
      let r₂ := if _ : body.unpair.2 < c then elimZeroFormulaCode d mask body.unpair.2 else 0
      impCode r₁ r₂
  | 4 =>
      let rT := if _ : body < c then elimZeroFormulaCode (d + 1) (mask + 2 ^ d) body else 0
      let rF := if _ : body < c then elimZeroFormulaCode (d + 1) mask body else 0
      andCode (allCode rT) (allCode rF)
  | _ => 0
termination_by c

private def elimZeroDiagAux (m d mask : ℕ) : ℕ :=
  if _ : d ≤ m ∧ mask < 2 ^ d then
    let c := m - d
    let body := c.unpair.2
    match c.unpair.1 with
    | 0 => falsumCode
    | 1 =>
        let z₁ := isZeroTermCode mask body.unpair.1
        let z₂ := isZeroTermCode mask body.unpair.2
        if z₁ && z₂ then topCode else if z₁ || z₂ then falsumCode else c
    | 3 =>
        let r₁ := if _ : d + body.unpair.1 < m then elimZeroDiagAux (d + body.unpair.1) d mask
          else 0
        let r₂ := if _ : d + body.unpair.2 < m then elimZeroDiagAux (d + body.unpair.2) d mask
          else 0
        impCode r₁ r₂
    | 4 =>
        let rT := if _ : (d + 1) + body < m then
            elimZeroDiagAux ((d + 1) + body) (d + 1) (mask + 2 ^ d)
          else 0
        let rF := if _ : (d + 1) + body < m then
            elimZeroDiagAux ((d + 1) + body) (d + 1) mask
          else 0
        andCode (allCode rT) (allCode rF)
    | _ => 0
  else 0
termination_by m

private lemma elimZeroDiagAux_eq (m d mask : ℕ) :
    elimZeroDiagAux m d mask =
      if d ≤ m ∧ mask < 2 ^ d then elimZeroFormulaCode d mask (m - d) else 0 := by
  induction m using Nat.strong_induction_on generalizing d mask with
  | ind m ih =>
    conv_lhs => rw [elimZeroDiagAux]
    by_cases hdm : d ≤ m ∧ mask < 2 ^ d
    · simp only [hdm]
      set c := m - d
      conv_rhs => rw [elimZeroFormulaCode]
      dsimp only
      rcases htag : c.unpair.1 with _ | _ | _ | _ | _ | _
      · rfl
      · rfl
      · rfl
      · have hce : c = impCode c.unpair.2.unpair.1 c.unpair.2.unpair.2 := by
          rw [impCode_def, Nat.pair_unpair]; exact (Nat.pair_unpair c).symm.trans (by rw [htag])
        have hlt₁ : c.unpair.2.unpair.1 < c := lt_of_lt_of_eq (lt_impCode_left _ _) hce.symm
        have hlt₂ : c.unpair.2.unpair.2 < c := lt_of_lt_of_eq (lt_impCode_right _ _) hce.symm
        have hm₁ : d + c.unpair.2.unpair.1 < m := by omega
        have hm₂ : d + c.unpair.2.unpair.2 < m := by omega
        simp only [hm₁, hm₂, hlt₁, hlt₂, ↓reduceDIte]
        rw [ih _ hm₁ d mask, ih _ hm₂ d mask]
        simp [hdm.2]
      · have hce : c = allCode c.unpair.2 :=
          (Nat.pair_unpair c).symm.trans (by rw [htag]; rfl)
        have hlt : c.unpair.2 < c := lt_of_lt_of_eq (lt_allCode _) hce.symm
        have hlt1 : c.unpair.2 + 1 < c := lt_of_lt_of_eq (lt_allCode_sub_one_nat _) hce.symm
        have hm' : (d + 1) + c.unpair.2 < m := by omega
        have hmaskF : mask < 2 ^ (d + 1) := lt_of_lt_of_le hdm.2 (by rw [Nat.pow_succ]; omega)
        have hmaskT : mask + 2 ^ d < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
        simp only [hm', hlt, ↓reduceDIte]
        rw [ih _ hm' (d + 1) (mask + 2 ^ d), ih _ hm' (d + 1) mask]
        simp [hmaskT, hmaskF]
      · rfl
    · simp only [hdm, ↓reduceDIte, ↓reduceIte]

private def elimZeroDiagRow (m : ℕ) : List (List ℕ) :=
  (List.range (m + 1)).map fun d ↦ (List.range (2 ^ d)).map (elimZeroDiagAux m d)

private lemma elimZeroDiagRow_getD (m k idx mask : ℕ) :
    ((((List.range m).map elimZeroDiagRow).getD k []).getD idx []).getD mask 0 =
      if k < m then if idx ≤ k ∧ mask < 2 ^ idx then elimZeroDiagAux k idx mask else 0 else 0 := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases hk : k < m
  · simp only [hk, ↓reduceIte, List.getElem?_map, List.getElem?_range hk, Option.map_some,
      Option.getD_some, elimZeroDiagRow]
    by_cases hidx : idx ≤ k
    · have hlt : idx < k + 1 := Nat.lt_succ_of_le hidx
      simp only [hidx, true_and, List.getElem?_range hlt, Option.map_some, Option.getD_some]
      by_cases hmask : mask < 2 ^ idx
      · simp [hmask]
      · simp [hmask]
    · simp [hidx]
  · simp [hk]

private lemma primrec_elimZeroFormulaCode_zero : Primrec (elimZeroFormulaCode 0 0) := by
  let Col := List ℕ
  let Row := List Col
  let Hist := List Row
  have hlookup : Primrec fun x : Hist × (ℕ × (ℕ × ℕ)) ↦
      ((x.1.getD x.2.1 []).getD x.2.2.1 []).getD x.2.2.2 0 :=
    (Primrec.list_getD 0).comp
      ((Primrec.list_getD ([] : Col)).comp
        ((Primrec.list_getD ([] : Row)).comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hm : Primrec fun p : (Hist × ℕ) × ℕ ↦ p.1.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)
  have hd : Primrec fun p : (Hist × ℕ) × ℕ ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hmask : Primrec fun p : (Hist × ℕ) × ℕ ↦ p.2 := Primrec.snd
  have hc : Primrec fun p : (Hist × ℕ) × ℕ ↦ p.1.1.length - p.1.2 := Primrec.nat_sub.comp hm hd
  have htag := Primrec.fst.comp (Primrec.unpair.comp hc)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hc)
  have hb1 := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hz1 : Primrec fun p : (Hist × ℕ) × ℕ ↦
      isZeroTermCode p.2 (p.1.1.length - p.1.2).unpair.2.unpair.1 :=
    primrec₂_isZeroTermCode.comp hmask hb1
  have hz2 : Primrec fun p : (Hist × ℕ) × ℕ ↦
      isZeroTermCode p.2 (p.1.1.length - p.1.2).unpair.2.unpair.2 :=
    primrec₂_isZeroTermCode.comp hmask hb2
  have heqBr : Primrec fun p : (Hist × ℕ) × ℕ ↦
      if isZeroTermCode p.2 (p.1.1.length - p.1.2).unpair.2.unpair.1 &&
          isZeroTermCode p.2 (p.1.1.length - p.1.2).unpair.2.unpair.2 then topCode
      else if isZeroTermCode p.2 (p.1.1.length - p.1.2).unpair.2.unpair.1 ||
          isZeroTermCode p.2 (p.1.1.length - p.1.2).unpair.2.unpair.2 then falsumCode
      else p.1.1.length - p.1.2 :=
    Primrec.ite (Primrec.eq.comp (Primrec.and.comp hz1 hz2) (Primrec.const true))
      (Primrec.const topCode)
      (Primrec.ite (Primrec.eq.comp (Primrec.or.comp hz1 hz2) (Primrec.const true))
        (Primrec.const falsumCode) hc)
  have himpBr : Primrec fun p : (Hist × ℕ) × ℕ ↦
      impCode
        ((p.1.1.getD (p.1.2 + (p.1.1.length - p.1.2).unpair.2.unpair.1) []).getD p.1.2 []
          |>.getD p.2 0)
        ((p.1.1.getD (p.1.2 + (p.1.1.length - p.1.2).unpair.2.unpair.2) []).getD p.1.2 []
          |>.getD p.2 0) :=
    primrec₂_impCode.comp
      (hlookup.comp ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.nat_add.comp hd hb1).pair (hd.pair hmask))))
      (hlookup.comp ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.nat_add.comp hd hb2).pair (hd.pair hmask))))
  have hallBr : Primrec fun p : (Hist × ℕ) × ℕ ↦
      andCode
        (allCode ((p.1.1.getD ((p.1.2 + 1) + (p.1.1.length - p.1.2).unpair.2) []).getD
          (p.1.2 + 1) [] |>.getD (p.2 + 2 ^ p.1.2) 0))
        (allCode ((p.1.1.getD ((p.1.2 + 1) + (p.1.1.length - p.1.2).unpair.2) []).getD
          (p.1.2 + 1) [] |>.getD p.2 0)) :=
    primrec₂_andCode.comp
      (primrec_allCode.comp (hlookup.comp ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.nat_add.comp (Primrec.succ.comp hd) hbody).pair
          ((Primrec.succ.comp hd).pair
            (Primrec.nat_add.comp hmask (primrec_two_pow.comp hd)))))))
      (primrec_allCode.comp (hlookup.comp ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.nat_add.comp (Primrec.succ.comp hd) hbody).pair
          ((Primrec.succ.comp hd).pair hmask)))))
  let cellFn : (Hist × ℕ) × ℕ → ℕ := fun p ↦
    let hist := p.1.1; let d := p.1.2; let mask := p.2
    if d ≤ hist.length ∧ mask < 2 ^ d then
      let c := hist.length - d
      if c.unpair.1 = 0 then falsumCode
      else if c.unpair.1 = 1 then
        let z₁ := isZeroTermCode mask c.unpair.2.unpair.1
        let z₂ := isZeroTermCode mask c.unpair.2.unpair.2
        if z₁ && z₂ then topCode else if z₁ || z₂ then falsumCode else c
      else if c.unpair.1 = 3 then
        impCode
          ((hist.getD (d + c.unpair.2.unpair.1) []).getD d [] |>.getD mask 0)
          ((hist.getD (d + c.unpair.2.unpair.2) []).getD d [] |>.getD mask 0)
      else if c.unpair.1 = 4 then
        andCode
          (allCode ((hist.getD ((d + 1) + c.unpair.2) []).getD (d + 1) []
            |>.getD (mask + 2 ^ d) 0))
          (allCode ((hist.getD ((d + 1) + c.unpair.2) []).getD (d + 1) []
            |>.getD mask 0))
      else 0
    else 0
  have hcell : Primrec₂ fun (hd' : Hist × ℕ) (mask : ℕ) ↦ cellFn (hd', mask) := by
    have hcond : PrimrecPred fun p : (Hist × ℕ) × ℕ ↦ p.1.2 ≤ p.1.1.length ∧ p.2 < 2 ^ p.1.2 :=
      (Primrec.nat_le.comp hd hm).and (Primrec.nat_lt.comp hmask (primrec_two_pow.comp hd))
    have h1 : Primrec cellFn :=
      (Primrec.ite hcond
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) (Primrec.const falsumCode)
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) heqBr
            (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) himpBr
              (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hallBr
                (Primrec.const 0)))))
        (Primrec.const 0)).of_eq fun _ ↦ rfl
    exact h1.to₂
  have hcol : Primrec₂ fun (hist : Hist) (d : ℕ) ↦
      (List.range (2 ^ d)).map (fun mask ↦ cellFn ((hist, d), mask)) :=
    Primrec.list_map (Primrec.list_range.comp (primrec_two_pow.comp Primrec.snd))
      hcell
  have hrowStep : Primrec fun hist : Hist ↦
      some ((List.range (hist.length + 1)).map fun d ↦
        (List.range (2 ^ d)).map fun mask ↦ cellFn ((hist, d), mask)) :=
    Primrec.option_some.comp
      (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length)) hcol)
  have hdiagRow : Primrec elimZeroDiagRow := by
    refine ((Primrec.nat_strong_rec (fun (_ : Unit) (m : ℕ) ↦ elimZeroDiagRow m)
      (hrowStep.comp Primrec.snd).to₂ fun _ m ↦ ?_).comp (Primrec.const ()) Primrec.id)
    simp only [Option.some.injEq]
    rw [elimZeroDiagRow]
    change List.map (fun d ↦ (List.range (2 ^ d)).map fun mask ↦
        cellFn (((List.range m).map elimZeroDiagRow, d), mask))
        (List.range (((List.range m).map elimZeroDiagRow).length + 1)) =
      List.map (fun d ↦ (List.range (2 ^ d)).map (elimZeroDiagAux m d)) (List.range (m + 1))
    rw [List.length_map, List.length_range]
    refine List.map_congr_left fun d hd_mem ↦ List.map_congr_left fun mask hmask_mem ↦ ?_
    have hdm : d ≤ m := Nat.le_of_lt_succ (List.mem_range.mp hd_mem)
    have hmask : mask < 2 ^ d := List.mem_range.mp hmask_mem
    dsimp only [cellFn]
    simp only [List.length_map, List.length_range, hdm, hmask, and_self, ↓reduceIte]
    conv_rhs => rw [elimZeroDiagAux]
    simp only [hdm, hmask, and_self, ↓reduceDIte]
    rcases (m - d).unpair.1 with _ | _ | _ | _ | _ | n
    · simp
    · simp
    · simp
    · simp only [Nat.reduceEqDiff, ↓reduceIte]
      rw [elimZeroDiagRow_getD, elimZeroDiagRow_getD]
      simp only [Nat.le_add_right, hmask, and_self, ↓reduceIte]
      split_ifs <;> rfl
    · have hmaskF : mask < 2 ^ (d + 1) := lt_of_lt_of_le hmask (by rw [Nat.pow_succ]; omega)
      have hmaskT : mask + 2 ^ d < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      rw [elimZeroDiagRow_getD, elimZeroDiagRow_getD]
      simp only [Nat.le_add_right, hmaskF, hmaskT, and_self, ↓reduceIte]
      split_ifs <;> rfl
    · simp
  refine ((Primrec.list_getD 0).comp
    ((Primrec.list_getD ([] : Col)).comp hdiagRow (Primrec.const 0)) (Primrec.const 0)).of_eq
    fun c ↦ ?_
  simp only [elimZeroDiagRow, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (Nat.zero_lt_succ c), Option.map_some, Option.getD_some, pow_zero,
    Nat.lt_one_iff, List.getElem?_range Nat.zero_lt_one, elimZeroDiagAux_eq, Nat.zero_le,
    true_and, ↓reduceIte, Nat.sub_zero]

private lemma elimZeroFormulaCode_encodeBoundedFormula :
    ∀ {d : ℕ} (Z : Fin d → Bool) (φ : mulLanguage.BoundedFormula Empty d),
      elimZeroFormulaCode d (maskCode Z) (encodeBoundedFormula φ) =
        encodeBoundedFormula (elimZeroFormula Z φ)
  | _, Z, .falsum => by
    rw [elimZeroFormulaCode, encodeBoundedFormula_falsum, falsumCode_def, Nat.unpair_pair,
      elimZeroFormula_falsum]
    rfl
  | _, Z, .equal t₁ t₂ => by
    change elimZeroFormulaCode _ (maskCode Z) (encodeBoundedFormula (t₁.bdEqual t₂)) =
      encodeBoundedFormula (elimZeroFormula Z (t₁.bdEqual t₂))
    rw [elimZeroFormulaCode, encodeBoundedFormula_bdEqual, elimZeroFormula_equal]
    have htag : (equalCode (encodeTerm t₁) (encodeTerm t₂)).unpair.1 = 1 := by
      rw [equalCode_def]; simp
    have hb1 : (equalCode (encodeTerm t₁) (encodeTerm t₂)).unpair.2.unpair.1 =
        encodeTerm t₁ := by rw [equalCode_def]; simp
    have hb2 : (equalCode (encodeTerm t₁) (encodeTerm t₂)).unpair.2.unpair.2 =
        encodeTerm t₂ := by rw [equalCode_def]; simp
    dsimp only
    rw [htag, hb1, hb2, isZeroTermCode_encodeTerm, isZeroTermCode_encodeTerm]
    by_cases h1 : isZeroTerm Z t₁ = true <;> by_cases h2 : isZeroTerm Z t₂ = true <;>
      simp [h1, h2, encodeBoundedFormula_top, encodeBoundedFormula_bdEqual]
  | _, _, .rel R _ => Empty.elim R
  | d, Z, .imp φ₁ φ₂ => by
    have hlt₁ := lt_impCode_left (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    have hlt₂ := lt_impCode_right (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    rw [elimZeroFormulaCode, encodeBoundedFormula_imp]
    have htag : (impCode (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)).unpair.1 = 3 := by
      rw [impCode_def]; simp
    have hb1 : (impCode (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)).unpair.2.unpair.1 =
        encodeBoundedFormula φ₁ := by rw [impCode_def]; simp
    have hb2 : (impCode (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)).unpair.2.unpair.2 =
        encodeBoundedFormula φ₂ := by rw [impCode_def]; simp
    dsimp only
    rw [htag, hb1, hb2]
    simp only [hlt₁, hlt₂, ↓reduceDIte,
      elimZeroFormulaCode_encodeBoundedFormula Z φ₁,
      elimZeroFormulaCode_encodeBoundedFormula Z φ₂,
      elimZeroFormula_imp, encodeBoundedFormula_imp]
  | d, Z, .all ψ => by
    have hlt := lt_allCode (encodeBoundedFormula ψ)
    rw [elimZeroFormulaCode, encodeBoundedFormula_all]
    have htag : (allCode (encodeBoundedFormula ψ)).unpair.1 = 4 := by rw [allCode_def]; simp
    have hb : (allCode (encodeBoundedFormula ψ)).unpair.2 = encodeBoundedFormula ψ := by
      rw [allCode_def]; simp
    dsimp only
    rw [htag, hb]
    simp only [hlt, ↓reduceDIte]
    rw [← maskCode_snoc_true Z, ← maskCode_snoc_false Z,
      elimZeroFormulaCode_encodeBoundedFormula (Fin.snoc Z true) ψ,
      elimZeroFormulaCode_encodeBoundedFormula (Fin.snoc Z false) ψ,
      elimZeroFormula_all, encodeBoundedFormula_inf, encodeBoundedFormula_all,
      encodeBoundedFormula_all]

end ComputableZeroElimination

/-! ## Section 3: Decidability of `skolemTheoryNat` (Theorem 4 over `ℕ`) -/

section NatDecidability

/-- Executable decision procedure for `mulLanguage` sentences over `ℕ` (`⟨ℕ; ·, =⟩`). -/
def decideSentenceNat (σ : mulLanguage.Sentence) : Bool :=
  decideSentence (elimZeroFormula Fin.elim0 σ)

lemma decideSentenceNat_def (σ : mulLanguage.Sentence) :
    decideSentenceNat σ = decideSentence (elimZeroFormula Fin.elim0 σ) := by rfl

/-- `decideSentenceNat σ = true` if and only if `ℕ ⊨ σ`. -/
@[simp, grind =] theorem decideSentenceNat_eq_true_iff (σ : mulLanguage.Sentence) :
    decideSentenceNat σ = true ↔ ℕ ⊨ σ := by
  rw [decideSentenceNat_def, decideSentence_eq_true_iff, ← realize_sentence_nat_iff]

/-- `decideSentenceNat σ = true` if and only if `σ ∈ skolemTheoryNat`. -/
theorem decideSentenceNat_eq_true_iff_mem_skolemTheoryNat (σ : mulLanguage.Sentence) :
    decideSentenceNat σ = true ↔ σ ∈ skolemTheoryNat :=
  (decideSentenceNat_eq_true_iff σ).trans (mem_skolemTheoryNat_iff σ).symm

/-- Constructive decidability predicate for membership in `skolemTheoryNat`. -/
@[instance_reducible] def decidableMemSkolemTheoryNat : DecidablePred (· ∈ skolemTheoryNat) :=
  fun σ ↦ decidable_of_iff _ (decideSentenceNat_eq_true_iff_mem_skolemTheoryNat σ)

/-- Total Gödel-code Boolean evaluator deciding `skolemTheoryNat` on sentence codes. -/
noncomputable def decideSentenceNatCode (c : ℕ) : Bool :=
  decideSentenceCode (elimZeroFormulaCode 0 0 c)

lemma decideSentenceNatCode_def (c : ℕ) :
    decideSentenceNatCode c = decideSentenceCode (elimZeroFormulaCode 0 0 c) := by rfl

/-- `decideSentenceNatCode` is a total computable function on `ℕ`. -/
theorem computable_decideSentenceNatCode : Computable decideSentenceNatCode :=
  computable_decideSentenceCode.comp primrec_elimZeroFormulaCode_zero.to_comp

/-- On any `mulLanguage` sentence `σ`, `decideSentenceNatCode (encodeSentence σ)` equals
`decideSentenceNat σ`. -/
@[simp, grind =] theorem decideSentenceNatCode_encodeSentence (σ : mulLanguage.Sentence) :
    decideSentenceNatCode (encodeSentence σ) = decideSentenceNat σ := by
  have hm0 : (0 : ℕ) = maskCode (Fin.elim0 : Fin 0 → Bool) := (maskCode_elim0 _).symm
  rw [decideSentenceNatCode_def, encodeSentence_def, encodeFormula_def]
  conv_lhs => arg 1; arg 2; rw [hm0]
  rw [elimZeroFormulaCode_encodeBoundedFormula, ← encodeFormula_def, ← encodeSentence_def,
    decideSentenceCode_encodeSentence, decideSentenceNat_def]

/-- **Decidability of Skolem Arithmetic over `ℕ`** (Theorem 4):
`skolemTheoryNat` (`Th(⟨ℕ; ·, =⟩)`) is recursion-theoretically decidable (`Theory.IsDecidable`). -/
theorem skolemTheoryNat_isDecidable : skolemTheoryNat.IsDecidable := by
  classical
  have hclosed : skolemTheoryNat.IsDeductivelyClosed := by
    rw [skolemTheoryNat_def]; exact Theory.completeTheory_isDeductivelyClosed ℕ
  rw [hclosed.isDecidable_iff]
  have hsent := computablePred_isSentenceCode mulLanguage
  have hboth : Computable fun c : ℕ ↦
      decide (isSentenceCode mulLanguage c) && decideSentenceNatCode c :=
    Primrec.and.to_comp.comp hsent.decide computable_decideSentenceNatCode
  refine (Computable.computablePred
    (p := fun c : ℕ ↦ (decide (isSentenceCode mulLanguage c) && decideSentenceNatCode c) = true)
    (hboth.of_eq fun _ ↦ by simp)).of_eq fun c ↦ ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, isSentenceCode_iff, theoryCodes_iff]
  constructor
  · rintro ⟨⟨σ, rfl⟩, hdec⟩
    rw [decideSentenceNatCode_encodeSentence,
      decideSentenceNat_eq_true_iff_mem_skolemTheoryNat] at hdec
    exact ⟨σ, hdec, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨⟨σ, rfl⟩, by
      rwa [decideSentenceNatCode_encodeSentence,
        decideSentenceNat_eq_true_iff_mem_skolemTheoryNat]⟩

/-- `skolemTheoryNat` is computably enumerable (`Theory.IsRE`). -/
theorem skolemTheoryNat_isRE : skolemTheoryNat.IsRE := by
  have hclosed : skolemTheoryNat.IsDeductivelyClosed := by
    rw [skolemTheoryNat_def]; exact Theory.completeTheory_isDeductivelyClosed ℕ
  exact skolemTheoryNat_isDecidable.isRE_of_isDeductivelyClosed hclosed

/-- `skolemTheoryNat` is not undecidable. -/
theorem not_isUndecidable_skolemTheoryNat : ¬ skolemTheoryNat.IsUndecidable :=
  not_not.mpr skolemTheoryNat_isDecidable

end NatDecidability

/-! ## Section 4: Definability Characterization and Effective Compilation over `ℕ` -/

section NatDefinability

private def isZeroLastFormula {α : Type*} (k : ℕ) : mulLanguage.BoundedFormula α (k + 1) :=
  ∀' ((Term.func mulLanguageOp ![&((Fin.last k).castSucc), &(Fin.last (k + 1))] :
    mulLanguage.Term (α ⊕ Fin (k + 2))).bdEqual (&((Fin.last k).castSucc)))

private lemma realize_isZeroLastFormula {α : Type*} (k : ℕ) (v : α → ℕ) (xs : Fin k → ℕ)
    (x : ℕ) :
    (isZeroLastFormula k).Realize (M := ℕ) v (Fin.snoc xs x) ↔ x = 0 := by
  simp only [isZeroLastFormula, BoundedFormula.realize_all, BoundedFormula.realize_bdEqual,
    Term.realize_func, mulLanguage_funMap_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun h ↦ by simpa using (h 0).symm, fun hx y ↦ by simp [hx]⟩

private def toPNatNZ (n : ℕ) (hn : n ≠ 0) : ℕ+ := ⟨n, Nat.pos_of_ne_zero hn⟩

@[simp] private lemma coe_toPNatNZ (n : ℕ) (hn : n ≠ 0) : (toPNatNZ n hn : ℕ) = n := rfl

private lemma relativizePosTerm_realize {α : Type*} {k : ℕ}
    (t : mulLanguage.Term (α ⊕ Fin k)) {v : α → ℕ} (hv : ∀ a, v a ≠ 0)
    {xs : Fin k → ℕ} (hxs : ∀ j, xs j ≠ 0) :
    t.realize (M := ℕ) (Sum.elim v xs) =
      (t.realize (M := ℕ+)
        (Sum.elim (fun a ↦ toPNatNZ (v a) (hv a)) (fun j ↦ toPNatNZ (xs j) (hxs j))) : ℕ) := by
  induction t with
  | var x => rcases x with a | j <;> rfl
  | func ω ts ih =>
    obtain ⟨rfl, hω⟩ := mulLanguage_func_eq ω
    dsimp only at hω
    subst hω
    simp [mulLanguage_funMap_two, ih 0, ih 1]

private def relativizePos {α : Type*} :
    ∀ {k : ℕ}, mulLanguage.BoundedFormula α k → mulLanguage.BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => t₁.bdEqual t₂
  | _, .rel R _ => Empty.elim R
  | _, .imp φ₁ φ₂ => (relativizePos φ₁).imp (relativizePos φ₂)
  | k, .all ψ => ∀' (((isZeroLastFormula k).not).imp (relativizePos ψ))

private lemma realize_relativizePos {α : Type*} :
    ∀ {k : ℕ} (φ : mulLanguage.BoundedFormula α k) {v : α → ℕ} (hv : ∀ a, v a ≠ 0)
      {xs : Fin k → ℕ} (hxs : ∀ j, xs j ≠ 0),
      (relativizePos φ).Realize (M := ℕ) v xs ↔
        φ.Realize (M := ℕ+) (fun a ↦ toPNatNZ (v a) (hv a))
          (fun j ↦ toPNatNZ (xs j) (hxs j))
  | _, .falsum, _, _, _, _ => by simp [relativizePos, BoundedFormula.Realize]
  | _, .equal t₁ t₂, v, hv, xs, hxs => by
    change (relativizePos (t₁.bdEqual t₂)).Realize (M := ℕ) v xs ↔
      (t₁.bdEqual t₂).Realize (M := ℕ+)
        (fun a ↦ toPNatNZ (v a) (hv a)) (fun j ↦ toPNatNZ (xs j) (hxs j))
    have hrel_eq : relativizePos (t₁.bdEqual t₂) = t₁.bdEqual t₂ := rfl
    rw [hrel_eq, BoundedFormula.realize_bdEqual, BoundedFormula.realize_bdEqual,
      relativizePosTerm_realize t₁ hv hxs, relativizePosTerm_realize t₂ hv hxs, PNat.coe_inj]
  | _, .rel R _, _, _, _, _ => Empty.elim R
  | _, .imp φ₁ φ₂, v, hv, xs, hxs => by
    dsimp only [relativizePos]
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp,
      realize_relativizePos φ₁ hv hxs, realize_relativizePos φ₂ hv hxs]
  | k, .all ψ, v, hv, xs, hxs => by
    simp only [relativizePos, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_not, realize_isZeroLastFormula]
    constructor
    · intro h a
      have hsnoc : ∀ j : Fin (k + 1), Fin.snoc (α := fun _ ↦ ℕ) xs (a : ℕ) j ≠ 0 := by
        intro j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [a.ne_zero]
        · simp [hxs i]
      have hr := (realize_relativizePos ψ hv hsnoc).mp (h (a : ℕ) a.ne_zero)
      refine (iff_of_eq (congrArg (BoundedFormula.Realize ψ _) ?_)).mp hr
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · apply PNat.eq; rw [coe_toPNatNZ, Fin.snoc_last, Fin.snoc_last]
      · apply PNat.eq; rw [coe_toPNatNZ, Fin.snoc_castSucc, Fin.snoc_castSucc, coe_toPNatNZ]
    · intro h x hx
      let a : ℕ+ := toPNatNZ x hx
      have hsnoc : ∀ j : Fin (k + 1), Fin.snoc (α := fun _ ↦ ℕ) xs x j ≠ 0 := by
        intro j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [hx]
        · simp [hxs i]
      refine (realize_relativizePos ψ hv hsnoc).mpr ?_
      refine (iff_of_eq (congrArg (BoundedFormula.Realize ψ _) ?_)).mpr (h a)
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · apply PNat.eq; rw [coe_toPNatNZ, Fin.snoc_last, Fin.snoc_last]; rfl
      · apply PNat.eq; rw [coe_toPNatNZ, Fin.snoc_castSucc, Fin.snoc_castSucc, coe_toPNatNZ]

private lemma formula_realize_relativizePos {α : Type*} (φ : mulLanguage.Formula α)
    {v : α → ℕ} (hv : ∀ a, v a ≠ 0) :
    Formula.Realize (M := ℕ) (relativizePos φ) v ↔
      φ.Realize (M := ℕ+) (fun a ↦ toPNatNZ (v a) (hv a)) := by
  have h := realize_relativizePos φ hv (xs := (Fin.elim0 : Fin 0 → ℕ)) (fun j ↦ j.elim0)
  simp only [Formula.Realize]
  refine h.trans (iff_of_eq (congrArg (BoundedFormula.Realize φ _) (Subsingleton.elim _ _)))

private lemma realize_relabel_sumInr {d : ℕ} {M : Type*} [mulLanguage.Structure M]
    (φ : mulLanguage.Formula (Fin d)) (u : Fin d → M) :
    (Language.BoundedFormula.relabel Sum.inr φ).Realize Empty.elim u ↔ φ.Realize u := by
  simp only [Formula.Realize, BoundedFormula.realize_relabel]
  refine iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) ?_ ?_)
  · ext i; simp
  · ext j; exact Fin.elim0 j

/-- **Exact `ℕ`-Definability Characterization** (Theorem 2 extended to `ℕ`):
a subset $S \subseteq \mathbb{N}^d$ is parameter-free definable in $\langle \mathbb{N}; \cdot, =
\rangle$ if and only if for every zero-coordinate mask $Z : \mathrm{Fin}\, d \to \mathrm{Bool}$,
the corresponding positive-integer slice is semiskolemian. -/
theorem definable_nat_iff_semiskolemian_slices {d : ℕ} (S : Set (Fin d → ℕ)) :
    (∅ : Set ℕ).Definable mulLanguage S ↔
      ∀ Z : Fin d → Bool,
        IsSemiskolemian {w : Fin d → ℕ+ | applyZeroMask Z w ∈ S} := by
  constructor
  · intro hS Z
    obtain ⟨φ, rfl⟩ := Set.empty_definable_iff.mp hS
    have hset : {w : Fin d → ℕ+ | applyZeroMask Z w ∈ {u : Fin d → ℕ | φ.Realize u}} =
        {w : Fin d → ℕ+ |
          (elimZeroFormula Z (Language.BoundedFormula.relabel Sum.inr φ)).Realize Empty.elim w} :=
      by
        ext w
        simp only [Set.mem_ofPred_eq]
        rw [← realize_relabel_sumInr φ (applyZeroMask Z w),
          realize_applyZeroMask_iff (Language.BoundedFormula.relabel Sum.inr φ) Z w]
    rw [hset]
    exact isSemiskolemian_realize_boundedFormula _
  · intro hSlices
    have hunion : S = ⋃ Z : Fin d → Bool, {u : Fin d → ℕ | zeroMask u = Z ∧ u ∈ S} := by
      ext u; simp
    rw [hunion]
    refine Set.definable_iUnion_of_finite fun Z ↦ ?_
    obtain ⟨ψ, hψ⟩ := Set.empty_definable_iff.mp (hSlices Z).definable
    let ψ' : mulLanguage.Formula (Unit ⊕ {i : Fin d // Z i = false}) :=
      Language.Formula.relabel
        (fun i ↦ if hi : Z i then Sum.inl () else Sum.inr ⟨i, Bool.eq_false_iff.mpr hi⟩) ψ
    let θ : mulLanguage.Formula (Fin d ⊕ Unit) :=
      Language.Formula.relabel
        (Sum.elim (fun _ ↦ Sum.inr ()) (fun i ↦ Sum.inl i.1)) (relativizePos ψ')
    have hθ_def : (∅ : Set ℕ).Definable mulLanguage {w : Fin d ⊕ Unit → ℕ | θ.Realize w} :=
      Set.empty_definable_iff.mpr ⟨θ, rfl⟩
    have hzero_def : ∀ i : Fin d,
        (∅ : Set ℕ).Definable mulLanguage {u : Fin d → ℕ | u i = 0} := fun i ↦ by
      let x : mulLanguage.Term (Fin d ⊕ Unit) := Term.var (Sum.inl i)
      let y : mulLanguage.Term (Fin d ⊕ Unit) := Term.var (Sum.inr ())
      let mulTerm : mulLanguage.Term (Fin d ⊕ Unit) := Term.func mulLanguageOp ![x, y]
      have hEq : (∅ : Set ℕ).Definable mulLanguage
          {v : Fin d ⊕ Unit → ℕ | mulTerm.realize v = x.realize v} :=
        Set.DefinableFun.ofPred_eq mulTerm.definableFun_realize x.definableFun_realize
      convert hEq.forall_of_finite using 1
      ext u
      simp only [Set.mem_ofPred_eq, mulTerm, x, y, Term.realize_func,
        mulLanguage_funMap_two, Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var,
        Sum.elim_inl, Sum.elim_inr]
      exact ⟨fun hu _ ↦ by simp [hu], fun hu ↦ by simpa using (hu fun _ ↦ 0).symm⟩
    have hmask_def : (∅ : Set ℕ).Definable mulLanguage {u : Fin d → ℕ | zeroMask u = Z} := by
      have hset : {u : Fin d → ℕ | zeroMask u = Z} =
          ⋂ i : Fin d, if Z i then {u : Fin d → ℕ | u i = 0} else {u : Fin d → ℕ | u i ≠ 0} := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_iInter, funext_iff, zeroMask_apply]
        refine forall_congr' fun i ↦ ?_
        cases Z i <;> simp
      rw [hset]
      refine Set.definable_iInter_of_finite fun i ↦ ?_
      cases h : Z i
      · have hc := (hzero_def i).compl
        rw [Set.compl_def] at hc
        simpa [h] using hc
      · simpa [h] using hzero_def i
    have hone_def : (∅ : Set ℕ).Definable mulLanguage
        {w : Fin d ⊕ Unit → ℕ | w (Sum.inr ()) = 1} := by
      let x : mulLanguage.Term ((Fin d ⊕ Unit) ⊕ Unit) := Term.var (Sum.inl (Sum.inr ()))
      let y : mulLanguage.Term ((Fin d ⊕ Unit) ⊕ Unit) := Term.var (Sum.inr ())
      let mulTerm : mulLanguage.Term ((Fin d ⊕ Unit) ⊕ Unit) := Term.func mulLanguageOp ![x, y]
      have hEq : (∅ : Set ℕ).Definable mulLanguage
          {v : (Fin d ⊕ Unit) ⊕ Unit → ℕ | mulTerm.realize v = y.realize v} :=
        Set.DefinableFun.ofPred_eq mulTerm.definableFun_realize y.definableFun_realize
      convert hEq.forall_of_finite using 1
      ext w
      simp only [Set.mem_ofPred_eq, mulTerm, x, y, Term.realize_func,
        mulLanguage_funMap_two, Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var,
        Sum.elim_inl, Sum.elim_inr]
      exact ⟨fun hw _ ↦ by simp [hw], fun hw ↦ by simpa using hw fun _ ↦ 1⟩
    have hmask_lift_def : (∅ : Set ℕ).Definable mulLanguage
        {w : Fin d ⊕ Unit → ℕ | zeroMask (w ∘ Sum.inl) = Z} := by
      have hset : {w : Fin d ⊕ Unit → ℕ | zeroMask (w ∘ Sum.inl) = Z} =
          ⋂ i : Fin d, if Z i then {w : Fin d ⊕ Unit → ℕ | w (Sum.inl i) = 0}
            else {w : Fin d ⊕ Unit → ℕ | w (Sum.inl i) ≠ 0} := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_iInter, funext_iff, zeroMask_apply,
          Function.comp_apply]
        refine forall_congr' fun i ↦ ?_
        cases Z i <;> simp
      rw [hset]
      refine Set.definable_iInter_of_finite fun i ↦ ?_
      have hi : (∅ : Set ℕ).Definable mulLanguage
          {w : Fin d ⊕ Unit → ℕ | w (Sum.inl i) = 0} := by
        let x : mulLanguage.Term ((Fin d ⊕ Unit) ⊕ Unit) := Term.var (Sum.inl (Sum.inl i))
        let y : mulLanguage.Term ((Fin d ⊕ Unit) ⊕ Unit) := Term.var (Sum.inr ())
        let mulTerm : mulLanguage.Term ((Fin d ⊕ Unit) ⊕ Unit) :=
          Term.func mulLanguageOp ![x, y]
        have hEq : (∅ : Set ℕ).Definable mulLanguage
            {v : (Fin d ⊕ Unit) ⊕ Unit → ℕ | mulTerm.realize v = x.realize v} :=
          Set.DefinableFun.ofPred_eq mulTerm.definableFun_realize x.definableFun_realize
        convert hEq.forall_of_finite using 1
        ext w
        simp only [Set.mem_ofPred_eq, mulTerm, x, y, Term.realize_func,
          mulLanguage_funMap_two, Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var,
          Sum.elim_inl, Sum.elim_inr]
        exact ⟨fun hw _ ↦ by simp [hw], fun hw ↦ by simpa using (hw fun _ ↦ 0).symm⟩
      cases h : Z i
      · have hc := hi.compl
        rw [Set.compl_def] at hc
        simpa [h] using hc
      · simpa [h] using hi
    have hex_def := (hone_def.inter (hmask_lift_def.inter hθ_def)).exists_of_finite
    convert hmask_def.inter hex_def using 1
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hZ, huS⟩
      refine ⟨hZ, fun _ ↦ 1, rfl, hZ, ?_⟩
      let v : Unit ⊕ {i : Fin d // Z i = false} → ℕ :=
        Sum.elim (fun _ ↦ 1) (fun i ↦ u i.1)
      have hv : ∀ a, v a ≠ 0 := by
        rintro (_ | ⟨i, hi⟩)
        · exact one_ne_zero
        · have hz := congrFun hZ i
          simp only [zeroMask_apply, hi, decide_eq_false_iff_not] at hz
          exact hz
      have hrel : Formula.Realize (relativizePos ψ') v := by
        rw [formula_realize_relativizePos ψ' hv]
        have hmem : pnatLift u ∈ {w : Fin d → ℕ+ | applyZeroMask Z w ∈ S} := by
          have happ : applyZeroMask Z (pnatLift u) = u := by
            ext i
            by_cases hZi : Z i = true
            · have hz := congrFun hZ i
              simp only [zeroMask_apply, hZi, decide_eq_true_eq] at hz
              simp [applyZeroMask_apply, hZi, hz]
            · have hZf : Z i = false := Bool.eq_false_iff.mpr hZi
              have hz := congrFun hZ i
              simp only [zeroMask_apply, hZf, decide_eq_false_iff_not] at hz
              simp [applyZeroMask_apply, hZf, coe_pnatLift_of_ne_zero u hz]
          simpa [happ] using huS
        have hψu : ψ.Realize (M := ℕ+) (pnatLift u) := by
          simpa [hψ] using hmem
        simp only [ψ', Language.Formula.realize_relabel]
        convert hψu using 2
        ext i
        apply Subtype.ext
        dsimp only [Function.comp_apply, toPNatNZ, v]
        by_cases hZi : Z i = true
        · have hz := congrFun hZ i
          simp only [zeroMask_apply, hZi, decide_eq_true_eq] at hz
          simp [hZi, pnatLift_def, hz]; rfl
        · have hZf : Z i = false := Bool.eq_false_iff.mpr hZi
          have hz := congrFun hZ i
          simp only [zeroMask_apply, hZf, decide_eq_false_iff_not] at hz
          simp [hZi, pnatLift_def, hz]
      simp only [θ, Language.Formula.realize_relabel]
      convert hrel using 2
      ext (_ | i) <;> rfl
    · rintro ⟨hZ, ⟨f, hf1, _, hθ⟩⟩
      have hf1' : f () = 1 := hf1
      refine ⟨hZ, ?_⟩
      let v : Unit ⊕ {i : Fin d // Z i = false} → ℕ :=
        Sum.elim (fun _ ↦ f ()) (fun i ↦ u i.1)
      have hv : ∀ a, v a ≠ 0 := by
        rintro (_ | ⟨i, hi⟩)
        · simp [v, hf1']
        · have hz := congrFun hZ i
          simp only [zeroMask_apply, hi, decide_eq_false_iff_not] at hz
          exact hz
      have hθ' : Formula.Realize (relativizePos ψ') v := by
        simp only [θ, Language.Formula.realize_relabel] at hθ
        convert hθ using 2
        ext (_ | i) <;> rfl
      rw [formula_realize_relativizePos ψ' hv] at hθ'
      have hψu : ψ.Realize (M := ℕ+) (pnatLift u) := by
        simp only [ψ', Language.Formula.realize_relabel] at hθ'
        convert hθ' using 2
        ext i
        apply Subtype.ext
        dsimp only [Function.comp_apply, toPNatNZ, v]
        by_cases hZi : Z i = true
        · have hz := congrFun hZ i
          simp only [zeroMask_apply, hZi, decide_eq_true_eq] at hz
          simp [hZi, pnatLift_def, hz, hf1']; rfl
        · have hZf : Z i = false := Bool.eq_false_iff.mpr hZi
          have hz := congrFun hZ i
          simp only [zeroMask_apply, hZf, decide_eq_false_iff_not] at hz
          simp [hZi, pnatLift_def, hz]
      have hmem : pnatLift u ∈ {w : Fin d → ℕ+ | applyZeroMask Z w ∈ S} := by
        simpa [hψ] using hψu
      have happ : applyZeroMask Z (pnatLift u) = u := by
        ext i
        by_cases hZi : Z i = true
        · have hz := congrFun hZ i
          simp only [zeroMask_apply, hZi, decide_eq_true_eq] at hz
          simp [applyZeroMask_apply, hZi, hz]
        · have hZf : Z i = false := Bool.eq_false_iff.mpr hZi
          have hz := congrFun hZ i
          simp only [zeroMask_apply, hZf, decide_eq_false_iff_not] at hz
          simp [applyZeroMask_apply, hZf, coe_pnatLift_of_ne_zero u hz]
      simpa [happ] using hmem

/-- **Effective Slice Compilation over `ℕ`** (Theorem 2 extended to `ℕ`):
given any `φ : mulLanguage.Formula (Fin d)` and zero-mask `Z : Fin d → Bool`, the compiled
presentation `compileBoundedFormula (elimZeroFormula Z (BoundedFormula.relabel Sum.inr φ))` is
well-formed and evaluates to `{w : Fin d → ℕ+ | φ.Realize (applyZeroMask Z w)}`. -/
theorem nat_compile_correct (d : ℕ) (Z : Fin d → Bool) (φ : mulLanguage.Formula (Fin d)) :
    SemiskolemPresentation.IsWellFormed
        (compileBoundedFormula (elimZeroFormula Z (Language.BoundedFormula.relabel Sum.inr φ))) ∧
      SemiskolemPresentation.eval
          (compileBoundedFormula
            (elimZeroFormula Z (Language.BoundedFormula.relabel Sum.inr φ))) =
        {w : Fin d → ℕ+ | φ.Realize (M := ℕ) (applyZeroMask Z w)} := by
  refine ⟨isWellFormed_compileBoundedFormula _, ?_⟩
  rw [eval_compileBoundedFormula]
  ext w
  simp only [Set.mem_ofPred_eq]
  rw [← realize_relabel_sumInr φ (applyZeroMask Z w),
    realize_applyZeroMask_iff (Language.BoundedFormula.relabel Sum.inr φ) Z w]

end NatDefinability

/-! ## Section 5: Concrete Non-Vacuity Witnesses on `ℕ` -/

section ConcreteNatWitnesses

/-- Sentence `∃ x, ∀ y, x · y = x` asserting existence of an absorbing element (`0` in `ℕ`), which
holds in `skolemTheoryNat` (`ℕ`) while failing in `skolemTheory` (`ℕ+`). -/
def existsZeroNatSentence : mulLanguage.Sentence :=
  ∃' ∀' ((Term.func mulLanguageOp ![&0, &1] : mulLanguage.Term (Empty ⊕ Fin 2)).bdEqual (&0))

/-- `decideSentenceNat existsZeroNatSentence = true` (since `0 ∈ ℕ`), while
`decideSentence existsZeroNatSentence = false` (since `0 ∉ ℕ+`). -/
theorem decideSentenceNat_existsZeroNatSentence_true :
    decideSentenceNat existsZeroNatSentence = true ∧
      decideSentence existsZeroNatSentence = false := by
  refine ⟨?_, ?_⟩
  · rw [decideSentenceNat_eq_true_iff]
    simp only [existsZeroNatSentence, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_bdEqual,
      Term.realize_func, mulLanguage_funMap_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨0, fun y ↦ by simp [Fin.snoc]⟩
  · rw [Bool.eq_false_iff]; intro h
    rw [decideSentence_eq_true_iff] at h
    simp only [existsZeroNatSentence, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_bdEqual,
      Term.realize_func, mulLanguage_funMap_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    obtain ⟨x, hx⟩ := h
    have hx2 := hx (2 : ℕ+)
    have hcoe : (x : ℕ) * 2 = (x : ℕ) := by
      simpa [Fin.snoc] using congrArg (fun z : ℕ+ ↦ (z : ℕ)) hx2
    have hpos := x.pos
    omega

/-- Negative benchmark sentence `∀ x, ∃ y, y · y = x` over `ℕ`, refuted by `2 : ℕ`. -/
def forallExistsSquareNatSentence : mulLanguage.Sentence :=
  ∀' ∃' ((Term.func mulLanguageOp ![&1, &1] : mulLanguage.Term (Empty ⊕ Fin 2)).bdEqual (&0))

/-- `decideSentenceNat forallExistsSquareNatSentence = false`, refuted by `2 : ℕ`. -/
theorem decideSentenceNat_forallExistsSquareNatSentence_false :
    decideSentenceNat forallExistsSquareNatSentence = false := by
  rw [Bool.eq_false_iff]; intro h
  rw [decideSentenceNat_eq_true_iff] at h
  simp only [forallExistsSquareNatSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    Term.realize_func, mulLanguage_funMap_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  obtain ⟨y, hy⟩ := h (2 : ℕ)
  have hy_nat : y * y = 2 := by simpa [Fin.snoc] using hy
  rcases le_or_gt y 1 with hle | hgt
  · have : y * y ≤ 1 := Nat.mul_le_mul hle hle
    omega
  · have : 4 ≤ y * y := Nat.mul_le_mul hgt hgt
    omega

end ConcreteNatWitnesses

end Papers.arxiv_2510_02062

