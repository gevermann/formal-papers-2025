module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Prunescu, "On the first-order theory
   of the remainder", arXiv:2506.03204, https://arxiv.org/abs/2506.03204. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Arithmetic.SemiringLanguage
public import PaperLib.ModelTheory.Decidability.InterpretationTransfer
public import PaperLib.ModelTheory.Interpretation.InterpretationComposition
public import Papers.arxiv_2506_03204.Languages

import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Definability in `(ℕ+, <, ∣)` and Undecidability via Tarski–Mostowski–Robinson

This module formalizes the first-order definability reductions cited in the proof of the Lemma in
Mihai Prunescu's *On the first-order theory of the remainder* (`arXiv:2506.03204`, lines 123–126):

1. Definability of the successor operation `S(y) = y + 1` on `ℕ+` from `<` (`pnatSuccFormula`),
   together with an explicit counterexample (`erratum_swapped_succFormula_counterexample`) showing
   that the displayed formula at line 124 of `modundecidable.tex` swaps `x` and `y` inside the
   universal clause.
2. Julia Robinson (1949), Theorem 1.1: definability of `+` in `(ℕ+, *, S)` via `pnatAddFormula`,
   and in `(ℕ+, *, <)` via `mulLtToMulSuccInterp`.
3. Julia Robinson (1949), Theorem 1.2: definability of `*` in `(ℕ+, S, ∣)` via `pnatMulFormula`.
4. Interpretation of `Language.arithmetic` on `ℕ` inside `(ℕ+, <, ∣)` (`orderDvdToArithInterp`),
   yielding undecidability of `(orderDvdLanguage.completeTheory ℕ+)` via
   `Theory.isUndecidable_completeTheory_of_interprets_of_finite`.

## Main declarations

- `Papers.arxiv_2506_03204.pnatSuccFormula`,
  `Papers.arxiv_2506_03204.realize_pnatSuccFormula`: definability of `S` from `<` on `ℕ+`.
- `Papers.arxiv_2506_03204.swappedSuccFormula`,
  `Papers.arxiv_2506_03204.erratum_swapped_succFormula_counterexample`: counterexample to the
  displayed successor formula at `modundecidable.tex:124`.
- `Papers.arxiv_2506_03204.pnatAddFormula`,
  `Papers.arxiv_2506_03204.robinsonThm1_1_add_in_mulSucc`,
  `Papers.arxiv_2506_03204.mulLtSuccFormula`,
  `Papers.arxiv_2506_03204.realize_mulLtSuccFormula`,
  `Papers.arxiv_2506_03204.mulLtToMulSuccInterp`,
  `Papers.arxiv_2506_03204.mulLtToMulSuccInterp_interprets`,
  `Papers.arxiv_2506_03204.robinsonThm1_1_add_in_mulLt`: Robinson (1949) Theorem 1.1.
- `Papers.arxiv_2506_03204.isOneFormula`, `Papers.arxiv_2506_03204.isPrimeFormula`,
  `Papers.arxiv_2506_03204.coprimeFormula`, `Papers.arxiv_2506_03204.isLcmFormula`,
  `Papers.arxiv_2506_03204.modEqRelFormula`, `Papers.arxiv_2506_03204.mulModPrimeFormula`,
  `Papers.arxiv_2506_03204.pnatMulFormula`,
  `Papers.arxiv_2506_03204.robinsonThm1_2_mul_in_succDvd`: Robinson (1949) Theorem 1.2.
- `Papers.arxiv_2506_03204.orderDvdToSuccDvdInterp`,
  `Papers.arxiv_2506_03204.succDvdToMulSuccInterp`,
  `Papers.arxiv_2506_03204.orderDvdToMulSuccInterp`,
  `Papers.arxiv_2506_03204.orderDvdAddFormula`,
  `Papers.arxiv_2506_03204.realize_orderDvdAddFormula`,
  `Papers.arxiv_2506_03204.orderDvdMulFormula`,
  `Papers.arxiv_2506_03204.realize_orderDvdMulFormula`,
  `Papers.arxiv_2506_03204.mulSuccToArithInterp`,
  `Papers.arxiv_2506_03204.orderDvdToArithInterp`,
  `Papers.arxiv_2506_03204.orderDvdToArithInterp_interprets`,
  `Papers.arxiv_2506_03204.tarski_mostowski_robinson_orderDvd_undecidable`: definability of
  `+` and `*` in `(ℕ+, <, ∣)` and undecidability of `orderDvdLanguage.completeTheory ℕ+`.

## Source correspondence

- `modundecidable.tex` (`arXiv:2506.03204`):
  - Line 123 (Robinson 1949, Theorem 1.1): `pnatAddFormula`, `robinsonThm1_1_add_in_mulSucc`,
    `mulLtToMulSuccInterp`, `robinsonThm1_1_add_in_mulLt`.
  - Lines 123–124 (Robinson 1949, Theorem 1.2 & successor from `<`): `pnatMulFormula`,
    `robinsonThm1_2_mul_in_succDvd`, `pnatSuccFormula`, `swappedSuccFormula`,
    `erratum_swapped_succFormula_counterexample`.
  - Lines 125–126 (definability in `(ℕ+, <, ∣)` & Tarski–Mostowski–Robinson 1953):
    `orderDvdToSuccDvdInterp`, `succDvdToMulSuccInterp`, `orderDvdAddFormula`,
    `orderDvdMulFormula`, `mulSuccToArithInterp`, `orderDvdToArithInterp`,
    `tarski_mostowski_robinson_orderDvd_undecidable`.

## Formalization Notes

- `modundecidable.tex:124` defines `x = S(y)` as
  `x > y ∧ ∀ z (z > x → (z = y ∨ z > y))`, swapping `x` and `y` inside the universal clause.
  Witnessed false in `ℕ+` at `y = 1, x = 3` by `erratum_swapped_succFormula_counterexample` and
  repaired in `pnatSuccFormula`.
-/

public section

namespace Papers.arxiv_2506_03204

open FirstOrder FirstOrder.Language BoundedFormula

private abbrev fvar {L : Language.{0, 0}} {α : Type*} {k : ℕ} (a : α) :
    L.Term (α ⊕ Fin k) :=
  Term.var (Sum.inl a)

private abbrev bvar {L : Language.{0, 0}} {α : Type*} {k : ℕ} (i : Fin k) :
    L.Term (α ⊕ Fin k) :=
  Term.var (Sum.inr i)

private abbrev mulSuccSucc {α : Type*} (t : mulSuccLanguage.Term α) : mulSuccLanguage.Term α :=
  Term.func (mulSuccFunc.succ : mulSuccLanguage.Functions 1) ![t]

private abbrev mulSuccMul {α : Type*} (t₁ t₂ : mulSuccLanguage.Term α) :
    mulSuccLanguage.Term α :=
  Term.func (mulSuccFunc.mul : mulSuccLanguage.Functions 2) ![t₁, t₂]

private abbrev mulLtMul {α : Type*} (t₁ t₂ : mulLtLanguage.Term α) : mulLtLanguage.Term α :=
  Term.func (mulLtFunc.mul : mulLtLanguage.Functions 2) ![t₁, t₂]

private abbrev mulLtLt {α : Type*} {k : ℕ} (t₁ t₂ : mulLtLanguage.Term (α ⊕ Fin k)) :
    mulLtLanguage.BoundedFormula α k :=
  Relations.boundedFormula (strictOrderRel.lt : mulLtLanguage.Relations 2) ![t₁, t₂]

private abbrev succDvdSucc {α : Type*} (t : succDvdLanguage.Term α) : succDvdLanguage.Term α :=
  Term.func (succFunc.succ : succDvdLanguage.Functions 1) ![t]

private abbrev succDvdDvd {α : Type*} {k : ℕ} (t₁ t₂ : succDvdLanguage.Term (α ⊕ Fin k)) :
    succDvdLanguage.BoundedFormula α k :=
  Relations.boundedFormula (dvdRel.dvd : succDvdLanguage.Relations 2) ![t₁, t₂]

/-! ### 1. Definability of Successor `S` from `<` and Line-124 Erratum -/

/-- Repaired first-order formula in `orderDvdLanguage` defining `x = y + 1` in `(ℕ+, <, ∣)`,
with free variables `0 ↦ x` and `1 ↦ y`:
`y < x ∧ ∀ z, (y < z → (z = x ∨ x < z))`. -/
def pnatSuccFormula : orderDvdLanguage.BoundedFormula (Fin 2) 0 :=
  orderDvdLt (fvar 1) (fvar 0) ⊓
    (orderDvdLt (fvar 1) (bvar 0) ⟹
      ((bvar 0 =' fvar 0) ⊔ orderDvdLt (fvar 0) (bvar 0))).all

/-- On `ℕ+`, `pnatSuccFormula` defines `x = y + 1`. -/
theorem realize_pnatSuccFormula (x y : ℕ+) :
    @BoundedFormula.Realize orderDvdLanguage ℕ+ orderDvdStructurePNat _ 0
        pnatSuccFormula (Fin.cases x (fun _ ↦ y)) default ↔ x = y + 1 := by
  let _ := orderDvdStructurePNat
  rw [pnatSuccFormula, realize_inf, realize_all]
  simp only [realize_imp, realize_sup, realize_bdEqual]
  change (y < x ∧ ∀ z : ℕ+, y < z → z = x ∨ x < z) ↔ x = y + 1
  constructor
  · rintro ⟨hyx, hall⟩
    have hlt : y < y + 1 := PNat.lt_add_right y 1
    rcases hall (y + 1) hlt with heq | hgt
    · exact heq.symm
    · exfalso
      have h1' : (y : ℕ) < (x : ℕ) := hyx
      have h2' : (x : ℕ) < (y : ℕ) + 1 := hgt
      omega
  · rintro rfl
    refine ⟨PNat.lt_add_right y 1, fun z hz ↦ ?_⟩
    have hz' : (y : ℕ) < (z : ℕ) := hz
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hz') with heq | hgt
    · exact Or.inl (PNat.eq heq.symm)
    · exact Or.inr hgt

/-- Verbatim successor formula from `modundecidable.tex:124` (with `x` and `y` swapped inside
`∀ z`), having free variables `0 ↦ x` and `1 ↦ y`:
`y < x ∧ ∀ z, (x < z → (z = y ∨ y < z))`. -/
def swappedSuccFormula : orderDvdLanguage.BoundedFormula (Fin 2) 0 :=
  orderDvdLt (fvar 1) (fvar 0) ⊓
    (orderDvdLt (fvar 0) (bvar 0) ⟹
      ((bvar 0 =' fvar 1) ⊔ orderDvdLt (fvar 1) (bvar 0))).all

/-- Counterexample showing `swappedSuccFormula` (`modundecidable.tex:124`) fails to define
successor in `ℕ+`: at `y = 1` and `x = 3`, `swappedSuccFormula` holds while `3 ≠ 1 + 1`. -/
theorem erratum_swapped_succFormula_counterexample :
    ∃ x y : ℕ+,
      @BoundedFormula.Realize orderDvdLanguage ℕ+ orderDvdStructurePNat _ 0
        swappedSuccFormula (Fin.cases x (fun _ ↦ y)) default ∧ x ≠ y + 1 := by
  let _ := orderDvdStructurePNat
  refine ⟨⟨3, by decide⟩, ⟨1, by decide⟩, ?_, fun h ↦ by
    have : (3 : ℕ) = 2 := congrArg PNat.val h
    omega⟩
  rw [swappedSuccFormula, realize_inf, realize_all]
  simp only [realize_imp, realize_sup, realize_bdEqual]
  change (⟨1, by decide⟩ < (⟨3, by decide⟩ : ℕ+) ∧
    ∀ z : ℕ+, (⟨3, by decide⟩ : ℕ+) < z → z = ⟨1, by decide⟩ ∨ ⟨1, by decide⟩ < z)
  refine ⟨by decide, fun z hz ↦ Or.inr ?_⟩
  have hz' : 3 < (z : ℕ) := hz
  change 1 < (z : ℕ)
  omega

/-! ### 2. Julia Robinson (1949) Theorem 1.1: `+` from `*` and `S` (and from `*` and `<`) -/

/-- Robinson (1949) Theorem 1.1 formula in `mulSuccLanguage` defining `a + b = c` on `ℕ+`
(`0 ↦ a, 1 ↦ b, 2 ↦ c`): `S(a * c) * S(b * c) = S((c * c) * S(a * b))`. -/
def pnatAddFormula : mulSuccLanguage.BoundedFormula (Fin 3) 0 :=
  mulSuccMul (mulSuccSucc (mulSuccMul (fvar 0) (fvar 2)))
      (mulSuccSucc (mulSuccMul (fvar 1) (fvar 2))) ='
    mulSuccSucc
      (mulSuccMul (mulSuccMul (fvar 2) (fvar 2)) (mulSuccSucc (mulSuccMul (fvar 0) (fvar 1))))

/-- On `ℕ+`, `pnatAddFormula` defines `a + b = c`. -/
theorem robinsonThm1_1_add_in_mulSucc (a b c : ℕ+) :
    @BoundedFormula.Realize mulSuccLanguage ℕ+ mulSuccStructurePNat _ 0
        pnatAddFormula (Fin.cases a (Fin.cases b (fun _ ↦ c))) default ↔ a + b = c := by
  let _ := mulSuccStructurePNat
  rw [pnatAddFormula, realize_bdEqual]
  change ((a * c + 1) * (b * c + 1) : ℕ+) = (c * c) * (a * b + 1) + 1 ↔ a + b = c
  rw [← PNat.coe_inj, ← PNat.coe_inj]
  push_cast
  have hc : (c : ℕ) ≠ 0 := c.ne_zero
  constructor
  · intro heq
    have hmul : ((a : ℕ) + (b : ℕ)) * (c : ℕ) = (c : ℕ) * (c : ℕ) := by nlinarith
    exact mul_right_cancel₀ hc hmul
  · intro heq
    rw [← heq]
    ring

/-- First-order formula in `mulLtLanguage` defining `x = y + 1` in `(ℕ+, *, <)`. -/
def mulLtSuccFormula : mulLtLanguage.BoundedFormula (Fin 2) 0 :=
  mulLtLt (fvar 1) (fvar 0) ⊓
    (mulLtLt (fvar 1) (bvar 0) ⟹
      ((bvar 0 =' fvar 0) ⊔ mulLtLt (fvar 0) (bvar 0))).all

/-- On `ℕ+`, `mulLtSuccFormula` defines `x = y + 1`. -/
theorem realize_mulLtSuccFormula (x y : ℕ+) :
    @BoundedFormula.Realize mulLtLanguage ℕ+ mulLtStructurePNat _ 0
        mulLtSuccFormula (Fin.cases x (fun _ ↦ y)) default ↔ x = y + 1 := by
  let _ := mulLtStructurePNat
  rw [mulLtSuccFormula, realize_inf, realize_all]
  simp only [realize_imp, realize_sup, realize_bdEqual]
  change (y < x ∧ ∀ z : ℕ+, y < z → z = x ∨ x < z) ↔ x = y + 1
  constructor
  · rintro ⟨hyx, hall⟩
    rcases hall (y + 1) (PNat.lt_add_right y 1) with heq | hgt
    · exact heq.symm
    · exfalso
      have h1' : (y : ℕ) < (x : ℕ) := hyx
      have h2' : (x : ℕ) < (y : ℕ) + 1 := hgt
      omega
  · rintro rfl
    refine ⟨PNat.lt_add_right y 1, fun z hz ↦ ?_⟩
    have hz' : (y : ℕ) < (z : ℕ) := hz
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hz') with heq | hgt
    · exact Or.inl (PNat.eq heq.symm)
    · exact Or.inr hgt

/-- Syntactic interpretation of `(ℕ+, *, S)` inside `(ℕ+, *, <)`. -/
def mulLtToMulSuccInterp : mulLtLanguage.SyntacticInterpretation mulSuccLanguage where
  domFormula := ⊤
  eqFormula := fvar 0 =' fvar 1
  funFormula {m} f := match m, f with
    | 1, .succ => relabelVars (Fin.cases (Sum.inl (Sum.inr 0))
        (fun _ ↦ Sum.inl (Sum.inl 0))) mulLtSuccFormula
    | 2, .mul => mulLtMul (fvar (Sum.inl 0)) (fvar (Sum.inl 1)) =' fvar (Sum.inr 0)
  relFormula r := r.elim

/-- `mulLtToMulSuccInterp` interprets `(ℕ+, *, S)` in `(ℕ+, *, <)` via `_root_.id`. -/
theorem mulLtToMulSuccInterp_interprets :
    @SyntacticInterpretation.Interprets mulLtLanguage mulSuccLanguage
      mulLtToMulSuccInterp ℕ+ mulLtStructurePNat ℕ+ mulSuccStructurePNat _root_.id := by
  let _ := mulLtStructurePNat
  let _ := mulSuccStructurePNat
  rw [SyntacticInterpretation.interprets_iff]
  refine ⟨fun b ↦ ⟨b, by simp [mulLtToMulSuccInterp], rfl⟩,
    fun {a₁ a₂} _ _ ↦ ?_, fun {m} f zs y _ _ ↦ ?_, fun r ↦ r.elim⟩
  · have h1 : @Fin.cases 1 (fun _ ↦ ℕ+) a₁ (fun _ ↦ a₂) 1 = a₂ := rfl
    simp [mulLtToMulSuccInterp, h1]
  · cases f with
    | succ =>
      simp only [mulLtToMulSuccInterp, realize_relabelVars, funMap_mulSucc_succ]
      refine (iff_of_eq (congrArg (fun fn ↦ @BoundedFormula.Realize mulLtLanguage ℕ+
        mulLtStructurePNat _ 0 mulLtSuccFormula fn default)
          (by ext i; fin_cases i <;> rfl))).trans
            ((realize_mulLtSuccFormula y (zs 0)).trans eq_comm)
    | mul =>
      simp only [mulLtToMulSuccInterp, funMap_mulSucc_mul, realize_bdEqual]
      rfl

/-- Robinson (1949) Theorem 1.1 (second part): addition on `ℕ+` is first-order definable in
`(ℕ+, *, <)`. -/
theorem robinsonThm1_1_add_in_mulLt (a b c : ℕ+) :
    @BoundedFormula.Realize mulLtLanguage ℕ+ mulLtStructurePNat _ 0
        (mulLtToMulSuccInterp.translateFormula false pnatAddFormula)
        (Fin.cases a (Fin.cases b (fun _ ↦ c))) default ↔ a + b = c := by
  let _ := mulLtStructurePNat
  let _ := mulSuccStructurePNat
  rw [mulLtToMulSuccInterp.realize_translateFormula_iff mulLtToMulSuccInterp_interprets
    pnatAddFormula false (fun _ ↦ by simp [mulLtToMulSuccInterp]) (fun i ↦ i.elim0)]
  exact robinsonThm1_1_add_in_mulSucc a b c

/-! ### 3. Julia Robinson (1949) Theorem 1.2: Defining `*` from `S` and `∣` -/

private lemma realize_succDvdSucc {α : Type*} (v : α → ℕ+) (t : succDvdLanguage.Term α) :
    @Term.realize succDvdLanguage ℕ+ succDvdStructurePNat α v (succDvdSucc t) =
      @Term.realize succDvdLanguage ℕ+ succDvdStructurePNat α v t + 1 :=
  rfl

private lemma realize_succDvdDvd {α : Type*} {k : ℕ} (v : α → ℕ+) (xs : Fin k → ℕ+)
    (t₁ t₂ : succDvdLanguage.Term (α ⊕ Fin k)) :
    @BoundedFormula.Realize succDvdLanguage ℕ+ succDvdStructurePNat α k
        (succDvdDvd t₁ t₂) v xs ↔
      @Term.realize succDvdLanguage ℕ+ succDvdStructurePNat (α ⊕ Fin k) (Sum.elim v xs) t₁ ∣
        @Term.realize succDvdLanguage ℕ+ succDvdStructurePNat (α ⊕ Fin k) (Sum.elim v xs) t₂ :=
  Iff.rfl

/-- First-order formula in `succDvdLanguage` defining `x = 1` on `ℕ+` (`0 ↦ x`). -/
def isOneFormula : succDvdLanguage.BoundedFormula (Fin 1) 0 :=
  (succDvdDvd (fvar 0) (bvar 0)).all

private lemma realize_isOneFormula_gen (v : Fin 1 → ℕ+) (xs : Fin 0 → ℕ+) :
    @BoundedFormula.Realize succDvdLanguage ℕ+ succDvdStructurePNat _ 0
        isOneFormula v xs ↔ v 0 = 1 := by
  let _ := succDvdStructurePNat
  rw [isOneFormula, realize_all]
  simp only [realize_succDvdDvd, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h ↦ PNat.eq (Nat.dvd_one.mp (PNat.dvd_iff.mp (h 1))), fun h u ↦ h ▸ one_dvd u⟩

/-- On `ℕ+`, `isOneFormula` defines `x = 1`. -/
theorem realize_isOneFormula (x : ℕ+) :
    @BoundedFormula.Realize succDvdLanguage ℕ+ succDvdStructurePNat _ 0
        isOneFormula (fun _ ↦ x) default ↔ x = 1 :=
  realize_isOneFormula_gen (fun _ ↦ x) default

/-- First-order formula in `succDvdLanguage` defining `Nat.Prime p` on `ℕ+` (`0 ↦ p`). -/
def isPrimeFormula : succDvdLanguage.BoundedFormula (Fin 1) 0 :=
  ∼(relabelVars (fun _ ↦ Sum.inl 0) isOneFormula) ⊓
    (succDvdDvd (bvar 0) (fvar 0) ⟹
      (relabelVars (fun _ ↦ Sum.inr 0) isOneFormula ⊔ (bvar 0 =' fvar 0))).all

private lemma realize_isPrimeFormula_gen (v : Fin 1 → ℕ+) (xs : Fin 0 → ℕ+) :
    @BoundedFormula.Realize succDvdLanguage ℕ+ succDvdStructurePNat _ 0
        isPrimeFormula v xs ↔ Nat.Prime ((v 0 : ℕ+) : ℕ) := by
  let _ := succDvdStructurePNat
  rw [isPrimeFormula, realize_inf, realize_not, realize_all, realize_relabelVars,
    realize_isOneFormula_gen]
  simp only [realize_imp, realize_sup, realize_relabelVars, realize_bdEqual, realize_succDvdDvd,
    realize_isOneFormula_gen, Term.realize_var, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨hp1, hall⟩
    have hp1' : ((v 0 : ℕ+) : ℕ) ≠ 1 := fun h ↦ hp1 (PNat.eq h)
    have h2le : 2 ≤ ((v 0 : ℕ+) : ℕ) := by have := (v 0).pos; omega
    refine Nat.prime_def_lt'.mpr ⟨h2le, fun m hm2 hmlt hmp ↦ ?_⟩
    have hmpos : 0 < m := by omega
    rcases hall ⟨m, hmpos⟩ (PNat.dvd_iff.mpr hmp) with h | h
    · have : m = 1 := congrArg PNat.val h; omega
    · have : m = ((v 0 : ℕ+) : ℕ) := congrArg PNat.val h; omega
  · intro hp
    refine ⟨fun h ↦ hp.ne_one (congrArg PNat.val h), fun d hd ↦ ?_⟩
    rcases hp.eq_one_or_self_of_dvd d (PNat.dvd_iff.mp hd) with h | h
    · exact Or.inl (PNat.eq h)
    · exact Or.inr (PNat.eq h)

/-- On `ℕ+`, `isPrimeFormula` defines `Nat.Prime (p : ℕ)`. -/
theorem realize_isPrimeFormula (p : ℕ+) :
    @BoundedFormula.Realize succDvdLanguage ℕ+ succDvdStructurePNat _ 0
        isPrimeFormula (fun _ ↦ p) default ↔ Nat.Prime (p : ℕ) :=
  realize_isPrimeFormula_gen (fun _ ↦ p) default

/-- First-order formula in `succDvdLanguage` defining `Nat.Coprime a b` on `ℕ+`
(`0 ↦ a, 1 ↦ b`). -/
def coprimeFormula : succDvdLanguage.BoundedFormula (Fin 2) 0 :=
  ((succDvdDvd (bvar 0) (fvar 0) ⊓ succDvdDvd (bvar 0) (fvar 1)) ⟹
    relabelVars (fun _ ↦ Sum.inr 0) isOneFormula).all

private lemma realize_coprimeFormula_gen (v : Fin 2 → ℕ+) (xs : Fin 0 → ℕ+) :
    @BoundedFormula.Realize succDvdLanguage ℕ+ succDvdStructurePNat _ 0
        coprimeFormula v xs ↔ Nat.Coprime (v 0 : ℕ) (v 1 : ℕ) := by
  let _ := succDvdStructurePNat
  rw [coprimeFormula, realize_all]
  simp only [realize_imp, realize_inf, realize_relabelVars, realize_succDvdDvd,
    realize_isOneFormula_gen, Term.realize_var, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro hall
    refine Nat.coprime_of_dvd' fun k _ hka hkb ↦ ?_
    have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hka (v 0).pos
    let k' : ℕ+ := ⟨k, hkpos⟩
    have h1 := hall k' ⟨PNat.dvd_iff.mpr hka, PNat.dvd_iff.mpr hkb⟩
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last] at h1
    have hk1 : k = 1 := congrArg PNat.val h1
    rw [hk1]
  · intro hco d ⟨hda, hdb⟩
    have hdg : (d : ℕ) ∣ Nat.gcd (v 0 : ℕ) (v 1 : ℕ) :=
      Nat.dvd_gcd (PNat.dvd_iff.mp hda) (PNat.dvd_iff.mp hdb)
    rw [hco.gcd_eq_one] at hdg
    exact PNat.eq (Nat.dvd_one.mp hdg)

/-- On `ℕ+`, `coprimeFormula` defines `Nat.Coprime (a : ℕ) (b : ℕ)`. -/
theorem realize_coprimeFormula (a b : ℕ+) :
    @BoundedFormula.Realize succDvdLanguage ℕ+ succDvdStructurePNat _ 0
        coprimeFormula (Fin.cases a (fun _ ↦ b)) default ↔ Nat.Coprime (a : ℕ) (b : ℕ) :=
  realize_coprimeFormula_gen (Fin.cases a (fun _ ↦ b)) default

/-- First-order formula in `succDvdLanguage` defining `Nat.lcm a b = m` on `ℕ+`
(`0 ↦ a, 1 ↦ b, 2 ↦ m`). -/
def isLcmFormula : succDvdLanguage.BoundedFormula (Fin 3) 0 :=
  (succDvdDvd (fvar 0) (fvar 2) ⊓ succDvdDvd (fvar 1) (fvar 2)) ⊓
    ((succDvdDvd (fvar 0) (bvar 0) ⊓ succDvdDvd (fvar 1) (bvar 0)) ⟹
      succDvdDvd (fvar 2) (bvar 0)).all

private lemma realize_isLcmFormula_gen (v : Fin 3 → ℕ+) (xs : Fin 0 → ℕ+) :
    @BoundedFormula.Realize succDvdLanguage ℕ+ succDvdStructurePNat _ 0
        isLcmFormula v xs ↔ Nat.lcm (v 0 : ℕ) (v 1 : ℕ) = (v 2 : ℕ) := by
  let _ := succDvdStructurePNat
  rw [isLcmFormula, realize_inf, realize_inf, realize_all]
  simp only [realize_imp, realize_inf, realize_succDvdDvd, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨ham, hbm⟩, hall⟩
    have hlcm_pos : 0 < Nat.lcm (v 0 : ℕ) (v 1 : ℕ) :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero (v 0).ne_zero (v 1).ne_zero)
    have hml : v 2 ∣ ⟨Nat.lcm (v 0 : ℕ) (v 1 : ℕ), hlcm_pos⟩ :=
      hall ⟨Nat.lcm (v 0 : ℕ) (v 1 : ℕ), hlcm_pos⟩
        ⟨PNat.dvd_iff.mpr (Nat.dvd_lcm_left _ _), PNat.dvd_iff.mpr (Nat.dvd_lcm_right _ _)⟩
    exact Nat.dvd_antisymm (Nat.lcm_dvd (PNat.dvd_iff.mp ham) (PNat.dvd_iff.mp hbm))
      (PNat.dvd_iff.mp hml)
  · intro heq
    refine ⟨⟨PNat.dvd_iff.mpr (heq ▸ Nat.dvd_lcm_left _ _),
      PNat.dvd_iff.mpr (heq ▸ Nat.dvd_lcm_right _ _)⟩, fun z ⟨haz, hbz⟩ ↦ ?_⟩
    exact PNat.dvd_iff.mpr (heq ▸ Nat.lcm_dvd (PNat.dvd_iff.mp haz) (PNat.dvd_iff.mp hbz))

/-- On `ℕ+`, `isLcmFormula` defines `Nat.lcm (a : ℕ) (b : ℕ) = (m : ℕ)`. -/
theorem realize_isLcmFormula (a b m : ℕ+) :
    @BoundedFormula.Realize succDvdLanguage ℕ+ succDvdStructurePNat _ 0
        isLcmFormula (Fin.cases a (Fin.cases b (fun _ ↦ m))) default ↔
      Nat.lcm (a : ℕ) (b : ℕ) = (m : ℕ) :=
  realize_isLcmFormula_gen (Fin.cases a (Fin.cases b (fun _ ↦ m))) default

private lemma modEq_witness_exists {p x y : ℕ+} (hp : Nat.Prime (p : ℕ))
    (hpx : ¬ (p : ℕ) ∣ x) (hpy : ¬ (p : ℕ) ∣ y) :
    ∃ u : ℕ+, Nat.Coprime (u : ℕ) (x : ℕ) ∧ Nat.Coprime (u : ℕ) (y : ℕ) ∧
      (p : ℕ) ∣ (x : ℕ) * u + 1 := by
  have hco_px : Nat.Coprime (p : ℕ) (x : ℕ) := hp.coprime_iff_not_dvd.mpr hpx
  have hco_py : Nat.Coprime (p : ℕ) (y : ℕ) := hp.coprime_iff_not_dvd.mpr hpy
  have hco_xy_p : Nat.Coprime ((x : ℕ) * (y : ℕ)) (p : ℕ) := (hco_px.mul_right hco_py).symm
  obtain ⟨r₀, hr₀_lt, hxr₀⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco_px.symm hp.one_lt
  let r : ℕ := (p : ℕ) - r₀
  obtain ⟨k, hkxy, hkp⟩ := Nat.chineseRemainder hco_xy_p 1 r
  let uVal : ℕ := k + (p : ℕ) * ((x : ℕ) * (y : ℕ))
  have hu_pos : 0 < uVal := Nat.add_pos_right _ (Nat.mul_pos p.pos (Nat.mul_pos x.pos y.pos))
  let u : ℕ+ := ⟨uVal, hu_pos⟩
  have huxy : uVal ≡ 1 [MOD (x : ℕ) * (y : ℕ)] := by
    simpa [uVal, Nat.ModEq, Nat.add_mul_mod_self_right, Nat.mul_left_comm] using hkxy
  have hco_u_xy : Nat.Coprime uVal ((x : ℕ) * (y : ℕ)) := by
    refine Nat.coprime_of_dvd' fun d _ hdu hdxy ↦ ?_
    have hmod1 : uVal ≡ 1 [MOD d] := huxy.of_dvd hdxy
    have hmod0 : uVal ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hdu
    exact Nat.modEq_zero_iff_dvd.mp (hmod1.symm.trans hmod0)
  have hup : uVal ≡ r [MOD (p : ℕ)] := by
    simpa [uVal, Nat.ModEq] using hkp
  have hxr₀_mod : (x : ℕ) * r₀ ≡ 1 [MOD (p : ℕ)] := by
    rw [Nat.ModEq, hxr₀, Nat.mod_eq_of_lt hp.one_lt]
  have hsum : (x : ℕ) * r + (x : ℕ) * r₀ = (x : ℕ) * (p : ℕ) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hr₀_lt.le]
  have hxrp : ((x : ℕ) * r + 1) ≡ 0 [MOD (p : ℕ)] := by
    have hadd : (x : ℕ) * r + 1 ≡ (x : ℕ) * r + (x : ℕ) * r₀ [MOD (p : ℕ)] :=
      Nat.ModEq.add_left _ hxr₀_mod.symm
    rw [hsum] at hadd
    exact hadd.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))
  have hdxu : (p : ℕ) ∣ (x : ℕ) * uVal + 1 :=
    Nat.modEq_zero_iff_dvd.mp (((hup.mul_left (x : ℕ)).add_right 1).trans hxrp)
  exact ⟨u, hco_u_xy.coprime_mul_right_right, hco_u_xy.coprime_mul_left_right, hdxu⟩

private lemma mul_modEq_witness_exists {p a c : ℕ+} (hp : Nat.Prime (p : ℕ))
    (hpa : ¬ (p : ℕ) ∣ a) (hpc : ¬ (p : ℕ) ∣ c) :
    ∃ u : ℕ+, Nat.Coprime (u : ℕ) (a : ℕ) ∧ Nat.Coprime (u : ℕ) (c : ℕ) ∧
      ¬ (p : ℕ) ∣ (u : ℕ) ∧ ((a : ℕ) * u) ≡ 1 [MOD (p : ℕ)] := by
  have hco_pa : Nat.Coprime (p : ℕ) (a : ℕ) := hp.coprime_iff_not_dvd.mpr hpa
  have hco_pc : Nat.Coprime (p : ℕ) (c : ℕ) := hp.coprime_iff_not_dvd.mpr hpc
  have hco_ac_p : Nat.Coprime ((a : ℕ) * (c : ℕ)) (p : ℕ) := (hco_pa.mul_right hco_pc).symm
  obtain ⟨r, _, har⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco_pa.symm hp.one_lt
  obtain ⟨k, hkac, hkp⟩ := Nat.chineseRemainder hco_ac_p 1 r
  let uVal : ℕ := k + (p : ℕ) * ((a : ℕ) * (c : ℕ))
  have hu_pos : 0 < uVal := Nat.add_pos_right _ (Nat.mul_pos p.pos (Nat.mul_pos a.pos c.pos))
  let u : ℕ+ := ⟨uVal, hu_pos⟩
  have huac : uVal ≡ 1 [MOD (a : ℕ) * (c : ℕ)] := by
    simpa [uVal, Nat.ModEq, Nat.add_mul_mod_self_right, Nat.mul_left_comm] using hkac
  have hco_u_ac : Nat.Coprime uVal ((a : ℕ) * (c : ℕ)) := by
    refine Nat.coprime_of_dvd' fun d _ hdu hdac ↦ ?_
    have hmod1 : uVal ≡ 1 [MOD d] := huac.of_dvd hdac
    have hmod0 : uVal ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hdu
    exact Nat.modEq_zero_iff_dvd.mp (hmod1.symm.trans hmod0)
  have hup : uVal ≡ r [MOD (p : ℕ)] := by
    simpa [uVal, Nat.ModEq] using hkp
  have har_mod : (a : ℕ) * r ≡ 1 [MOD (p : ℕ)] := by
    rw [Nat.ModEq, har, Nat.mod_eq_of_lt hp.one_lt]
  have hau : (a : ℕ) * uVal ≡ 1 [MOD (p : ℕ)] := (hup.mul_left (a : ℕ)).trans har_mod
  have hpu : ¬ (p : ℕ) ∣ uVal := by
    intro hdu
    have h0 : (a : ℕ) * uVal ≡ 0 [MOD (p : ℕ)] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdu _)
    have hd1 : (p : ℕ) ∣ 1 := Nat.modEq_zero_iff_dvd.mp (hau.symm.trans h0)
    exact hp.not_dvd_one hd1
  exact ⟨u, hco_u_ac.coprime_mul_right_right, hco_u_ac.coprime_mul_left_right, hpu, hau⟩

private lemma snoc2_0 {α : Type*} (xs : Fin 0 → α) (a b : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) xs a) b 0 = a := rfl

private lemma snoc2_1 {α : Type*} (xs : Fin 0 → α) (a b : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) xs a) b 1 = b := rfl

private lemma snoc3_0 {α : Type*} (xs : Fin 0 → α) (a b c : α) :
    Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) xs a) b) c 0 = a := rfl

private lemma snoc3_1 {α : Type*} (xs : Fin 0 → α) (a b c : α) :
    Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) xs a) b) c 1 = b := rfl

private lemma snoc3_2 {α : Type*} (xs : Fin 0 → α) (a b c : α) :
    Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) xs a) b) c 2 = c := rfl

private lemma snoc4_0 {α : Type*} (xs : Fin 0 → α) (a b c d : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) xs a) b) c) d 0 = a := rfl

private lemma snoc4_1 {α : Type*} (xs : Fin 0 → α) (a b c d : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) xs a) b) c) d 1 = b := rfl

private lemma snoc4_2 {α : Type*} (xs : Fin 0 → α) (a b c d : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) xs a) b) c) d 2 = c := rfl

private lemma snoc4_3 {α : Type*} (xs : Fin 0 → α) (a b c d : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) xs a) b) c) d 3 = d := rfl

/-- First-order formula in `succDvdLanguage` defining `x ≡ y [MOD p]` on `ℕ+` when `p` is prime
and `p ∤ x, p ∤ y` (`0 ↦ p, 1 ↦ x, 2 ↦ y`). -/
def modEqRelFormula : succDvdLanguage.BoundedFormula (Fin 3) 0 :=
  (relabelVars ![Sum.inr 0, Sum.inl 1] coprimeFormula ⊓
    relabelVars ![Sum.inr 0, Sum.inl 2] coprimeFormula ⊓
    relabelVars ![Sum.inl 1, Sum.inr 0, Sum.inr 1] isLcmFormula ⊓
    relabelVars ![Sum.inl 2, Sum.inr 0, Sum.inr 2] isLcmFormula ⊓
    succDvdDvd (fvar 0) (succDvdSucc (bvar 1)) ⊓
    succDvdDvd (fvar 0) (succDvdSucc (bvar 2))).ex.ex.ex

attribute [local instance] succDvdStructurePNat in
private lemma realize_modEqRelFormula_gen (v : Fin 3 → ℕ+) (xs : Fin 0 → ℕ+)
    (hp : Nat.Prime (v 0 : ℕ)) (hpx : ¬ (v 0 : ℕ) ∣ v 1) (hpy : ¬ (v 0 : ℕ) ∣ v 2) :
    modEqRelFormula.Realize v xs ↔ (v 1 : ℕ) ≡ (v 2 : ℕ) [MOD (v 0 : ℕ)] := by
  rw [modEqRelFormula]
  simp only [realize_ex, realize_inf, realize_relabelVars, realize_coprimeFormula_gen,
    realize_isLcmFormula_gen, realize_succDvdDvd, realize_succDvdSucc, Term.realize_var,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Sum.elim_inl, Sum.elim_inr, snoc3_0, snoc3_1, snoc3_2]
  constructor
  · rintro ⟨u, w₁, w₂, ⟨⟨⟨⟨⟨hux, huy⟩, hw₁⟩, hw₂⟩, hp₁⟩, hp₂⟩⟩
    have hw₁_eq : (w₁ : ℕ) = (v 1 : ℕ) * u := by rw [← hw₁, hux.symm.lcm_eq_mul]
    have hw₂_eq : (w₂ : ℕ) = (v 2 : ℕ) * u := by rw [← hw₂, huy.symm.lcm_eq_mul]
    have hdp₁ : (v 0 : ℕ) ∣ (v 1 : ℕ) * u + 1 := by
      simpa [hw₁_eq] using PNat.dvd_iff.mp hp₁
    have hdp₂ : (v 0 : ℕ) ∣ (v 2 : ℕ) * u + 1 := by
      simpa [hw₂_eq] using PNat.dvd_iff.mp hp₂
    have hpu : ¬ (v 0 : ℕ) ∣ (u : ℕ) := by
      intro hdu
      exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right hdu _)).mp hdp₁)
    have hmod_xu : (v 1 : ℕ) * u + 1 ≡ (v 2 : ℕ) * u + 1 [MOD (v 0 : ℕ)] :=
      (Nat.modEq_zero_iff_dvd.mpr hdp₁).trans (Nat.modEq_zero_iff_dvd.mpr hdp₂).symm
    have hmod_mul : (v 1 : ℕ) * u ≡ (v 2 : ℕ) * u [MOD (v 0 : ℕ)] :=
      Nat.ModEq.add_right_cancel' 1 hmod_xu
    exact hmod_mul.cancel_right_of_coprime (hp.coprime_iff_not_dvd.mpr hpu)
  · intro hxy
    obtain ⟨u, hux, huy, hdxu⟩ := modEq_witness_exists hp hpx hpy
    refine ⟨u, v 1 * u, v 2 * u, ⟨⟨⟨⟨⟨hux, huy⟩, hux.symm.lcm_eq_mul⟩,
      huy.symm.lcm_eq_mul⟩, PNat.dvd_iff.mpr (by simpa using hdxu)⟩, ?_⟩⟩
    have hmod_yu : (v 2 : ℕ) * u + 1 ≡ (v 1 : ℕ) * u + 1 [MOD (v 0 : ℕ)] :=
      ((hxy.symm.mul_right (u : ℕ)).add_right 1)
    have hdyu : (v 0 : ℕ) ∣ (v 2 : ℕ) * u + 1 :=
      Nat.modEq_zero_iff_dvd.mp (hmod_yu.trans (Nat.modEq_zero_iff_dvd.mpr hdxu))
    exact PNat.dvd_iff.mpr (by simpa using hdyu)

/-- On `ℕ+`, for a prime `p` dividing neither `x` nor `y`, `modEqRelFormula` defines
`(x : ℕ) ≡ (y : ℕ) [MOD (p : ℕ)]`. -/
theorem realize_modEqRelFormula {p x y : ℕ+} (hp : Nat.Prime (p : ℕ))
    (hpx : ¬ (p : ℕ) ∣ x) (hpy : ¬ (p : ℕ) ∣ y) :
    @BoundedFormula.Realize succDvdLanguage ℕ+ succDvdStructurePNat _ 0
        modEqRelFormula (Fin.cases p (Fin.cases x (fun _ ↦ y))) default ↔
      (x : ℕ) ≡ (y : ℕ) [MOD (p : ℕ)] := by
  let v : Fin 3 → ℕ+ := Fin.cases p (Fin.cases x (fun _ ↦ y))
  exact realize_modEqRelFormula_gen v default hp hpx hpy

/-- First-order formula in `succDvdLanguage` defining `c ≡ a * b [MOD p]` on `ℕ+` when `p` is
prime and divides none of `a, b, c` (`0 ↦ p, 1 ↦ a, 2 ↦ b, 3 ↦ c`). -/
def mulModPrimeFormula : succDvdLanguage.BoundedFormula (Fin 4) 0 :=
  (relabelVars ![Sum.inr 0, Sum.inl 1] coprimeFormula ⊓
    relabelVars ![Sum.inr 0, Sum.inl 3] coprimeFormula ⊓
    ∼(succDvdDvd (fvar 0) (bvar 0)) ⊓
    relabelVars (fun _ ↦ Sum.inr 3) isOneFormula ⊓
    relabelVars ![Sum.inl 1, Sum.inr 0, Sum.inr 1] isLcmFormula ⊓
    relabelVars ![Sum.inl 3, Sum.inr 0, Sum.inr 2] isLcmFormula ⊓
    relabelVars ![Sum.inl 0, Sum.inr 1, Sum.inr 3] modEqRelFormula ⊓
    relabelVars ![Sum.inl 0, Sum.inr 2, Sum.inl 2] modEqRelFormula).ex.ex.ex.ex

attribute [local instance] succDvdStructurePNat in
private lemma realize_mulModPrimeFormula_gen (v : Fin 4 → ℕ+) (xs : Fin 0 → ℕ+)
    (hp : Nat.Prime (v 0 : ℕ)) (hpa : ¬ (v 0 : ℕ) ∣ v 1)
    (hpb : ¬ (v 0 : ℕ) ∣ v 2) (hpc : ¬ (v 0 : ℕ) ∣ v 3) :
    mulModPrimeFormula.Realize v xs ↔
      (v 3 : ℕ) ≡ (v 1 : ℕ) * (v 2 : ℕ) [MOD (v 0 : ℕ)] := by
  rw [mulModPrimeFormula]
  simp only [realize_ex, realize_inf, realize_not, realize_relabelVars,
    realize_coprimeFormula_gen, realize_isOneFormula_gen, realize_isLcmFormula_gen,
    realize_succDvdDvd, Term.realize_var, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Sum.elim_inl, Sum.elim_inr, snoc4_0, snoc4_1, snoc4_2, snoc4_3]
  constructor
  · rintro ⟨u, w₁, w₂, e, ⟨⟨⟨⟨⟨⟨⟨hua, huc⟩, hpu⟩, he⟩, hw₁⟩, hw₂⟩, hmw₁⟩, hmw₂⟩⟩
    have hpu' : ¬ (v 0 : ℕ) ∣ (u : ℕ) := fun hd ↦ hpu (PNat.dvd_iff.mpr hd)
    have hw₁_eq : (w₁ : ℕ) = (v 1 : ℕ) * u := by rw [← hw₁, hua.symm.lcm_eq_mul]
    have hw₂_eq : (w₂ : ℕ) = (v 3 : ℕ) * u := by rw [← hw₂, huc.symm.lcm_eq_mul]
    have hpw₁ : ¬ (v 0 : ℕ) ∣ (w₁ : ℕ) := by rw [hw₁_eq]; exact hp.not_dvd_mul hpa hpu'
    have hpw₂ : ¬ (v 0 : ℕ) ∣ (w₂ : ℕ) := by rw [hw₂_eq]; exact hp.not_dvd_mul hpc hpu'
    have hpe : ¬ (v 0 : ℕ) ∣ (e : ℕ) := by rw [he]; exact hp.not_dvd_one
    have hmod₁ : (w₁ : ℕ) ≡ (e : ℕ) [MOD (v 0 : ℕ)] := by
      have hsub := (realize_modEqRelFormula_gen _ default (by simpa using hp)
        (by simpa [snoc4_1] using hpw₁) (by simpa [snoc4_3] using hpe)).mp hmw₁
      simpa [snoc4_1, snoc4_3] using hsub
    have hmod₂ : (w₂ : ℕ) ≡ (v 2 : ℕ) [MOD (v 0 : ℕ)] := by
      have hsub := (realize_modEqRelFormula_gen _ default (by simpa using hp)
        (by simpa [snoc4_2] using hpw₂) (by simpa using hpb)).mp hmw₂
      simpa [snoc4_2] using hsub
    rw [hw₁_eq, he] at hmod₁
    rw [hw₂_eq] at hmod₂
    have hcu_eq : (v 3 : ℕ) * u ≡ ((v 1 : ℕ) * v 2) * u [MOD (v 0 : ℕ)] := by
      calc (v 3 : ℕ) * u ≡ (v 2 : ℕ) [MOD (v 0 : ℕ)] := hmod₂
        _ = 1 * (v 2 : ℕ) := (one_mul _).symm
        _ ≡ ((v 1 : ℕ) * u) * v 2 [MOD (v 0 : ℕ)] := hmod₁.symm.mul_right (v 2 : ℕ)
        _ = ((v 1 : ℕ) * v 2) * u := by ring
    exact hcu_eq.cancel_right_of_coprime (hp.coprime_iff_not_dvd.mpr hpu')
  · intro hcab
    obtain ⟨u, hua, huc, hpu, hau⟩ := mul_modEq_witness_exists hp hpa hpc
    refine ⟨u, v 1 * u, v 3 * u, 1, ⟨⟨⟨⟨⟨⟨⟨hua, huc⟩, fun hd ↦ hpu (PNat.dvd_iff.mp hd)⟩,
      rfl⟩, hua.symm.lcm_eq_mul⟩, huc.symm.lcm_eq_mul⟩, ?_⟩, ?_⟩⟩
    · have hpau : ¬ (v 0 : ℕ) ∣ ((v 1 * u : ℕ+) : ℕ) := by
        simpa using hp.not_dvd_mul hpa hpu
      refine (realize_modEqRelFormula_gen _ default (by simpa using hp)
        (by simpa [snoc4_1] using hpau) (by simpa [snoc4_3] using hp.not_dvd_one)).mpr ?_
      simpa [snoc4_1, snoc4_3] using hau
    · have hpcu : ¬ (v 0 : ℕ) ∣ ((v 3 * u : ℕ+) : ℕ) := by
        simpa using hp.not_dvd_mul hpc hpu
      have hcu_mod : (v 3 : ℕ) * u ≡ (v 2 : ℕ) [MOD (v 0 : ℕ)] := by
        calc (v 3 : ℕ) * u ≡ ((v 1 : ℕ) * v 2) * u [MOD (v 0 : ℕ)] := hcab.mul_right (u : ℕ)
          _ = ((v 1 : ℕ) * u) * v 2 := by ring
          _ ≡ 1 * (v 2 : ℕ) [MOD (v 0 : ℕ)] := hau.mul_right (v 2 : ℕ)
          _ = (v 2 : ℕ) := one_mul _
      refine (realize_modEqRelFormula_gen _ default (by simpa using hp)
        (by simpa [snoc4_2] using hpcu) (by simpa using hpb)).mpr ?_
      simpa [snoc4_2] using hcu_mod

/-- On `ℕ+`, for a prime `p` dividing none of `a, b, c`, `mulModPrimeFormula` defines
`(c : ℕ) ≡ (a : ℕ) * (b : ℕ) [MOD (p : ℕ)]`. -/
theorem realize_mulModPrimeFormula {p a b c : ℕ+} (hp : Nat.Prime (p : ℕ))
    (hpa : ¬ (p : ℕ) ∣ a) (hpb : ¬ (p : ℕ) ∣ b) (hpc : ¬ (p : ℕ) ∣ c) :
    @BoundedFormula.Realize succDvdLanguage ℕ+ succDvdStructurePNat _ 0
        mulModPrimeFormula (Fin.cases p (Fin.cases a (Fin.cases b (fun _ ↦ c)))) default ↔
      (c : ℕ) ≡ (a : ℕ) * (b : ℕ) [MOD (p : ℕ)] := by
  let v : Fin 4 → ℕ+ := Fin.cases p (Fin.cases a (Fin.cases b (fun _ ↦ c)))
  exact realize_mulModPrimeFormula_gen v default hp hpa hpb hpc

/-- Robinson (1949) Theorem 1.2 formula in `succDvdLanguage` defining `a * b = c` on `ℕ+`
(`0 ↦ a, 1 ↦ b, 2 ↦ c`). -/
def pnatMulFormula : succDvdLanguage.BoundedFormula (Fin 3) 0 :=
  (succDvdDvd (fvar 0) (bvar 0) ⊓ succDvdDvd (fvar 1) (bvar 0) ⊓ succDvdDvd (fvar 2) (bvar 0) ⊓
    (relabelVars (fun _ ↦ Sum.inr 1) isPrimeFormula ⟹
      (∼(succDvdDvd (bvar 1) (bvar 0)) ⟹
        relabelVars ![Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inl 2]
          mulModPrimeFormula)).all).ex

attribute [local instance] succDvdStructurePNat in
private lemma robinsonThm1_2_mul_in_succDvd_gen (v : Fin 3 → ℕ+) (xs : Fin 0 → ℕ+) :
    pnatMulFormula.Realize v xs ↔ v 0 * v 1 = v 2 := by
  rw [pnatMulFormula, realize_ex]
  simp only [realize_inf, realize_all, realize_imp, realize_not, realize_relabelVars,
    realize_isPrimeFormula_gen, realize_succDvdDvd, Term.realize_var, Function.comp_apply,
    Sum.elim_inl, Sum.elim_inr, snoc2_0, snoc2_1]
  constructor
  · rintro ⟨m, ⟨⟨⟨ham, hbm⟩, hcm⟩, hall⟩⟩
    obtain ⟨pVal, _, hpPrime⟩ :=
      Nat.exists_infinite_primes (max (max (m : ℕ) ((v 0 : ℕ) * v 1)) (v 2) + 1)
    let p : ℕ+ := ⟨pVal, hpPrime.pos⟩
    have hpm_lt : (m : ℕ) < pVal := by omega
    have hpab_lt : (v 0 : ℕ) * (v 1 : ℕ) < pVal := by omega
    have hpc_lt : (v 2 : ℕ) < pVal := by omega
    have hnpm : ¬ p ∣ m := fun h ↦ Nat.not_lt.mpr (Nat.le_of_dvd m.pos (PNat.dvd_iff.mp h)) hpm_lt
    have hnpa : ¬ (p : ℕ) ∣ v 0 := fun h ↦ hnpm (PNat.dvd_iff.mpr (h.trans (PNat.dvd_iff.mp ham)))
    have hnpb : ¬ (p : ℕ) ∣ v 1 := fun h ↦ hnpm (PNat.dvd_iff.mpr (h.trans (PNat.dvd_iff.mp hbm)))
    have hnpc : ¬ (p : ℕ) ∣ v 2 := fun h ↦ hnpm (PNat.dvd_iff.mpr (h.trans (PNat.dvd_iff.mp hcm)))
    have hmul_real := hall p hpPrime hnpm
    have hpP : Nat.Prime (p : ℕ) := hpPrime
    have hmod : (v 2 : ℕ) ≡ (v 0 : ℕ) * (v 1 : ℕ) [MOD (p : ℕ)] := by
      have hsub := (realize_mulModPrimeFormula_gen _ default (by simpa [snoc2_1] using hpP)
        (by simpa [snoc2_1] using hnpa) (by simpa [snoc2_1] using hnpb)
        (by simpa [snoc2_1] using hnpc)).mp hmul_real
      simpa [snoc2_1] using hsub
    have heq_nat : (v 2 : ℕ) = (v 0 : ℕ) * (v 1 : ℕ) := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hpc_lt, Nat.mod_eq_of_lt hpab_lt, p] using hmod
    exact (PNat.eq heq_nat).symm
  · rintro heq
    refine ⟨v 2, ⟨⟨⟨heq ▸ dvd_mul_right _ _, heq ▸ dvd_mul_left _ _⟩, dvd_refl _⟩,
      fun p hp hnpm ↦ ?_⟩⟩
    have hnpm' : ¬ (p : ℕ) ∣ (v 2 : ℕ) := fun h ↦ hnpm (PNat.dvd_iff.mpr h)
    have hnpa : ¬ (p : ℕ) ∣ v 0 := fun h ↦ hnpm' (heq ▸ by simpa using h.mul_right (v 1 : ℕ))
    have hnpb : ¬ (p : ℕ) ∣ v 1 := fun h ↦ hnpm' (heq ▸ by simpa using h.mul_left (v 0 : ℕ))
    refine (realize_mulModPrimeFormula_gen _ default (by simpa [snoc2_1] using hp)
      (by simpa [snoc2_1] using hnpa) (by simpa [snoc2_1] using hnpb)
      (by simpa [snoc2_1] using hnpm')).mpr ?_
    simpa [snoc2_1, ← heq] using Nat.ModEq.refl ((v 0 : ℕ) * (v 1 : ℕ))

/-- On `ℕ+`, `pnatMulFormula` defines `a * b = c`. -/
theorem robinsonThm1_2_mul_in_succDvd (a b c : ℕ+) :
    @BoundedFormula.Realize succDvdLanguage ℕ+ succDvdStructurePNat _ 0
        pnatMulFormula (Fin.cases a (Fin.cases b (fun _ ↦ c))) default ↔ a * b = c := by
  let v : Fin 3 → ℕ+ := Fin.cases a (Fin.cases b (fun _ ↦ c))
  exact robinsonThm1_2_mul_in_succDvd_gen v default

/-! ### 4. Definability of `(+, *)` and Undecidability of `(ℕ+, <, ∣)` -/

private lemma realize_pnatSuccFormula_gen (v : Fin 2 → ℕ+) (xs : Fin 0 → ℕ+) :
    @BoundedFormula.Realize orderDvdLanguage ℕ+ orderDvdStructurePNat _ 0
        pnatSuccFormula v xs ↔ v 0 = v 1 + 1 := by
  have hv : v = Fin.cases (v 0) (fun _ ↦ v 1) := by ext i; fin_cases i <;> rfl
  have hxs : xs = default := Subsingleton.elim xs default
  rw [hv, hxs]
  exact realize_pnatSuccFormula (v 0) (v 1)

private lemma realize_pnatAddFormula_gen (v : Fin 3 → ℕ+) (xs : Fin 0 → ℕ+) :
    @BoundedFormula.Realize mulSuccLanguage ℕ+ mulSuccStructurePNat _ 0
        pnatAddFormula v xs ↔ v 0 + v 1 = v 2 := by
  have hv : v = Fin.cases (v 0) (Fin.cases (v 1) (fun _ ↦ v 2)) := by
    ext i; fin_cases i <;> rfl
  have hxs : xs = default := Subsingleton.elim xs default
  rw [hv, hxs]
  exact robinsonThm1_1_add_in_mulSucc (v 0) (v 1) (v 2)

/-- Syntactic interpretation of `(ℕ+, S, ∣)` inside `(ℕ+, <, ∣)`. -/
def orderDvdToSuccDvdInterp : orderDvdLanguage.SyntacticInterpretation succDvdLanguage where
  domFormula := ⊤
  eqFormula := fvar 0 =' fvar 1
  funFormula {m} f := match m, f with
    | 1, .succ => relabelVars ![Sum.inl (Sum.inr 0), Sum.inl (Sum.inl 0)] pnatSuccFormula
  relFormula {m} R := match m, R with
    | 2, .dvd => orderDvdDvd (fvar 0) (fvar 1)

attribute [local instance] orderDvdStructurePNat succDvdStructurePNat in
private lemma orderDvdToSuccDvdInterp_interprets_aux :
    orderDvdToSuccDvdInterp.Interprets ℕ+ ℕ+ _root_.id := by
  rw [SyntacticInterpretation.interprets_iff]
  refine ⟨fun b ↦ ⟨b, by simp [orderDvdToSuccDvdInterp], rfl⟩,
    fun {a₁ a₂} _ _ ↦ ?_, fun {m} f zs y _ _ ↦ ?_, fun {m} R zs _ ↦ ?_⟩
  · have h1 : @Fin.cases 1 (fun _ ↦ ℕ+) a₁ (fun _ ↦ a₂) 1 = a₂ := rfl
    simp [orderDvdToSuccDvdInterp, h1]
  · cases f with
    | succ =>
      simp only [orderDvdToSuccDvdInterp, realize_relabelVars, funMap_succDvd_succ]
      rw [realize_pnatSuccFormula_gen]
      simp [eq_comm]
  · cases R with
    | dvd => rfl

/-- `orderDvdToSuccDvdInterp` interprets `(ℕ+, S, ∣)` inside `(ℕ+, <, ∣)` via `_root_.id`. -/
theorem orderDvdToSuccDvdInterp_interprets :
    @SyntacticInterpretation.Interprets orderDvdLanguage succDvdLanguage
      orderDvdToSuccDvdInterp ℕ+ orderDvdStructurePNat ℕ+ succDvdStructurePNat _root_.id :=
  orderDvdToSuccDvdInterp_interprets_aux

/-- Syntactic interpretation of `(ℕ+, *, S)` inside `(ℕ+, S, ∣)`. -/
def succDvdToMulSuccInterp : succDvdLanguage.SyntacticInterpretation mulSuccLanguage where
  domFormula := ⊤
  eqFormula := fvar 0 =' fvar 1
  funFormula {m} f := match m, f with
    | 1, .succ => succDvdSucc (fvar (Sum.inl 0)) =' fvar (Sum.inr 0)
    | 2, .mul =>
      relabelVars ![Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 1), Sum.inl (Sum.inr 0)]
        pnatMulFormula
  relFormula r := r.elim

attribute [local instance] succDvdStructurePNat mulSuccStructurePNat in
private lemma succDvdToMulSuccInterp_interprets_aux :
    succDvdToMulSuccInterp.Interprets ℕ+ ℕ+ _root_.id := by
  rw [SyntacticInterpretation.interprets_iff]
  refine ⟨fun b ↦ ⟨b, by simp [succDvdToMulSuccInterp], rfl⟩,
    fun {a₁ a₂} _ _ ↦ ?_, fun {m} f zs y _ _ ↦ ?_, fun r ↦ r.elim⟩
  · have h1 : @Fin.cases 1 (fun _ ↦ ℕ+) a₁ (fun _ ↦ a₂) 1 = a₂ := rfl
    simp [succDvdToMulSuccInterp, h1]
  · cases f with
    | succ => rfl
    | mul =>
      simp only [succDvdToMulSuccInterp, realize_relabelVars, funMap_mulSucc_mul]
      rw [robinsonThm1_2_mul_in_succDvd_gen]
      rfl

/-- `succDvdToMulSuccInterp` interprets `(ℕ+, *, S)` inside `(ℕ+, S, ∣)` via `_root_.id`. -/
theorem succDvdToMulSuccInterp_interprets :
    @SyntacticInterpretation.Interprets succDvdLanguage mulSuccLanguage
      succDvdToMulSuccInterp ℕ+ succDvdStructurePNat ℕ+ mulSuccStructurePNat _root_.id :=
  succDvdToMulSuccInterp_interprets_aux

/-- Composite syntactic interpretation of `(ℕ+, *, S)` inside `(ℕ+, <, ∣)`. -/
def orderDvdToMulSuccInterp : orderDvdLanguage.SyntacticInterpretation mulSuccLanguage :=
  succDvdToMulSuccInterp.comp orderDvdToSuccDvdInterp

attribute [local instance] orderDvdStructurePNat mulSuccStructurePNat succDvdStructurePNat in
private lemma orderDvdToMulSuccInterp_interprets_aux :
    orderDvdToMulSuccInterp.Interprets ℕ+ ℕ+ _root_.id :=
  succDvdToMulSuccInterp_interprets.comp orderDvdToSuccDvdInterp_interprets

/-- `orderDvdToMulSuccInterp` interprets `(ℕ+, *, S)` inside `(ℕ+, <, ∣)` via `_root_.id`. -/
theorem orderDvdToMulSuccInterp_interprets :
    @SyntacticInterpretation.Interprets orderDvdLanguage mulSuccLanguage
      orderDvdToMulSuccInterp ℕ+ orderDvdStructurePNat ℕ+ mulSuccStructurePNat _root_.id :=
  orderDvdToMulSuccInterp_interprets_aux

/-- First-order formula in `(ℕ+, <, ∣)` defining addition `a + b = c`. -/
def orderDvdAddFormula : orderDvdLanguage.BoundedFormula (Fin 3) 0 :=
  orderDvdToMulSuccInterp.translateFormula false pnatAddFormula

/-- On `ℕ+`, `orderDvdAddFormula` defines `a + b = c` in `(ℕ+, <, ∣)`. -/
theorem realize_orderDvdAddFormula (a b c : ℕ+) :
    @BoundedFormula.Realize orderDvdLanguage ℕ+ orderDvdStructurePNat _ 0
        orderDvdAddFormula (Fin.cases a (Fin.cases b (fun _ ↦ c))) default ↔ a + b = c := by
  let _ := orderDvdStructurePNat
  let _ := succDvdStructurePNat
  let _ := mulSuccStructurePNat
  rw [orderDvdAddFormula,
    orderDvdToMulSuccInterp.realize_translateFormula_iff orderDvdToMulSuccInterp_interprets
      pnatAddFormula false (fun x ↦ ?_) (fun i ↦ i.elim0)]
  · exact robinsonThm1_1_add_in_mulSucc a b c
  · rw [orderDvdToMulSuccInterp,
      succDvdToMulSuccInterp.mem_comp_domSet_iff orderDvdToSuccDvdInterp_interprets]
    simp [orderDvdToSuccDvdInterp, succDvdToMulSuccInterp]

/-- First-order formula in `(ℕ+, <, ∣)` defining multiplication `a * b = c`. -/
def orderDvdMulFormula : orderDvdLanguage.BoundedFormula (Fin 3) 0 :=
  orderDvdToSuccDvdInterp.translateFormula false pnatMulFormula

/-- On `ℕ+`, `orderDvdMulFormula` defines `a * b = c` in `(ℕ+, <, ∣)`. -/
theorem realize_orderDvdMulFormula (a b c : ℕ+) :
    @BoundedFormula.Realize orderDvdLanguage ℕ+ orderDvdStructurePNat _ 0
        orderDvdMulFormula (Fin.cases a (Fin.cases b (fun _ ↦ c))) default ↔ a * b = c := by
  let _ := orderDvdStructurePNat
  let _ := succDvdStructurePNat
  rw [orderDvdMulFormula,
    orderDvdToSuccDvdInterp.realize_translateFormula_iff orderDvdToSuccDvdInterp_interprets
      pnatMulFormula false (fun _ ↦ by simp [orderDvdToSuccDvdInterp]) (fun i ↦ i.elim0)]
  exact robinsonThm1_2_mul_in_succDvd a b c

/-- Syntactic interpretation of `Language.arithmetic` on `ℕ` inside `(ℕ+, *, S)` along
`x ↦ (x : ℕ) - 1`. -/
def mulSuccToArithInterp : mulSuccLanguage.SyntacticInterpretation Language.arithmetic where
  domFormula := ⊤
  eqFormula := fvar 0 =' fvar 1
  funFormula {m} f := match m, f with
    | 0, .inl .zero => ∼(fvar (Sum.inr 0) =' mulSuccSucc (bvar 0)).ex
    | 0, .inl .one =>
      ((∼(bvar 0 =' mulSuccSucc (bvar 1)).ex) ⊓
        (fvar (Sum.inr 0) =' mulSuccSucc (bvar 0))).ex
    | 2, .inl .add =>
      ((bvar 0 =' mulSuccSucc (fvar (Sum.inr 0))) ⊓
        relabelVars ![Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 1), Sum.inr 0]
          pnatAddFormula).ex
    | 2, .inl .mul =>
      ((bvar 1 ='
          mulSuccSucc (mulSuccSucc (mulSuccMul (fvar (Sum.inl 0)) (fvar (Sum.inl 1))))) ⊓
        relabelVars ![Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 1), Sum.inr 0] pnatAddFormula ⊓
        relabelVars ![Sum.inl (Sum.inr 0), Sum.inr 0, Sum.inr 1] pnatAddFormula).ex.ex
    | _, .inr e => e.elim
  relFormula {m} R := match m, R with
    | _, .inl e => e.elim
    | 2, .inr .le =>
      (fvar 0 =' fvar 1) ⊔ (relabelVars ![Sum.inl 0, Sum.inr 0, Sum.inl 1] pnatAddFormula).ex

private lemma pnat_pred_eq_zero_iff (y : ℕ+) :
    (¬ ∃ z : ℕ+, y = z + 1) ↔ (y : ℕ) - 1 = 0 := by
  constructor
  · intro h
    by_contra hne
    have hy2 : 2 ≤ (y : ℕ) := by have := y.pos; omega
    let w : ℕ+ := ⟨(y : ℕ) - 1, by omega⟩
    have hw : (w : ℕ) = (y : ℕ) - 1 := rfl
    exact h ⟨w, PNat.eq (by simp only [PNat.add_coe, PNat.one_coe, hw]; omega)⟩
  · intro h ⟨z, hz⟩
    have hz' : (y : ℕ) = (z : ℕ) + 1 := congrArg PNat.val hz
    have := z.pos
    omega

attribute [local instance] mulSuccStructurePNat in
private lemma mulSuccToArithInterp_interprets_aux :
    mulSuccToArithInterp.Interprets ℕ+ ℕ (fun x : ℕ+ ↦ (x : ℕ) - 1) := by
  rw [SyntacticInterpretation.interprets_iff]
  refine ⟨fun b ↦ ?_,
    fun {a₁ a₂} _ _ ↦ ?_, fun {m} f zs y _ _ ↦ ?_, fun {m} R zs _ ↦ ?_⟩
  · let a : ℕ+ := ⟨b + 1, Nat.succ_pos b⟩
    refine ⟨a, ?_, by simp [a]⟩
    rw [SyntacticInterpretation.mem_domSet_iff]
    simp [mulSuccToArithInterp]
  · have h1 : @Fin.cases 1 (fun _ ↦ ℕ+) a₁ (fun _ ↦ a₂) 1 = a₂ := rfl
    have ha₁ := a₁.pos
    have ha₂ := a₂.pos
    simp only [mulSuccToArithInterp, realize_bdEqual, Term.realize_var, Sum.elim_inl,
      Fin.cases_zero, h1]
    exact ⟨fun h ↦ by rw [h], fun h ↦ PNat.eq (by omega)⟩
  · rcases f with fn | e
    · cases fn with
      | zero =>
        simp only [mulSuccToArithInterp, realize_not, realize_ex, realize_bdEqual,
          Term.realize_var, Sum.elim_inl, Sum.elim_inr]
        change (¬ ∃ z : ℕ+, y = z + 1) ↔
          @Structure.funMap Language.arithmetic ℕ inferInstance 0
            FirstOrder.Arithmetic.zeroFunc _ = (y : ℕ) - 1
        rw [FirstOrder.Arithmetic.funMap_zero, eq_comm]
        exact pnat_pred_eq_zero_iff y
      | one =>
        simp only [mulSuccToArithInterp, realize_ex, realize_inf, realize_not, realize_bdEqual,
          Term.realize_var, Sum.elim_inl, Sum.elim_inr, snoc2_0]
        change (∃ u : ℕ+, (¬ ∃ z : ℕ+, u = z + 1) ∧ y = u + 1) ↔
          @Structure.funMap Language.arithmetic ℕ inferInstance 0
            FirstOrder.Arithmetic.oneFunc _ = (y : ℕ) - 1
        rw [FirstOrder.Arithmetic.funMap_one]
        constructor
        · rintro ⟨u, hu1, hyu⟩
          have hu0 := (pnat_pred_eq_zero_iff u).mp hu1
          have hupos := u.pos
          have hy' : (y : ℕ) = (u : ℕ) + 1 := congrArg PNat.val hyu
          omega
        · intro hy1
          refine ⟨1, (pnat_pred_eq_zero_iff 1).mpr rfl, PNat.eq (by simp; omega)⟩
      | add =>
        simp only [mulSuccToArithInterp, realize_ex, realize_inf, realize_bdEqual,
          Term.realize_var, realize_relabelVars, realize_pnatAddFormula_gen, Function.comp_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Sum.elim_inl, Sum.elim_inr]
        change (∃ w : ℕ+, w = y + 1 ∧ zs 0 + zs 1 = w) ↔
          @Structure.funMap Language.arithmetic ℕ inferInstance 2
            FirstOrder.Arithmetic.addFunc (fun i ↦ (zs i : ℕ) - 1) = (y : ℕ) - 1
        rw [FirstOrder.Arithmetic.funMap_add]
        have hz0 := (zs 0).pos
        have hz1 := (zs 1).pos
        have hy := y.pos
        constructor
        · rintro ⟨w, rfl, hadd⟩
          have hadd' : (zs 0 : ℕ) + (zs 1 : ℕ) = (y : ℕ) + 1 := congrArg PNat.val hadd
          omega
        · intro hadd
          refine ⟨y + 1, rfl, PNat.eq (by simp; omega)⟩
      | mul =>
        simp only [mulSuccToArithInterp, realize_ex, realize_inf, realize_bdEqual,
          Term.realize_var, realize_relabelVars, realize_pnatAddFormula_gen, Function.comp_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Sum.elim_inl, Sum.elim_inr, snoc2_0, snoc2_1]
        change (∃ q p : ℕ+, (p = zs 0 * zs 1 + 1 + 1 ∧ zs 0 + zs 1 = q) ∧ y + q = p) ↔
          @Structure.funMap Language.arithmetic ℕ inferInstance 2
            FirstOrder.Arithmetic.mulFunc (fun i ↦ (zs i : ℕ) - 1) = (y : ℕ) - 1
        rw [FirstOrder.Arithmetic.funMap_mul]
        set a := (zs 0 : ℕ) - 1
        set b := (zs 1 : ℕ) - 1
        set c := (y : ℕ) - 1
        have ha : (zs 0 : ℕ) = a + 1 := by have := (zs 0).pos; omega
        have hb : (zs 1 : ℕ) = b + 1 := by have := (zs 1).pos; omega
        have hc : (y : ℕ) = c + 1 := by have := y.pos; omega
        have hmul_expand : ((zs 0 : ℕ) * (zs 1 : ℕ)) = a * b + a + b + 1 := by
          rw [ha, hb]; ring
        constructor
        · rintro ⟨q, p, ⟨hp, hq⟩, hyp⟩
          have hp' : (p : ℕ) = (zs 0 : ℕ) * (zs 1 : ℕ) + 2 := by
            simpa [add_assoc] using congrArg PNat.val hp
          have hq' : (q : ℕ) = (zs 0 : ℕ) + (zs 1 : ℕ) := by
            simpa using (congrArg PNat.val hq).symm
          have hyp' : (y : ℕ) + (q : ℕ) = (p : ℕ) := by
            simpa using congrArg PNat.val hyp
          rw [hmul_expand] at hp'
          omega
        · intro hmul
          refine ⟨zs 0 + zs 1, zs 0 * zs 1 + 1 + 1, ⟨rfl, rfl⟩, PNat.eq ?_⟩
          simp only [PNat.add_coe, PNat.mul_coe, PNat.one_coe]
          rw [hmul_expand]
          omega
    · exact e.elim
  · rcases R with e | r
    · exact e.elim
    · cases r
      simp only [mulSuccToArithInterp, realize_sup, realize_bdEqual, realize_ex,
        realize_relabelVars, realize_pnatAddFormula_gen, Term.realize_var, Function.comp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Sum.elim_inl, Sum.elim_inr]
      change (zs 0 = zs 1 ∨ ∃ d : ℕ+, zs 0 + d = zs 1) ↔
        @Structure.RelMap Language.arithmetic ℕ inferInstance 2
          Language.leSymb (fun i ↦ (zs i : ℕ) - 1)
      rw [relMap_leSymb]
      have hz0 := (zs 0).pos
      have hz1 := (zs 1).pos
      constructor
      · rintro (heq | ⟨d, hd⟩)
        · rw [heq]
        · have hd' : (zs 0 : ℕ) + (d : ℕ) = (zs 1 : ℕ) := congrArg PNat.val hd
          have := d.pos; omega
      · intro hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact Or.inl (PNat.eq (by omega))
        · let d : ℕ+ := ⟨(zs 1 : ℕ) - (zs 0 : ℕ), by omega⟩
          have hd : (d : ℕ) = (zs 1 : ℕ) - (zs 0 : ℕ) := rfl
          refine Or.inr ⟨d, PNat.eq (by simp only [PNat.add_coe, hd]; omega)⟩

/-- `mulSuccToArithInterp` interprets `Language.arithmetic` on `ℕ` inside `(ℕ+, *, S)` along
`x ↦ (x : ℕ) - 1`. -/
theorem mulSuccToArithInterp_interprets :
    @SyntacticInterpretation.Interprets mulSuccLanguage Language.arithmetic
      mulSuccToArithInterp ℕ+ mulSuccStructurePNat ℕ inferInstance (fun x : ℕ+ ↦ (x : ℕ) - 1) :=
  mulSuccToArithInterp_interprets_aux

/-- Syntactic interpretation of `Language.arithmetic` on `ℕ` inside `(ℕ+, <, ∣)` along
`x ↦ (x : ℕ) - 1`. -/
def orderDvdToArithInterp : orderDvdLanguage.SyntacticInterpretation Language.arithmetic :=
  mulSuccToArithInterp.comp orderDvdToMulSuccInterp

attribute [local instance] orderDvdStructurePNat mulSuccStructurePNat in
private lemma orderDvdToArithInterp_interprets_aux :
    orderDvdToArithInterp.Interprets ℕ+ ℕ (fun x : ℕ+ ↦ (x : ℕ) - 1) :=
  mulSuccToArithInterp_interprets.comp orderDvdToMulSuccInterp_interprets

/-- `orderDvdToArithInterp` interprets `Language.arithmetic` on `ℕ` inside `(ℕ+, <, ∣)` along
`x ↦ (x : ℕ) - 1`. -/
theorem orderDvdToArithInterp_interprets :
    @SyntacticInterpretation.Interprets orderDvdLanguage Language.arithmetic
      orderDvdToArithInterp ℕ+ orderDvdStructurePNat ℕ inferInstance (fun x : ℕ+ ↦ (x : ℕ) - 1) :=
  orderDvdToArithInterp_interprets_aux

/-- Tarski–Mostowski–Robinson (1953): the complete first-order theory of `(ℕ+, <, ∣)` is
undecidable. -/
theorem tarski_mostowski_robinson_orderDvd_undecidable :
    (@orderDvdLanguage.completeTheory ℕ+ orderDvdStructurePNat).IsUndecidable := by
  have _ : Finite (Σ n, Language.arithmetic.Functions n) :=
    Finite.of_injective (Sum.inl : _ → Language.arithmetic.Symbols) Sum.inl_injective
  have _ : Finite (Σ n, Language.arithmetic.Relations n) :=
    Finite.of_injective (Sum.inr : _ → Language.arithmetic.Symbols) Sum.inr_injective
  exact @Theory.isUndecidable_completeTheory_of_interprets_of_finite
    orderDvdLanguage Language.arithmetic instComputableLanguageOrderDvd inferInstance _ _
    ℕ+ ℕ inferInstance inferInstance orderDvdStructurePNat inferInstance
    orderDvdToArithInterp (fun x : ℕ+ ↦ (x : ℕ) - 1)
    orderDvdToArithInterp_interprets Theory.isUndecidable_completeTheory_arithmetic_nat

end Papers.arxiv_2506_03204
