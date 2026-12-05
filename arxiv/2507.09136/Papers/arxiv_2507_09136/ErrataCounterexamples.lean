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
public import PaperLib.Logic.Modal.Correspondence

import Mathlib.Tactic

/-!
# Source Proof Discrepancies and Kripke-Frame Counterexamples

Compiling counterexamples on genuine relational Kripke frames satisfying the standing frame-validity
assumptions of `arXiv:2507.09136` (`main-3-eng-ds-3-arXiv.tex`),
witnessing the literal discrepancies in the proofs of the three hardness theorems:

- **Two-variable reduction valuation**: on $1 + \omega^*$ with $\ge$ (`frameThm1`, validating
  $\mathrm{Grz.3}$), the literal valuation $k \models q \iff \mathrm{Even}(k)$ and
  $k \models p \iff \mathrm{Even}(k) \land v(k) = 1$ (`valThm1_lit`) yields $\omega \models \beta_1$
  even when $v(1) = \mathrm{false}$ and $v(2) = \mathrm{true}$.
- **One-variable reduction recursion**: defining $\delta'_{n+1} = \Diamond \delta_n$
  (`delta2_literal`) references the two-variable $\delta_n$, so `beta2_literal n` violates
  `usesVarsLt 1`; moreover, on $1 + \omega^*$ with $>$ (`frameThm2`, validating $\mathrm{GL.3}$)
  and empty valuation on $q$, $\omega \models \beta'_1$ holds when $v(1) = 0, v(2) = 1$, and
  $\omega \not\models \beta'_k$ for all $k \ge 2$ even when $v \equiv 1$.
- **Variable-free reduction formula, frame, and index range**:
  - `beta3_literal n` ($\Diamond(p \land \alpha'_n)$) is not variable-free (`¬ IsVarFree`) and
    fails at $w$ when $V(0) = \emptyset$ and $v(1) = \mathrm{true}$.
  - The literal frame relation `frameThm3_literal v` on `WorldThm3` is not transitive (violating
    axiom $(4)$ and failing to validate $\mathrm{wGrz}$).
  - Closing `frameThm3_literal v` transitively without $(w^\ast, w^\ast)$
    (`frameThm3_transNoLoop v`) validates $\mathrm{wGrz}$ yet fails $w^\ast \models \Diamond \top$,
    so $\Diamond \Box^+ \Diamond \top$ fails at every world and $w \not\models \Diamond \alpha''_1$
    when $v(1) = \mathrm{true}$.
  - Adding $(w^\ast, w^\ast)$ and transitivity while keeping `{(w, x) | x ≠ w}` literally
    (`frameThm3_withLoopLiteralW v`) validates $\mathrm{wGrz}$ yet places $(w, w^1_0) \in R$ even
    for $v \equiv \mathrm{false}$, giving $w \models \Diamond \alpha''_1$ while $v(1) =
    \mathrm{false}$.
  - On the repaired frame `frameThm3_repaired v` (validating $\mathrm{wGrz}$ and satisfying
    $w \models \Diamond \alpha''_k \iff v(k) = \mathrm{true}$ for all $k \ge 1$), index $k = 0$
    fails $w \models \Diamond \alpha''_0$ when $v(0) = \mathrm{true}$.

## Main declarations

- `Errata.delta1`, `Errata.alpha1`, `Errata.beta1_lit`, `Errata.frameThm1`, `Errata.valThm1_lit`,
  `Errata.validOnFrame_logicGrz3_frameThm1`, `Errata.thm1_lit_counterexample`.
- `Errata.delta2_literal`, `Errata.alpha2_literal`, `Errata.beta2_literal`,
  `Errata.delta2_repaired`, `Errata.alpha2_repaired`, `Errata.frameThm2`, `Errata.valThm2`,
  `Errata.validOnFrame_logicGL3_frameThm2`, `Errata.thm2_lit_not_usesVarsLt_one`,
  `Errata.thm2_lit_beta1_counterexample`, `Errata.thm2_lit_beta2_counterexample`.
- `Errata.alpha3_repaired`, `Errata.beta3_repaired`, `Errata.beta3_literal`, `Errata.WorldThm3`,
  `Errata.frameThm3_literal`, `Errata.frameThm3_transNoLoop`, `Errata.frameThm3_withLoopLiteralW`,
  `Errata.frameThm3_repaired`, `Errata.thm3_lit_not_isVarFree`,
  `Errata.thm3_lit_emptyVal_counterexample`, `Errata.thm3_lit_not_validOnFrame_axFour`,
  `Errata.thm3_lit_not_validOnFrame_logicWGrz`, `Errata.thm3_transNoLoop_counterexample`,
  `Errata.thm3_withLoopLiteralW_counterexample`, `Errata.thm3_repaired_iff_pos`,
  `Errata.thm3_repaired_k0_counterexample`.

## Source correspondence

- `main-3-eng-ds-3-arXiv.tex` (`arXiv:2507.09136`):
  - Theorem 1 proof, lines 182–195 (`k ⊨ p ↔ Even(k) ∧ v(p_k) = 1` on line 186 vs. line 192):
    `Errata.frameThm1`, `Errata.valThm1_lit`, `Errata.thm1_lit_counterexample`,
    `Errata.thm1_lit_counterexample_ext`.
  - Theorem 2 proof, lines 204–251 (`δ'_{n+1} = ◇ δ_n` on line 208; `F' = (ω ∪ {ω}, >)` and line
    242 valuation; line 248): `Errata.delta2_literal`, `Errata.beta2_literal`,
    `Errata.thm2_lit_not_usesVarsLt_one`, `Errata.thm2_lit_beta1_counterexample`,
    `Errata.thm2_lit_beta2_counterexample`.
  - Theorem 3 proof, lines 259–304 (line 263 `β''_n = ◇(p ∧ α'_n)`; lines 291–295 literal frame
    `F''` lacking transitivity, `(w*, w*)`, and excluding `w^k_0` from `{(w, x) | x ≠ w}`; line
    298 `∀ k ∈ ℕ`): `Errata.beta3_literal`, `Errata.WorldThm3`, `Errata.frameThm3_literal`,
    `Errata.frameThm3_transNoLoop`, `Errata.frameThm3_withLoopLiteralW`,
    `Errata.frameThm3_repaired`, and the corresponding counterexample theorems.

## Formalization Notes

Each discrepancy listed above is witnessed by a compiling counterexample on a Kripke frame
validating the target logic (`logicGrz3`, `logicGL3`, or `logicWGrz`) required by the proof, except
where the literal frame itself violates transitivity (`axFour`). Under the literal formula
`δ'_1 = ◇ δ_0 = ◇ □ q` on `(ω ∪ {ω}, >)` with empty valuation on `q`, `0 ⊨ □ q` holds vacuously, so
`ω ⊨ β'_1` still holds for `v ≡ 1` while failing at `k = 1` for `v(1) = 0, v(2) = 1` and failing
at every `k ≥ 2` for `v ≡ 1`.
-/

@[expose] public section

namespace Papers.arxiv_2507_09136

namespace Errata

/-! ### Private Kripke-Semantics and Soundness Helpers -/

private theorem satisfies_nbhdImp {W : Type*} {R : SetRel W W} {V : ℕ → Set W} {w : W}
    {φ ψ : ModalFormula ℕ} :
    (φ.nbhdImp ψ).Satisfies R V w ↔ (φ.Satisfies R V w → ψ.Satisfies R V w) := by
  rw [ModalFormula.nbhdImp_def, ModalFormula.satisfies_or, ModalFormula.satisfies_neg,
    imp_iff_not_or]

private theorem satisfies_boxPlus {W : Type*} {R : SetRel W W} {V : ℕ → Set W} {w : W}
    {φ : ModalFormula ℕ} :
    (boxPlus φ).Satisfies R V w ↔ φ.Satisfies R V w ∧ φ.box.Satisfies R V w := by
  rw [boxPlus_def, ModalFormula.satisfies_and]

private theorem validOnFrame_of_mem_normalOfAxioms {W : Type*} {A : Set (ModalFormula ℕ)}
    (R : SetRel W W) (hA : ∀ ψ ∈ A, ψ.ValidOnFrame R) {φ : ModalFormula ℕ}
    (hφ : φ ∈ normalOfAxioms A) : φ.ValidOnFrame R := by
  rw [mem_normalOfAxioms_iff] at hφ
  induction hφ with
  | ax h => exact hA _ h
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

private theorem validOnFrame_axFour_iff_isTrans {W : Type*} (R : SetRel W W) :
    (ModalLogic.axFour 0).ValidOnFrame R ↔ R.IsTrans := by
  change ((ModalFormula.var 0).box.imp (ModalFormula.var 0).box.box).ValidOnFrame R ↔ R.IsTrans
  exact (SetRel.isTrans_iff_validOnFrame_axiomFour_var (K := ℕ) (R := R) 0).symm

/-! ### Part 1: Two-Variable Parity Valuation Discrepancy -/

/-- Recursive marker formulas $\delta_n$ using variables $p = x_0$ and $q = x_1$:
$\delta_0 = \Box q$ and $\delta_{n+1} = q \land \Diamond(\neg q \land \Diamond \delta_n)$. -/
def delta1 : ℕ → ModalFormula ℕ
  | 0 => (ModalFormula.var 1).box
  | n + 1 => (ModalFormula.var 1).and ((ModalFormula.var 1).neg.and (delta1 n).dia).dia

/-- Base equation for `delta1`. -/
@[simp, grind =] theorem delta1_zero : delta1 0 = (ModalFormula.var 1).box := rfl

/-- Step equation for `delta1`. -/
@[simp, grind =] theorem delta1_succ (n : ℕ) :
    delta1 (n + 1) =
      (ModalFormula.var 1).and ((ModalFormula.var 1).neg.and (delta1 n).dia).dia := rfl

/-- Definitional expansion of `delta1`. -/
lemma delta1_def (n : ℕ) :
    delta1 n = match n with
      | 0 => (ModalFormula.var 1).box
      | m + 1 => (ModalFormula.var 1).and ((ModalFormula.var 1).neg.and (delta1 m).dia).dia := by
  cases n <;> rfl

/-- Difference formula $\alpha_n := \delta_n \land \neg \delta_{n+1}$. -/
def alpha1 (n : ℕ) : ModalFormula ℕ := (delta1 n).and (delta1 (n + 1)).neg

/-- Definitional expansion of `alpha1`. -/
lemma alpha1_def (n : ℕ) : alpha1 n = (delta1 n).and (delta1 (n + 1)).neg := rfl

/-- Literal witnessing formula $\beta_n := \Diamond(p \land \alpha_n)$. -/
def beta1_lit (n : ℕ) : ModalFormula ℕ := ((ModalFormula.var 0).and (alpha1 n)).dia

/-- Definitional expansion of `beta1_lit`. -/
lemma beta1_lit_def (n : ℕ) :
    beta1_lit n = ((ModalFormula.var 0).and (alpha1 n)).dia := rfl

/-- The $1 + \omega^*$ Kripke frame $\langle \omega \cup \{\omega\}, \ge \rangle$ represented on
`ℕ ⊕ Unit` with root `Sum.inr ()` accessing all worlds and `Sum.inl m` accessing `Sum.inl n`
for `n ≤ m`. -/
def frameThm1 : SetRel (ℕ ⊕ Unit) (ℕ ⊕ Unit) :=
  {p | match p.1, p.2 with
    | .inl m, .inl n => n ≤ m
    | .inr (), _ => True
    | .inl _, .inr () => False}

/-- Definitional expansion of `frameThm1`. -/
lemma frameThm1_def :
    frameThm1 = {p : (ℕ ⊕ Unit) × (ℕ ⊕ Unit) | match p.1, p.2 with
      | .inl m, .inl n => n ≤ m
      | .inr (), _ => True
      | .inl _, .inr () => False} := rfl

/-- Accessibility between finite worlds in `frameThm1` is `n ≤ m`. -/
@[simp, grind =] theorem mem_frameThm1_inl_inl {m n : ℕ} :
    (Sum.inl m, Sum.inl n) ∈ frameThm1 ↔ n ≤ m := Iff.rfl

/-- The root `Sum.inr ()` accesses every world in `frameThm1`. -/
@[simp] theorem mem_frameThm1_inr {x : ℕ ⊕ Unit} : (Sum.inr (), x) ∈ frameThm1 := trivial

/-- No finite world `Sum.inl m` accesses `Sum.inr ()` in `frameThm1`. -/
@[simp] theorem not_mem_frameThm1_inl_inr {m : ℕ} : (Sum.inl m, Sum.inr ()) ∉ frameThm1 := id

/-- `frameThm1` is reflexive. -/
theorem isRefl_frameThm1 : frameThm1.IsRefl :=
  ⟨fun x ↦ match x with | .inl m => Nat.le_refl m | .inr _ => mem_frameThm1_inr⟩

/-- `frameThm1` is transitive. -/
theorem isTrans_frameThm1 : frameThm1.IsTrans := by
  refine ⟨fun x y z hxy hyz ↦ ?_⟩
  cases x with
  | inr _ => exact mem_frameThm1_inr
  | inl m => cases y with
    | inr _ => exact False.elim (not_mem_frameThm1_inl_inr hxy)
    | inl n => cases z with
      | inr _ => exact False.elim (not_mem_frameThm1_inl_inr hyz)
      | inl k => exact Nat.le_trans (mem_frameThm1_inl_inl.mp hyz) (mem_frameThm1_inl_inl.mp hxy)

/-- Every pair of worlds in `frameThm1` is comparable. -/
theorem total_frameThm1 (x y : ℕ ⊕ Unit) : (x, y) ∈ frameThm1 ∨ (y, x) ∈ frameThm1 := by
  cases x with
  | inr _ => exact Or.inl mem_frameThm1_inr
  | inl m => cases y with
    | inr _ => exact Or.inr mem_frameThm1_inr
    | inl n => exact le_total n m

private theorem satisfies_axGrz_body_inl {V : ℕ → Set (ℕ ⊕ Unit)} {m : ℕ} :
    ((((ModalFormula.var 0).nbhdImp (ModalFormula.var 0).box).box.nbhdImp
      (.var 0)).box).Satisfies frameThm1 V (.inl m) →
      (ModalFormula.var 0).Satisfies frameThm1 V (.inl m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hbox; by_contra hnp
    have hm_imp := ModalFormula.satisfies_box.mp hbox (.inl m) (isRefl_frameThm1.refl _)
    have hnb : ¬ ((ModalFormula.var 0).nbhdImp (ModalFormula.var 0).box).box.Satisfies
        frameThm1 V (.inl m) := fun h ↦ hnp (satisfies_nbhdImp.mp hm_imp h)
    rw [ModalFormula.satisfies_box] at hnb; push Not at hnb
    rcases hnb with ⟨u₁, hmu₁, hnu₁⟩
    have hu₁p : (ModalFormula.var 0).Satisfies frameThm1 V u₁ := by
      by_contra h; exact hnu₁ (satisfies_nbhdImp.mpr fun hp ↦ False.elim (h hp))
    have hu₁nb : ¬ (ModalFormula.var 0).box.Satisfies frameThm1 V u₁ :=
      fun hb ↦ hnu₁ (satisfies_nbhdImp.mpr fun _ ↦ hb)
    cases u₁ with
    | inr _ => exact False.elim (not_mem_frameThm1_inl_inr hmu₁)
    | inl m₁ =>
      have hm₁_lt : m₁ < m := by
        rcases eq_or_lt_of_le (mem_frameThm1_inl_inl.mp hmu₁) with rfl | hlt
        · exact False.elim (hnp hu₁p)
        · exact hlt
      rw [ModalFormula.satisfies_box] at hu₁nb; push Not at hu₁nb
      rcases hu₁nb with ⟨u₂, hu₁u₂, hnu₂p⟩
      cases u₂ with
      | inr _ => exact False.elim (not_mem_frameThm1_inl_inr hu₁u₂)
      | inl m₂ =>
        have hmu₂ := isTrans_frameThm1.trans (.inl m) (.inl m₁) (.inl m₂) hmu₁ hu₁u₂
        have hu₂box : ((((ModalFormula.var 0).nbhdImp (ModalFormula.var 0).box).box.nbhdImp
            (.var 0)).box).Satisfies frameThm1 V (.inl m₂) := by
          rw [ModalFormula.satisfies_box]; intro z hz
          exact ModalFormula.satisfies_box.mp hbox z
            (isTrans_frameThm1.trans (.inl m) (.inl m₂) z hmu₂ hz)
        exact hnu₂p (ih m₂ (Nat.lt_of_le_of_lt (mem_frameThm1_inl_inl.mp hu₁u₂) hm₁_lt) hu₂box)

/-- `axGrz` is valid on `frameThm1`. -/
theorem validOnFrame_axGrz_frameThm1 : axGrz.ValidOnFrame frameThm1 := by
  intro V w; rw [axGrz_def, satisfies_nbhdImp]; intro hbox
  cases w with
  | inl m => exact satisfies_axGrz_body_inl hbox
  | inr _ =>
    by_contra hnp
    have htop_imp := ModalFormula.satisfies_box.mp hbox (.inr ()) (isRefl_frameThm1.refl _)
    have hnb : ¬ ((ModalFormula.var 0).nbhdImp (ModalFormula.var 0).box).box.Satisfies
        frameThm1 V (.inr ()) := fun h ↦ hnp (satisfies_nbhdImp.mp htop_imp h)
    rw [ModalFormula.satisfies_box] at hnb; push Not at hnb
    rcases hnb with ⟨u₁, _, hnu₁⟩
    have hu₁p : (ModalFormula.var 0).Satisfies frameThm1 V u₁ := by
      by_contra h; exact hnu₁ (satisfies_nbhdImp.mpr fun hp ↦ False.elim (h hp))
    have hu₁nb : ¬ (ModalFormula.var 0).box.Satisfies frameThm1 V u₁ :=
      fun hb ↦ hnu₁ (satisfies_nbhdImp.mpr fun _ ↦ hb)
    cases u₁ with
    | inr _ => exact hnp hu₁p
    | inl m₁ =>
      rw [ModalFormula.satisfies_box] at hu₁nb; push Not at hu₁nb
      rcases hu₁nb with ⟨u₂, hu₁u₂, hnu₂p⟩
      cases u₂ with
      | inr _ => exact False.elim (not_mem_frameThm1_inl_inr hu₁u₂)
      | inl m₂ =>
        have hu₂box : ((((ModalFormula.var 0).nbhdImp (ModalFormula.var 0).box).box.nbhdImp
            (.var 0)).box).Satisfies frameThm1 V (.inl m₂) := by
          rw [ModalFormula.satisfies_box]; intro z _
          exact ModalFormula.satisfies_box.mp hbox z mem_frameThm1_inr
        exact hnu₂p (satisfies_axGrz_body_inl hu₂box)

/-- Linearity axiom `axThree` is valid on `frameThm1`. -/
theorem validOnFrame_axThree_frameThm1 : axThree.ValidOnFrame frameThm1 := by
  intro V w; rw [axThree_def, ModalFormula.satisfies_or]; by_contra hnot; push Not at hnot
  rcases hnot with ⟨h1, h2⟩; rw [ModalFormula.satisfies_box] at h1 h2; push Not at h1 h2
  rcases h1 with ⟨u₁, _, hu₁⟩; rcases h2 with ⟨u₂, _, hu₂⟩
  have hbp1 : (boxPlus (.var 0)).Satisfies frameThm1 V u₁ := by
    by_contra h; exact hu₁ (satisfies_nbhdImp.mpr fun hp ↦ False.elim (h hp))
  have hnq1 : ¬ (ModalFormula.var 1).Satisfies frameThm1 V u₁ :=
    fun hq ↦ hu₁ (satisfies_nbhdImp.mpr fun _ ↦ hq)
  have hbp2 : (boxPlus (.var 1)).Satisfies frameThm1 V u₂ := by
    by_contra h; exact hu₂ (satisfies_nbhdImp.mpr fun hq ↦ False.elim (h hq))
  have hnp2 : ¬ (ModalFormula.var 0).Satisfies frameThm1 V u₂ :=
    fun hp ↦ hu₂ (satisfies_nbhdImp.mpr fun _ ↦ hp)
  rcases total_frameThm1 u₁ u₂ with h12 | h21
  · exact hnp2 (ModalFormula.satisfies_box.mp (satisfies_boxPlus.mp hbp1).2 u₂ h12)
  · exact hnq1 (ModalFormula.satisfies_box.mp (satisfies_boxPlus.mp hbp2).2 u₁ h21)

/-- `frameThm1` validates every formula of `logicGrz3`. -/
theorem validOnFrame_logicGrz3_frameThm1 {φ : ModalFormula ℕ} (hφ : φ ∈ logicGrz3) :
    φ.ValidOnFrame frameThm1 := by
  rw [logicGrz3_def] at hφ
  refine validOnFrame_of_mem_normalOfAxioms frameThm1 ?_ hφ
  rintro _ (rfl | rfl); exacts [validOnFrame_axGrz_frameThm1, validOnFrame_axThree_frameThm1]

/-- The literal parity valuation on `ℕ ⊕ Unit`: at finite worlds `k`, `q = var 1` holds iff
`Even k` and `p = var 0` holds iff `Even k ∧ v k = true`. -/
def valThm1_lit (v : ℕ → Bool) : ℕ → Set (ℕ ⊕ Unit)
  | 0 => {x | ∃ k : ℕ, x = .inl k ∧ Even k ∧ v k = true}
  | 1 => {x | ∃ k : ℕ, x = .inl k ∧ Even k}
  | _ => ∅

/-- Definitional match expansion of `valThm1_lit`. -/
lemma valThm1_lit_def (v : ℕ → Bool) (i : ℕ) :
    valThm1_lit v i = match i with
      | 0 => {x | ∃ k : ℕ, x = .inl k ∧ Even k ∧ v k = true}
      | 1 => {x | ∃ k : ℕ, x = .inl k ∧ Even k}
      | _ => ∅ := by
  match i with | 0 | 1 | _ + 2 => rfl

/-- Membership characterization for `valThm1_lit v 0` at finite worlds. -/
@[simp, grind =] theorem mem_valThm1_lit_zero_inl {v : ℕ → Bool} {k : ℕ} :
    Sum.inl k ∈ valThm1_lit v 0 ↔ Even k ∧ v k = true := by
  rw [valThm1_lit_def]
  simp only [Set.mem_ofPred_eq, Sum.inl.injEq, exists_eq_left']

/-- Membership characterization for `valThm1_lit v 1` at finite worlds. -/
@[simp, grind =] theorem mem_valThm1_lit_one_inl {v : ℕ → Bool} {k : ℕ} :
    Sum.inl k ∈ valThm1_lit v 1 ↔ Even k := by
  rw [valThm1_lit_def]
  simp only [Set.mem_ofPred_eq, Sum.inl.injEq, exists_eq_left']

private theorem alpha1_one_at_inl_two {V : ℕ → Set (ℕ ⊕ Unit)}
    (hq : ∀ k : ℕ, Sum.inl k ∈ V 1 ↔ Even k) :
    (alpha1 1).Satisfies frameThm1 V (.inl 2) := by
  have hd0 : (delta1 0).Satisfies frameThm1 V (.inl 0) := by
    rw [delta1_zero, ModalFormula.satisfies_box]
    intro y hy
    cases y with
    | inr _ => exact False.elim (not_mem_frameThm1_inl_inr hy)
    | inl k =>
      have hk0 : k = 0 := Nat.le_zero.mp (mem_frameThm1_inl_inl.mp hy)
      rw [hk0, ModalFormula.satisfies_var, hq]
      exact ⟨0, rfl⟩
  have hd1 : (delta1 1).Satisfies frameThm1 V (.inl 2) := by
    rw [delta1_succ, ModalFormula.satisfies_and, ModalFormula.satisfies_var, hq]
    refine ⟨⟨1, rfl⟩, ?_⟩
    rw [ModalFormula.satisfies_dia]
    refine ⟨.inl 1, mem_frameThm1_inl_inl.mpr (by omega), ?_⟩
    rw [ModalFormula.satisfies_and, ModalFormula.satisfies_neg, ModalFormula.satisfies_var, hq]
    refine ⟨by rw [Nat.even_iff]; decide, ?_⟩
    rw [ModalFormula.satisfies_dia]
    exact ⟨.inl 0, mem_frameThm1_inl_inl.mpr (by omega), hd0⟩
  have hnd2 : ¬ (delta1 2).Satisfies frameThm1 V (.inl 2) := by
    intro h2
    rw [delta1_succ, ModalFormula.satisfies_and, ModalFormula.satisfies_dia] at h2
    rcases h2.2 with ⟨y₁, hy₁, hyn⟩
    rw [ModalFormula.satisfies_and, ModalFormula.satisfies_neg, ModalFormula.satisfies_var,
      ModalFormula.satisfies_dia] at hyn
    cases y₁ with
    | inr _ => exact not_mem_frameThm1_inl_inr hy₁
    | inl k₁ =>
      have hk₁_le : k₁ ≤ 2 := mem_frameThm1_inl_inl.mp hy₁
      have hk₁_odd : ¬ Even k₁ := fun he ↦ hyn.1 ((hq k₁).mpr he)
      have hk₁_eq : k₁ = 1 := by rw [Nat.even_iff] at hk₁_odd; omega
      rcases hyn.2 with ⟨y₂, hy₂, hy₂_d1⟩
      cases y₂ with
      | inr _ => exact not_mem_frameThm1_inl_inr (hk₁_eq ▸ hy₂)
      | inl k₂ =>
        have hk₂_le : k₂ ≤ 1 := mem_frameThm1_inl_inl.mp (hk₁_eq ▸ hy₂)
        rw [delta1_succ, ModalFormula.satisfies_and, ModalFormula.satisfies_var, hq,
          ModalFormula.satisfies_dia] at hy₂_d1
        have hk₂_eq : k₂ = 0 := by have he := Nat.even_iff.mp hy₂_d1.1; omega
        rcases hy₂_d1.2 with ⟨y₃, hy₃, hy₃_and⟩
        rw [ModalFormula.satisfies_and, ModalFormula.satisfies_neg,
          ModalFormula.satisfies_var] at hy₃_and
        cases y₃ with
        | inr _ => exact not_mem_frameThm1_inl_inr (hk₂_eq ▸ hy₃)
        | inl k₃ =>
          have hk₃_eq : k₃ = 0 := Nat.le_zero.mp (mem_frameThm1_inl_inl.mp (hk₂_eq ▸ hy₃))
          rw [hk₃_eq] at hy₃_and
          exact hy₃_and.1 ((hq 0).mpr ⟨0, rfl⟩)
  rw [alpha1_def, ModalFormula.satisfies_and, ModalFormula.satisfies_neg]
  exact ⟨hd1, hnd2⟩

/-- Counterexample for any valuation extending the literal parity definition on `ω`: taking
`v 1 = false` and `v 2 = true` still makes `beta1_lit 1` true at the root `Sum.inr ()`. -/
theorem thm1_lit_counterexample_ext (V : ℕ → Set (ℕ ⊕ Unit))
    (hq : ∀ k : ℕ, Sum.inl k ∈ V 1 ↔ Even k)
    (hp : ∀ k : ℕ, Sum.inl k ∈ V 0 ↔ Even k ∧ decide (k = 2) = true) :
    (beta1_lit 1).Satisfies frameThm1 V (.inr ()) ∧
      ¬ ((beta1_lit 1).Satisfies frameThm1 V (.inr ()) ↔ decide (1 = 2) = true) := by
  have hsat : (beta1_lit 1).Satisfies frameThm1 V (.inr ()) := by
    rw [beta1_lit_def, ModalFormula.satisfies_dia]
    refine ⟨.inl 2, mem_frameThm1_inr, ?_⟩
    rw [ModalFormula.satisfies_and, ModalFormula.satisfies_var, hp 2]
    exact ⟨⟨⟨1, rfl⟩, rfl⟩, alpha1_one_at_inl_two hq⟩
  refine ⟨hsat, fun hiff ↦ ?_⟩
  have h1 : decide (1 = 2) = true := hiff.mp hsat
  simp at h1

/-- Under the literal valuation `valThm1_lit`, choosing `v := fun k ↦ decide (k = 2)` satisfies
`v 1 = false` while `Sum.inr () ⊨ beta1_lit 1` holds on `frameThm1`. -/
theorem thm1_lit_counterexample :
    let v : ℕ → Bool := fun k ↦ decide (k = 2)
    v 1 = false ∧ (beta1_lit 1).Satisfies frameThm1 (valThm1_lit v) (.inr ()) ∧
      ¬ ((beta1_lit 1).Satisfies frameThm1 (valThm1_lit v) (.inr ()) ↔ v 1 = true) := by
  let v : ℕ → Bool := fun k ↦ decide (k = 2)
  have h := thm1_lit_counterexample_ext (valThm1_lit v)
    (fun _ ↦ mem_valThm1_lit_one_inl) (fun _ ↦ mem_valThm1_lit_zero_inl)
  exact ⟨rfl, h.1, h.2⟩

/-! ### Part 2: One-Variable Reduction Formula Discrepancy -/

/-- Literal recursion $\delta'_0 = \Box \bot$ and $\delta'_{n+1} = \Diamond \delta_n$ (referencing
the two-variable `delta1 n`). -/
def delta2_literal : ℕ → ModalFormula ℕ
  | 0 => ModalFormula.bot.box
  | n + 1 => (delta1 n).dia

/-- Base equation for `delta2_literal`. -/
@[simp, grind =] theorem delta2_literal_zero : delta2_literal 0 = ModalFormula.bot.box := rfl

/-- Step equation for `delta2_literal`. -/
@[simp, grind =] theorem delta2_literal_succ (n : ℕ) :
    delta2_literal (n + 1) = (delta1 n).dia := rfl

/-- Definitional expansion of `delta2_literal`. -/
lemma delta2_literal_def (n : ℕ) :
    delta2_literal n = match n with | 0 => ModalFormula.bot.box | m + 1 => (delta1 m).dia := by
  cases n <;> rfl

/-- Literal difference formula $\alpha'_n := \delta'_n \land \neg \delta'_{n+1}$. -/
def alpha2_literal (n : ℕ) : ModalFormula ℕ :=
  (delta2_literal n).and (delta2_literal (n + 1)).neg

/-- Definitional expansion of `alpha2_literal`. -/
lemma alpha2_literal_def (n : ℕ) :
    alpha2_literal n = (delta2_literal n).and (delta2_literal (n + 1)).neg := rfl

/-- Literal one-variable witness formula $\beta'_n := \Diamond(p \land \alpha'_n)$. -/
def beta2_literal (n : ℕ) : ModalFormula ℕ := ((ModalFormula.var 0).and (alpha2_literal n)).dia

/-- Definitional expansion of `beta2_literal`. -/
lemma beta2_literal_def (n : ℕ) :
    beta2_literal n = ((ModalFormula.var 0).and (alpha2_literal n)).dia := rfl

/-- Repaired recursion $\delta'_0 = \Box \bot$ and $\delta'_{n+1} = \Diamond \delta'_n$. -/
def delta2_repaired : ℕ → ModalFormula ℕ
  | 0 => ModalFormula.bot.box
  | n + 1 => (delta2_repaired n).dia

/-- Base equation for `delta2_repaired`. -/
@[simp, grind =] theorem delta2_repaired_zero : delta2_repaired 0 = ModalFormula.bot.box := rfl

/-- Step equation for `delta2_repaired`. -/
@[simp, grind =] theorem delta2_repaired_succ (n : ℕ) :
    delta2_repaired (n + 1) = (delta2_repaired n).dia := rfl

/-- Definitional expansion of `delta2_repaired`. -/
lemma delta2_repaired_def (n : ℕ) :
    delta2_repaired n =
      match n with | 0 => ModalFormula.bot.box | m + 1 => (delta2_repaired m).dia := by
  cases n <;> rfl

/-- Repaired difference formula $\alpha'_n := \delta'_n \land \neg \delta'_{n+1}$. -/
def alpha2_repaired (n : ℕ) : ModalFormula ℕ :=
  (delta2_repaired n).and (delta2_repaired (n + 1)).neg

/-- Definitional expansion of `alpha2_repaired`. -/
lemma alpha2_repaired_def (n : ℕ) :
    alpha2_repaired n = (delta2_repaired n).and (delta2_repaired (n + 1)).neg := rfl

/-- Every `delta1 n` contains `var 1`, violating `usesVarsLt 1`. -/
theorem not_usesVarsLt_one_delta1 (n : ℕ) : ¬ usesVarsLt 1 (delta1 n) := by
  cases n with
  | zero => rw [delta1_zero, usesVarsLt_box, usesVarsLt_var]; omega
  | succ m => rw [delta1_succ, usesVarsLt_and, usesVarsLt_var]; rintro ⟨h, _⟩; omega

/-- Every literal `beta2_literal n` fails the one-variable bound `usesVarsLt 1`. -/
theorem thm2_lit_not_usesVarsLt_one (n : ℕ) : ¬ usesVarsLt 1 (beta2_literal n) := by
  rw [beta2_literal_def, alpha2_literal_def, usesVarsLt_dia, usesVarsLt_and, usesVarsLt_and,
    usesVarsLt_neg, delta2_literal_succ, usesVarsLt_dia]
  rintro ⟨_, _, h⟩
  exact not_usesVarsLt_one_delta1 n h

/-- The $1 + \omega^*$ Kripke frame $\langle \omega \cup \{\omega\}, > \rangle$ with the strict
converse order on `ℕ ⊕ Unit`. -/
def frameThm2 : SetRel (ℕ ⊕ Unit) (ℕ ⊕ Unit) :=
  {p | match p.1, p.2 with
    | .inl m, .inl n => n < m
    | .inr (), .inl _ => True
    | _, .inr () => False}

/-- Definitional expansion of `frameThm2`. -/
lemma frameThm2_def :
    frameThm2 = {p : (ℕ ⊕ Unit) × (ℕ ⊕ Unit) | match p.1, p.2 with
      | .inl m, .inl n => n < m
      | .inr (), .inl _ => True
      | _, .inr () => False} := rfl

/-- Accessibility between finite worlds in `frameThm2` is `n < m`. -/
@[simp, grind =] theorem mem_frameThm2_inl_inl {m n : ℕ} :
    (Sum.inl m, Sum.inl n) ∈ frameThm2 ↔ n < m := Iff.rfl

/-- The root `Sum.inr ()` accesses every finite world `Sum.inl n` in `frameThm2`. -/
@[simp] theorem mem_frameThm2_inr_inl {n : ℕ} : (Sum.inr (), Sum.inl n) ∈ frameThm2 := trivial

/-- No world accesses `Sum.inr ()` in `frameThm2`. -/
@[simp] theorem not_mem_frameThm2_inr_right {x : ℕ ⊕ Unit} :
    (x, Sum.inr ()) ∉ frameThm2 := by cases x <;> exact id

/-- `frameThm2` is transitive. -/
theorem isTrans_frameThm2 : frameThm2.IsTrans := by
  refine ⟨fun x y z hxy hyz ↦ ?_⟩
  cases z with
  | inr _ => exact False.elim (not_mem_frameThm2_inr_right hyz)
  | inl k =>
    cases x with
    | inr _ => exact mem_frameThm2_inr_inl
    | inl m =>
      cases y with
      | inr _ => exact False.elim (not_mem_frameThm2_inr_right hxy)
      | inl n => exact Nat.lt_trans (mem_frameThm2_inl_inl.mp hyz) (mem_frameThm2_inl_inl.mp hxy)

private theorem satisfies_axLob_inl {V : ℕ → Set (ℕ ⊕ Unit)} {m : ℕ} :
    ((ModalFormula.var 0).box.nbhdImp (.var 0)).box.Satisfies frameThm2 V (.inl m) →
      (ModalFormula.var 0).box.Satisfies frameThm2 V (.inl m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hbox
    rw [ModalFormula.satisfies_box]
    intro y hy
    cases y with
    | inr _ => exact False.elim (not_mem_frameThm2_inr_right hy)
    | inl k =>
      have hk_box : ((ModalFormula.var 0).box.nbhdImp (.var 0)).box.Satisfies
          frameThm2 V (.inl k) := by
        rw [ModalFormula.satisfies_box]
        intro z hz
        exact ModalFormula.satisfies_box.mp hbox z
          (isTrans_frameThm2.trans (.inl m) (.inl k) z hy hz)
      exact satisfies_nbhdImp.mp (ModalFormula.satisfies_box.mp hbox (.inl k) hy)
        (ih k (mem_frameThm2_inl_inl.mp hy) hk_box)

/-- Löb's axiom `axLob` is valid on `frameThm2`. -/
theorem validOnFrame_axLob_frameThm2 : axLob.ValidOnFrame frameThm2 := by
  intro V w
  rw [axLob_def, satisfies_nbhdImp]
  intro hbox
  cases w with
  | inl m => exact satisfies_axLob_inl hbox
  | inr _ =>
    rw [ModalFormula.satisfies_box]
    intro y hy
    cases y with
    | inr _ => exact False.elim (not_mem_frameThm2_inr_right hy)
    | inl m =>
      have hm_box : ((ModalFormula.var 0).box.nbhdImp (.var 0)).box.Satisfies
          frameThm2 V (.inl m) := by
        rw [ModalFormula.satisfies_box]
        intro z hz
        exact ModalFormula.satisfies_box.mp hbox z
          (isTrans_frameThm2.trans (.inr ()) (.inl m) z hy hz)
      exact satisfies_nbhdImp.mp (ModalFormula.satisfies_box.mp hbox (.inl m) hy)
        (satisfies_axLob_inl hm_box)

/-- Linearity axiom `axThree` is valid on `frameThm2`. -/
theorem validOnFrame_axThree_frameThm2 : axThree.ValidOnFrame frameThm2 := by
  intro V w
  rw [axThree_def, ModalFormula.satisfies_or]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2⟩
  rw [ModalFormula.satisfies_box] at h1 h2
  push Not at h1 h2
  rcases h1 with ⟨u₁, hwu₁, hu₁⟩
  rcases h2 with ⟨u₂, hwu₂, hu₂⟩
  have hbp1 : (boxPlus (.var 0)).Satisfies frameThm2 V u₁ := by
    by_contra h; exact hu₁ (satisfies_nbhdImp.mpr fun hp ↦ False.elim (h hp))
  have hnq1 : ¬ (ModalFormula.var 1).Satisfies frameThm2 V u₁ :=
    fun hq ↦ hu₁ (satisfies_nbhdImp.mpr fun _ ↦ hq)
  have hbp2 : (boxPlus (.var 1)).Satisfies frameThm2 V u₂ := by
    by_contra h; exact hu₂ (satisfies_nbhdImp.mpr fun hq ↦ False.elim (h hq))
  have hnp2 : ¬ (ModalFormula.var 0).Satisfies frameThm2 V u₂ :=
    fun hp ↦ hu₂ (satisfies_nbhdImp.mpr fun _ ↦ hp)
  cases u₁ with
  | inr _ => exact not_mem_frameThm2_inr_right hwu₁
  | inl m₁ =>
    cases u₂ with
    | inr _ => exact not_mem_frameThm2_inr_right hwu₂
    | inl m₂ =>
      rcases lt_trichotomy m₂ m₁ with hlt | rfl | hgt
      · exact hnp2 (ModalFormula.satisfies_box.mp (satisfies_boxPlus.mp hbp1).2 (.inl m₂)
          (mem_frameThm2_inl_inl.mpr hlt))
      · exact hnp2 (satisfies_boxPlus.mp hbp1).1
      · exact hnq1 (ModalFormula.satisfies_box.mp (satisfies_boxPlus.mp hbp2).2 (.inl m₁)
          (mem_frameThm2_inl_inl.mpr hgt))

/-- `frameThm2` validates every formula of `logicGL3`. -/
theorem validOnFrame_logicGL3_frameThm2 {φ : ModalFormula ℕ} (hφ : φ ∈ logicGL3) :
    φ.ValidOnFrame frameThm2 := by
  rw [logicGL3_def] at hφ
  refine validOnFrame_of_mem_normalOfAxioms frameThm2 ?_ hφ
  rintro _ (rfl | rfl)
  · exact validOnFrame_axLob_frameThm2
  · exact validOnFrame_axThree_frameThm2

/-- Valuation matching the one-variable proof on `p = var 0` (`k ⊨ p ↔ v k = true`) and empty on
all other variables (including `q = var 1`). -/
def valThm2 (v : ℕ → Bool) : ℕ → Set (ℕ ⊕ Unit)
  | 0 => {x | ∃ k : ℕ, x = .inl k ∧ v k = true}
  | _ => ∅

/-- Definitional match expansion of `valThm2`. -/
lemma valThm2_def (v : ℕ → Bool) (i : ℕ) :
    valThm2 v i = match i with
      | 0 => {x | ∃ k : ℕ, x = .inl k ∧ v k = true}
      | _ => ∅ := by cases i <;> rfl

/-- Membership characterization for `valThm2 v 0` at finite worlds. -/
@[simp, grind =] theorem mem_valThm2_zero_inl {v : ℕ → Bool} {k : ℕ} :
    Sum.inl k ∈ valThm2 v 0 ↔ v k = true := by
  rw [valThm2_def]
  simp only [Set.mem_ofPred_eq, Sum.inl.injEq, exists_eq_left']

/-- Every non-zero variable has empty valuation under `valThm2 v`. -/
@[simp, grind =] theorem valThm2_succ (v : ℕ → Bool) (i : ℕ) : valThm2 v (i + 1) = ∅ := by
  rw [valThm2_def]; rfl

private theorem not_satisfies_delta1_succ_of_q_empty {W : Type*} {R : SetRel W W}
    {V : ℕ → Set W} (hq : V 1 = ∅) (m : ℕ) (x : W) :
    ¬ (delta1 (m + 1)).Satisfies R V x := by
  rw [delta1_succ, ModalFormula.satisfies_and, ModalFormula.satisfies_var, hq]
  exact fun ⟨hx, _⟩ ↦ hx

/-- On `(frameThm2, valThm2 v)` with `v := fun k ↦ decide (k = 2)`, `Sum.inr () ⊨ beta2_literal 1`
holds even though `v 1 = false` (since `0 ⊨ □q` vacuously, so `2 ⊨ ◇□q = delta2_literal 1` and
`2 ⊭ delta2_literal 2`). -/
theorem thm2_lit_beta1_counterexample :
    let v : ℕ → Bool := fun k ↦ decide (k = 2)
    v 1 = false ∧ (beta2_literal 1).Satisfies frameThm2 (valThm2 v) (.inr ()) ∧
      ¬ ((beta2_literal 1).Satisfies frameThm2 (valThm2 v) (.inr ()) ↔ v 1 = true) := by
  let v : ℕ → Bool := fun k ↦ decide (k = 2)
  have hsat : (beta2_literal 1).Satisfies frameThm2 (valThm2 v) (.inr ()) := by
    rw [beta2_literal_def, ModalFormula.satisfies_dia]
    refine ⟨.inl 2, mem_frameThm2_inr_inl, ?_⟩
    rw [ModalFormula.satisfies_and, ModalFormula.satisfies_var, mem_valThm2_zero_inl,
      alpha2_literal_def, ModalFormula.satisfies_and, ModalFormula.satisfies_neg,
      delta2_literal_succ, delta2_literal_succ, ModalFormula.satisfies_dia,
      ModalFormula.satisfies_dia]
    refine ⟨rfl, ⟨.inl 0, mem_frameThm2_inl_inl.mpr (by omega), ?_⟩, ?_⟩
    · rw [delta1_zero, ModalFormula.satisfies_box]
      intro y hy
      cases y with
      | inl m => exact False.elim (Nat.not_lt_zero m (mem_frameThm2_inl_inl.mp hy))
      | inr _ => exact False.elim (not_mem_frameThm2_inr_right hy)
    · rintro ⟨y, _, hy⟩
      exact not_satisfies_delta1_succ_of_q_empty (valThm2_succ v 0) 0 y hy
  refine ⟨rfl, hsat, fun hiff ↦ ?_⟩
  have h1 : v 1 = true := hiff.mp hsat
  simp [v] at h1

/-- On `(frameThm2, valThm2 (fun _ ↦ true))`, every `beta2_literal (k + 2)` fails at `Sum.inr ()`
even though `(fun _ : ℕ ↦ true) (k + 2) = true`. -/
theorem thm2_lit_beta2_counterexample (k : ℕ) :
    let v : ℕ → Bool := fun _ ↦ true
    v (k + 2) = true ∧ ¬ (beta2_literal (k + 2)).Satisfies frameThm2 (valThm2 v) (.inr ()) ∧
      ¬ ((beta2_literal (k + 2)).Satisfies frameThm2 (valThm2 v) (.inr ()) ↔
        v (k + 2) = true) := by
  let v : ℕ → Bool := fun _ ↦ true
  have hnsat : ¬ (beta2_literal (k + 2)).Satisfies frameThm2 (valThm2 v) (.inr ()) := by
    rw [beta2_literal_def, alpha2_literal_def, delta2_literal_succ, ModalFormula.satisfies_dia]
    rintro ⟨y, _, hy⟩
    rw [ModalFormula.satisfies_and, ModalFormula.satisfies_and, ModalFormula.satisfies_dia] at hy
    rcases hy.2.1 with ⟨z, _, hz⟩
    exact not_satisfies_delta1_succ_of_q_empty (valThm2_succ v 0) k z hz
  exact ⟨rfl, hnsat, fun hiff ↦ hnsat (hiff.mpr rfl)⟩

/-! ### Part 3: Variable-Free Reduction Formula, Frame, and Index Counterexamples -/

/-- Repaired variable-free conjunction
$\alpha''_n := \Diamond \Box^+ \Diamond \top \land \alpha'_n$. -/
def alpha3_repaired (n : ℕ) : ModalFormula ℕ :=
  (boxPlus (ModalFormula.top : ModalFormula ℕ).dia).dia.and (alpha2_repaired n)

/-- Definitional expansion of `alpha3_repaired`. -/
lemma alpha3_repaired_def (n : ℕ) :
    alpha3_repaired n =
      (boxPlus (ModalFormula.top : ModalFormula ℕ).dia).dia.and (alpha2_repaired n) := rfl

/-- Repaired variable-free witnessing formula $\beta''_n := \Diamond \alpha''_n$. -/
def beta3_repaired (n : ℕ) : ModalFormula ℕ := (alpha3_repaired n).dia

/-- Definitional expansion of `beta3_repaired`. -/
lemma beta3_repaired_def (n : ℕ) : beta3_repaired n = (alpha3_repaired n).dia := rfl

/-- Literal witnessing formula $\beta''_n := \Diamond(p \land \alpha'_n)$ retaining $p$ and
dropping $\Diamond \Box^+ \Diamond \top$. -/
def beta3_literal (n : ℕ) : ModalFormula ℕ := ((ModalFormula.var 0).and (alpha2_repaired n)).dia

/-- Definitional expansion of `beta3_literal`. -/
lemma beta3_literal_def (n : ℕ) :
    beta3_literal n = ((ModalFormula.var 0).and (alpha2_repaired n)).dia := rfl

/-- Every `beta3_literal n` contains `var 0` and therefore is not variable-free. -/
theorem thm3_lit_not_isVarFree (n : ℕ) : ¬ (beta3_literal n).IsVarFree := by
  rw [beta3_literal_def, ModalFormula.isVarFree_dia, ModalFormula.isVarFree_and]
  exact fun ⟨h, _⟩ ↦ ModalFormula.not_isVarFree_var 0 h

/-- World carrier $W = \{w, w^\ast\} \cup \{w^k_m : k \in \mathbb{N}^+,\, 0 \le m \le k\}$ for the
variable-free reduction frame. -/
inductive WorldThm3 : Type
  /-- Root world $w$. -/
  | w : WorldThm3
  /-- Reflexive terminal anchor $w^\ast$. -/
  | wStar : WorldThm3
  /-- Chain world $w^k_m$ with $k \ge 1$ and $0 \le m \le k$. -/
  | node (k m : ℕ) (hk : 0 < k) (hm : m ≤ k) : WorldThm3

/-- Literal accessibility relation on `WorldThm3` without transitive closure, without
$(w^\ast, w^\ast)$, and with all of `W \ {w}` accessible from `w`. -/
def frameThm3_literal (v : ℕ → Bool) : SetRel WorldThm3 WorldThm3 :=
  {p |
    (p.1 = .w ∧ p.2 ≠ .w) ∨
    (∃ (k m : ℕ) (hk : 0 < k) (hm : m ≤ k) (hm1 : m + 1 ≤ k),
      p.1 = .node k m hk hm ∧ p.2 = .node k (m + 1) hk hm1) ∨
    (∃ (k : ℕ) (hk : 0 < k) (hm : 0 ≤ k),
      p.1 = .node k 0 hk hm ∧ p.2 = .wStar) ∨
    (p.1 = .w ∧ ∃ (k : ℕ) (hk : 0 < k) (hm : 0 ≤ k),
      p.2 = .node k 0 hk hm ∧ v k = true)}

/-- Definitional expansion of `frameThm3_literal`. -/
lemma frameThm3_literal_def (v : ℕ → Bool) :
    frameThm3_literal v = {p : WorldThm3 × WorldThm3 |
      (p.1 = .w ∧ p.2 ≠ .w) ∨
      (∃ (k m : ℕ) (hk : 0 < k) (hm : m ≤ k) (hm1 : m + 1 ≤ k),
        p.1 = .node k m hk hm ∧ p.2 = .node k (m + 1) hk hm1) ∨
      (∃ (k : ℕ) (hk : 0 < k) (hm : 0 ≤ k),
        p.1 = .node k 0 hk hm ∧ p.2 = .wStar) ∨
      (p.1 = .w ∧ ∃ (k : ℕ) (hk : 0 < k) (hm : 0 ≤ k),
        p.2 = .node k 0 hk hm ∧ v k = true)} := rfl

/-- Membership characterization for `frameThm3_literal`. -/
@[simp, grind =] theorem mem_frameThm3_literal_iff {v : ℕ → Bool} {a b : WorldThm3} :
    (a, b) ∈ frameThm3_literal v ↔
      (a = .w ∧ b ≠ .w) ∨
      (∃ (k m : ℕ) (hk : 0 < k) (hm : m ≤ k) (hm1 : m + 1 ≤ k),
        a = .node k m hk hm ∧ b = .node k (m + 1) hk hm1) ∨
      (∃ (k : ℕ) (hk : 0 < k) (hm : 0 ≤ k),
        a = .node k 0 hk hm ∧ b = .wStar) ∨
      (a = .w ∧ ∃ (k : ℕ) (hk : 0 < k) (hm : 0 ≤ k),
        b = .node k 0 hk hm ∧ v k = true) := Iff.rfl

/-- Transitivity fails on `frameThm3_literal v` (e.g. along $w^2_0 \to w^2_1 \to w^2_2$). -/
theorem thm3_lit_not_isTrans (v : ℕ → Bool) : ¬ (frameThm3_literal v).IsTrans := by
  intro h
  have hk : 0 < (2 : ℕ) := by omega
  have h01 : (WorldThm3.node 2 0 hk (by omega), WorldThm3.node 2 1 hk (by omega)) ∈
      frameThm3_literal v :=
    mem_frameThm3_literal_iff.mpr (Or.inr (Or.inl ⟨2, 0, hk, by omega, by omega, rfl, rfl⟩))
  have h12 : (WorldThm3.node 2 1 hk (by omega), WorldThm3.node 2 2 hk (by omega)) ∈
      frameThm3_literal v :=
    mem_frameThm3_literal_iff.mpr (Or.inr (Or.inl ⟨2, 1, hk, by omega, by omega, rfl, rfl⟩))
  have h02 := h.trans (.node 2 0 hk (by omega)) (.node 2 1 hk (by omega))
    (.node 2 2 hk (by omega)) h01 h12
  rcases mem_frameThm3_literal_iff.mp h02 with
    ⟨hw, _⟩ | ⟨_, _, _, _, _, h1, h2⟩ | ⟨_, _, _, _, h2⟩ | ⟨hw, _⟩
  · cases hw
  · cases h1; cases h2
  · cases h2
  · cases hw

/-- Axiom $(4)$ is not valid on `frameThm3_literal v`. -/
theorem thm3_lit_not_validOnFrame_axFour (v : ℕ → Bool) :
    ¬ (ModalLogic.axFour 0).ValidOnFrame (frameThm3_literal v) := by
  rw [validOnFrame_axFour_iff_isTrans]
  exact thm3_lit_not_isTrans v

/-- `frameThm3_literal v` does not validate `logicWGrz`. -/
theorem thm3_lit_not_validOnFrame_logicWGrz (v : ℕ → Bool) :
    ¬ ∀ φ ∈ logicWGrz, φ.ValidOnFrame (frameThm3_literal v) :=
  fun h ↦ thm3_lit_not_validOnFrame_axFour v (h (ModalLogic.axFour 0) axFour_mem_logicWGrz)

private def stepRel (loop : Bool) (v : ℕ → Bool) (x y : WorldThm3) : Prop :=
  (x, y) ∈ frameThm3_literal v ∨ (loop = true ∧ x = .wStar ∧ y = .wStar)

private lemma stepRel_false_eq (v : ℕ → Bool) :
    stepRel false v = fun x y ↦ (x, y) ∈ frameThm3_literal v := by
  funext x y; exact propext ⟨fun h ↦ h.elim id (fun ⟨hf, _⟩ ↦ by cases hf), Or.inl⟩

private lemma stepRel_true_eq (v : ℕ → Bool) :
    stepRel true v =
      fun x y ↦ (x, y) ∈ frameThm3_literal v ∨ (x = .wStar ∧ y = .wStar) := by
  funext x y
  exact propext ⟨fun h ↦ h.elim Or.inl fun ⟨_, h⟩ ↦ Or.inr h,
    fun h ↦ h.elim Or.inl fun h2 ↦ Or.inr ⟨rfl, h2⟩⟩

private theorem not_stepRel_to_w {loop : Bool} {v : ℕ → Bool} {x : WorldThm3} :
    ¬ stepRel loop v x .w := by
  rintro (h | ⟨_, _, hw⟩)
  · rcases mem_frameThm3_literal_iff.mp h with
      ⟨_, hne⟩ | ⟨_, _, _, _, _, _, h2⟩ | ⟨_, _, _, _, h2⟩ | ⟨_, _, _, _, h2, _⟩
    · exact hne rfl
    · cases h2
    · cases h2
    · cases h2
  · cases hw

private theorem transGen_not_to_w {loop : Bool} {v : ℕ → Bool} {x : WorldThm3}
    (h : Relation.TransGen (stepRel loop v) x .w) : False := by
  cases h with
  | single h1 => exact not_stepRel_to_w h1
  | tail _ hstep => exact not_stepRel_to_w hstep

private theorem transGen_wStar_elim {loop : Bool} {v : ℕ → Bool} {y : WorldThm3}
    (h : Relation.TransGen (stepRel loop v) .wStar y) : loop = true ∧ y = .wStar := by
  have aux : ∀ a b : WorldThm3, Relation.TransGen (stepRel loop v) a b →
      a = .wStar → loop = true ∧ b = .wStar := by
    intro a b hab
    induction hab with
    | single h1 =>
      rintro rfl
      rcases h1 with h1 | ⟨hl, _, rfl⟩
      · rcases mem_frameThm3_literal_iff.mp h1 with
          ⟨hw, _⟩ | ⟨_, _, _, _, _, hw, _⟩ | ⟨_, _, _, hw, _⟩ | ⟨hw, _⟩ <;> cases hw
      · exact ⟨hl, rfl⟩
    | tail _ hstep ih =>
      intro ha; rcases ih ha with ⟨hl, rfl⟩
      rcases hstep with h1 | ⟨_, _, rfl⟩
      · rcases mem_frameThm3_literal_iff.mp h1 with
          ⟨hw, _⟩ | ⟨_, _, _, _, _, hw, _⟩ | ⟨_, _, _, hw, _⟩ | ⟨hw, _⟩ <;> cases hw
      · exact ⟨hl, rfl⟩
  exact aux .wStar y h rfl

private theorem transGen_node_elim {loop : Bool} {v : ℕ → Bool} {k m : ℕ} {hk : 0 < k}
    {hm : m ≤ k} {y : WorldThm3} (h : Relation.TransGen (stepRel loop v) (.node k m hk hm) y) :
    (y = .wStar ∧ m = 0) ∨ ∃ (j : ℕ) (hj : j ≤ k), m < j ∧ y = .node k j hk hj := by
  have aux : ∀ a b : WorldThm3, Relation.TransGen (stepRel loop v) a b →
      ∀ (k m : ℕ) (hk : 0 < k) (hm : m ≤ k), a = .node k m hk hm →
        (b = .wStar ∧ m = 0) ∨ ∃ (j : ℕ) (hj : j ≤ k), m < j ∧ b = .node k j hk hj := by
    intro a b hab
    induction hab with
    | single h1 =>
      intro k m hk hm ha; subst ha
      rcases h1 with h1 | ⟨_, hw, _⟩
      · rcases mem_frameThm3_literal_iff.mp h1 with
          ⟨hw, _⟩ | ⟨k', m', hk', hm', hm1', h1', h2'⟩ | ⟨k', hk', hm', h1', hb⟩ | ⟨hw, _⟩
        · cases hw
        · cases h1'; exact Or.inr ⟨m + 1, hm1', Nat.lt_succ_self m, h2'⟩
        · cases h1'; exact Or.inl ⟨hb, rfl⟩
        · cases hw
      · cases hw
    | tail _ hstep ih =>
      intro k m hk hm ha
      rcases ih k m hk hm ha with ⟨rfl, rfl⟩ | ⟨j, hj, hmj, rfl⟩
      · rcases hstep with h1 | ⟨_, _, rfl⟩
        · rcases mem_frameThm3_literal_iff.mp h1 with
            ⟨hw, _⟩ | ⟨_, _, _, _, _, hw, _⟩ | ⟨_, _, _, hw, _⟩ | ⟨hw, _⟩ <;> cases hw
        · exact Or.inl ⟨rfl, rfl⟩
      · rcases hstep with h1 | ⟨_, hw, _⟩
        · rcases mem_frameThm3_literal_iff.mp h1 with
            ⟨hw, _⟩ | ⟨k', m', hk', hm', hm1', h1', h2'⟩ | ⟨k', hk', hm', h1', _⟩ | ⟨hw, _⟩
          · cases hw
          · cases h1'; exact Or.inr ⟨j + 1, hm1', Nat.lt_trans hmj (Nat.lt_succ_self j), h2'⟩
          · cases h1'; omega
          · cases hw
        · cases hw
  exact aux (.node k m hk hm) y h k m hk hm rfl

private theorem transGen_node_step {loop : Bool} {v : ℕ → Bool} {k m : ℕ} {hk : 0 < k}
    {hm : m ≤ k} {hm1 : m + 1 ≤ k} :
    Relation.TransGen (stepRel loop v) (.node k m hk hm) (.node k (m + 1) hk hm1) :=
  Relation.TransGen.single (Or.inl (mem_frameThm3_literal_iff.mpr
    (Or.inr (Or.inl ⟨k, m, hk, hm, hm1, rfl, rfl⟩))))

private theorem transGen_node_reach {loop : Bool} {v : ℕ → Bool} {k m₁ m₂ : ℕ} {hk : 0 < k}
    {h1 : m₁ ≤ k} {h2 : m₂ ≤ k} (hlt : m₁ < m₂) :
    Relation.TransGen (stepRel loop v) (.node k m₁ hk h1) (.node k m₂ hk h2) := by
  induction m₂ with
  | zero => omega
  | succ m₂ ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
    · exact Relation.TransGen.trans (ih (h2 := Nat.le_of_succ_le h2) hlt') transGen_node_step
    · exact transGen_node_step

/-- Transitive closure of `frameThm3_literal v`, still omitting `(w*, w*)`. -/
def frameThm3_transNoLoop (v : ℕ → Bool) : SetRel WorldThm3 WorldThm3 :=
  {p | Relation.TransGen (fun x y ↦ (x, y) ∈ frameThm3_literal v) p.1 p.2}

/-- Definitional expansion of `frameThm3_transNoLoop`. -/
lemma frameThm3_transNoLoop_def (v : ℕ → Bool) :
    frameThm3_transNoLoop v =
      {p | Relation.TransGen (fun x y ↦ (x, y) ∈ frameThm3_literal v) p.1 p.2} := rfl

/-- Membership characterization for `frameThm3_transNoLoop`. -/
@[simp, grind =] theorem mem_frameThm3_transNoLoop_iff {v : ℕ → Bool} {a b : WorldThm3} :
    (a, b) ∈ frameThm3_transNoLoop v ↔
      Relation.TransGen (fun x y ↦ (x, y) ∈ frameThm3_literal v) a b := Iff.rfl

private theorem mem_transNoLoop_iff_stepRel {v : ℕ → Bool} {a b : WorldThm3} :
    (a, b) ∈ frameThm3_transNoLoop v ↔ Relation.TransGen (stepRel false v) a b := by
  rw [mem_frameThm3_transNoLoop_iff, stepRel_false_eq]

/-- `frameThm3_transNoLoop v` is transitive. -/
theorem thm3_transNoLoop_isTrans (v : ℕ → Bool) : (frameThm3_transNoLoop v).IsTrans :=
  ⟨fun _ _ _ h1 h2 ↦ Relation.TransGen.trans h1 h2⟩

private theorem not_mem_transNoLoop_wStar {v : ℕ → Bool} {y : WorldThm3} :
    (WorldThm3.wStar, y) ∉ frameThm3_transNoLoop v := fun h ↦ by
  have ⟨hf, _⟩ := transGen_wStar_elim (mem_transNoLoop_iff_stepRel.mp h); cases hf

private theorem not_mem_transNoLoop_node_end {v : ℕ → Bool} {k : ℕ} {hk : 0 < k}
    {hm : k ≤ k} {y : WorldThm3} :
    (WorldThm3.node k k hk hm, y) ∉ frameThm3_transNoLoop v := fun h ↦ by
  rcases transGen_node_elim (mem_transNoLoop_iff_stepRel.mp h) with
    ⟨_, h0⟩ | ⟨_, _, hlt, _⟩ <;> omega

private theorem satisfies_axLob_frameThm3_transNoLoop {v : ℕ → Bool} {V : ℕ → Set WorldThm3} :
    ∀ x : WorldThm3,
      ((ModalFormula.var 0).box.nbhdImp (.var 0)).box.Satisfies (frameThm3_transNoLoop v) V x →
      (ModalFormula.var 0).box.Satisfies (frameThm3_transNoLoop v) V x := by
  have hnode : ∀ (k d m : ℕ) (hk : 0 < k) (hm : m ≤ k), k - m ≤ d →
      ((ModalFormula.var 0).box.nbhdImp (.var 0)).box.Satisfies
        (frameThm3_transNoLoop v) V (.node k m hk hm) →
      (ModalFormula.var 0).box.Satisfies (frameThm3_transNoLoop v) V (.node k m hk hm) := by
    intro k d
    induction d with
    | zero =>
      intro m hk hm hd _
      have hmk : m = k := by omega
      subst m
      rw [ModalFormula.satisfies_box]
      exact fun _ hy ↦ False.elim (not_mem_transNoLoop_node_end hy)
    | succ d ih =>
      intro m hk hm hd hbox
      rw [ModalFormula.satisfies_box]
      intro y hy
      rcases transGen_node_elim (mem_transNoLoop_iff_stepRel.mp hy) with
        ⟨rfl, _⟩ | ⟨j, hj, _, rfl⟩
      · have hwbox : (ModalFormula.var 0).box.Satisfies (frameThm3_transNoLoop v) V .wStar := by
          rw [ModalFormula.satisfies_box]
          exact fun _ hz ↦ False.elim (not_mem_transNoLoop_wStar hz)
        exact satisfies_nbhdImp.mp (ModalFormula.satisfies_box.mp hbox .wStar hy) hwbox
      · have hj_box : ((ModalFormula.var 0).box.nbhdImp (.var 0)).box.Satisfies
            (frameThm3_transNoLoop v) V (.node k j hk hj) := by
          rw [ModalFormula.satisfies_box]
          intro z hz
          exact ModalFormula.satisfies_box.mp hbox z
            ((thm3_transNoLoop_isTrans v).trans _ _ z hy hz)
        exact satisfies_nbhdImp.mp (ModalFormula.satisfies_box.mp hbox (.node k j hk hj) hy)
          (ih j hk hj (by omega) hj_box)
  intro x hbox
  cases x with
  | wStar =>
    rw [ModalFormula.satisfies_box]; exact fun _ hy ↦ False.elim (not_mem_transNoLoop_wStar hy)
  | node k m hk hm => exact hnode k (k - m) m hk hm (le_refl _) hbox
  | w =>
    rw [ModalFormula.satisfies_box]
    intro y hy
    have hybox : ((ModalFormula.var 0).box.nbhdImp (.var 0)).box.Satisfies
        (frameThm3_transNoLoop v) V y := by
      rw [ModalFormula.satisfies_box]
      intro z hz
      exact ModalFormula.satisfies_box.mp hbox z ((thm3_transNoLoop_isTrans v).trans .w y z hy hz)
    have hyp : (ModalFormula.var 0).box.Satisfies (frameThm3_transNoLoop v) V y := by
      cases y with
      | wStar =>
        rw [ModalFormula.satisfies_box]; exact fun _ hz ↦ False.elim (not_mem_transNoLoop_wStar hz)
      | node k m hk hm => exact hnode k (k - m) m hk hm (le_refl _) hybox
      | w => exact False.elim (transGen_not_to_w (mem_transNoLoop_iff_stepRel.mp hy))
    exact satisfies_nbhdImp.mp (ModalFormula.satisfies_box.mp hbox y hy) hyp

/-- `frameThm3_transNoLoop v` validates every formula of `logicWGrz`. -/
theorem thm3_transNoLoop_validOnFrame_logicWGrz (v : ℕ → Bool) {φ : ModalFormula ℕ}
    (hφ : φ ∈ logicWGrz) : φ.ValidOnFrame (frameThm3_transNoLoop v) := by
  have hGL : φ ∈ logicGL := logicWGrz_subset_logicGL hφ
  rw [logicGL_def] at hGL
  refine validOnFrame_of_mem_normalOfAxioms (frameThm3_transNoLoop v) ?_ hGL
  rintro _ rfl V x
  rw [axLob_def, satisfies_nbhdImp]
  exact satisfies_axLob_frameThm3_transNoLoop x

/-- Without `(w*, w*)`, `wStar` fails $\Diamond \top$ in `frameThm3_transNoLoop v`. -/
theorem thm3_transNoLoop_wStar_not_dia_top (v : ℕ → Bool) (V : ℕ → Set WorldThm3) :
    ¬ (ModalFormula.top : ModalFormula ℕ).dia.Satisfies (frameThm3_transNoLoop v) V .wStar := by
  rw [ModalFormula.satisfies_dia]
  exact fun ⟨_, hy, _⟩ ↦ not_mem_transNoLoop_wStar hy

/-- Without `(w*, w*)`, $\Diamond \Box^+ \Diamond \top$ fails at every world of
`frameThm3_transNoLoop v`. -/
theorem thm3_transNoLoop_not_dia_boxPlus_dia_top (v : ℕ → Bool) (V : ℕ → Set WorldThm3)
    (x : WorldThm3) :
    ¬ (boxPlus (ModalFormula.top : ModalFormula ℕ).dia).dia.Satisfies
      (frameThm3_transNoLoop v) V x := by
  rw [ModalFormula.satisfies_dia]
  rintro ⟨y, _, hy⟩
  rw [satisfies_boxPlus, ModalFormula.satisfies_box] at hy
  cases y with
  | wStar => exact thm3_transNoLoop_wStar_not_dia_top v V hy.1
  | w =>
    have hw_star : (WorldThm3.w, WorldThm3.wStar) ∈ frameThm3_transNoLoop v :=
      mem_transNoLoop_iff_stepRel.mpr (Relation.TransGen.single
        (Or.inl (mem_frameThm3_literal_iff.mpr (Or.inl ⟨rfl, fun h ↦ by cases h⟩))))
    exact thm3_transNoLoop_wStar_not_dia_top v V (hy.2 .wStar hw_star)
  | node k m hk hm =>
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · rw [ModalFormula.satisfies_dia] at hy
      exact let ⟨_, hz, _⟩ := hy.1; not_mem_transNoLoop_node_end hz
    · have hreach : (WorldThm3.node k m hk hm, WorldThm3.node k k hk (le_refl k)) ∈
          frameThm3_transNoLoop v := mem_transNoLoop_iff_stepRel.mpr (transGen_node_reach hlt)
      have hkk := hy.2 (.node k k hk (le_refl k)) hreach
      rw [ModalFormula.satisfies_dia] at hkk
      exact let ⟨_, hz, _⟩ := hkk; not_mem_transNoLoop_node_end hz

/-- Even after transitive closure (still omitting `(w*, w*)`), `beta3_repaired 1` fails at `.w`
when `v := fun _ ↦ true` and `v 1 = true`. -/
theorem thm3_transNoLoop_counterexample :
    let v : ℕ → Bool := fun _ ↦ true
    let V : ℕ → Set WorldThm3 := fun _ ↦ ∅
    v 1 = true ∧ ¬ (beta3_repaired 1).Satisfies (frameThm3_transNoLoop v) V .w ∧
      ¬ ((beta3_repaired 1).Satisfies (frameThm3_transNoLoop v) V .w ↔ v 1 = true) := by
  let v : ℕ → Bool := fun _ ↦ true
  let V : ℕ → Set WorldThm3 := fun _ ↦ ∅
  have hnsat : ¬ (beta3_repaired 1).Satisfies (frameThm3_transNoLoop v) V .w := by
    rw [beta3_repaired_def, ModalFormula.satisfies_dia]
    rintro ⟨y, _, hy⟩
    rw [alpha3_repaired_def, ModalFormula.satisfies_and] at hy
    exact thm3_transNoLoop_not_dia_boxPlus_dia_top v V y hy.1
  exact ⟨rfl, hnsat, fun hiff ↦ hnsat (hiff.mpr rfl)⟩

/-- Transitive closure of `frameThm3_literal v ∪ {(w*, w*)}` (adding `(w*, w*)` while keeping
`{(w, x) | x ≠ w}` literal). -/
def frameThm3_withLoopLiteralW (v : ℕ → Bool) : SetRel WorldThm3 WorldThm3 :=
  {p | Relation.TransGen (fun x y ↦ (x, y) ∈ frameThm3_literal v ∨ (x = .wStar ∧ y = .wStar))
    p.1 p.2}

/-- Definitional expansion of `frameThm3_withLoopLiteralW`. -/
lemma frameThm3_withLoopLiteralW_def (v : ℕ → Bool) :
    frameThm3_withLoopLiteralW v =
      {p | Relation.TransGen
        (fun x y ↦ (x, y) ∈ frameThm3_literal v ∨ (x = .wStar ∧ y = .wStar)) p.1 p.2} := rfl

/-- Membership characterization for `frameThm3_withLoopLiteralW`. -/
@[simp, grind =] theorem mem_frameThm3_withLoopLiteralW_iff {v : ℕ → Bool} {a b : WorldThm3} :
    (a, b) ∈ frameThm3_withLoopLiteralW v ↔
      Relation.TransGen (fun x y ↦ (x, y) ∈ frameThm3_literal v ∨ (x = .wStar ∧ y = .wStar))
        a b := Iff.rfl

private theorem mem_withLoopLiteralW_iff_stepRel {v : ℕ → Bool} {a b : WorldThm3} :
    (a, b) ∈ frameThm3_withLoopLiteralW v ↔ Relation.TransGen (stepRel true v) a b := by
  rw [mem_frameThm3_withLoopLiteralW_iff, stepRel_true_eq]

/-- `frameThm3_withLoopLiteralW v` is transitive. -/
theorem thm3_withLoopLiteralW_isTrans (v : ℕ → Bool) : (frameThm3_withLoopLiteralW v).IsTrans :=
  ⟨fun _ _ _ h1 h2 ↦ Relation.TransGen.trans h1 h2⟩

/-- Repaired accessibility relation on `WorldThm3`: `w` accesses `w*`, `w^k_m` for `m ≥ 1`, and
`w^k_0` iff `v k = true`; `w*` has a reflexive loop `(w*, w*)`; chain transitions are transitively
closed; and `w^k_0` accesses `w*`. -/
def frameThm3_repaired (v : ℕ → Bool) : SetRel WorldThm3 WorldThm3 :=
  {p | match p.1, p.2 with
    | .w, .wStar => True
    | .w, .node k m _ _ => if m = 0 then v k = true else True
    | .wStar, .wStar => True
    | .node k₁ m₁ _ _, .node k₂ m₂ _ _ => k₁ = k₂ ∧ m₁ < m₂
    | .node _ m₁ _ _, .wStar => m₁ = 0
    | _, _ => False}

/-- Definitional expansion of `frameThm3_repaired`. -/
lemma frameThm3_repaired_def (v : ℕ → Bool) :
    frameThm3_repaired v = {p : WorldThm3 × WorldThm3 | match p.1, p.2 with
      | .w, .wStar => True
      | .w, .node k m _ _ => if m = 0 then v k = true else True
      | .wStar, .wStar => True
      | .node k₁ m₁ _ _, .node k₂ m₂ _ _ => k₁ = k₂ ∧ m₁ < m₂
      | .node _ m₁ _ _, .wStar => m₁ = 0
      | _, _ => False} := rfl

/-- `frameThm3_repaired v` is transitive. -/
theorem thm3_repaired_isTrans (v : ℕ → Bool) : (frameThm3_repaired v).IsTrans := by
  refine ⟨fun x y z hxy hyz ↦ ?_⟩
  cases x with
  | wStar => cases y with | wStar => exact hyz | w | node _ _ _ _ => exact False.elim hxy
  | w => cases y with
    | w => exact False.elim hxy
    | wStar => cases z with | wStar => trivial | w | node _ _ _ _ => exact False.elim hyz
    | node k₁ m₁ _ _ => cases z with
      | w => exact False.elim hyz
      | wStar => trivial
      | node k₂ m₂ _ _ =>
        have h : k₁ = k₂ ∧ m₁ < m₂ := hyz; have hm2 : m₂ ≠ 0 := by omega
        change (if m₂ = 0 then v k₂ = true else True); split_ifs; exact False.elim (hm2 ‹_›)
  | node k₁ m₁ _ _ => cases y with
    | w => exact False.elim hxy
    | wStar => cases z with | wStar => exact hxy | w | node _ _ _ _ => exact False.elim hyz
    | node k₂ m₂ _ _ => cases z with
      | w => exact False.elim hyz
      | wStar => have hm2 : m₂ = 0 := hyz; have h : k₁ = k₂ ∧ m₁ < m₂ := hxy; omega
      | node k₃ m₃ _ _ =>
        have h1 : k₁ = k₂ ∧ m₁ < m₂ := hxy; have h2 : k₂ = k₃ ∧ m₂ < m₃ := hyz
        exact ⟨h1.1.trans h2.1, lt_trans h1.2 h2.2⟩

private theorem validOnFrame_axWGrz_of_shape (R : SetRel WorldThm3 WorldThm3)
    (hTrans : R.IsTrans) (hNoToW : ∀ x : WorldThm3, (x, .w) ∉ R)
    (hWStar : ∀ y : WorldThm3, (WorldThm3.wStar, y) ∈ R ↔ y = .wStar)
    (hNode : ∀ {k m : ℕ} {hk : 0 < k} {hm : m ≤ k} {y : WorldThm3},
      (WorldThm3.node k m hk hm, y) ∈ R →
        (y = .wStar ∧ m = 0) ∨ ∃ (j : ℕ) (hj : j ≤ k), m < j ∧ y = .node k j hk hj) :
    axWGrz.ValidOnFrame R := by
  intro V x
  rw [axWGrz_def, satisfies_nbhdImp, satisfies_boxPlus]
  have hwStar : ∀ {V' : ℕ → Set WorldThm3},
      (((ModalFormula.var 0).nbhdImp (ModalFormula.var 0).box).box.nbhdImp
        (.var 0)).Satisfies R V' .wStar →
      ((((ModalFormula.var 0).nbhdImp (ModalFormula.var 0).box).box.nbhdImp
        (.var 0)).box).Satisfies R V' .wStar →
      (ModalFormula.var 0).Satisfies R V' .wStar := by
    intro V' h1 _; by_contra hnp
    have hnb : ¬ ((ModalFormula.var 0).nbhdImp (ModalFormula.var 0).box).box.Satisfies
        R V' .wStar := fun h ↦ hnp (satisfies_nbhdImp.mp h1 h)
    rw [ModalFormula.satisfies_box] at hnb; push Not at hnb
    rcases hnb with ⟨u, hwu, hnu⟩; rw [hWStar] at hwu; subst hwu
    have hbox : (ModalFormula.var 0).box.Satisfies R V' .wStar := by
      rw [ModalFormula.satisfies_box]; intro z hz; rw [hWStar] at hz; subst hz
      by_contra h; exact hnu (satisfies_nbhdImp.mpr fun hp ↦ False.elim (h hp))
    exact hnu (satisfies_nbhdImp.mpr fun _ ↦ hbox)
  have hnode_ok : ∀ (k d m : ℕ) (hk : 0 < k) (hm : m ≤ k), k - m ≤ d →
      (((ModalFormula.var 0).nbhdImp (ModalFormula.var 0).box).box.nbhdImp
        (.var 0)).Satisfies R V (.node k m hk hm) →
      ((((ModalFormula.var 0).nbhdImp (ModalFormula.var 0).box).box.nbhdImp
        (.var 0)).box).Satisfies R V (.node k m hk hm) →
      (ModalFormula.var 0).Satisfies R V (.node k m hk hm) := by
    intro k d
    induction d with
    | zero =>
      intro m hk hm hd h1 _; have hmk : m = k := by omega
      subst m; by_contra hnp
      have hnb : ¬ ((ModalFormula.var 0).nbhdImp (ModalFormula.var 0).box).box.Satisfies
          R V (.node k k hk hm) := fun h ↦ hnp (satisfies_nbhdImp.mp h1 h)
      rw [ModalFormula.satisfies_box] at hnb; push Not at hnb
      rcases hnb with ⟨u, hku, _⟩; rcases hNode hku with ⟨_, hk0⟩ | ⟨_, _, hlt, _⟩ <;> omega
    | succ d ih =>
      intro m hk hm hd h1 hbox; by_contra hnp
      have hnb : ¬ ((ModalFormula.var 0).nbhdImp (ModalFormula.var 0).box).box.Satisfies
          R V (.node k m hk hm) := fun h ↦ hnp (satisfies_nbhdImp.mp h1 h)
      rw [ModalFormula.satisfies_box] at hnb; push Not at hnb
      rcases hnb with ⟨u₁, hmu₁, hnu₁⟩
      have hu₁p : (ModalFormula.var 0).Satisfies R V u₁ := by
        by_contra h; exact hnu₁ (satisfies_nbhdImp.mpr fun hp ↦ False.elim (h hp))
      have hu₁nb : ¬ (ModalFormula.var 0).box.Satisfies R V u₁ :=
        fun hb ↦ hnu₁ (satisfies_nbhdImp.mpr fun _ ↦ hb)
      rcases hNode hmu₁ with ⟨rfl, _⟩ | ⟨m₁, hm₁, hmm₁, rfl⟩
      · apply hu₁nb; rw [ModalFormula.satisfies_box]
        intro z hz; rw [hWStar] at hz; exact hz ▸ hu₁p
      · rw [ModalFormula.satisfies_box] at hu₁nb; push Not at hu₁nb
        rcases hu₁nb with ⟨u₂, hu₁u₂, hnu₂p⟩
        rcases hNode hu₁u₂ with ⟨rfl, hm₁0⟩ | ⟨m₂, hm₂, hm₁₂, rfl⟩
        · omega
        · have hmu₂ := hTrans.trans (.node k m hk hm) (.node k m₁ hk hm₁)
            (.node k m₂ hk hm₂) hmu₁ hu₁u₂
          have hu₂_box : ((((ModalFormula.var 0).nbhdImp (ModalFormula.var 0).box).box.nbhdImp
              (.var 0)).box).Satisfies R V (.node k m₂ hk hm₂) := by
            rw [ModalFormula.satisfies_box]; intro z hz
            exact ModalFormula.satisfies_box.mp hbox z
              (hTrans.trans (.node k m hk hm) (.node k m₂ hk hm₂) z hmu₂ hz)
          exact hnu₂p (ih m₂ hk hm₂ (by omega)
            (ModalFormula.satisfies_box.mp hbox (.node k m₂ hk hm₂) hmu₂) hu₂_box)
  rintro ⟨h1, hbox⟩
  cases x with
  | wStar => exact hwStar h1 hbox
  | node k m hk hm => exact hnode_ok k (k - m) m hk hm (le_refl _) h1 hbox
  | w =>
    by_contra hnp
    have hnb : ¬ ((ModalFormula.var 0).nbhdImp (ModalFormula.var 0).box).box.Satisfies
        R V .w := fun h ↦ hnp (satisfies_nbhdImp.mp h1 h)
    rw [ModalFormula.satisfies_box] at hnb; push Not at hnb
    rcases hnb with ⟨u₁, hwu₁, hnu₁⟩
    have hu₁p : (ModalFormula.var 0).Satisfies R V u₁ := by
      by_contra h; exact hnu₁ (satisfies_nbhdImp.mpr fun hp ↦ False.elim (h hp))
    have hu₁nb : ¬ (ModalFormula.var 0).box.Satisfies R V u₁ :=
      fun hb ↦ hnu₁ (satisfies_nbhdImp.mpr fun _ ↦ hb)
    cases u₁ with
    | w => exact hNoToW .w hwu₁
    | wStar =>
      apply hu₁nb; rw [ModalFormula.satisfies_box]
      intro z hz; rw [hWStar] at hz; exact hz ▸ hu₁p
    | node k m hk hm =>
      rw [ModalFormula.satisfies_box] at hu₁nb; push Not at hu₁nb
      rcases hu₁nb with ⟨u₂, hu₁u₂, hnu₂p⟩
      have hwu₂ := hTrans.trans .w (.node k m hk hm) u₂ hwu₁ hu₁u₂
      have hu₂_1 := ModalFormula.satisfies_box.mp hbox u₂ hwu₂
      have hu₂_box : ((((ModalFormula.var 0).nbhdImp (ModalFormula.var 0).box).box.nbhdImp
          (.var 0)).box).Satisfies R V u₂ := by
        rw [ModalFormula.satisfies_box]; intro z hz
        exact ModalFormula.satisfies_box.mp hbox z (hTrans.trans .w u₂ z hwu₂ hz)
      cases u₂ with
      | w => exact hNoToW (.node k m hk hm) hu₁u₂
      | wStar => exact hnu₂p (hwStar hu₂_1 hu₂_box)
      | node k' m' hk' hm' =>
        exact hnu₂p (hnode_ok k' (k' - m') m' hk' hm' (le_refl _) hu₂_1 hu₂_box)

private theorem mem_withLoopLiteralW_wStar_iff {v : ℕ → Bool} {y : WorldThm3} :
    (WorldThm3.wStar, y) ∈ frameThm3_withLoopLiteralW v ↔ y = .wStar :=
  ⟨fun h ↦ (transGen_wStar_elim (mem_withLoopLiteralW_iff_stepRel.mp h)).2,
    fun h ↦ match y, h with
      | .wStar, rfl => mem_withLoopLiteralW_iff_stepRel.mpr
          (Relation.TransGen.single (Or.inr ⟨rfl, rfl, rfl⟩))⟩

/-- `frameThm3_withLoopLiteralW v` validates every formula of `logicWGrz`. -/
theorem thm3_withLoopLiteralW_validOnFrame_logicWGrz (v : ℕ → Bool) {φ : ModalFormula ℕ}
    (hφ : φ ∈ logicWGrz) : φ.ValidOnFrame (frameThm3_withLoopLiteralW v) := by
  rw [logicWGrz_def] at hφ
  refine validOnFrame_of_mem_normalOfAxioms (frameThm3_withLoopLiteralW v) ?_ hφ
  rintro _ rfl
  exact validOnFrame_axWGrz_of_shape (frameThm3_withLoopLiteralW v)
    (thm3_withLoopLiteralW_isTrans v)
    (fun _ h ↦ transGen_not_to_w (mem_withLoopLiteralW_iff_stepRel.mp h))
    (fun _ ↦ mem_withLoopLiteralW_wStar_iff)
    (fun h ↦ transGen_node_elim (mem_withLoopLiteralW_iff_stepRel.mp h))

/-- `frameThm3_repaired v` validates every formula of `logicWGrz`. -/
theorem thm3_repaired_validOnFrame_logicWGrz (v : ℕ → Bool) {φ : ModalFormula ℕ}
    (hφ : φ ∈ logicWGrz) : φ.ValidOnFrame (frameThm3_repaired v) := by
  rw [logicWGrz_def] at hφ
  refine validOnFrame_of_mem_normalOfAxioms (frameThm3_repaired v) ?_ hφ
  rintro _ rfl
  refine validOnFrame_axWGrz_of_shape (frameThm3_repaired v)
    (thm3_repaired_isTrans v) (fun x h ↦ by cases x <;> exact h)
    (fun y ↦ by cases y <;> simp [frameThm3_repaired_def]) ?_
  intro k m hk hm y hy
  cases y with
  | w => exact False.elim hy
  | wStar => have hm0 : m = 0 := hy; exact Or.inl ⟨rfl, hm0⟩
  | node k' m' hk' hm' =>
    have hk'eq : k = k' ∧ m < m' := hy
    rcases hk'eq with ⟨rfl, hlt⟩; exact Or.inr ⟨m', hm', hlt, rfl⟩

/-- Even when `v := fun _ ↦ false`, keeping `W \ {w}` literal places `(w, node 1 0)` in
`frameThm3_withLoopLiteralW v`. -/
theorem thm3_withLoopLiteralW_w_to_node10 (v : ℕ → Bool) :
    (WorldThm3.w, WorldThm3.node 1 0 (by omega) (by omega)) ∈ frameThm3_withLoopLiteralW v :=
  mem_withLoopLiteralW_iff_stepRel.mpr (Relation.TransGen.single
    (Or.inl (mem_frameThm3_literal_iff.mpr (Or.inl ⟨rfl, fun h ↦ by cases h⟩))))

private theorem not_satisfies_delta2_repaired_wStar (R : SetRel WorldThm3 WorldThm3)
    (hWStar : ∀ y : WorldThm3, (WorldThm3.wStar, y) ∈ R ↔ y = .wStar)
    (V : ℕ → Set WorldThm3) (n : ℕ) : ¬ (delta2_repaired n).Satisfies R V .wStar := by
  induction n with
  | zero =>
    rw [delta2_repaired_zero, ModalFormula.satisfies_box]
    exact fun h ↦ ModalFormula.satisfies_bot R V .wStar (h .wStar ((hWStar .wStar).mpr rfl))
  | succ m ih =>
    rw [delta2_repaired_succ, ModalFormula.satisfies_dia]
    rintro ⟨y, hy, hsat⟩; rw [hWStar] at hy; subst hy; exact ih hsat

private theorem satisfies_delta2_repaired_zero_node_iff (R : SetRel WorldThm3 WorldThm3)
    (hNodeElim : ∀ {k m : ℕ} {hk : 0 < k} {hm : m ≤ k} {y : WorldThm3},
      (WorldThm3.node k m hk hm, y) ∈ R →
        (y = .wStar ∧ m = 0) ∨ ∃ (j : ℕ) (hj : j ≤ k), m < j ∧ y = .node k j hk hj)
    (hNodeStep : ∀ {k m : ℕ} {hk : 0 < k} {hm : m ≤ k} {hm1 : m + 1 ≤ k},
      (WorldThm3.node k m hk hm, WorldThm3.node k (m + 1) hk hm1) ∈ R)
    (V : ℕ → Set WorldThm3) {k m : ℕ} (hk : 0 < k) (hm : m ≤ k) :
    (delta2_repaired 0).Satisfies R V (.node k m hk hm) ↔ m = k := by
  rw [delta2_repaired_zero, ModalFormula.satisfies_box]
  constructor
  · intro h; by_contra hne
    exact ModalFormula.satisfies_bot R V (.node k (m + 1) hk (Nat.lt_of_le_of_ne hm hne))
      (h _ hNodeStep)
  · rintro rfl y hy; rcases hNodeElim hy with ⟨_, hk0⟩ | ⟨_, _, hlt, _⟩ <;> omega

private theorem satisfies_delta2_repaired_succ_node_iff (R : SetRel WorldThm3 WorldThm3)
    (hWStar : ∀ y : WorldThm3, (WorldThm3.wStar, y) ∈ R ↔ y = .wStar)
    (hNodeElim : ∀ {k m : ℕ} {hk : 0 < k} {hm : m ≤ k} {y : WorldThm3},
      (WorldThm3.node k m hk hm, y) ∈ R →
        (y = .wStar ∧ m = 0) ∨ ∃ (j : ℕ) (hj : j ≤ k), m < j ∧ y = .node k j hk hj)
    (hNodeStep : ∀ {k m : ℕ} {hk : 0 < k} {hm : m ≤ k} {hm1 : m + 1 ≤ k},
      (WorldThm3.node k m hk hm, WorldThm3.node k (m + 1) hk hm1) ∈ R)
    (hNodeEnd : ∀ {k m : ℕ} {hk : 0 < k} {hm : m ≤ k}, m < k →
      (WorldThm3.node k m hk hm, WorldThm3.node k k hk (le_refl k)) ∈ R)
    (V : ℕ → Set WorldThm3) (n : ℕ) {k m : ℕ} (hk : 0 < k) (hm : m ≤ k) :
    (delta2_repaired (n + 1)).Satisfies R V (.node k m hk hm) ↔ m + (n + 1) ≤ k := by
  induction n generalizing m with
  | zero =>
    rw [delta2_repaired_succ, ModalFormula.satisfies_dia]
    constructor
    · rintro ⟨y, hy, hsat⟩
      rcases hNodeElim hy with ⟨rfl, _⟩ | ⟨j, hj, _, rfl⟩
      · exact False.elim (not_satisfies_delta2_repaired_wStar R hWStar V 0 hsat)
      · have hjk := (satisfies_delta2_repaired_zero_node_iff R hNodeElim hNodeStep
          V hk hj).mp hsat; omega
    · intro hle
      exact ⟨.node k k hk (le_refl k), hNodeEnd (by omega),
        (satisfies_delta2_repaired_zero_node_iff R hNodeElim hNodeStep
          V hk (le_refl k)).mpr rfl⟩
  | succ n ih =>
    rw [delta2_repaired_succ, ModalFormula.satisfies_dia]
    constructor
    · rintro ⟨y, hy, hsat⟩
      rcases hNodeElim hy with ⟨rfl, _⟩ | ⟨j, hj, _, rfl⟩
      · exact False.elim (not_satisfies_delta2_repaired_wStar R hWStar V (n + 1) hsat)
      · have hjn := (ih hj).mp hsat; omega
    · intro hle
      have hm1 : m + 1 ≤ k := by omega
      exact ⟨.node k (m + 1) hk hm1, hNodeStep, (ih hm1).mpr (by omega)⟩

private theorem satisfies_dia_boxPlus_dia_top_node_iff (R : SetRel WorldThm3 WorldThm3)
    (hWStar : ∀ y : WorldThm3, (WorldThm3.wStar, y) ∈ R ↔ y = .wStar)
    (hNodeElim : ∀ {k m : ℕ} {hk : 0 < k} {hm : m ≤ k} {y : WorldThm3},
      (WorldThm3.node k m hk hm, y) ∈ R →
        (y = .wStar ∧ m = 0) ∨ ∃ (j : ℕ) (hj : j ≤ k), m < j ∧ y = .node k j hk hj)
    (hNodeWStar : ∀ {k : ℕ} {hk : 0 < k} {hm : 0 ≤ k}, (WorldThm3.node k 0 hk hm, .wStar) ∈ R)
    (hNodeEnd : ∀ {k m : ℕ} {hk : 0 < k} {hm : m ≤ k}, m < k →
      (WorldThm3.node k m hk hm, WorldThm3.node k k hk (le_refl k)) ∈ R)
    (V : ℕ → Set WorldThm3) {k m : ℕ} (hk : 0 < k) (hm : m ≤ k) :
    (boxPlus (ModalFormula.top : ModalFormula ℕ).dia).dia.Satisfies
      R V (.node k m hk hm) ↔ m = 0 := by
  constructor
  · rw [ModalFormula.satisfies_dia]; rintro ⟨y, hy, hybp⟩
    rw [satisfies_boxPlus, ModalFormula.satisfies_box] at hybp
    rcases hNodeElim hy with ⟨_, hm0⟩ | ⟨j, hj, _, rfl⟩
    · exact hm0
    · exfalso
      rcases Nat.eq_or_lt_of_le hj with rfl | hjk
      · rw [ModalFormula.satisfies_dia] at hybp; rcases hybp.1 with ⟨z, hz, _⟩
        rcases hNodeElim hz with ⟨_, hk0⟩ | ⟨_, _, hlt, _⟩ <;> omega
      · have hkk := hybp.2 (.node k k hk (le_refl k)) (hNodeEnd hjk)
        rw [ModalFormula.satisfies_dia] at hkk; rcases hkk with ⟨z, hz, _⟩
        rcases hNodeElim hz with ⟨_, hk0⟩ | ⟨_, _, hlt, _⟩ <;> omega
  · rintro rfl; rw [ModalFormula.satisfies_dia]
    refine ⟨.wStar, hNodeWStar, ?_⟩
    rw [satisfies_boxPlus, ModalFormula.satisfies_dia, ModalFormula.satisfies_box]
    refine ⟨⟨.wStar, (hWStar .wStar).mpr rfl, ModalFormula.satisfies_top R V .wStar⟩, ?_⟩
    intro z hz; rw [hWStar] at hz; subst hz; rw [ModalFormula.satisfies_dia]
    exact ⟨.wStar, (hWStar .wStar).mpr rfl, ModalFormula.satisfies_top R V .wStar⟩

/-- With `(w*, w*)` and transitivity, keeping `{(w, x) | x ≠ w}` literally gives
`w ⊨ beta3_repaired 1` even for `v := fun _ ↦ false`. -/
theorem thm3_withLoopLiteralW_counterexample :
    let v : ℕ → Bool := fun _ ↦ false
    let V : ℕ → Set WorldThm3 := fun _ ↦ ∅
    v 1 = false ∧ (beta3_repaired 1).Satisfies (frameThm3_withLoopLiteralW v) V .w ∧
      ¬ ((beta3_repaired 1).Satisfies (frameThm3_withLoopLiteralW v) V .w ↔ v 1 = true) := by
  let v : ℕ → Bool := fun _ ↦ false; let V : ℕ → Set WorldThm3 := fun _ ↦ ∅
  have hk1 : 0 < (1 : ℕ) := by omega
  have h01 : (0 : ℕ) ≤ 1 := by omega
  have hNodeWStar : ∀ {k : ℕ} {hk : 0 < k} {hm : 0 ≤ k},
      (WorldThm3.node k 0 hk hm, WorldThm3.wStar) ∈ frameThm3_withLoopLiteralW v :=
    fun {k hk hm} ↦ mem_withLoopLiteralW_iff_stepRel.mpr (Relation.TransGen.single
      (Or.inl (mem_frameThm3_literal_iff.mpr (Or.inr (Or.inr (Or.inl ⟨k, hk, hm, rfl, rfl⟩))))))
  have hsat : (beta3_repaired 1).Satisfies (frameThm3_withLoopLiteralW v) V .w := by
    rw [beta3_repaired_def, ModalFormula.satisfies_dia]
    refine ⟨.node 1 0 hk1 h01, thm3_withLoopLiteralW_w_to_node10 v, ?_⟩
    rw [alpha3_repaired_def, ModalFormula.satisfies_and, alpha2_repaired_def,
      ModalFormula.satisfies_and, ModalFormula.satisfies_neg]
    have hguard := (satisfies_dia_boxPlus_dia_top_node_iff (frameThm3_withLoopLiteralW v)
      (fun _ ↦ mem_withLoopLiteralW_wStar_iff)
      (fun h ↦ transGen_node_elim (mem_withLoopLiteralW_iff_stepRel.mp h)) hNodeWStar
      (fun hlt ↦ mem_withLoopLiteralW_iff_stepRel.mpr (transGen_node_reach hlt)) V hk1 h01).mpr rfl
    have hd1 := (satisfies_delta2_repaired_succ_node_iff (frameThm3_withLoopLiteralW v)
      (fun _ ↦ mem_withLoopLiteralW_wStar_iff)
      (fun h ↦ transGen_node_elim (mem_withLoopLiteralW_iff_stepRel.mp h))
      (mem_withLoopLiteralW_iff_stepRel.mpr transGen_node_step)
      (fun hlt ↦ mem_withLoopLiteralW_iff_stepRel.mpr (transGen_node_reach hlt)) V 0 hk1 h01).mpr
      (by omega)
    have hnd2 : ¬ (delta2_repaired 2).Satisfies (frameThm3_withLoopLiteralW v) V
        (.node 1 0 hk1 h01) := by
      rw [satisfies_delta2_repaired_succ_node_iff (frameThm3_withLoopLiteralW v)
        (fun _ ↦ mem_withLoopLiteralW_wStar_iff)
        (fun h ↦ transGen_node_elim (mem_withLoopLiteralW_iff_stepRel.mp h))
        (mem_withLoopLiteralW_iff_stepRel.mpr transGen_node_step)
        (fun hlt ↦ mem_withLoopLiteralW_iff_stepRel.mpr (transGen_node_reach hlt)) V 1 hk1 h01]
      omega
    exact ⟨hguard, hd1, hnd2⟩
  refine ⟨rfl, hsat, fun hiff ↦ ?_⟩
  have hf := hiff.mp hsat; simp at hf

/-- On the repaired frame `frameThm3_repaired v`, `beta3_repaired k` holds at `.w` if and only
if `v k = true` for every positive index `k > 0`. -/
theorem thm3_repaired_iff_pos (v : ℕ → Bool) (V : ℕ → Set WorldThm3) {k : ℕ} (hk : 0 < k) :
    (beta3_repaired k).Satisfies (frameThm3_repaired v) V .w ↔ v k = true := by
  have hWStar : ∀ y : WorldThm3, (WorldThm3.wStar, y) ∈ frameThm3_repaired v ↔ y = .wStar := by
    intro y; cases y <;> simp [frameThm3_repaired_def]
  have hNodeElim : ∀ {k' m : ℕ} {hk' : 0 < k'} {hm : m ≤ k'} {y : WorldThm3},
      (WorldThm3.node k' m hk' hm, y) ∈ frameThm3_repaired v →
        (y = .wStar ∧ m = 0) ∨ ∃ (j : ℕ) (hj : j ≤ k'), m < j ∧ y = .node k' j hk' hj := by
    intro k' m hk' hm y hy
    cases y with
    | w => exact False.elim hy
    | wStar => have hm0 : m = 0 := hy; exact Or.inl ⟨rfl, hm0⟩
    | node k'' m'' hk'' hm'' =>
      have hk''eq : k' = k'' ∧ m < m'' := hy
      rcases hk''eq with ⟨rfl, hlt⟩; exact Or.inr ⟨m'', hm'', hlt, rfl⟩
  have hStep : ∀ {k' m : ℕ} {hk' : 0 < k'} {hm : m ≤ k'} {hm1 : m + 1 ≤ k'},
      (WorldThm3.node k' m hk' hm, WorldThm3.node k' (m + 1) hk' hm1) ∈ frameThm3_repaired v :=
    fun {k' m hk' hm hm1} ↦ ⟨rfl, Nat.lt_succ_self m⟩
  have hNodeWStar : ∀ {k' : ℕ} {hk' : 0 < k'} {hm : 0 ≤ k'},
      (WorldThm3.node k' 0 hk' hm, WorldThm3.wStar) ∈ frameThm3_repaired v := fun {_ _ _} ↦ rfl
  have hNodeEnd : ∀ {k' m : ℕ} {hk' : 0 < k'} {hm : m ≤ k'}, m < k' →
      (WorldThm3.node k' m hk' hm, WorldThm3.node k' k' hk' (le_refl k')) ∈ frameThm3_repaired v :=
    fun {_ _ _ _} hlt ↦ ⟨rfl, hlt⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [beta3_repaired_def, ModalFormula.satisfies_dia]
  constructor
  · rintro ⟨y, hwy, hy⟩
    rw [alpha3_repaired_def, ModalFormula.satisfies_and, alpha2_repaired_def,
      ModalFormula.satisfies_and, ModalFormula.satisfies_neg] at hy
    cases y with
    | w => exact False.elim hwy
    | wStar =>
      exact False.elim (not_satisfies_delta2_repaired_wStar (frameThm3_repaired v)
        hWStar V (m + 1) hy.2.1)
    | node k' m' hk' hm' =>
      have hm0 : m' = 0 := (satisfies_dia_boxPlus_dia_top_node_iff (frameThm3_repaired v)
        hWStar hNodeElim hNodeWStar hNodeEnd V hk' hm').mp hy.1
      subst hm0
      have hle1 := (satisfies_delta2_repaired_succ_node_iff (frameThm3_repaired v)
        hWStar hNodeElim hStep hNodeEnd V m hk' hm').mp hy.2.1
      have hgt2 : ¬ 0 + (m + 2) ≤ k' := fun h ↦ hy.2.2
        ((satisfies_delta2_repaired_succ_node_iff (frameThm3_repaired v)
          hWStar hNodeElim hStep hNodeEnd V (m + 1) hk' hm').mpr h)
      have hk_eq : k' = m + 1 := by omega
      subst hk_eq; simpa [frameThm3_repaired_def] using hwy
  · intro hv
    refine ⟨.node (m + 1) 0 hk (Nat.zero_le _), by simpa [frameThm3_repaired_def] using hv, ?_⟩
    rw [alpha3_repaired_def, ModalFormula.satisfies_and, alpha2_repaired_def,
      ModalFormula.satisfies_and, ModalFormula.satisfies_neg]
    refine ⟨(satisfies_dia_boxPlus_dia_top_node_iff (frameThm3_repaired v)
      hWStar hNodeElim hNodeWStar hNodeEnd V hk (Nat.zero_le _)).mpr rfl,
      (satisfies_delta2_repaired_succ_node_iff (frameThm3_repaired v)
        hWStar hNodeElim hStep hNodeEnd V m hk (Nat.zero_le _)).mpr (by omega), ?_⟩
    rw [satisfies_delta2_repaired_succ_node_iff (frameThm3_repaired v)
      hWStar hNodeElim hStep hNodeEnd V (m + 1) hk (Nat.zero_le _)]
    omega

/-- Under empty valuation `V 0 = ∅` and `v := fun _ ↦ true`, the literal `beta3_literal 1`
fails at `.w` on `frameThm3_repaired v` while `v 1 = true`. -/
theorem thm3_lit_emptyVal_counterexample :
    let v : ℕ → Bool := fun _ ↦ true
    let V : ℕ → Set WorldThm3 := fun _ ↦ ∅
    v 1 = true ∧ ¬ (beta3_literal 1).Satisfies (frameThm3_repaired v) V .w ∧
      ¬ ((beta3_literal 1).Satisfies (frameThm3_repaired v) V .w ↔ v 1 = true) := by
  let v : ℕ → Bool := fun _ ↦ true; let V : ℕ → Set WorldThm3 := fun _ ↦ ∅
  have hnsat : ¬ (beta3_literal 1).Satisfies (frameThm3_repaired v) V .w := by
    rw [beta3_literal_def, ModalFormula.satisfies_dia]
    rintro ⟨y, _, hy⟩; rw [ModalFormula.satisfies_and, ModalFormula.satisfies_var] at hy; exact hy.1
  exact ⟨rfl, hnsat, fun hiff ↦ hnsat (hiff.mpr rfl)⟩

/-- At index `k = 0`, `beta3_repaired 0` is unsatisfiable at every world of any frame (since
$\Diamond \Box^+ \Diamond \top$ requires a successor while $\delta'_0 = \Box \bot$ forbids one);
in particular on `frameThm3_repaired (fun _ ↦ true)`, `.w ⊭ beta3_repaired 0` while `v 0 = true`.
-/
theorem thm3_repaired_k0_counterexample :
    let v : ℕ → Bool := fun _ ↦ true
    let V : ℕ → Set WorldThm3 := fun _ ↦ ∅
    v 0 = true ∧ ¬ (beta3_repaired 0).Satisfies (frameThm3_repaired v) V .w ∧
      ¬ ((beta3_repaired 0).Satisfies (frameThm3_repaired v) V .w ↔ v 0 = true) := by
  let v : ℕ → Bool := fun _ ↦ true; let V : ℕ → Set WorldThm3 := fun _ ↦ ∅
  have hnsat : ¬ (beta3_repaired 0).Satisfies (frameThm3_repaired v) V .w := by
    rw [beta3_repaired_def, ModalFormula.satisfies_dia]
    rintro ⟨y, _, hy⟩
    rw [alpha3_repaired_def, ModalFormula.satisfies_and, alpha2_repaired_def,
      ModalFormula.satisfies_and, delta2_repaired_zero, ModalFormula.satisfies_dia,
      ModalFormula.satisfies_box] at hy
    rcases hy.1 with ⟨z, hyz, _⟩
    exact ModalFormula.satisfies_bot (frameThm3_repaired v) V z (hy.2.1 z hyz)
  exact ⟨rfl, hnsat, fun hiff ↦ hnsat (hiff.mpr rfl)⟩

end Errata

end Papers.arxiv_2507_09136
